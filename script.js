(() => {
    'use strict';
  
    // =========================================================================
    // CONSTANTS & WORLD PARAMETERS
    // =========================================================================
    const MAP_SIZE = 512;
    const TILE_WORLD = 512.0;
    const SEA_LEVEL = 0.34;
    const HEIGHT_SCALE = 76.0;
    const CLOUD_BASE = 46.0;
    const CLOUD_TOP = 57.0;
    const SUN_DIR = normalize3([-0.82, 0.23, -0.52]);
    const VIEW_NAMES = ['TOP-DOWN', 'CHASE', 'COCKPIT'];
  
    // =========================================================================
    // MATH HELPERS
    // =========================================================================
    function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }
    function lerp(a, b, t) { return a + (b - a) * t; }
    function smoothstep(t) { t = clamp(t, 0, 1); return t * t * (3 - 2 * t); }
    function normalize3(v) {
      const l = Math.hypot(v[0], v[1], v[2]) || 1;
      return [v[0] / l, v[1] / l, v[2] / l];
    }
    function cross3(a, b) {
      return [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0]
      ];
    }
    function dot3(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
    function add3(a, b) { return [a[0] + b[0], a[1] + b[1], a[2] + b[2]]; }
    function sub3(a, b) { return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]; }
    function scale3(v, s) { return [v[0] * s, v[1] * s, v[2] * s]; }
    function dist3(a, b) { return Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]); }
    function wrapAngle(a) {
      while (a > Math.PI) a -= Math.PI * 2;
      while (a < -Math.PI) a += Math.PI * 2;
      return a;
    }
  
    function mat4Perspective(fovY, aspect, near, far) {
      const f = 1.0 / Math.tan(fovY * 0.5);
      const nf = 1.0 / (near - far);
      return new Float32Array([
        f / aspect, 0, 0, 0,
        0, f, 0, 0,
        0, 0, (far + near) * nf, -1,
        0, 0, 2 * far * near * nf, 0
      ]);
    }
  
    function mat4LookAt(eye, target, up) {
      const z = normalize3(sub3(eye, target));
      const x = normalize3(cross3(up, z));
      const y = cross3(z, x);
      return new Float32Array([
        x[0], y[0], z[0], 0,
        x[1], y[1], z[1], 0,
        x[2], y[2], z[2], 0,
        -dot3(x, eye), -dot3(y, eye), -dot3(z, eye), 1
      ]);
    }
  
    function mat4Mul(a, b) {
      const out = new Float32Array(16);
      for (let c = 0; c < 4; c++) {
        for (let r = 0; r < 4; r++) {
          out[c * 4 + r] =
            a[0 * 4 + r] * b[c * 4 + 0] +
            a[1 * 4 + r] * b[c * 4 + 1] +
            a[2 * 4 + r] * b[c * 4 + 2] +
            a[3 * 4 + r] * b[c * 4 + 3];
        }
      }
      return out;
    }
  
    function mat4BasisPos(right, up, back, pos, scale = 1.0) {
      return new Float32Array([
        right[0] * scale, right[1] * scale, right[2] * scale, 0,
        up[0] * scale, up[1] * scale, up[2] * scale, 0,
        back[0] * scale, back[1] * scale, back[2] * scale, 0,
        pos[0], pos[1], pos[2], 1
      ]);
    }
  
    // =========================================================================
    // DOM ELEMENTS
    // =========================================================================
    const appEl = document.getElementById('app');
    const glCanvas = document.getElementById('glCanvas');
    const hudCanvas = document.getElementById('hudCanvas');
    const hudCtx = hudCanvas.getContext('2d', { alpha: true });
    const loaderEl = document.getElementById('loader');
    const barFill = document.getElementById('barFill');
    const barLabel = document.getElementById('barLabel');
    const titleCard = document.getElementById('titleCard');
    const scoreBar = document.getElementById('scoreBar');
    const scoreValEl = document.getElementById('scoreVal');
    const comboValEl = document.getElementById('comboVal');
    const killsValEl = document.getElementById('killsVal');
    const bottomBar = document.getElementById('bottomBar');
    const viewBadge = document.getElementById('viewBadge');
    const missilePips = Array.from(document.querySelectorAll('.msl-pip'));
    const mslCountEl = document.getElementById('mslCount');
    const soundBtn = document.getElementById('soundBtn');
    const touchLayer = document.getElementById('touchLayer');
    const touchPad = document.getElementById('touchPad');
    const touchKnob = document.getElementById('touchKnob');
  
    // =========================================================================
    // WEBGL2 INIT
    // =========================================================================
    const gl = glCanvas.getContext('webgl2', {
      antialias: false,
      alpha: false,
      depth: true,
      stencil: false,
      powerPreference: 'high-performance'
    });
  
    if (!gl) {
      barLabel.textContent = 'WEBGL2 IS REQUIRED TO RUN DUSK PATROL.';
      return;
    }
  
    // =========================================================================
    // WEB WORKER SEAMLESS EXOPLANET TERRAIN + SHADOW + CLOUD GENERATOR
    // =========================================================================
    const workerSource = `
      function hash2(ix, iy, seed) {
        let n = Math.imul(ix, 374761393) + Math.imul(iy, 668265263) + Math.imul(seed, 1442695041);
        n = (n ^ (n >>> 13)) >>> 0;
        n = Math.imul(n, 1274126177) >>> 0;
        return ((n ^ (n >>> 16)) >>> 0) / 4294967295;
      }
  
      function periodicNoise(u, v, period, seed) {
        const x = u * period;
        const y = v * period;
        const ix = Math.floor(x);
        const iy = Math.floor(y);
        const fx = x - ix;
        const fy = y - iy;
        const sx = fx * fx * (3 - 2 * fx);
        const sy = fy * fy * (3 - 2 * fy);
        const x0 = ((ix % period) + period) % period;
        const y0 = ((iy % period) + period) % period;
        const x1 = (x0 + 1) % period;
        const y1 = (y0 + 1) % period;
        const a = hash2(x0, y0, seed);
        const b = hash2(x1, y0, seed);
        const c = hash2(x0, y1, seed);
        const d = hash2(x1, y1, seed);
        return (a + (b - a) * sx) + ((c + (d - c) * sx) - (a + (b - a) * sx)) * sy;
      }
  
      function fbm(u, v, basePeriod, octaves, seed) {
        let sum = 0, amp = 0.5, norm = 0, p = basePeriod;
        for (let i = 0; i < octaves; i++) {
          sum += amp * periodicNoise(u, v, p, seed + i * 31);
          norm += amp;
          amp *= 0.5;
          p *= 2;
        }
        return sum / norm;
      }
  
      function ridged(u, v, basePeriod, octaves, seed) {
        let sum = 0, amp = 0.5, norm = 0, p = basePeriod;
        for (let i = 0; i < octaves; i++) {
          const n = 1.0 - Math.abs(periodicNoise(u, v, p, seed + i * 47) * 2.0 - 1.0);
          sum += amp * n * n;
          norm += amp;
          amp *= 0.5;
          p *= 2;
        }
        return sum / norm;
      }
  
      self.onmessage = function(e) {
        const msg = e.data;
        const N = msg.size;
        if (msg.phase === 'height') {
          const y0 = msg.y0, y1 = msg.y1;
          const rows = y1 - y0;
          const hOut = new Float32Array(rows * N);
          const fOut = new Float32Array(rows * N);
          const cOut = new Float32Array(rows * N);
  
          for (let y = y0; y < y1; y++) {
            const v = y / N;
            const rowOff = (y - y0) * N;
            for (let x = 0; x < N; x++) {
              const u = x / N;
              const wx = (fbm(u, v, 4, 3, 17) - 0.5) * 0.14;
              const wy = (fbm(u, v, 4, 3, 37) - 0.5) * 0.14;
              const uu = (u + wx + 1) % 1;
              const vv = (v + wy + 1) % 1;
  
              const lakes = fbm(uu, vv, 4, 5, 107);
              const ridges = ridged(uu, vv, 4, 5, 223);
              const detail = fbm(u, v, 16, 3, 313);
  
              let h = lakes * 0.65 + ridges * 0.30 + detail * 0.11 - 0.08;
              if (h < 0.34) {
                h = 0.34 - Math.pow((0.34 - h) / 0.34, 1.15) * 0.34;
              } else {
                const land = (h - 0.34) / 0.66;
                const peak = Math.pow(Math.max(0, ridges - 0.45) / 0.55, 1.75) * 0.40;
                h = 0.34 + Math.pow(land, 1.1) * 0.54 + peak;
              }
              h = Math.max(0.01, Math.min(0.99, h));
  
              const forestPatch = fbm(u, v, 8, 4, 509);
              const floraNoise = periodicNoise(u, v, 64, 619);
              const fVal = Math.max(0, Math.min(1, forestPatch * 0.8 + floraNoise * 0.2));
  
              // Scattered puffy cumulus clouds (lots of clear sky to see the ringed planet!)
              const cBase = fbm(u, v, 4, 4, 811);
              const cPuff = fbm(u, v, 16, 3, 929);
              let cVal = (cBase * 0.72 + cPuff * 0.28 - 0.54) * 3.4;
              cVal = Math.max(0, Math.min(1, cVal));
  
              hOut[rowOff + x] = h;
              fOut[rowOff + x] = fVal;
              cOut[rowOff + x] = cVal;
            }
            if (((y - y0) & 15) === 15) {
              self.postMessage({ phase: 'progress', done: y - y0 + 1, total: rows });
            }
          }
          self.postMessage({ phase: 'heightDone', y0, y1, hOut, fOut, cOut }, [hOut.buffer, fOut.buffer, cOut.buffer]);
        } else if (msg.phase === 'shadow') {
          const y0 = msg.y0, y1 = msg.y1;
          const heights = msg.heights;
          const sun = msg.sun;
          const sea = msg.sea;
          const hScale = msg.hScale;
          const rows = y1 - y0;
          const sOut = new Float32Array(rows * N);
  
          const stepWorld = 2.0;
          const stepPxX = (sun[0] / msg.tileWorld) * N * stepWorld;
          const stepPxZ = (sun[2] / msg.tileWorld) * N * stepWorld;
          const stepY = sun[1] * stepWorld;
          const maxSteps = 84;
  
          for (let y = y0; y < y1; y++) {
            const rowOff = (y - y0) * N;
            for (let x = 0; x < N; x++) {
              const h0 = heights[y * N + x];
              const baseWorldY = Math.max(0, (h0 - sea) * hScale);
              let lit = 1.0;
              let sx = x, sy = y, rayY = baseWorldY + 0.35;
              for (let s = 1; s <= maxSteps; s++) {
                sx += stepPxX;
                sy += stepPxZ;
                rayY += stepY;
                if (rayY > (1.0 - sea) * hScale + 2.0) break;
                const ix = ((Math.floor(sx) % N) + N) % N;
                const iy = ((Math.floor(sy) % N) + N) % N;
                const terrY = (heights[iy * N + ix] - sea) * hScale;
                const diff = terrY - rayY;
                if (diff > 0.0) {
                  lit = Math.min(lit, Math.max(0.0, 1.0 - diff * 0.5));
                  if (lit <= 0.02) { lit = 0.0; break; }
                }
              }
              sOut[rowOff + x] = lit;
            }
            if (((y - y0) & 15) === 15) {
              self.postMessage({ phase: 'progress', done: y - y0 + 1, total: rows });
            }
          }
          self.postMessage({ phase: 'shadowDone', y0, y1, sOut }, [sOut.buffer]);
        }
      };
    `;
  
    function generateWorldAsync(onProgress) {
      return new Promise((resolve) => {
        const N = MAP_SIZE;
        const heights = new Float32Array(N * N);
        const forest = new Float32Array(N * N);
        const clouds = new Float32Array(N * N);
        const shadows = new Float32Array(N * N);
  
        const numWorkers = Math.min(4, Math.max(1, navigator.hardwareConcurrency || 2));
        let workerUrl = null;
        let workers = [];
  
        try {
          workerUrl = URL.createObjectURL(new Blob([workerSource], { type: 'application/javascript' }));
          for (let i = 0; i < numWorkers; i++) workers.push(new Worker(workerUrl));
        } catch (_) {
          workers = [];
        }
  
        if (workers.length === 0) {
          const fn = new Function('self', workerSource);
          const mockSelf = { postMessage() {} };
          fn(mockSelf);
          mockSelf.postMessage = (d) => {
            if (d.phase === 'heightDone') {
              heights.set(d.hOut, 0); forest.set(d.fOut, 0); clouds.set(d.cOut, 0);
            } else if (d.phase === 'shadowDone') {
              shadows.set(d.sOut, 0);
            }
          };
          mockSelf.onmessage({ data: { phase: 'height', size: N, y0: 0, y1: N } });
          onProgress(0.65, 'BAKING DUSK SHADOWS...');
          mockSelf.onmessage({ data: { phase: 'shadow', size: N, y0: 0, y1: N, heights, sun: SUN_DIR, sea: SEA_LEVEL, hScale: HEIGHT_SCALE, tileWorld: TILE_WORLD } });
          onProgress(1.0, 'READY');
          resolve({ packed: packWorldRGBA(N, heights, shadows, forest, clouds), heights });
          return;
        }
  
        const slice = Math.ceil(N / numWorkers);
        const prog = new Float32Array(numWorkers);
        let completed = 0;
  
        workers.forEach((w, idx) => {
          const y0 = idx * slice;
          const y1 = Math.min(N, y0 + slice);
          w.onmessage = (e) => {
            const d = e.data;
            if (d.phase === 'progress') {
              prog[idx] = d.done / d.total;
              const avg = prog.reduce((a, b) => a + b, 0) / numWorkers;
              onProgress(avg * 0.55, `GENERATING TERRAIN... ${Math.round(avg * 55)}%`);
            } else if (d.phase === 'heightDone') {
              heights.set(d.hOut, d.y0 * N);
              forest.set(d.fOut, d.y0 * N);
              clouds.set(d.cOut, d.y0 * N);
              if (++completed === numWorkers) startShadows();
            }
          };
          w.postMessage({ phase: 'height', size: N, y0, y1 });
        });
  
        function startShadows() {
          completed = 0;
          prog.fill(0);
          workers.forEach((w, idx) => {
            const y0 = idx * slice;
            const y1 = Math.min(N, y0 + slice);
            w.onmessage = (e) => {
              const d = e.data;
              if (d.phase === 'progress') {
                prog[idx] = d.done / d.total;
                const avg = prog.reduce((a, b) => a + b, 0) / numWorkers;
                const pct = 55 + avg * 45;
                onProgress(pct / 100, `BAKING DUSK SHADOWS... ${Math.round(pct)}%`);
              } else if (d.phase === 'shadowDone') {
                shadows.set(d.sOut, d.y0 * N);
                if (++completed === numWorkers) {
                  workers.forEach((wk) => wk.terminate());
                  if (workerUrl) URL.revokeObjectURL(workerUrl);
                  onProgress(1.0, 'LAUNCHING SORTIE... 100%');
                  resolve({ packed: packWorldRGBA(N, heights, shadows, forest, clouds), heights });
                }
              }
            };
            w.postMessage({ phase: 'shadow', size: N, y0, y1, heights, sun: SUN_DIR, sea: SEA_LEVEL, hScale: HEIGHT_SCALE, tileWorld: TILE_WORLD });
          });
        }
      });
    }
  
    function packWorldRGBA(N, heights, shadows, forest, clouds) {
      const out = new Float32Array(N * N * 4);
      for (let i = 0; i < N * N; i++) {
        const k = i * 4;
        out[k] = heights[i];
        out[k + 1] = shadows[i];
        out[k + 2] = forest[i];
        out[k + 3] = clouds[i];
      }
      return out;
    }
  
    // =========================================================================
    // SHADERS (CLEAN PIXEL ART — NARROW BAYER SEAMS, RINGED ALIEN PLANET SKY)
    // =========================================================================
    const FULLSCREEN_VS = `#version 300 es
  precision highp float;
  out vec2 vUv;
  void main() {
    vec2 p = vec2((gl_VertexID == 1) ? 3.0 : -1.0, (gl_VertexID == 2) ? 3.0 : -1.0);
    vUv = p * 0.5 + 0.5;
    gl_Position = vec4(p, 0.0, 1.0);
  }
  `;
  
    const WORLD_FS = `#version 300 es
  precision highp float;
  precision highp int;
  
  in vec2 vUv;
  out vec4 fragColor;
  
  uniform sampler2D uWorldTex;
  uniform vec3 uCamPos;
  uniform vec3 uCamRight;
  uniform vec3 uCamUp;
  uniform vec3 uCamFwd;
  uniform float uTanHalfFov;
  uniform float uAspect;
  uniform mat4 uViewProj;
  uniform float uTime;
  uniform vec3 uSunDir;
  uniform vec3 uJetPos;
  uniform vec3 uJetFwd;
  uniform vec3 uJetRight;
  uniform vec4 uImpacts[8];
  uniform float uImpactTypes[8];
  uniform vec4 uWakePts[10];
  
  const float TILE_WORLD = 512.0;
  const float SEA_LEVEL = 0.34;
  const float HEIGHT_SCALE = 76.0;
  const float CLOUD_BASE = 46.0;
  const float CLOUD_TOP = 57.0;
  const float MAX_TERR_Y = 52.0;
  
  // Ordered 4x4 Bayer matrix
  float bayer4(ivec2 p) {
    int x = p.x & 3;
    int y = p.y & 3;
    int b = (((x ^ y) & 1) << 3) | ((y & 1) << 2) | ((((x ^ y) & 2) >> 1) << 1) | ((y & 2) >> 1);
    return (float(b) + 0.5) / 16.0;
  }
  
  // CLEAN pixel-art band transition: solid colors with Bayer ONLY in the narrow 22% seam!
  vec3 bandMix(vec3 a, vec3 b, float t, float bay) {
    float s = clamp((t - 0.39) / 0.22, 0.0, 1.0);
    return mix(a, b, step(bay, s));
  }
  
  // Slightly softer seam for lighting/clouds (still 65% clean solid pixels)
  vec3 softBand(vec3 a, vec3 b, float t, float bay) {
    float s = clamp((t - 0.30) / 0.40, 0.0, 1.0);
    return mix(a, b, step(bay, s));
  }
  
  float hash21(vec2 p) {
    p = fract(p * vec2(234.34, 435.345));
    p += dot(p, p + 34.23);
    return fract(p.x * p.y);
  }
  
  vec4 sampleWorld(vec2 xz) {
    return texture(uWorldTex, fract(xz / TILE_WORLD));
  }
  
  float terrainY(vec2 xz) {
    return (sampleWorld(xz).r - SEA_LEVEL) * HEIGHT_SCALE;
  }
  
  vec3 terrainNormal(vec2 xz) {
    float e = 1.6;
    float hL = terrainY(xz - vec2(e, 0.0));
    float hR = terrainY(xz + vec2(e, 0.0));
    float hD = terrainY(xz - vec2(0.0, e));
    float hU = terrainY(xz + vec2(0.0, e));
    return normalize(vec3(hL - hR, 2.0 * e, hD - hU));
  }
  
  float cloudDensity(vec2 xz) {
    vec2 drift = vec2(uTime * 1.2, -uTime * 0.45);
    return texture(uWorldTex, fract((xz + drift) / TILE_WORLD)).a;
  }
  
  float jetShadowMask(vec3 p) {
    if (p.y > uJetPos.y + 1.0) return 0.0;
    float t = (uJetPos.y - p.y) / max(0.08, uSunDir.y);
    if (t < 0.0 || t > 240.0) return 0.0;
    vec3 rel = (p + uSunDir * t) - uJetPos;
    float along = dot(rel, uJetFwd);
    float across = abs(dot(rel, uJetRight));
    if (along < -3.4 || along > 3.8) return 0.0;
    float wingHalf = (along < 1.2) ? mix(3.0, 0.55, clamp((along + 3.0) / 4.2, 0.0, 1.0)) : 0.45;
    return step(across, wingHalf);
  }
  
  // Alien Dusk Sky: crisp stepped twilight gradient, twinkling stars, aurora wisps,
  // low sun, companion moon, and a MASSIVE RINGED ALIEN GAS GIANT!
  vec3 skyColor(vec3 rd, float bay, bool fullDetail) {
    float elev = clamp(rd.y, 0.0, 1.0);
    float sunAmt = max(0.0, dot(rd, uSunDir));
    float sunSide = clamp(dot(normalize(vec3(rd.x, 0.0, rd.z) + vec3(1e-5)), normalize(vec3(uSunDir.x, 0.0, uSunDir.z))), -1.0, 1.0) * 0.5 + 0.5;
  
    // Crisp 5-stop twilight palette (NO noisy dithering across the whole sky!)
    vec3 cSpace   = vec3(0.07, 0.07, 0.16);
    vec3 cIndigo  = vec3(0.15, 0.13, 0.28);
    vec3 cViolet  = vec3(0.32, 0.21, 0.40);
    vec3 cCoral   = vec3(0.68, 0.34, 0.41);
    vec3 cPeach   = vec3(0.92, 0.58, 0.44);
    vec3 cGold    = vec3(0.98, 0.79, 0.50);
    vec3 cLilac   = vec3(0.49, 0.35, 0.56);
  
    vec3 lowBand = bandMix(cLilac, cPeach, sunSide, bay);
    vec3 horBand = bandMix(vec3(0.64, 0.45, 0.62), cGold, sunSide, bay);
  
    vec3 col;
    if (elev < 0.09) {
      col = bandMix(horBand, lowBand, elev / 0.09, bay);
    } else if (elev < 0.20) {
      col = bandMix(lowBand, cCoral, (elev - 0.09) / 0.11, bay);
    } else if (elev < 0.36) {
      col = bandMix(cCoral, cViolet, (elev - 0.20) / 0.16, bay);
    } else if (elev < 0.56) {
      col = bandMix(cViolet, cIndigo, (elev - 0.36) / 0.20, bay);
    } else {
      col = bandMix(cIndigo, cSpace, (elev - 0.56) / 0.35, bay);
    }
  
    if (!fullDetail) return col;
  
    // Crisp 1-pixel stars in upper sky
    if (elev > 0.24) {
      vec2 starUv = floor(vec2(atan(rd.z, rd.x) * 90.0, asin(clamp(rd.y, -1.0, 1.0)) * 90.0));
      float st = hash21(starUv);
      if (st > 0.992) {
        float tw = step(0.35, sin(uTime * 3.0 + st * 90.0) * 0.5 + 0.5);
        col = mix(vec3(0.65, 0.72, 0.95), vec3(1.0, 0.96, 0.86), tw);
      }
    }
  
    // Subtle turquoise alien aurora ribbon across high twilight sky
    if (elev > 0.14 && elev < 0.62) {
      float az = atan(rd.z, rd.x);
      float wave = 0.34 + 0.06 * sin(az * 2.5 + uTime * 0.15) + 0.03 * cos(az * 5.0 - uTime * 0.1);
      float distA = abs(elev - wave);
      if (distA < 0.055) {
        float strength = (1.0 - distA / 0.055) * (0.55 + 0.45 * sin(az * 9.0 + uTime * 0.4));
        if (strength > 0.42) {
          col = bandMix(col, vec3(0.24, 0.78, 0.74), strength * 0.68, bay);
        }
      }
    }
  
    // ---- MASSIVE RINGED ALIEN GAS GIANT (visible prominently ahead/north-east) ----
    vec3 pCenter = normalize(vec3(0.26, 0.30, -0.92)) * 10.0;
    float pRad = 2.45;
    // Tilted ring plane normal
    vec3 ringNorm = normalize(vec3(-0.34, 0.87, 0.36));
    vec3 ringU = normalize(cross(ringNorm, vec3(0.0, 0.0, 1.0)));
    vec3 ringV = cross(ringNorm, ringU);
  
    // Ray-sphere test (origin = 0)
    float bSphere = dot(rd, pCenter);
    float cSphere = dot(pCenter, pCenter) - pRad * pRad;
    float disc = bSphere * bSphere - cSphere;
    float tPlanet = 1e9;
    bool hitPlanet = false;
    if (disc > 0.0) {
      float t0 = bSphere - sqrt(disc);
      if (t0 > 0.0) {
        tPlanet = t0;
        hitPlanet = true;
      }
    }
  
    // Ray-ring plane intersection
    float denom = dot(rd, ringNorm);
    float tRing = 1e9;
    bool hitRing = false;
    float ringRad = 0.0;
    vec3 ringHitPos = vec3(0.0);
    if (abs(denom) > 0.001) {
      float tr = dot(pCenter, ringNorm) / denom;
      if (tr > 0.0) {
        vec3 hp = rd * tr;
        vec3 rel = hp - pCenter;
        float rr = length(rel);
        if (rr > pRad * 1.24 && rr < pRad * 2.25) {
          // Cassini gap in the rings
          if (abs(rr - pRad * 1.78) > 0.11) {
            tRing = tr;
            hitRing = true;
            ringRad = rr;
            ringHitPos = hp;
          }
        }
      }
    }
  
    // Helper to shade ring pixel
    vec3 ringCol = vec3(0.0);
    bool drawRing = false;
    if (hitRing) {
      // Check if planet casts shadow onto ring
      vec3 toSun = uSunDir;
      vec3 oc = ringHitPos - pCenter;
      float bSh = dot(oc, toSun);
      float cSh = dot(oc, oc) - pRad * pRad;
      bool inPlanetShadow = (bSh < 0.0) && (bSh * bSh - cSh > 0.0);
  
      float band = fract((ringRad - pRad * 1.24) * 3.8);
      vec3 rLight = (band < 0.35) ? vec3(0.95, 0.78, 0.62) : ((band < 0.72) ? vec3(0.75, 0.56, 0.68) : vec3(0.54, 0.75, 0.78));
      ringCol = inPlanetShadow ? (rLight * vec3(0.28, 0.24, 0.42)) : rLight;
      drawRing = true;
    }
  
    // Back half of ring behind planet
    if (drawRing && tRing > tPlanet) {
      // Planet will overwrite where they overlap; otherwise draw ring
    }
    if (drawRing && (!hitPlanet || tRing > tPlanet)) {
      col = bandMix(col, ringCol, 0.85, bay);
    }
  
    // Planet surface (overwrites back half of ring)
    if (hitPlanet) {
      vec3 hp = rd * tPlanet;
      vec3 n = normalize(hp - pCenter);
      float lat = dot(n, ringNorm);
      float lon = atan(dot(n, ringV), dot(n, ringU));
      float swirl = sin(lon * 3.0 + lat * 9.0) * 0.06 + cos(lon * 6.0 - lat * 14.0) * 0.03;
      float bandV = lat + swirl;
  
      // Stepped alien gas-giant bands (turquoise, violet, salmon, cream)
      vec3 pCol;
      if (bandV > 0.48) pCol = vec3(0.32, 0.56, 0.66);
      else if (bandV > 0.22) pCol = vec3(0.56, 0.42, 0.62);
      else if (bandV > -0.05) pCol = vec3(0.91, 0.64, 0.52);
      else if (bandV > -0.32) pCol = vec3(0.44, 0.70, 0.72);
      else pCol = vec3(0.29, 0.31, 0.52);
  
      // Great storm eye spot
      float eyeD = length(vec2((lon - 0.6) * 1.2, (lat - 0.08) * 2.5));
      if (eyeD < 0.26) pCol = vec3(0.97, 0.82, 0.62);
  
      // Ring shadow cast onto planet
      float rDen = dot(uSunDir, ringNorm);
      float ringSh = 1.0;
      if (abs(rDen) > 0.001) {
        float ts = dot(pCenter - hp, ringNorm) / rDen;
        if (ts > 0.0) {
          float sr = length((hp + uSunDir * ts) - pCenter);
          if (sr > pRad * 1.24 && sr < pRad * 2.25 && abs(sr - pRad * 1.78) > 0.11) {
            ringSh = 0.45;
          }
        }
      }
  
      float ndl = dot(n, uSunDir) * ringSh;
      // Crisp crescent lighting: lit side bright, night side blends cleanly into twilight sky!
      vec3 litCol = pCol * vec3(1.12, 1.04, 0.96);
      vec3 midCol = pCol * vec3(0.75, 0.66, 0.82);
      vec3 darkCol = mix(col, vec3(0.14, 0.12, 0.26), 0.65);
  
      vec3 finalP;
      if (ndl > 0.36) finalP = litCol;
      else if (ndl > 0.06) finalP = bandMix(midCol, litCol, (ndl - 0.06) / 0.30, bay);
      else if (ndl > -0.14) finalP = bandMix(darkCol, midCol, (ndl + 0.14) / 0.20, bay);
      else finalP = darkCol;
  
      // Bright thin atmospheric crescent rim on sunward edge
      float rim = 1.0 - max(0.0, dot(n, -rd));
      if (rim > 0.78 && ndl > -0.05) {
        finalP = vec3(0.74, 0.95, 0.94);
      }
      col = finalP;
    }
  
    // Front half of ring in front of planet
    if (drawRing && tRing < tPlanet) {
      col = bandMix(col, ringCol, 0.92, bay);
    }
  
    // ---- COMPANION CRATERED MOON ----
    vec3 mCenter = normalize(vec3(-0.34, 0.42, -0.84)) * 10.0;
    float mRad = 0.56;
    float bm = dot(rd, mCenter);
    float cm = dot(mCenter, mCenter) - mRad * mRad;
    float dm = bm * bm - cm;
    if (dm > 0.0 && bm > 0.0) {
      vec3 hp = rd * (bm - sqrt(dm));
      vec3 mn = normalize(hp - mCenter);
      float mLit = dot(mn, uSunDir);
      vec3 mBase = vec3(0.86, 0.78, 0.74);
      if (sin(mn.x * 11.0) * cos(mn.y * 13.0) > 0.55) mBase *= 0.82;
      col = (mLit > 0.12) ? mBase : mix(col, vec3(0.18, 0.15, 0.30), 0.75);
    }
  
    // ---- CRISP LOW SUN DISC (no huge checkerboard halo!) ----
    if (sunAmt > 0.9955) {
      col = vec3(1.0, 0.97, 0.84);
    } else if (sunAmt > 0.9920) {
      col = vec3(1.0, 0.84, 0.54);
    } else if (sunAmt > 0.985) {
      col = bandMix(col, vec3(0.98, 0.72, 0.46), (sunAmt - 0.985) / 0.007, bay);
    }
  
    return col;
  }
  
  vec3 horizonHazeColor(vec3 rd, float bay) {
    float sunSide = clamp(dot(normalize(vec3(rd.x, 0.0, rd.z) + vec3(1e-5)), normalize(vec3(uSunDir.x, 0.0, uSunDir.z))), -1.0, 1.0) * 0.5 + 0.5;
    vec3 lilac = vec3(0.46, 0.33, 0.54);
    vec3 gold  = vec3(0.92, 0.66, 0.48);
    return bandMix(lilac, gold, sunSide, bay);
  }
  
  // Shade exoplanet autumn-dusk terrain (crisp solid tones, minimal clean dithering)
  vec3 shadeLand(vec3 p, vec4 wData, float bay) {
    float h = wData.r;
    float bakedSun = wData.g;
    float fVal = wData.b;
    vec3 n = terrainNormal(p.xz);
    float slope = 1.0 - n.y;
    float elev = (h - SEA_LEVEL) / (1.0 - SEA_LEVEL);
  
    float terrace = step(0.88, fract(p.y * 0.30)) * 0.12;
  
    vec3 cSand       = vec3(0.84, 0.71, 0.54);
    vec3 cMeadow     = vec3(0.56, 0.54, 0.42);
    vec3 cOrange     = vec3(0.86, 0.46, 0.24);
    vec3 cCrimson    = vec3(0.69, 0.23, 0.31);
    vec3 cGold       = vec3(0.92, 0.69, 0.28);
    vec3 cTealFlora  = vec3(0.16, 0.42, 0.44); // alien teal pines
    vec3 cRockLight  = vec3(0.45, 0.38, 0.54);
    vec3 cRockDark   = vec3(0.28, 0.24, 0.39);
    vec3 cSnowLit    = vec3(0.94, 0.89, 0.92);
  
    vec2 cell = floor(p.xz * 0.42);
    float rnd = hash21(cell);
  
    vec3 col;
    if (elev < 0.04 && slope < 0.25) {
      col = cSand;
    } else if (elev > 0.62 && slope < 0.42) {
      col = cSnowLit;
    } else if (slope > 0.32 || elev > 0.48) {
      col = (dot(n, uSunDir) > 0.2) ? cRockLight : cRockDark;
    } else if (fVal > 0.42) {
      float patchSel = fract(fVal * 3.5 + hash21(floor(p.xz * 0.08)) * 0.4);
      if (rnd < 0.24) col = cTealFlora;
      else if (patchSel < 0.36) col = cOrange;
      else if (patchSel < 0.68) col = cGold;
      else col = cCrimson;
    } else {
      col = cMeadow;
    }
  
    // Cloud + jet shadows
    float cT = (CLOUD_BASE - p.y) / max(0.1, uSunDir.y);
    float cloudSh = (cT > 0.0) ? step(0.42, cloudDensity(p.xz + uSunDir.xz * cT)) : 0.0;
    float jetSh = jetShadowMask(p);
  
    float ndl = clamp(dot(n, uSunDir), 0.0, 1.0);
    float lit = ndl * bakedSun * (1.0 - cloudSh * 0.58) * (1.0 - jetSh * 0.68) - terrace;
  
    // Clean 3-tone stepped lighting (solid bands!)
    vec3 cShad = col * vec3(0.40, 0.34, 0.58);
    vec3 cMid  = col * vec3(0.92, 0.85, 0.86);
    vec3 cLit  = col * vec3(1.16, 1.02, 0.86);
  
    if (lit < 0.22) col = bandMix(cShad, cMid, clamp(lit / 0.22, 0.0, 1.0), bay);
    else col = bandMix(cMid, cLit, clamp((lit - 0.22) / 0.42, 0.0, 1.0), bay);
  
    // Scorch craters + glowing embers
    for (int i = 0; i < 8; i++) {
      vec4 imp = uImpacts[i];
      if (imp.w >= 0.0 && uImpactTypes[i] < 0.5) {
        float d = length(p.xz - imp.xz);
        if (d < 8.5) {
          float fade = clamp(1.0 - imp.w / 30.0, 0.0, 1.0);
          if (d < 5.5 * fade) col = vec3(0.11, 0.08, 0.15);
          float eNoise = hash21(floor(p.xz * 1.5));
          if (eNoise > 0.78 && d < 4.5 && imp.w < 14.0) {
            col = (eNoise > 0.89) ? vec3(1.0, 0.85, 0.38) : vec3(0.96, 0.38, 0.18);
          }
        }
      }
    }
  
    return col;
  }
  
  // Shade exoplanet turquoise-to-indigo lakes (clean depth bands, foam, glints, glitter)
  vec3 shadeWater(vec3 p, vec3 rd, vec4 wData, float bay) {
    float depth = clamp((SEA_LEVEL - wData.r) / SEA_LEVEL, 0.0, 1.0);
    float bakedSun = wData.g;
  
    vec3 cShallow = vec3(0.32, 0.80, 0.78);
    vec3 cTeal    = vec3(0.16, 0.52, 0.62);
    vec3 cBlue    = vec3(0.13, 0.27, 0.47);
    vec3 cNavy    = vec3(0.09, 0.13, 0.29);
  
    vec3 col;
    if (depth < 0.10) col = bandMix(cShallow, cTeal, depth / 0.10, bay);
    else if (depth < 0.28) col = bandMix(cTeal, cBlue, (depth - 0.10) / 0.18, bay);
    else col = bandMix(cBlue, cNavy, clamp((depth - 0.28) / 0.32, 0.0, 1.0), bay);
  
    float jetSh = jetShadowMask(p);
    if (bakedSun < 0.45 || jetSh > 0.5) col *= vec3(0.62, 0.58, 0.80);
  
    // Subtle low-angle sky tint reflection
    float fresnel = pow(1.0 - clamp(-rd.y, 0.0, 1.0), 3.2);
    if (fresnel > 0.38) {
      vec3 reflCol = skyColor(normalize(vec3(rd.x, abs(rd.y) + 0.05, rd.z)), bay, false);
      col = bandMix(col, reflCol, fresnel * 0.75, bay);
    }
  
    // Crisp glitter path under sun
    vec3 viewDir = normalize(uCamPos - p);
    vec3 halfVec = normalize(uSunDir + viewDir);
    float rip = sin(p.x * 0.9 + uTime * 2.5) * cos(p.z * 0.8 - uTime * 2.0);
    vec3 wNorm = normalize(vec3(rip * 0.12, 1.0, cos(p.x * 0.5 - p.z * 0.8 + uTime * 2.1) * 0.12));
    float spec = pow(max(0.0, dot(wNorm, halfVec)), 52.0) * bakedSun;
    if (spec > 0.28 && hash21(floor(p.xz * vec2(0.8, 1.6) + vec2(0.0, floor(uTime * 5.0) * 0.3))) > 0.38) {
      col = (spec > 0.58) ? vec3(1.0, 0.95, 0.78) : vec3(0.98, 0.74, 0.44);
    }
  
    // Short white wave glints
    vec2 gCell = floor(vec2(p.x * 0.28 + floor(uTime * 1.6) * 0.2, p.z * 0.65));
    if (hash21(gCell) > 0.972 && bakedSun > 0.4) {
      float lx = fract(p.x * 0.28 + floor(uTime * 1.6) * 0.2);
      if (lx > 0.3 && lx < 0.7) col = vec3(0.92, 0.97, 0.96);
    }
  
    // Animated shoreline foam
    float foamWave = sin(depth * 92.0 - uTime * 3.2 + sin(p.x * 0.35) * 1.4);
    if (depth < 0.042 && (depth < 0.014 || foamWave > 0.52)) {
      col = vec3(0.88, 0.98, 0.96);
    }
  
    // Jet water-skim wake
    for (int i = 0; i < 10; i++) {
      vec4 wk = uWakePts[i];
      if (wk.y > 0.02) {
        float d = length(p.xz - wk.xz);
        if (abs(d - wk.w) < 1.35 || (d < wk.w * 0.4 && wk.y > 0.45)) {
          col = vec3(0.90, 0.98, 0.96);
        }
      }
    }
  
    // Water missile splash rings
    for (int i = 0; i < 8; i++) {
      vec4 imp = uImpacts[i];
      if (imp.w >= 0.0 && uImpactTypes[i] > 0.5 && imp.w < 6.5) {
        float d = length(p.xz - imp.xz);
        float ringR = imp.w * 6.0 + 1.5;
        if (abs(d - ringR) < 1.5 || (d < 4.5 && imp.w < 2.2)) {
          col = vec3(0.94, 0.99, 0.98);
        }
      }
    }
  
    return col;
  }
  
  // Stepped peach/violet cumulus puffs
  bool marchClouds(vec3 ro, vec3 rd, float tMax, float bay, out float outT, out vec3 outCol) {
    outT = tMax;
    outCol = vec3(0.0);
    if (abs(rd.y) < 0.004 && (ro.y < CLOUD_BASE || ro.y > CLOUD_TOP)) return false;
  
    float t0, t1;
    if (abs(rd.y) < 0.004) {
      t0 = 4.0; t1 = min(tMax, 220.0);
    } else {
      float ta = (CLOUD_BASE - ro.y) / rd.y;
      float tb = (CLOUD_TOP - ro.y) / rd.y;
      t0 = max(2.0, min(ta, tb));
      t1 = min(tMax, max(ta, tb));
    }
    if (t1 <= t0 || t0 > 340.0) return false;
  
    const int CSTEPS = 7;
    float dt = min(t1 - t0, 110.0) / float(CSTEPS);
    float t = t0 + bay * dt * 0.4;
  
    for (int i = 0; i < CSTEPS; i++) {
      vec3 p = ro + rd * t;
      float hNorm = (p.y - CLOUD_BASE) / (CLOUD_TOP - CLOUD_BASE);
      float dome = sin(clamp(hNorm, 0.0, 1.0) * 3.14159);
      float dens = cloudDensity(p.xz) * dome;
      if (dens > 0.38) {
        float sunSamp = cloudDensity(p.xz + uSunDir.xz * 7.0);
        float light = clamp(hNorm * 0.72 + (dens - sunSamp) * 0.65 + 0.22, 0.0, 1.0);
        light *= (1.0 - jetShadowMask(p) * 0.6);
  
        vec3 cPlum  = vec3(0.40, 0.30, 0.50);
        vec3 cRose  = vec3(0.75, 0.47, 0.54);
        vec3 cPeach = vec3(0.96, 0.70, 0.56);
        vec3 cCream = vec3(1.00, 0.90, 0.74);
  
        vec3 col;
        if (light < 0.33) col = softBand(cPlum, cRose, light / 0.33, bay);
        else if (light < 0.66) col = softBand(cRose, cPeach, (light - 0.33) / 0.33, bay);
        else col = softBand(cPeach, cCream, (light - 0.66) / 0.34, bay);
  
        if (t > 240.0) col = bandMix(col, horizonHazeColor(rd, bay), (t - 240.0) / 140.0, bay);
        outT = t;
        outCol = col;
        return true;
      }
      t += dt;
      if (t > t1) break;
    }
    return false;
  }
  
  void main() {
    ivec2 px = ivec2(gl_FragCoord.xy);
    float bay = bayer4(px);
  
    vec2 ndc = vUv * 2.0 - 1.0;
    vec3 rd = normalize(uCamFwd + uCamRight * (ndc.x * uAspect * uTanHalfFov) + uCamUp * (ndc.y * uTanHalfFov));
    vec3 ro = uCamPos;
  
    vec3 col = skyColor(rd, bay, true);
    float hitDist = 520.0;
    bool hitSurface = false;
  
    float maxDist = 470.0;
    float tStart = (ro.y > MAX_TERR_Y && rd.y < -0.002) ? max(1.5, (MAX_TERR_Y - ro.y) / rd.y) : 1.5;
    bool canHitTerrain = !(ro.y > MAX_TERR_Y + 1.0 && rd.y >= -0.002);
  
    if (canHitTerrain && tStart < maxDist) {
      float tWater = (rd.y < -0.001 && ro.y > 0.0) ? (-ro.y / rd.y) : 9999.0;
      float t = tStart;
      float prevT = t;
      bool foundLand = false;
  
      for (int i = 0; i < 64; i++) {
        vec3 p = ro + rd * t;
        if (p.y < -1.0 && t > tWater) break;
        float ty = terrainY(p.xz);
        if (p.y <= ty && ty >= 0.0) {
          float a = prevT, b = t;
          for (int j = 0; j < 4; j++) {
            float m = 0.5 * (a + b);
            vec3 mp = ro + rd * m;
            if (mp.y <= terrainY(mp.xz)) b = m; else a = m;
          }
          hitDist = 0.5 * (a + b);
          foundLand = true;
          break;
        }
        prevT = t;
        float clearance = max(0.0, p.y - max(0.0, ty));
        t += max(1.3, min(clearance * 0.54, t * 0.036 + 1.4));
        if (t > maxDist || (rd.y > 0.0 && p.y > MAX_TERR_Y + 4.0)) break;
      }
  
      if (foundLand && hitDist <= tWater) {
        vec3 p = ro + rd * hitDist;
        col = shadeLand(p, sampleWorld(p.xz), bay);
        hitSurface = true;
      } else if (tWater > 0.5 && tWater < maxDist) {
        vec3 pw = ro + rd * tWater;
        vec4 wd = sampleWorld(pw.xz);
        if (wd.r <= SEA_LEVEL + 0.004) {
          hitDist = tWater;
          col = shadeWater(pw, rd, wd, bay);
          hitSurface = true;
        }
      }
  
      // Clean stepped horizon haze (2 crisp distance bands instead of polka-dot noise!)
      if (hitSurface && hitDist > 195.0) {
        vec3 hazeCol = horizonHazeColor(rd, bay);
        vec3 midHaze = mix(col, hazeCol, 0.45);
        if (hitDist < 310.0) {
          col = bandMix(col, midHaze, (hitDist - 195.0) / 115.0, bay);
        } else {
          col = bandMix(midHaze, hazeCol, clamp((hitDist - 310.0) / 140.0, 0.0, 1.0), bay);
        }
      }
    }
  
    float cDist;
    vec3 cCol;
    if (marchClouds(ro, rd, hitDist, bay, cDist, cCol)) {
      col = cCol;
      hitDist = cDist;
      hitSurface = true;
    }
  
    if (hitSurface) {
      vec3 hitP = ro + rd * hitDist;
      vec4 clip = uViewProj * vec4(hitP, 1.0);
      gl_FragDepth = clamp((clip.z / clip.w) * 0.5 + 0.5, 0.0, 0.99999);
    } else {
      gl_FragDepth = 0.99999;
    }
  
    fragColor = vec4(col, 1.0);
  }
  `;
  
    // Flat-shaded 3-tone mesh shader (jet, missiles, drones, obelisks, boost rings)
    const MESH_VS = `#version 300 es
  precision highp float;
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec3 aNorm;
  layout(location = 2) in vec3 aColor;
  layout(location = 3) in float aEmissive;
  
  uniform mat4 uViewProj;
  uniform mat4 uModel;
  
  out vec3 vNorm;
  out vec3 vColor;
  out float vEmissive;
  
  void main() {
    vec4 wp = uModel * vec4(aPos, 1.0);
    vNorm = normalize(mat3(uModel) * aNorm);
    vColor = aColor;
    vEmissive = aEmissive;
    gl_Position = uViewProj * wp;
  }
  `;
  
    const MESH_FS = `#version 300 es
  precision highp float;
  in vec3 vNorm;
  in vec3 vColor;
  in float vEmissive;
  
  uniform vec3 uSunDir;
  uniform float uGlowBoost;
  out vec4 fragColor;
  
  void main() {
    if (vEmissive > 0.5) {
      vec3 glow = mix(vColor, vec3(1.0, 0.96, 0.85), clamp(uGlowBoost * 0.6, 0.0, 0.8));
      fragColor = vec4(glow, 1.0);
      return;
    }
    float ndl = dot(normalize(vNorm), uSunDir);
    vec3 col;
    if (ndl > 0.34) col = vColor * vec3(1.18, 1.07, 0.95);
    else if (ndl > -0.15) col = vColor * vec3(0.92, 0.89, 0.95);
    else col = vColor * vec3(0.52, 0.46, 0.68);
    fragColor = vec4(col, 1.0);
  }
  `;
  
    // Clean VFX shader: solid opaque below threshold, gentle dither only when fading out
    const VFX_VS = `#version 300 es
  precision highp float;
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec4 aColor;
  uniform mat4 uViewProj;
  out vec4 vColor;
  void main() {
    vColor = aColor;
    gl_Position = uViewProj * vec4(aPos, 1.0);
  }
  `;
  
    const VFX_FS = `#version 300 es
  precision highp float;
  precision highp int;
  in vec4 vColor;
  out vec4 fragColor;
  
  float bayer4(ivec2 p) {
    int x = p.x & 3;
    int y = p.y & 3;
    int b = (((x ^ y) & 1) << 3) | ((y & 1) << 2) | ((((x ^ y) & 2) >> 1) << 1) | ((y & 2) >> 1);
    return (float(b) + 0.5) / 16.0;
  }
  
  void main() {
    if (vColor.a < 0.82 && vColor.a < bayer4(ivec2(gl_FragCoord.xy))) discard;
    fragColor = vec4(vColor.rgb, 1.0);
  }
  `;
  
    // Composite pass: 1-pixel dark outline around fighter jet & 3D targets
    const COMP_FS = `#version 300 es
  precision highp float;
  in vec2 vUv;
  out vec4 fragColor;
  
  uniform sampler2D uSceneTex;
  uniform sampler2D uJetTex;
  uniform vec2 uTexel;
  
  void main() {
    vec4 fg = texture(uJetTex, vUv);
    if (fg.a > 0.5) {
      fragColor = vec4(fg.rgb, 1.0);
      return;
    }
    float n1 = texture(uJetTex, vUv + vec2(uTexel.x, 0.0)).a;
    float n2 = texture(uJetTex, vUv - vec2(uTexel.x, 0.0)).a;
    float n3 = texture(uJetTex, vUv + vec2(0.0, uTexel.y)).a;
    float n4 = texture(uJetTex, vUv - vec2(0.0, uTexel.y)).a;
    if (max(max(n1, n2), max(n3, n4)) > 0.5) {
      fragColor = vec4(0.08, 0.06, 0.13, 1.0);
      return;
    }
    fragColor = texture(uSceneTex, vUv);
  }
  `;
  
    function compileShader(type, src) {
      const sh = gl.createShader(type);
      gl.shaderSource(sh, src);
      gl.compileShader(sh);
      if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
        console.error('Shader error:', gl.getShaderInfoLog(sh));
        throw new Error(gl.getShaderInfoLog(sh));
      }
      return sh;
    }
  
    function createProgram(vsSrc, fsSrc) {
      const p = gl.createProgram();
      gl.attachShader(p, compileShader(gl.VERTEX_SHADER, vsSrc));
      gl.attachShader(p, compileShader(gl.FRAGMENT_SHADER, fsSrc));
      gl.linkProgram(p);
      if (!gl.getProgramParameter(p, gl.LINK_STATUS)) {
        console.error('Program error:', gl.getProgramInfoLog(p));
        throw new Error(gl.getProgramInfoLog(p));
      }
      return p;
    }
  
    const worldProg = createProgram(FULLSCREEN_VS, WORLD_FS);
    const meshProg = createProgram(MESH_VS, MESH_FS);
    const vfxProg = createProgram(VFX_VS, VFX_FS);
    const compProg = createProgram(FULLSCREEN_VS, COMP_FS);
  
    const uWorld = {
      worldTex: gl.getUniformLocation(worldProg, 'uWorldTex'),
      camPos: gl.getUniformLocation(worldProg, 'uCamPos'),
      camRight: gl.getUniformLocation(worldProg, 'uCamRight'),
      camUp: gl.getUniformLocation(worldProg, 'uCamUp'),
      camFwd: gl.getUniformLocation(worldProg, 'uCamFwd'),
      tanHalfFov: gl.getUniformLocation(worldProg, 'uTanHalfFov'),
      aspect: gl.getUniformLocation(worldProg, 'uAspect'),
      viewProj: gl.getUniformLocation(worldProg, 'uViewProj'),
      time: gl.getUniformLocation(worldProg, 'uTime'),
      sunDir: gl.getUniformLocation(worldProg, 'uSunDir'),
      jetPos: gl.getUniformLocation(worldProg, 'uJetPos'),
      jetFwd: gl.getUniformLocation(worldProg, 'uJetFwd'),
      jetRight: gl.getUniformLocation(worldProg, 'uJetRight'),
      impacts: gl.getUniformLocation(worldProg, 'uImpacts'),
      impactTypes: gl.getUniformLocation(worldProg, 'uImpactTypes'),
      wakePts: gl.getUniformLocation(worldProg, 'uWakePts')
    };
  
    const uMesh = {
      viewProj: gl.getUniformLocation(meshProg, 'uViewProj'),
      model: gl.getUniformLocation(meshProg, 'uModel'),
      sunDir: gl.getUniformLocation(meshProg, 'uSunDir'),
      glowBoost: gl.getUniformLocation(meshProg, 'uGlowBoost')
    };
  
    const uVfx = { viewProj: gl.getUniformLocation(vfxProg, 'uViewProj') };
    const uComp = {
      sceneTex: gl.getUniformLocation(compProg, 'uSceneTex'),
      jetTex: gl.getUniformLocation(compProg, 'uJetTex'),
      texel: gl.getUniformLocation(compProg, 'uTexel')
    };
  
    const emptyVao = gl.createVertexArray();
  
    // =========================================================================
    // 3D LOW-POLY MESHES (FIGHTER, MISSILE, ALIEN DRONE, CRYSTAL OBELISK, RING)
    // =========================================================================
    function createFlatMesh(tris) {
      const data = new Float32Array(tris.length * 3 * 10);
      let idx = 0;
      for (const t of tris) {
        const n = normalize3(cross3(sub3(t.b, t.a), sub3(t.c, t.a)));
        const em = t.emissive ? 1.0 : 0.0;
        for (const v of [t.a, t.b, t.c]) {
          data[idx++] = v[0]; data[idx++] = v[1]; data[idx++] = v[2];
          data[idx++] = n[0]; data[idx++] = n[1]; data[idx++] = n[2];
          data[idx++] = t.color[0]; data[idx++] = t.color[1]; data[idx++] = t.color[2];
          data[idx++] = em;
        }
      }
      const vao = gl.createVertexArray();
      const vbo = gl.createBuffer();
      gl.bindVertexArray(vao);
      gl.bindBuffer(gl.ARRAY_BUFFER, vbo);
      gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
      const stride = 40;
      gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, stride, 0);
      gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, stride, 12);
      gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 3, gl.FLOAT, false, stride, 24);
      gl.enableVertexAttribArray(3); gl.vertexAttribPointer(3, 1, gl.FLOAT, false, stride, 36);
      gl.bindVertexArray(null);
      return { vao, count: tris.length * 3 };
    }
  
    function pushQuad(list, a, b, c, d, color, emissive = false) {
      list.push({ a, b, c, color, emissive });
      list.push({ a, b: c, c: d, color, emissive });
    }
    function pushSymTri(list, a, b, c, color, emissive = false) {
      list.push({ a, b, c, color, emissive });
      list.push({ a: [-a[0], a[1], a[2]], b: [-c[0], c[1], c[2]], c: [-b[0], b[1], b[2]], color, emissive });
    }
    function pushSymQuad(list, a, b, c, d, color, emissive = false) {
      pushSymTri(list, a, b, c, color, emissive);
      pushSymTri(list, a, c, d, color, emissive);
    }
  
    function buildJetMesh() {
      const tris = [];
      const cRadome = [0.22, 0.21, 0.30];
      const cLight  = [0.70, 0.74, 0.80];
      const cSlate  = [0.44, 0.49, 0.59];
      const cDark   = [0.30, 0.33, 0.43];
      const cGold   = [0.97, 0.75, 0.34];
      const cRed    = [0.92, 0.29, 0.29];
      const cNozzle = [0.19, 0.18, 0.25];
      const cGlow   = [1.00, 0.65, 0.22];
  
      const nose = [0, -0.02, -3.75], rTop = [0, 0.28, -2.15], rMid = [0.32, 0, -2.15], rBot = [0, -0.22, -2.15];
      pushSymTri(tris, nose, rMid, rTop, cRadome);
      pushSymTri(tris, nose, rBot, rMid, cRadome);
  
      const fTop1 = [0, 0.40, -0.65], fSide1 = [0.62, 0.08, -0.55], fBot1 = [0.45, -0.26, -0.55], fBotC1 = [0, -0.28, -0.55];
      pushSymQuad(tris, rTop, rMid, fSide1, fTop1, cLight);
      pushSymQuad(tris, rMid, rBot, fBot1, fSide1, cSlate);
      pushSymTri(tris, rBot, fBotC1, fBot1, cDark);
  
      const fTop2 = [0, 0.42, 1.35], fEngOut2 = [0.76, 0.12, 1.55], fEngBot2 = [0.68, -0.24, 1.55], fBotC2 = [0, -0.22, 1.55];
      pushSymQuad(tris, fTop1, fSide1, fEngOut2, fTop2, cSlate);
      pushSymQuad(tris, fSide1, fBot1, fEngBot2, fEngOut2, cDark);
      pushSymQuad(tris, fBot1, fBotC1, fBotC2, fEngBot2, cDark);
  
      const tailEnd = [0, 0.14, 2.55], tailBot = [0, -0.14, 2.55];
      const engTop3 = [0.54, 0.24, 2.55], engOut3 = [0.74, 0, 2.55], engBot3 = [0.54, -0.22, 2.55];
      pushSymQuad(tris, fTop2, fEngOut2, engTop3, tailEnd, cLight);
      pushSymTri(tris, fEngOut2, engOut3, engTop3, cSlate);
      pushSymQuad(tris, fEngOut2, fEngBot2, engBot3, engOut3, cDark);
      pushSymQuad(tris, fEngBot2, fBotC2, tailBot, engBot3, cDark);
  
      // Bubble canopy
      const cFront = [0, 0.30, -1.95], cPeak = [0, 0.68, -1.05], cSideF = [0.24, 0.36, -1.30], cSideB = [0.23, 0.38, -0.55], cBack = [0, 0.44, -0.10];
      pushSymTri(tris, cFront, cSideF, cPeak, cGold);
      pushSymQuad(tris, cPeak, cSideF, cSideB, cBack, cGold);
      pushSymTri(tris, cFront, [0.22, 0.28, -1.75], cSideF, cGold);
  
      // Cropped delta wings
      const wRootF = [0.55, 0.04, -0.65], wMidF = [1.65, 0.01, 0.35], wTipF = [2.75, -0.02, 1.15];
      const wTipB = [2.75, -0.02, 1.82], wMidB = [1.55, 0.01, 1.72], wRootB = [0.68, 0.04, 1.78];
      const wRootFb = [0.55, -0.08, -0.65], wMidFb = [1.65, -0.06, 0.35], wTipFb = [2.75, -0.05, 1.15];
      const wTipBb = [2.75, -0.05, 1.82], wMidBb = [1.55, -0.06, 1.72], wRootBb = [0.68, -0.08, 1.78];
      pushSymQuad(tris, wRootF, wMidF, wMidB, wRootB, cLight);
      pushSymQuad(tris, wMidF, wTipF, wTipB, wMidB, cSlate);
      pushSymQuad(tris, wRootFb, wRootBb, wMidBb, wMidFb, cDark);
      pushSymQuad(tris, wMidFb, wMidBb, wTipBb, wTipFb, cSlate);
      pushSymQuad(tris, wTipF, wTipFb, wTipBb, wTipB, cDark);
  
      // Stabilators
      pushSymQuad(tris, [0.66, 0.02, 1.92], [1.58, -0.02, 2.38], [1.52, -0.02, 2.75], [0.66, 0.02, 2.65], cSlate);
      pushSymQuad(tris, [0.66, 0.02, 1.92], [0.66, 0.02, 2.65], [1.52, -0.02, 2.75], [1.58, -0.02, 2.38], cDark);
  
      // Canted twin fins with red caps
      const fnBaseF = [0.56, 0.20, 1.15], fnBaseB = [0.58, 0.16, 2.48];
      const fnMidF = [0.88, 0.96, 1.92], fnMidB = [0.88, 0.96, 2.58];
      const fnTopF = [0.98, 1.24, 2.15], fnTopB = [0.98, 1.24, 2.62];
      pushSymQuad(tris, fnBaseF, fnBaseB, fnMidB, fnMidF, cSlate);
      pushSymQuad(tris, fnBaseF, fnMidF, fnMidB, fnBaseB, cLight);
      pushSymQuad(tris, fnMidF, fnMidB, fnTopB, fnTopF, cRed);
      pushSymQuad(tris, fnMidF, fnTopF, fnTopB, fnMidB, cRed);
  
      // Twin glowing nozzles
      for (let s = 0; s < 6; s++) {
        const a0 = (s / 6) * Math.PI * 2, a1 = ((s + 1) / 6) * Math.PI * 2;
        const p0 = [0.42 + Math.cos(a0) * 0.25, Math.sin(a0) * 0.25, 2.52];
        const p1 = [0.42 + Math.cos(a1) * 0.25, Math.sin(a1) * 0.25, 2.52];
        const q0 = [0.42 + Math.cos(a0) * 0.21, Math.sin(a0) * 0.21, 3.05];
        const q1 = [0.42 + Math.cos(a1) * 0.21, Math.sin(a1) * 0.21, 3.05];
        pushSymQuad(tris, p0, p1, q1, q0, cNozzle);
        pushSymTri(tris, [0.42, 0, 3.01], q0, q1, cGlow, true);
      }
      return createFlatMesh(tris);
    }
  
    function buildMissileMesh() {
      const tris = [];
      const r = 0.08, z0 = -0.45, z1 = 0.60, tip = [0, 0, -0.82];
      const ring0 = [[0, r, z0], [r, 0, z0], [0, -r, z0], [-r, 0, z0]];
      const ring1 = [[0, r, z1], [r, 0, z1], [0, -r, z1], [-r, 0, z1]];
      for (let i = 0; i < 4; i++) {
        const j = (i + 1) & 3;
        tris.push({ a: tip, b: ring0[j], c: ring0[i], color: [0.95, 0.32, 0.28] });
        pushQuad(tris, ring0[i], ring0[j], ring1[j], ring1[i], [0.93, 0.94, 0.97]);
      }
      return createFlatMesh(tris);
    }
  
    // Alien Scout Drone (hovering diamond saucer with glowing crimson/cyan energy core)
    function buildDroneMesh() {
      const tris = [];
      const cHull = [0.24, 0.22, 0.34];
      const cTrim = [0.42, 0.36, 0.56];
      const cCore = [1.00, 0.28, 0.48];
      const cCyan = [0.36, 0.94, 0.88];
      const top = [0, 1.5, 0], bot = [0, -1.5, 0];
      const rim = [];
      for (let i = 0; i < 6; i++) {
        const a = (i / 6) * Math.PI * 2;
        rim.push([Math.cos(a) * 3.1, 0, Math.sin(a) * 3.1]);
      }
      for (let i = 0; i < 6; i++) {
        const j = (i + 1) % 6;
        const col = (i % 2 === 0) ? cHull : cTrim;
        tris.push({ a: top, b: rim[j], c: rim[i], color: col });
        tris.push({ a: bot, b: rim[i], c: rim[j], color: cHull });
      }
      // Glowing inner eye ring & wing pods
      for (let i = 0; i < 4; i++) {
        const a = (i / 4) * Math.PI * 2;
        const ca = Math.cos(a), sa = Math.sin(a);
        const p0 = [ca * 1.4, 0.7, sa * 1.4];
        const p1 = [ca * 1.4, -0.7, sa * 1.4];
        const p2 = [ca * 4.2, 0.0, sa * 4.2];
        tris.push({ a: p0, b: p2, c: p1, color: cCore, emissive: true });
        tris.push({ a: p0, b: p1, c: p2, color: cCore, emissive: true });
      }
      // Bright glowing crystal core diamond
      const ct = [0, 2.2, 0], cb = [0, -2.2, 0];
      const cr = [[0.9, 0, 0], [0, 0, 0.9], [-0.9, 0, 0], [0, 0, -0.9]];
      for (let i = 0; i < 4; i++) {
        const j = (i + 1) & 3;
        tris.push({ a: ct, b: cr[j], c: cr[i], color: cCyan, emissive: true });
        tris.push({ a: cb, b: cr[i], c: cr[j], color: cCyan, emissive: true });
      }
      return createFlatMesh(tris);
    }
  
    // Alien Crystal Obelisk Tower (ground/island target)
    function buildObeliskMesh() {
      const tris = [];
      const cStone = [0.22, 0.19, 0.32];
      const cGlow = [1.00, 0.42, 0.28];
      const bR = 2.4, tR = 1.1, h = 11.5;
      const base = [[bR, 0, 0], [0, 0, bR], [-bR, 0, 0], [0, 0, -bR]];
      const mid  = [[tR, h, 0], [0, h, tR], [-tR, h, 0], [0, h, -tR]];
      const peak = [0, h + 3.2, 0];
      for (let i = 0; i < 4; i++) {
        const j = (i + 1) & 3;
        pushQuad(tris, base[i], base[j], mid[j], mid[i], cStone);
        tris.push({ a: mid[i], b: mid[j], c: peak, color: cGlow, emissive: true });
      }
      // Floating glowing beacon crystal above obelisk
      const bt = [0, h + 8.0, 0], bb = [0, h + 3.8, 0];
      const br = [[1.5, h + 5.9, 0], [0, h + 5.9, 1.5], [-1.5, h + 5.9, 0], [0, h + 5.9, -1.5]];
      for (let i = 0; i < 4; i++) {
        const j = (i + 1) & 3;
        tris.push({ a: bt, b: br[j], c: br[i], color: [0.38, 0.96, 0.88], emissive: true });
        tris.push({ a: bb, b: br[i], c: br[j], color: [1.0, 0.78, 0.34], emissive: true });
      }
      return createFlatMesh(tris);
    }
  
    // Sky Boost Ring (fly through for +200 score, missile refill & speed burst)
    function buildRingMesh() {
      const tris = [];
      const segs = 10, rIn = 7.2, rOut = 8.6, thick = 0.8;
      const cRing = [0.36, 0.95, 0.88];
      const cGold = [1.00, 0.80, 0.38];
      for (let i = 0; i < segs; i++) {
        const a0 = (i / segs) * Math.PI * 2;
        const a1 = ((i + 1) / segs) * Math.PI * 2;
        const c0 = Math.cos(a0), s0 = Math.sin(a0), c1 = Math.cos(a1), s1 = Math.sin(a1);
        const col = (i % 2 === 0) ? cRing : cGold;
        pushQuad(tris, [c0 * rIn, s0 * rIn, -thick], [c0 * rOut, s0 * rOut, -thick], [c1 * rOut, s1 * rOut, -thick], [c1 * rIn, s1 * rIn, -thick], col, true);
        pushQuad(tris, [c0 * rIn, s0 * rIn, thick], [c1 * rIn, s1 * rIn, thick], [c1 * rOut, s1 * rOut, thick], [c0 * rOut, s0 * rOut, thick], col, true);
        pushQuad(tris, [c0 * rOut, s0 * rOut, -thick], [c0 * rOut, s0 * rOut, thick], [c1 * rOut, s1 * rOut, thick], [c1 * rOut, s1 * rOut, -thick], col, true);
      }
      return createFlatMesh(tris);
    }
  
    const jetMesh = buildJetMesh();
    const missileMesh = buildMissileMesh();
    const droneMesh = buildDroneMesh();
    const obeliskMesh = buildObeliskMesh();
    const ringMesh = buildRingMesh();
  
    // Dynamic VFX buffer
    const MAX_VFX_VERTS = 18000;
    const vfxData = new Float32Array(MAX_VFX_VERTS * 7);
    let vfxVertCount = 0;
    const vfxVao = gl.createVertexArray();
    const vfxVbo = gl.createBuffer();
    gl.bindVertexArray(vfxVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, vfxVbo);
    gl.bufferData(gl.ARRAY_BUFFER, vfxData.byteLength, gl.DYNAMIC_DRAW);
    gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 28, 0);
    gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 4, gl.FLOAT, false, 28, 12);
    gl.bindVertexArray(null);
  
    function pushVfxTri(a, b, c, r, g, bl, al) {
      if (vfxVertCount + 3 > MAX_VFX_VERTS) return;
      let o = vfxVertCount * 7;
      vfxData[o++] = a[0]; vfxData[o++] = a[1]; vfxData[o++] = a[2]; vfxData[o++] = r; vfxData[o++] = g; vfxData[o++] = bl; vfxData[o++] = al;
      vfxData[o++] = b[0]; vfxData[o++] = b[1]; vfxData[o++] = b[2]; vfxData[o++] = r; vfxData[o++] = g; vfxData[o++] = bl; vfxData[o++] = al;
      vfxData[o++] = c[0]; vfxData[o++] = c[1]; vfxData[o++] = c[2]; vfxData[o++] = r; vfxData[o++] = g; vfxData[o++] = bl; vfxData[o++] = al;
      vfxVertCount += 3;
    }
    function pushVfxQuad(a, b, c, d, r, g, bl, al) {
      pushVfxTri(a, b, c, r, g, bl, al);
      pushVfxTri(a, c, d, r, g, bl, al);
    }
    function pushBillboard(pos, radius, camRight, camUp, r, g, b, a) {
      const rx = camRight[0] * radius, ry = camRight[1] * radius, rz = camRight[2] * radius;
      const ux = camUp[0] * radius, uy = camUp[1] * radius, uz = camUp[2] * radius;
      pushVfxQuad(
        [pos[0] - rx - ux, pos[1] - ry - uy, pos[2] - rz - uz],
        [pos[0] + rx - ux, pos[1] + ry - uy, pos[2] + rz - uz],
        [pos[0] + rx + ux, pos[1] + ry + uy, pos[2] + rz + uz],
        [pos[0] - rx + ux, pos[1] - ry + uy, pos[2] - rz + uz],
        r, g, b, a
      );
    }
  
    // =========================================================================
    // BALANCED RESOLUTION FRAMEBUFFERS (CRISP ON BOTH DESKTOP & PORTRAIT MOBILE)
    // =========================================================================
    let internalW = 600;
    let internalH = 340;
    let resScale = 1.0;
    let sceneFBO = null, jetFBO = null;
    let sceneTex = null, jetTex = null, depthRBO = null;
  
    function createColorTex(w, h) {
      const t = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D, t);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, w, h, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      return t;
    }
  
    function rebuildTargets() {
      const rect = appEl.getBoundingClientRect();
      const aspect = Math.max(0.45, rect.width / Math.max(1, rect.height));
      if (aspect >= 1.0) {
        internalH = Math.round(340 * resScale);
        internalW = Math.round(internalH * aspect);
      } else {
        // Portrait mobile: keep width ~270px so pixel art stays razor crisp, not blobby!
        internalW = Math.round(272 * resScale);
        internalH = Math.round(internalW / aspect);
      }
  
      glCanvas.width = internalW;
      glCanvas.height = internalH;
      hudCanvas.width = internalW;
      hudCanvas.height = internalH;
      hudCtx.imageSmoothingEnabled = false;
  
      if (sceneTex) gl.deleteTexture(sceneTex);
      if (jetTex) gl.deleteTexture(jetTex);
      if (depthRBO) gl.deleteRenderbuffer(depthRBO);
      if (sceneFBO) gl.deleteFramebuffer(sceneFBO);
      if (jetFBO) gl.deleteFramebuffer(jetFBO);
  
      sceneTex = createColorTex(internalW, internalH);
      jetTex = createColorTex(internalW, internalH);
      depthRBO = gl.createRenderbuffer();
      gl.bindRenderbuffer(gl.RENDERBUFFER, depthRBO);
      gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT24, internalW, internalH);
  
      sceneFBO = gl.createFramebuffer();
      gl.bindFramebuffer(gl.FRAMEBUFFER, sceneFBO);
      gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, sceneTex, 0);
      gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, depthRBO);
  
      jetFBO = gl.createFramebuffer();
      gl.bindFramebuffer(gl.FRAMEBUFFER, jetFBO);
      gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, jetTex, 0);
      gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, depthRBO);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    }
    window.addEventListener('resize', rebuildTargets);
  
    // =========================================================================
    // WEB AUDIO SYNTHESIZER (OFF BY DEFAULT)
    // =========================================================================
    const audio = {
      enabled: false, ctx: null, master: null,
      engineGain: null, engineOsc: null, engineFilter: null, abGain: null,
      noiseBuf: null, lastLockPing: 0,
  
      init() {
        if (this.ctx) return;
        const AC = window.AudioContext || window.webkitAudioContext;
        if (!AC) return;
        this.ctx = new AC();
        this.master = this.ctx.createGain();
        this.master.gain.value = 0.0;
        this.master.connect(this.ctx.destination);
  
        const sr = this.ctx.sampleRate;
        this.noiseBuf = this.ctx.createBuffer(1, sr * 2, sr);
        const ch = this.noiseBuf.getChannelData(0);
        for (let i = 0; i < ch.length; i++) ch[i] = Math.random() * 2 - 1;
  
        const nSrc = this.ctx.createBufferSource();
        nSrc.buffer = this.noiseBuf; nSrc.loop = true;
        this.engineFilter = this.ctx.createBiquadFilter();
        this.engineFilter.type = 'bandpass'; this.engineFilter.frequency.value = 320; this.engineFilter.Q.value = 1.0;
        this.engineGain = this.ctx.createGain(); this.engineGain.gain.value = 0.12;
        nSrc.connect(this.engineFilter); this.engineFilter.connect(this.engineGain); this.engineGain.connect(this.master);
        nSrc.start();
  
        this.engineOsc = this.ctx.createOscillator();
        this.engineOsc.type = 'triangle'; this.engineOsc.frequency.value = 100;
        const oscG = this.ctx.createGain(); oscG.gain.value = 0.03;
        this.engineOsc.connect(oscG); oscG.connect(this.master); this.engineOsc.start();
  
        const abSrc = this.ctx.createBufferSource();
        abSrc.buffer = this.noiseBuf; abSrc.loop = true;
        const abF = this.ctx.createBiquadFilter(); abF.type = 'lowpass'; abF.frequency.value = 200;
        this.abGain = this.ctx.createGain(); this.abGain.gain.value = 0.0;
        abSrc.connect(abF); abF.connect(this.abGain); this.abGain.connect(this.master);
        abSrc.start();
      },
  
      toggle() {
        this.init();
        if (!this.ctx) return;
        if (this.ctx.state === 'suspended') this.ctx.resume();
        this.enabled = !this.enabled;
        const now = this.ctx.currentTime;
        this.master.gain.cancelScheduledValues(now);
        this.master.gain.setTargetAtTime(this.enabled ? 0.36 : 0.0, now, 0.05);
        soundBtn.textContent = this.enabled ? 'SFX: ON' : 'SFX: OFF';
        soundBtn.classList.toggle('on', this.enabled);
      },
  
      update(speedNorm, abAmt, hasLock) {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        this.engineFilter.frequency.setTargetAtTime(260 + speedNorm * 320 + abAmt * 220, now, 0.08);
        this.engineOsc.frequency.setTargetAtTime(90 + speedNorm * 52 + abAmt * 38, now, 0.08);
        this.abGain.gain.setTargetAtTime(abAmt * 0.28, now, 0.06);
        if (hasLock && now - this.lastLockPing > 0.35) {
          this.lastLockPing = now;
          const o = this.ctx.createOscillator(), g = this.ctx.createGain();
          o.type = 'square'; o.frequency.setValueAtTime(1180, now);
          g.gain.setValueAtTime(0.035, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.06);
          o.connect(g); g.connect(this.master); o.start(now); o.stop(now + 0.065);
        }
      },
  
      playLaser() {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const o = this.ctx.createOscillator(), g = this.ctx.createGain();
        o.type = 'sawtooth';
        o.frequency.setValueAtTime(860, now);
        o.frequency.exponentialRampToValueAtTime(210, now + 0.11);
        g.gain.setValueAtTime(0.14, now);
        g.gain.exponentialRampToValueAtTime(0.001, now + 0.12);
        o.connect(g); g.connect(this.master); o.start(now); o.stop(now + 0.13);
      },
  
      playMissile() {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const src = this.ctx.createBufferSource(); src.buffer = this.noiseBuf;
        const f = this.ctx.createBiquadFilter(); f.type = 'bandpass';
        f.frequency.setValueAtTime(1500, now); f.frequency.exponentialRampToValueAtTime(380, now + 0.42);
        const g = this.ctx.createGain(); g.gain.setValueAtTime(0.26, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.44);
        src.connect(f); f.connect(g); g.connect(this.master); src.start(now); src.stop(now + 0.45);
      },
  
      playExplosion(isWater, isTarget) {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const osc = this.ctx.createOscillator(), og = this.ctx.createGain();
        osc.type = 'sine';
        osc.frequency.setValueAtTime(isTarget ? 160 : (isWater ? 95 : 120), now);
        osc.frequency.exponentialRampToValueAtTime(28, now + 0.48);
        og.gain.setValueAtTime(0.45, now); og.gain.exponentialRampToValueAtTime(0.001, now + 0.52);
        osc.connect(og); og.connect(this.master); osc.start(now); osc.stop(now + 0.54);
  
        const src = this.ctx.createBufferSource(); src.buffer = this.noiseBuf;
        const f = this.ctx.createBiquadFilter(); f.type = isWater ? 'bandpass' : 'lowpass';
        f.frequency.setValueAtTime(isWater ? 1100 : 720, now); f.frequency.exponentialRampToValueAtTime(130, now + 0.7);
        const g = this.ctx.createGain(); g.gain.setValueAtTime(0.32, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.72);
        src.connect(f); f.connect(g); g.connect(this.master); src.start(now); src.stop(now + 0.75);
  
        if (isTarget) {
          // Satisfying arcade hit chime!
          const ch = this.ctx.createOscillator(), cg = this.ctx.createGain();
          ch.type = 'triangle';
          ch.frequency.setValueAtTime(520, now); ch.frequency.setValueAtTime(780, now + 0.06);
          cg.gain.setValueAtTime(0.16, now); cg.gain.exponentialRampToValueAtTime(0.001, now + 0.24);
          ch.connect(cg); cg.connect(this.master); ch.start(now); ch.stop(now + 0.25);
        }
      },
  
      playRing() {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const o = this.ctx.createOscillator(), g = this.ctx.createGain();
        o.type = 'triangle';
        o.frequency.setValueAtTime(440, now); o.frequency.exponentialRampToValueAtTime(1040, now + 0.26);
        g.gain.setValueAtTime(0.22, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.30);
        o.connect(g); g.connect(this.master); o.start(now); o.stop(now + 0.32);
      },
  
      playRoll() {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const src = this.ctx.createBufferSource(); src.buffer = this.noiseBuf;
        const f = this.ctx.createBiquadFilter(); f.type = 'bandpass';
        f.frequency.setValueAtTime(300, now); f.frequency.exponentialRampToValueAtTime(920, now + 0.2);
        const g = this.ctx.createGain(); g.gain.setValueAtTime(0.16, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.45);
        src.connect(f); f.connect(g); g.connect(this.master); src.start(now); src.stop(now + 0.46);
      },
  
      playClick() {
        if (!this.enabled || !this.ctx) return;
        const now = this.ctx.currentTime;
        const o = this.ctx.createOscillator(), g = this.ctx.createGain();
        o.type = 'triangle'; o.frequency.setValueAtTime(540, now);
        g.gain.setValueAtTime(0.08, now); g.gain.exponentialRampToValueAtTime(0.001, now + 0.05);
        o.connect(g); g.connect(this.master); o.start(now); o.stop(now + 0.06);
      }
    };
  
    soundBtn.addEventListener('click', (e) => { e.stopPropagation(); audio.toggle(); });
  
    // =========================================================================
    // GAME STATE, TARGETS, SCORE & COMBO
    // =========================================================================
    let worldHeights = null;
    let worldTex = null;
  
    function sampleHeightCPU(wx, wz) {
      if (!worldHeights) return 0;
      const u = ((wx / TILE_WORLD) % 1 + 1) % 1;
      const v = ((wz / TILE_WORLD) % 1 + 1) % 1;
      const fx = u * MAP_SIZE, fy = v * MAP_SIZE;
      const x0 = Math.floor(fx) % MAP_SIZE, y0 = Math.floor(fy) % MAP_SIZE;
      const x1 = (x0 + 1) % MAP_SIZE, y1 = (y0 + 1) % MAP_SIZE;
      const tx = fx - Math.floor(fx), ty = fy - Math.floor(fy);
      const h = lerp(
        lerp(worldHeights[y0 * MAP_SIZE + x0], worldHeights[y0 * MAP_SIZE + x1], tx),
        lerp(worldHeights[y1 * MAP_SIZE + x0], worldHeights[y1 * MAP_SIZE + x1], tx),
        ty
      );
      return (h - SEA_LEVEL) * HEIGHT_SCALE;
    }
  
    function sampleRawHeightCPU(wx, wz) {
      if (!worldHeights) return SEA_LEVEL;
      const u = ((wx / TILE_WORLD) % 1 + 1) % 1;
      const v = ((wz / TILE_WORLD) % 1 + 1) % 1;
      return worldHeights[(Math.floor(v * MAP_SIZE) % MAP_SIZE) * MAP_SIZE + (Math.floor(u * MAP_SIZE) % MAP_SIZE)];
    }
  
    const game = {
      score: 0,
      kills: 0,
      combo: 1,
      comboTimer: 0,
      popups: [], // { pos, text, color, age }
      lockedTarget: null
    };
  
    function addScore(pts, worldPos, label) {
      game.comboTimer = 5.5;
      const gained = pts * game.combo;
      game.score += gained;
      scoreValEl.textContent = String(game.score).padStart(5, '0');
      comboValEl.textContent = `x${game.combo}`;
      killsValEl.textContent = String(game.kills);
      game.popups.push({
        pos: [...worldPos],
        text: label ? `${label} +${gained}` : `+${gained}`,
        color: game.combo >= 3 ? '#5ce6d8' : '#ffe08a',
        age: 0
      });
      game.combo = Math.min(8, game.combo + 1);
    }
  
    // Jet starts pointing toward the massive ringed alien planet!
    const jet = {
      pos: [120, 62, 180],
      yaw: 0.24,
      pitch: 0.0,
      roll: 0.0,
      speed: 48.0,
      boostSurge: 0.0,
      abAmt: 0.0,
      gLoad: 1.0,
      turnRate: 0.0,
      vSpeed: 0.0,
      ralt: 62.0,
      pullUpWarn: false,
      lowAltWarn: false,
      rollTimer: 0.0,
      rollDir: 1,
      rollAngle: 0.0,
      fwd: [0, 0, -1],
      right: [1, 0, 0],
      up: [0, 1, 0],
      wingLeftTrail: [],
      wingRightTrail: []
    };
  
    const RAIL_OFFSETS = [
      [-1.12, -0.14, 0.55],
      [ 1.12, -0.14, 0.55],
      [-1.84, -0.11, 1.05],
      [ 1.84, -0.11, 1.05]
    ];
    const rails = [
      { ready: true, cd: 0 },
      { ready: true, cd: 0 },
      { ready: true, cd: 0 },
      { ready: true, cd: 0 }
    ];
    let nextRail = 0;
    let fireCooldown = 0;
    let gunCooldown = 0;
  
    const activeMissiles = [];
    const plasmaBolts = [];
    const targets = []; // { id, kind: 'drone'|'obelisk'|'ring', pos, basePos, phase, yaw, radius, hp, alive }
    let nextTargetId = 1;
  
    const particles = [];
    const shockRings = [];
    const impacts = Array.from({ length: 8 }, () => ({ x: 0, y: 0, z: 0, age: -1, isWater: 0 }));
    let impactCursor = 0;
    const wakePts = Array.from({ length: 10 }, () => ({ x: 0, z: 0, life: 0, rad: 1 }));
    let wakeCursor = 0;
    let wakeTimer = 0;
  
    function spawnTargetAhead(kind, minDist = 75, maxDist = 230) {
      const spread = (Math.random() - 0.5) * 1.55;
      const ang = jet.yaw + spread;
      const dist = minDist + Math.random() * (maxDist - minDist);
      const wx = jet.pos[0] + Math.sin(ang) * dist;
      const wz = jet.pos[2] - Math.cos(ang) * dist;
      const gY = Math.max(0.0, sampleHeightCPU(wx, wz));
  
      if (kind === 'obelisk') {
        // Plant obelisks cleanly on land or shallow islands
        const h = sampleHeightCPU(wx, wz);
        const y = Math.max(0.0, h);
        targets.push({
          id: nextTargetId++,
          kind: 'obelisk',
          pos: [wx, y, wz],
          hitCenter: [wx, y + 7.5, wz],
          basePos: [wx, y, wz],
          phase: Math.random() * 6.28,
          yaw: Math.random() * 6.28,
          radius: 7.5,
          alive: true
        });
      } else if (kind === 'ring') {
        const y = Math.max(gY + 22, 40 + Math.random() * 44);
        targets.push({
          id: nextTargetId++,
          kind: 'ring',
          pos: [wx, y, wz],
          hitCenter: [wx, y, wz],
          basePos: [wx, y, wz],
          phase: Math.random() * 6.28,
          yaw: jet.yaw + (Math.random() - 0.5) * 0.5,
          radius: 10.5,
          alive: true
        });
      } else {
        const y = Math.max(gY + 18, 34 + Math.random() * 48);
        targets.push({
          id: nextTargetId++,
          kind: 'drone',
          pos: [wx, y, wz],
          hitCenter: [wx, y, wz],
          basePos: [wx, y, wz],
          phase: Math.random() * 6.28,
          yaw: Math.random() * 6.28,
          radius: 6.2,
          alive: true
        });
      }
    }
  
    function maintainTargets() {
      let drones = 0, obelisks = 0, rings = 0;
      for (let i = targets.length - 1; i >= 0; i--) {
        const t = targets[i];
        if (!t.alive || dist3(t.pos, jet.pos) > 310) {
          targets.splice(i, 1);
          continue;
        }
        if (t.kind === 'drone') drones++;
        else if (t.kind === 'obelisk') obelisks++;
        else if (t.kind === 'ring') rings++;
      }
      while (drones < 8) { spawnTargetAhead('drone', 80, 240); drones++; }
      while (obelisks < 5) { spawnTargetAhead('obelisk', 90, 250); obelisks++; }
      while (rings < 3) { spawnTargetAhead('ring', 85, 220); rings++; }
    }
  
    // Camera state (rock-steady, zero random jitter!)
    const cam = {
      mode: 1,
      prevMode: 1,
      blend: 1.0,
      pos: [120, 66, 195],
      fwd: [0, 0, -1],
      right: [1, 0, 0],
      up: [0, 1, 0],
      fov: 56 * Math.PI / 180,
      cockpitAlpha: 0.0,
      smoothYaw: 0.24,
      smoothPitch: 0.0,
      hitKick: 0.0,
      lastViewProj: null
    };
  
    // Input state (Mouse + Touch + Keyboard WASD/Arrows)
    const keys = {};
    const input = {
      hasMoved: false,
      mouseX: 0,
      mouseY: 0,
      lmbDown: false,
      lmbDownAt: 0,
      rmbDown: false,
      touchAb: false,
      touchFire: false,
      titleDismissed: false
    };
  
    function dismissTitle() {
      if (!input.titleDismissed) {
        input.titleDismissed = true;
        titleCard.classList.add('fade-out');
      }
    }
  
    function updateMissileUI() {
      let readyCount = 0;
      for (let i = 0; i < 4; i++) {
        if (rails[i].ready) readyCount++;
        missilePips[i].classList.toggle('ready', rails[i].ready);
      }
      mslCountEl.textContent = `${readyCount}/4`;
    }
  
    function triggerRoll() {
      if (jet.rollTimer > 0.05) return;
      jet.rollDir = jet.roll < -0.1 ? -1 : 1;
      jet.rollTimer = 0.62;
      audio.playRoll();
    }
  
    function firePlasmaPair() {
      if (gunCooldown > 0) return;
      gunCooldown = 0.14;
      audio.playLaser();
      // Slight auto-aim assist toward locked target!
      let aimDir = [...jet.fwd];
      if (game.lockedTarget && game.lockedTarget.alive) {
        const toT = normalize3(sub3(game.lockedTarget.hitCenter, jet.pos));
        if (dot3(toT, jet.fwd) > 0.88) aimDir = toT;
      }
      for (const s of [-1, 1]) {
        const p = [
          jet.pos[0] + jet.right[0] * (s * 1.45) + jet.fwd[0] * 1.6,
          jet.pos[1] + jet.right[1] * (s * 1.45) + jet.fwd[1] * 1.6,
          jet.pos[2] + jet.right[2] * (s * 1.45) + jet.fwd[2] * 1.6
        ];
        plasmaBolts.push({
          pos: p,
          vel: scale3(aimDir, jet.speed + 195.0),
          dir: aimDir,
          age: 0
        });
      }
    }
  
    function fireWeapon() {
      // Always fire twin plasma bolts for instant responsiveness + launch a homing missile if ready!
      firePlasmaPair();
      if (fireCooldown > 0) return;
  
      let chosen = -1;
      for (let k = 0; k < 4; k++) {
        const idx = (nextRail + k) & 3;
        if (rails[idx].ready) {
          chosen = idx;
          nextRail = (idx + 1) & 3;
          break;
        }
      }
      if (chosen === -1) return;
  
      rails[chosen].ready = false;
      rails[chosen].cd = 2.5;
      fireCooldown = 0.24;
      updateMissileUI();
      audio.playMissile();
  
      const off = RAIL_OFFSETS[chosen];
      const spawn = [
        jet.pos[0] + jet.right[0] * off[0] + jet.up[0] * off[1] - jet.fwd[0] * (off[2] - 1.4),
        jet.pos[1] + jet.right[1] * off[0] + jet.up[1] * off[1] - jet.fwd[1] * (off[2] - 1.4),
        jet.pos[2] + jet.right[2] * off[0] + jet.up[2] * off[1] - jet.fwd[2] * (off[2] - 1.4)
      ];
  
      let dir = [...jet.fwd];
      const lockT = game.lockedTarget && game.lockedTarget.alive ? game.lockedTarget : null;
      if (!lockT && dir[1] > -0.10) {
        dir = normalize3([dir[0], Math.min(dir[1] - 0.14, -0.14), dir[2]]);
      }
  
      activeMissiles.push({
        pos: spawn,
        vel: scale3(dir, jet.speed + 95.0),
        dir,
        target: lockT,
        age: 0,
        smokeTimer: 0
      });
    }
  
    function cycleCamera() {
      cam.prevMode = cam.mode;
      cam.mode = (cam.mode + 1) % 3;
      cam.blend = 0.0;
      viewBadge.textContent = VIEW_NAMES[cam.mode];
      audio.playClick();
    }
  
    // Mouse & Keyboard Listeners
    window.addEventListener('mousemove', (e) => {
      const r = appEl.getBoundingClientRect();
      const nx = ((e.clientX - r.left) / Math.max(1, r.width)) * 2 - 1;
      const ny = ((e.clientY - r.top) / Math.max(1, r.height)) * 2 - 1;
      if (!input.hasMoved && Math.hypot(nx - input.mouseX, ny - input.mouseY) > 0.02) {
        input.hasMoved = true;
        dismissTitle();
      }
      input.mouseX = clamp(nx, -1, 1);
      input.mouseY = clamp(ny, -1, 1);
    });
  
    appEl.addEventListener('mousedown', (e) => {
      if (e.target.closest('button')) return;
      input.hasMoved = true;
      dismissTitle();
      if (e.button === 0) {
        input.lmbDown = true;
        input.lmbDownAt = performance.now();
      } else if (e.button === 2) {
        input.rmbDown = true;
        fireWeapon();
      }
    });
  
    window.addEventListener('mouseup', (e) => {
      if (e.button === 0 && input.lmbDown) {
        const held = performance.now() - input.lmbDownAt;
        input.lmbDown = false;
        if (held < 220) triggerRoll();
      } else if (e.button === 2) {
        input.rmbDown = false;
      }
    });
  
    window.addEventListener('contextmenu', (e) => e.preventDefault());
  
    window.addEventListener('keydown', (e) => {
      keys[e.code] = true;
      if (['KeyW', 'KeyA', 'KeyS', 'KeyD', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(e.code)) {
        input.hasMoved = true;
        dismissTitle();
      }
      if (e.code === 'Space') {
        e.preventDefault();
        if (!e.repeat) cycleCamera();
      } else if (e.code === 'KeyF') {
        e.preventDefault();
        input.hasMoved = true;
        dismissTitle();
        fireWeapon();
      } else if (e.code === 'KeyQ' && !e.repeat) {
        triggerRoll();
      } else if (e.code === 'KeyM') {
        audio.toggle();
      }
    });
    window.addEventListener('keyup', (e) => { keys[e.code] = false; });
  
    // Touch Controls
    const isTouchDevice = ('ontouchstart' in window) || navigator.maxTouchPoints > 0;
    function setupTouch() {
      if (!isTouchDevice) return;
      touchLayer.classList.remove('hidden');
      let padId = null;
  
      function updatePad(cx0, cy0) {
        const r = touchPad.getBoundingClientRect();
        const maxR = r.width * 0.42;
        let dx = (cx0 - (r.left + r.width * 0.5)) / maxR;
        let dy = (cy0 - (r.top + r.height * 0.5)) / maxR;
        const len = Math.hypot(dx, dy);
        if (len > 1) { dx /= len; dy /= len; }
        input.mouseX = dx;
        input.mouseY = dy;
        input.hasMoved = true;
        dismissTitle();
        touchKnob.style.transform = `translate(${dx * 30}px, ${dy * 30}px)`;
      }
  
      touchPad.addEventListener('touchstart', (e) => {
        e.preventDefault();
        padId = e.changedTouches[0].identifier;
        updatePad(e.changedTouches[0].clientX, e.changedTouches[0].clientY);
      }, { passive: false });
  
      touchPad.addEventListener('touchmove', (e) => {
        e.preventDefault();
        for (const t of e.changedTouches) if (t.identifier === padId) updatePad(t.clientX, t.clientY);
      }, { passive: false });
  
      const resetPad = (e) => {
        for (const t of e.changedTouches) {
          if (t.identifier === padId) {
            padId = null;
            input.mouseX = 0;
            input.mouseY = 0;
            touchKnob.style.transform = 'translate(0px, 0px)';
          }
        }
      };
      touchPad.addEventListener('touchend', resetPad);
      touchPad.addEventListener('touchcancel', resetPad);
  
      const tView = document.getElementById('tView');
      const tRoll = document.getElementById('tRoll');
      const tAb = document.getElementById('tAb');
      const tFire = document.getElementById('tFire');
  
      tView.addEventListener('touchstart', (e) => { e.preventDefault(); dismissTitle(); cycleCamera(); }, { passive: false });
      tRoll.addEventListener('touchstart', (e) => { e.preventDefault(); dismissTitle(); triggerRoll(); }, { passive: false });
      tFire.addEventListener('touchstart', (e) => {
        e.preventDefault(); dismissTitle(); input.hasMoved = true; input.touchFire = true; tFire.classList.add('active'); fireWeapon();
      }, { passive: false });
      const endFire = () => { input.touchFire = false; tFire.classList.remove('active'); };
      tFire.addEventListener('touchend', endFire);
      tFire.addEventListener('touchcancel', endFire);
  
      tAb.addEventListener('touchstart', (e) => { e.preventDefault(); dismissTitle(); input.touchAb = true; tAb.classList.add('active'); }, { passive: false });
      const endAb = () => { input.touchAb = false; tAb.classList.remove('active'); };
      tAb.addEventListener('touchend', endAb);
      tAb.addEventListener('touchcancel', endAb);
    }
    setupTouch();
  
    // =========================================================================
    // EXPLOSIONS & TARGET DESTRUCTION
    // =========================================================================
    function spawnExplosion(pos, isWater, isTarget = false) {
      audio.playExplosion(isWater, isTarget);
      cam.hitKick = Math.min(0.4, cam.hitKick + (isTarget ? 0.25 : 0.14));
  
      if (!isTarget) {
        const slot = impacts[impactCursor];
        impactCursor = (impactCursor + 1) % impacts.length;
        slot.x = pos[0]; slot.y = pos[1]; slot.z = pos[2];
        slot.age = 0.0;
        slot.isWater = isWater ? 1.0 : 0.0;
      }
  
      shockRings.push({
        pos: [pos[0], pos[1] + 0.5, pos[2]],
        age: 0,
        maxAge: isTarget ? 0.65 : 0.9,
        maxRad: isTarget ? 22.0 : 24.0,
        isWater,
        isTarget
      });
  
      particles.push({
        pos: [pos[0], pos[1] + 1.0, pos[2]],
        vel: [0, 1.5, 0],
        age: 0,
        maxAge: 0.14,
        size: isTarget ? 7.5 : 6.0,
        grow: 14.0,
        kind: 'flash'
      });
  
      if (isWater && !isTarget) {
        for (let i = 0; i < 22; i++) {
          const ang = Math.random() * 6.28, spd = 2 + Math.random() * 7;
          particles.push({
            pos: [pos[0], pos[1] + 0.5, pos[2]],
            vel: [Math.cos(ang) * spd, 12 + Math.random() * 22, Math.sin(ang) * spd],
            age: 0, maxAge: 1.2 + Math.random() * 0.7, size: 1.4, grow: 1.8, gravity: 22, kind: 'spray'
          });
        }
      } else {
        const count = isTarget ? 22 : 15;
        for (let i = 0; i < count; i++) {
          const ang = Math.random() * 6.28, spd = 3 + Math.random() * (isTarget ? 18 : 10);
          const vy = isTarget ? (Math.random() - 0.35) * 18 : (4 + Math.random() * 10);
          particles.push({
            pos: [pos[0], pos[1], pos[2]],
            vel: [Math.cos(ang) * spd, vy, Math.sin(ang) * spd],
            age: 0, maxAge: 0.45 + Math.random() * 0.45,
            size: isTarget ? 2.6 : 2.0, grow: 3.5, gravity: isTarget ? 5 : 4,
            kind: (isTarget && i % 3 === 0) ? 'shard' : 'fire'
          });
        }
        for (let i = 0; i < 10; i++) {
          const ang = Math.random() * 6.28, spd = 1 + Math.random() * 4;
          particles.push({
            pos: [pos[0], pos[1] + 0.8, pos[2]],
            vel: [Math.cos(ang) * spd, 3 + Math.random() * 4, Math.sin(ang) * spd],
            age: 0, maxAge: 2.0 + Math.random() * 1.4, size: 2.2, grow: 2.0, gravity: -0.5, kind: 'smoke'
          });
        }
      }
    }
  
    function destroyTarget(t) {
      if (!t.alive) return;
      t.alive = false;
      game.kills++;
      const pts = t.kind === 'drone' ? 150 : 100;
      const lbl = t.kind === 'drone' ? 'DRONE' : 'OBELISK';
      addScore(pts, t.hitCenter, lbl);
      spawnExplosion(t.hitCenter, false, true);
    }
  
    // =========================================================================
    // SIMULATION UPDATE
    // =========================================================================
    function updateSim(dt, time) {
      maintainTargets();
  
      // Combo decay
      if (game.comboTimer > 0) {
        game.comboTimer -= dt;
        if (game.comboTimer <= 0) {
          game.combo = 1;
          comboValEl.textContent = 'x1';
        }
      }
  
      // Missile re-arm
      let railChanged = false;
      for (let i = 0; i < 4; i++) {
        if (!rails[i].ready) {
          rails[i].cd -= dt;
          if (rails[i].cd <= 0) { rails[i].ready = true; rails[i].cd = 0; railChanged = true; }
        }
      }
      if (railChanged) updateMissileUI();
  
      fireCooldown = Math.max(0, fireCooldown - dt);
      gunCooldown = Math.max(0, gunCooldown - dt);
      if ((input.rmbDown || input.touchFire || keys['KeyF']) && gunCooldown <= 0) {
        fireWeapon();
      }
  
      // Afterburner & Ring Boost Surge
      const abHeld = input.touchAb || keys['ShiftLeft'] || keys['ShiftRight'] || (input.lmbDown && (performance.now() - input.lmbDownAt) > 150);
      jet.boostSurge = Math.max(0, jet.boostSurge - dt * 0.65);
      jet.abAmt = lerp(jet.abAmt, (abHeld || jet.boostSurge > 0.1) ? 1.0 : 0.0, Math.min(1, dt * 7.0));
      const targetSpeed = lerp(46.0, 76.0, jet.abAmt) + jet.boostSurge * 22.0;
      jet.speed = lerp(jet.speed, targetSpeed, Math.min(1, dt * 3.5));
  
      // Steering (Keyboard overrides smoothly if pressed, otherwise Mouse/Touch)
      let kbX = (keys['KeyD'] || keys['ArrowRight'] ? 1 : 0) - (keys['KeyA'] || keys['ArrowLeft'] ? 1 : 0);
      let kbY = (keys['KeyW'] || keys['ArrowUp'] ? -1 : 0) + (keys['KeyS'] || keys['ArrowDown'] ? 1 : 0);
      let steerX = kbX !== 0 ? kbX * 0.85 : input.mouseX;
      let steerY = kbY !== 0 ? kbY * 0.85 : input.mouseY;
  
      let desiredTurn = 0;
      let desiredPitch = 0;
  
      if (!input.hasMoved) {
        desiredTurn = Math.sin(time * 0.25) * 0.30;
        desiredPitch = clamp((64.0 - jet.pos[1]) * 0.025, -0.2, 0.2);
      } else if (cam.mode === 0) {
        const targetYaw = Math.atan2(steerX, -steerY);
        if (Math.hypot(steerX, steerY) > 0.06) {
          desiredTurn = clamp(wrapAngle(targetYaw - jet.yaw) * 1.55, -1.0, 1.0);
        }
        desiredPitch = clamp((62.0 - jet.pos[1]) * 0.028, -0.35, 0.35);
      } else {
        const dx = Math.abs(steerX) < 0.03 ? 0 : steerX;
        const dy = Math.abs(steerY) < 0.03 ? 0 : steerY;
        desiredTurn = clamp(dx * 1.25, -1.0, 1.0);
        desiredPitch = clamp(-dy * 0.68, -0.62, 0.62);
      }
  
      // Smooth terrain avoidance (never crashes)
      const groundHere = Math.max(0.0, sampleHeightCPU(jet.pos[0], jet.pos[2]));
      const look1 = Math.max(0.0, sampleHeightCPU(jet.pos[0] + jet.fwd[0] * 28, jet.pos[2] + jet.fwd[2] * 28));
      const look2 = Math.max(0.0, sampleHeightCPU(jet.pos[0] + jet.fwd[0] * 58, jet.pos[2] + jet.fwd[2] * 58));
      const safeFloor = Math.max(groundHere, look1, look2) + 8.0;
  
      jet.ralt = Math.max(0, jet.pos[1] - groundHere);
      jet.lowAltWarn = jet.ralt < 15.0;
      jet.pullUpWarn = false;
  
      if (jet.pos[1] < safeFloor + 12.0) {
        const urg = clamp((safeFloor + 12.0 - jet.pos[1]) / 12.0, 0, 1);
        const minPitch = lerp(0.08, 0.50, urg);
        if (desiredPitch < minPitch) desiredPitch = lerp(desiredPitch, minPitch, Math.min(1, urg * 1.35));
        if (urg > 0.35) jet.pullUpWarn = true;
      }
      if (jet.pos[1] > 125.0) desiredPitch = Math.min(desiredPitch, -0.18);
  
      const prevPitch = jet.pitch, prevYaw = jet.yaw;
      jet.turnRate = lerp(jet.turnRate, desiredTurn * 1.55, Math.min(1, dt * 6.0));
      jet.yaw = wrapAngle(jet.yaw + jet.turnRate * dt);
      jet.pitch = lerp(jet.pitch, desiredPitch, Math.min(1, dt * 5.2));
      jet.roll = lerp(jet.roll, clamp(desiredTurn * 0.85, -0.88, 0.88), Math.min(1, dt * 6.5));
  
      if (jet.rollTimer > 0) {
        jet.rollTimer = Math.max(0, jet.rollTimer - dt);
        jet.rollAngle = smoothstep(1.0 - jet.rollTimer / 0.62) * Math.PI * 2 * jet.rollDir;
        if (jet.rollTimer <= 0) jet.rollAngle = 0;
      } else {
        jet.rollAngle = 0;
      }
  
      const cp = Math.cos(jet.pitch), sp = Math.sin(jet.pitch);
      const sy = Math.sin(jet.yaw), cy = Math.cos(jet.yaw);
      const fwd = [sy * cp, sp, -cy * cp];
      const right0 = [cy, 0, sy];
      const up0 = cross3(right0, fwd);
      const totRoll = jet.roll + jet.rollAngle;
      const cr = Math.cos(totRoll), sr = Math.sin(totRoll);
      jet.fwd = fwd;
      jet.right = [right0[0] * cr - up0[0] * sr, right0[1] * cr - up0[1] * sr, right0[2] * cr - up0[2] * sr];
      jet.up = [up0[0] * cr + right0[0] * sr, up0[1] * cr + right0[1] * sr, up0[2] * cr + right0[2] * sr];
  
      const prevY = jet.pos[1];
      jet.pos[0] += fwd[0] * jet.speed * dt;
      jet.pos[1] += fwd[1] * jet.speed * dt;
      jet.pos[2] += fwd[2] * jet.speed * dt;
  
      const hardFloor = Math.max(0.0, sampleHeightCPU(jet.pos[0], jet.pos[2])) + 4.8;
      if (jet.pos[1] < hardFloor) { jet.pos[1] = hardFloor; jet.pitch = Math.max(jet.pitch, 0.14); }
  
      jet.vSpeed = (jet.pos[1] - prevY) / Math.max(0.001, dt);
      const dPitch = (jet.pitch - prevPitch) / Math.max(0.001, dt);
      const dYaw = wrapAngle(jet.yaw - prevYaw) / Math.max(0.001, dt);
      jet.gLoad = lerp(jet.gLoad, clamp(1.0 + dPitch * 2.5 + Math.abs(dYaw) * 1.4, 0.3, 7.2), Math.min(1, dt * 6));
  
      // Update targets & find best HUD Lock-On target
      let bestTarget = null;
      let bestScore = 0.86; // min forward cosine for lock-on
      for (const t of targets) {
        if (!t.alive) continue;
        if (t.kind === 'drone') {
          t.phase += dt * 1.1;
          t.pos[0] = t.basePos[0] + Math.cos(t.phase) * 18.0;
          t.pos[2] = t.basePos[2] + Math.sin(t.phase) * 18.0;
          t.pos[1] = t.basePos[1] + Math.sin(t.phase * 2.1) * 4.0;
          t.hitCenter = t.pos;
          t.yaw += dt * 1.8;
        } else if (t.kind === 'ring') {
          t.phase += dt * 1.6;
          // Check if jet flew through Boost Ring!
          if (dist3(jet.pos, t.pos) < t.radius + 3.2) {
            t.alive = false;
            jet.boostSurge = 1.0;
            // Instant missile reload!
            for (const r of rails) { r.ready = true; r.cd = 0; }
            updateMissileUI();
            audio.playRing();
            addScore(200, t.pos, 'RING BOOST');
          }
        }
  
        if (t.alive && t.kind !== 'ring') {
          const toT = sub3(t.hitCenter, jet.pos);
          const d = Math.hypot(toT[0], toT[1], toT[2]);
          if (d > 10 && d < 250) {
            const align = dot3(scale3(toT, 1 / d), jet.fwd);
            if (align > bestScore) {
              bestScore = align;
              bestTarget = t;
            }
          }
        }
      }
      game.lockedTarget = bestTarget;
  
      // Wingtip vapour trails (crisp thin ribbons)
      const tipL = [jet.pos[0] - jet.right[0] * 2.75 - jet.fwd[0] * 1.75, jet.pos[1] - jet.right[1] * 2.75 - jet.fwd[1] * 1.75, jet.pos[2] - jet.right[2] * 2.75 - jet.fwd[2] * 1.75];
      const tipR = [jet.pos[0] + jet.right[0] * 2.75 - jet.fwd[0] * 1.75, jet.pos[1] + jet.right[1] * 2.75 - jet.fwd[1] * 1.75, jet.pos[2] + jet.right[2] * 2.75 - jet.fwd[2] * 1.75];
      jet.wingLeftTrail.push({ p: tipL });
      jet.wingRightTrail.push({ p: tipR });
      if (jet.wingLeftTrail.length > 22) jet.wingLeftTrail.shift();
      if (jet.wingRightTrail.length > 22) jet.wingRightTrail.shift();
  
      // Water skim wake
      if (sampleRawHeightCPU(jet.pos[0], jet.pos[2]) < SEA_LEVEL && jet.pos[1] < 13.0) {
        wakeTimer += dt;
        if (wakeTimer > 0.06) {
          wakeTimer = 0;
          const wk = wakePts[wakeCursor];
          wakeCursor = (wakeCursor + 1) % wakePts.length;
          wk.x = jet.pos[0]; wk.z = jet.pos[2]; wk.life = 1.0; wk.rad = 1.5;
        }
      }
      for (const wk of wakePts) {
        if (wk.life > 0) { wk.life = Math.max(0, wk.life - dt * 0.4); wk.rad += dt * 4.5; }
      }
  
      // Update Plasma Bolts
      for (let i = plasmaBolts.length - 1; i >= 0; i--) {
        const b = plasmaBolts[i];
        b.age += dt;
        b.pos[0] += b.vel[0] * dt;
        b.pos[1] += b.vel[1] * dt;
        b.pos[2] += b.vel[2] * dt;
  
        let hit = false;
        for (const t of targets) {
          if (!t.alive || t.kind === 'ring') continue;
          if (dist3(b.pos, t.hitCenter) < t.radius + 2.4) {
            destroyTarget(t);
            hit = true;
            break;
          }
        }
        const surfY = Math.max(0, sampleHeightCPU(b.pos[0], b.pos[2]));
        if (hit || b.pos[1] <= surfY || b.age > 1.8) {
          if (!hit && b.pos[1] <= surfY) {
            particles.push({ pos: [b.pos[0], surfY + 0.6, b.pos[2]], vel: [0, 3, 0], age: 0, maxAge: 0.22, size: 1.5, grow: 3.0, kind: 'flash' });
          }
          plasmaBolts.splice(i, 1);
        }
      }
  
      // Update Homing Missiles
      for (let i = activeMissiles.length - 1; i >= 0; i--) {
        const m = activeMissiles[i];
        m.age += dt;
  
        // Active homing guidance toward locked target!
        if (m.target && m.target.alive) {
          const desired = normalize3(sub3(m.target.hitCenter, m.pos));
          const speed = Math.hypot(m.vel[0], m.vel[1], m.vel[2]);
          const newDir = normalize3([
            lerp(m.dir[0], desired[0], Math.min(1, dt * 8.5)),
            lerp(m.dir[1], desired[1], Math.min(1, dt * 8.5)),
            lerp(m.dir[2], desired[2], Math.min(1, dt * 8.5))
          ]);
          m.dir = newDir;
          m.vel = scale3(newDir, speed);
        } else {
          m.vel[1] -= 2.6 * dt;
          m.dir = normalize3(m.vel);
        }
  
        m.pos[0] += m.vel[0] * dt;
        m.pos[1] += m.vel[1] * dt;
        m.pos[2] += m.vel[2] * dt;
  
        m.smokeTimer += dt;
        if (m.smokeTimer > 0.025) {
          m.smokeTimer = 0;
          particles.push({
            pos: [m.pos[0] - m.dir[0] * 0.9, m.pos[1] - m.dir[1] * 0.9, m.pos[2] - m.dir[2] * 0.9],
            vel: [0, 0.5, 0], age: 0, maxAge: 0.65, size: 0.65, grow: 1.5, kind: 'mslSmoke'
          });
        }
  
        let hitTarget = false;
        for (const t of targets) {
          if (!t.alive || t.kind === 'ring') continue;
          if (dist3(m.pos, t.hitCenter) < t.radius + 3.2) {
            destroyTarget(t);
            hitTarget = true;
            break;
          }
        }
        if (hitTarget) { activeMissiles.splice(i, 1); continue; }
  
        const terrY = sampleHeightCPU(m.pos[0], m.pos[2]);
        const surfY = Math.max(0.0, terrY);
        if (m.pos[1] <= surfY || m.age > 4.5) {
          if (m.pos[1] <= surfY) spawnExplosion([m.pos[0], surfY, m.pos[2]], terrY < 0.0, false);
          activeMissiles.splice(i, 1);
        }
      }
  
      // Update effects & popups
      for (const imp of impacts) if (imp.age >= 0) { imp.age += dt; if (imp.age > 30) imp.age = -1; }
      for (let i = shockRings.length - 1; i >= 0; i--) {
        shockRings[i].age += dt;
        if (shockRings[i].age >= shockRings[i].maxAge) shockRings.splice(i, 1);
      }
      for (let i = particles.length - 1; i >= 0; i--) {
        const p = particles[i];
        p.age += dt;
        if (p.age >= p.maxAge) { particles.splice(i, 1); continue; }
        p.pos[0] += p.vel[0] * dt; p.pos[1] += p.vel[1] * dt; p.pos[2] += p.vel[2] * dt;
        if (p.gravity) p.vel[1] -= p.gravity * dt;
      }
      for (let i = game.popups.length - 1; i >= 0; i--) {
        game.popups[i].age += dt;
        game.popups[i].pos[1] += dt * 7.5;
        if (game.popups[i].age > 1.2) game.popups.splice(i, 1);
      }
  
      // ---- ROCK-STEADY, BUTTERY-SMOOTH CAMERA (ZERO JITTER!) ----
      cam.hitKick = Math.max(0, cam.hitKick - dt * 2.2);
      cam.blend = Math.min(1.0, cam.blend + dt / 0.9);
      // Smoothly track yaw & pitch without rolling or jerking over terrain!
      cam.smoothYaw = wrapAngle(cam.smoothYaw + wrapAngle(jet.yaw - cam.smoothYaw) * Math.min(1, dt * 6.0));
      cam.smoothPitch = lerp(cam.smoothPitch, jet.pitch, Math.min(1, dt * 5.5));
  
      const csy = Math.sin(cam.smoothYaw), ccy = Math.cos(cam.smoothYaw);
      const ccp = Math.cos(cam.smoothPitch), csp = Math.sin(cam.smoothPitch);
      const chaseFwd = [csy * ccp, csp, -ccy * ccp];
  
      function getCamPose(mode) {
        if (mode === 0) {
          return {
            pos: [jet.pos[0], jet.pos[1] + 115.0, jet.pos[2] + 8.0],
            fwd: normalize3([0, -115.0, -8.0]),
            up: [0, 0, -1],
            fov: 46 * Math.PI / 180
          };
        } else if (mode === 1) {
          const backDist = 14.5 + jet.abAmt * 1.5 - cam.hitKick * 1.8;
          const pos = [
            jet.pos[0] - chaseFwd[0] * backDist,
            jet.pos[1] - chaseFwd[1] * backDist + 3.6,
            jet.pos[2] - chaseFwd[2] * backDist
          ];
          const lookAt = [
            jet.pos[0] + jet.fwd[0] * 28.0,
            jet.pos[1] + jet.fwd[1] * 28.0 + 1.0,
            jet.pos[2] + jet.fwd[2] * 28.0
          ];
          return {
            pos,
            fwd: normalize3(sub3(lookAt, pos)),
            up: [0, 1, 0], // Level horizon = zero dizzying camera wobble!
            fov: (56 + jet.abAmt * 6.0) * Math.PI / 180
          };
        } else {
          return {
            pos: [
              jet.pos[0] + jet.fwd[0] * 1.15 + jet.up[0] * 0.65,
              jet.pos[1] + jet.fwd[1] * 1.15 + jet.up[1] * 0.65,
              jet.pos[2] + jet.fwd[2] * 1.15 + jet.up[2] * 0.65
            ],
            fwd: [...jet.fwd],
            up: [...jet.up],
            fov: (62 + jet.abAmt * 4.0) * Math.PI / 180
          };
        }
      }
  
      const fromPose = getCamPose(cam.prevMode);
      const toPose = getCamPose(cam.mode);
      const bt = smoothstep(cam.blend);
  
      cam.pos = [lerp(fromPose.pos[0], toPose.pos[0], bt), lerp(fromPose.pos[1], toPose.pos[1], bt), lerp(fromPose.pos[2], toPose.pos[2], bt)];
      cam.fwd = normalize3([lerp(fromPose.fwd[0], toPose.fwd[0], bt), lerp(fromPose.fwd[1], toPose.fwd[1], bt), lerp(fromPose.fwd[2], toPose.fwd[2], bt)]);
      const upB = normalize3([lerp(fromPose.up[0], toPose.up[0], bt), lerp(fromPose.up[1], toPose.up[1], bt), lerp(fromPose.up[2], toPose.up[2], bt)]);
      cam.right = normalize3(cross3(cam.fwd, upB));
      cam.up = normalize3(cross3(cam.right, cam.fwd));
      cam.fov = lerp(fromPose.fov, toPose.fov, bt);
  
      cam.cockpitAlpha = cam.mode === 2
        ? smoothstep(clamp((cam.blend - 0.35) / 0.65, 0, 1))
        : (cam.prevMode === 2 ? 1.0 - smoothstep(clamp(cam.blend / 0.5, 0, 1)) : 0.0);
  
      audio.update((jet.speed - 44) / 36, jet.abAmt, !!game.lockedTarget);
    }
  
    // =========================================================================
    // WEBGL2 RENDER PASSES
    // =========================================================================
    const impactUniformData = new Float32Array(8 * 4);
    const impactTypeData = new Float32Array(8);
    const wakeUniformData = new Float32Array(10 * 4);
  
    function renderWebGL(time) {
      const aspect = internalW / Math.max(1, internalH);
      const proj = mat4Perspective(cam.fov, aspect, 0.8, 660.0);
      const view = mat4LookAt(cam.pos, add3(cam.pos, cam.fwd), cam.up);
      const viewProj = mat4Mul(proj, view);
      cam.lastViewProj = viewProj;
  
      for (let i = 0; i < 8; i++) {
        const imp = impacts[i];
        impactUniformData[i * 4 + 0] = imp.x; impactUniformData[i * 4 + 1] = imp.y;
        impactUniformData[i * 4 + 2] = imp.z; impactUniformData[i * 4 + 3] = imp.age;
        impactTypeData[i] = imp.isWater;
      }
      for (let i = 0; i < 10; i++) {
        const wk = wakePts[i];
        wakeUniformData[i * 4 + 0] = wk.x; wakeUniformData[i * 4 + 1] = wk.life;
        wakeUniformData[i * 4 + 2] = wk.z; wakeUniformData[i * 4 + 3] = wk.rad;
      }
  
      gl.viewport(0, 0, internalW, internalH);
  
      // ---- PASS 1: Ray-marched exoplanet world & ringed gas giant sky ----
      gl.bindFramebuffer(gl.FRAMEBUFFER, sceneFBO);
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.ALWAYS);
      gl.depthMask(true);
      gl.disable(gl.CULL_FACE);
  
      gl.useProgram(worldProg);
      gl.activeTexture(gl.TEXTURE0);
      gl.bindTexture(gl.TEXTURE_2D, worldTex);
      gl.uniform1i(uWorld.worldTex, 0);
      gl.uniform3fv(uWorld.camPos, cam.pos);
      gl.uniform3fv(uWorld.camRight, cam.right);
      gl.uniform3fv(uWorld.camUp, cam.up);
      gl.uniform3fv(uWorld.camFwd, cam.fwd);
      gl.uniform1f(uWorld.tanHalfFov, Math.tan(cam.fov * 0.5));
      gl.uniform1f(uWorld.aspect, aspect);
      gl.uniformMatrix4fv(uWorld.viewProj, false, viewProj);
      gl.uniform1f(uWorld.time, time);
      gl.uniform3fv(uWorld.sunDir, SUN_DIR);
      gl.uniform3fv(uWorld.jetPos, jet.pos);
      gl.uniform3fv(uWorld.jetFwd, jet.fwd);
      gl.uniform3fv(uWorld.jetRight, jet.right);
      gl.uniform4fv(uWorld.impacts, impactUniformData);
      gl.uniform1fv(uWorld.impactTypes, impactTypeData);
      gl.uniform4fv(uWorld.wakePts, wakeUniformData);
      gl.bindVertexArray(emptyVao);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
  
      // ---- PASS 2: Outlined 3D Objects (Jet + Wing Missiles + Drones + Obelisks + Rings) ----
      gl.bindFramebuffer(gl.FRAMEBUFFER, jetFBO);
      gl.clearColor(0, 0, 0, 0);
      gl.clear(gl.COLOR_BUFFER_BIT);
      gl.depthFunc(gl.LEQUAL);
      gl.depthMask(true);
  
      gl.useProgram(meshProg);
      gl.uniformMatrix4fv(uMesh.viewProj, false, viewProj);
      gl.uniform3fv(uMesh.sunDir, SUN_DIR);
  
      const drawJet = cam.cockpitAlpha < 0.82;
      const jetBack = scale3(jet.fwd, -1);
  
      if (drawJet) {
        gl.uniform1f(uMesh.glowBoost, jet.abAmt);
        gl.uniformMatrix4fv(uMesh.model, false, mat4BasisPos(jet.right, jet.up, jetBack, jet.pos));
        gl.bindVertexArray(jetMesh.vao);
        gl.drawArrays(gl.TRIANGLES, 0, jetMesh.count);
  
        gl.bindVertexArray(missileMesh.vao);
        for (let i = 0; i < 4; i++) {
          if (!rails[i].ready) continue;
          const off = RAIL_OFFSETS[i];
          const mp = [
            jet.pos[0] + jet.right[0] * off[0] + jet.up[0] * off[1] + jetBack[0] * off[2],
            jet.pos[1] + jet.right[1] * off[0] + jet.up[1] * off[1] + jetBack[1] * off[2],
            jet.pos[2] + jet.right[2] * off[0] + jet.up[2] * off[1] + jetBack[2] * off[2]
          ];
          gl.uniformMatrix4fv(uMesh.model, false, mat4BasisPos(jet.right, jet.up, jetBack, mp));
          gl.drawArrays(gl.TRIANGLES, 0, missileMesh.count);
        }
      }
  
      // Draw 3D Targets into jetFBO too so they get razor-sharp 1px dark outlines!
      const pulse = 0.5 + 0.5 * Math.sin(time * 7.0);
      for (const t of targets) {
        if (!t.alive) continue;
        const cy = Math.cos(t.yaw), sy = Math.sin(t.yaw);
        const model = mat4BasisPos([cy, 0, sy], [0, 1, 0], [-sy, 0, cy], t.pos, 1.0);
        gl.uniformMatrix4fv(uMesh.model, false, model);
        gl.uniform1f(uMesh.glowBoost, (game.lockedTarget === t ? 0.9 : 0.3) * pulse);
        if (t.kind === 'drone') {
          gl.bindVertexArray(droneMesh.vao);
          gl.drawArrays(gl.TRIANGLES, 0, droneMesh.count);
        } else if (t.kind === 'obelisk') {
          gl.bindVertexArray(obeliskMesh.vao);
          gl.drawArrays(gl.TRIANGLES, 0, obeliskMesh.count);
        } else if (t.kind === 'ring') {
          gl.bindVertexArray(ringMesh.vao);
          gl.drawArrays(gl.TRIANGLES, 0, ringMesh.count);
        }
      }
  
      // ---- PASS 3: Active Missiles & Clean Solid VFX into sceneFBO ----
      gl.bindFramebuffer(gl.FRAMEBUFFER, sceneFBO);
      gl.depthFunc(gl.LEQUAL);
      gl.depthMask(true);
  
      if (activeMissiles.length > 0) {
        gl.useProgram(meshProg);
        gl.uniformMatrix4fv(uMesh.viewProj, false, viewProj);
        gl.uniform3fv(uMesh.sunDir, SUN_DIR);
        gl.uniform1f(uMesh.glowBoost, 1.0);
        gl.bindVertexArray(missileMesh.vao);
        for (const m of activeMissiles) {
          const mb = scale3(m.dir, -1);
          const mr = normalize3(cross3(m.dir, Math.abs(m.dir[1]) > 0.9 ? [1, 0, 0] : [0, 1, 0]));
          const mu = cross3(mr, m.dir);
          gl.uniformMatrix4fv(uMesh.model, false, mat4BasisPos(mr, mu, mb, m.pos));
          gl.drawArrays(gl.TRIANGLES, 0, missileMesh.count);
        }
      }
  
      vfxVertCount = 0;
  
      // 1. Clean solid thin white wingtip vapour trails (no dither dots!)
      if (drawJet) {
        for (const trail of [jet.wingLeftTrail, jet.wingRightTrail]) {
          for (let i = 1; i < trail.length; i++) {
            const t = i / trail.length;
            const w = lerp(0.03, 0.11, t);
            const side = scale3(cam.right, w);
            // Alpha > 0.85 for solid ribbon, tapering smoothly at tail end
            const al = t > 0.35 ? 0.95 : (t / 0.35) * 0.7;
            pushVfxQuad(sub3(trail[i - 1].p, side), add3(trail[i - 1].p, side), add3(trail[i].p, side), sub3(trail[i].p, side), 0.96, 0.95, 0.98, al);
          }
        }
  
        // 2. Twin afterburner plumes with bright white inner core
        const flick = 0.90 + 0.20 * Math.sin(time * 55.0);
        const plumeLen = (1.8 + jet.abAmt * 4.4) * flick;
        const coreLen = (0.9 + jet.abAmt * 2.4) * flick;
        const plumeR = 0.20 + jet.abAmt * 0.11;
        const coreR = 0.11 + jet.abAmt * 0.06;
  
        for (const s of [-1, 1]) {
          const base = [
            jet.pos[0] + jet.right[0] * (s * 0.42) + jetBack[0] * 3.04,
            jet.pos[1] + jet.right[1] * (s * 0.42) + jetBack[1] * 3.04,
            jet.pos[2] + jet.right[2] * (s * 0.42) + jetBack[2] * 3.04
          ];
          const tipO = add3(base, scale3(jetBack, plumeLen));
          const tipC = add3(base, scale3(jetBack, coreLen));
          for (const axis of [jet.right, jet.up]) {
            pushVfxTri(add3(base, scale3(axis, plumeR)), sub3(base, scale3(axis, plumeR)), tipO, 1.0, 0.54, 0.18, 0.96);
            pushVfxTri(add3(base, scale3(axis, coreR)), sub3(base, scale3(axis, coreR)), tipC, 1.0, 0.98, 0.88, 1.0);
          }
        }
      }
  
      // 3. Bright Cyan Twin Plasma Bolts
      for (const b of plasmaBolts) {
        const tail = sub3(b.pos, scale3(b.dir, 5.5));
        const side = scale3(cam.right, 0.22);
        pushVfxQuad(sub3(tail, side), add3(tail, side), add3(b.pos, side), sub3(b.pos, side), 0.45, 0.98, 0.94, 1.0);
      }
  
      // 4. Missile flames
      for (const m of activeMissiles) {
        const fp = sub3(m.pos, scale3(m.dir, 0.72));
        pushBillboard(fp, 0.55, cam.right, cam.up, 1.0, 0.74, 0.28, 1.0);
        pushBillboard(fp, 0.28, cam.right, cam.up, 1.0, 0.98, 0.90, 1.0);
      }
  
      // 5. Shock rings
      for (const sr of shockRings) {
        const t = sr.age / sr.maxAge;
        const rIn = lerp(1.5, sr.maxRad, smoothstep(t));
        const rOut = rIn + lerp(2.0, 0.6, t);
        const col = sr.isTarget ? [0.42, 0.96, 0.92] : (sr.isWater ? [0.92, 0.98, 0.97] : [1.0, 0.84, 0.58]);
        const al = (1.0 - t) * 0.95;
        for (let s = 0; s < 16; s++) {
          const a0 = (s / 16) * 6.283, a1 = ((s + 1) / 16) * 6.283;
          const c0 = Math.cos(a0), s0 = Math.sin(a0), c1 = Math.cos(a1), s1 = Math.sin(a1);
          pushVfxQuad(
            [sr.pos[0] + c0 * rIn, sr.pos[1], sr.pos[2] + s0 * rIn],
            [sr.pos[0] + c0 * rOut, sr.pos[1], sr.pos[2] + s0 * rOut],
            [sr.pos[0] + c1 * rOut, sr.pos[1], sr.pos[2] + s1 * rOut],
            [sr.pos[0] + c1 * rIn, sr.pos[1], sr.pos[2] + s1 * rIn],
            col[0], col[1], col[2], al
          );
        }
      }
  
      // 6. Explosion & Smoke Particles
      for (const p of particles) {
        const t = p.age / p.maxAge;
        const rad = p.size + p.grow * t;
        let r = 1, g = 1, b = 1, a = 1 - t;
        if (p.kind === 'flash') { r = 1; g = 0.97; b = 0.86; a = 1.0; }
        else if (p.kind === 'shard') { r = 0.42; g = 0.96; b = 0.92; a = 1.0 - t * 0.7; }
        else if (p.kind === 'fire') {
          if (t < 0.3) { r = 1; g = 0.92; b = 0.56; }
          else if (t < 0.65) { r = 0.98; g = 0.46; b = 0.20; }
          else { r = 0.72; g = 0.18; b = 0.22; }
          a = 1.0 - t * 0.8;
        } else if (p.kind === 'smoke') { r = 0.25; g = 0.20; b = 0.34; a = (1 - t) * 0.8; }
        else if (p.kind === 'mslSmoke') { r = 0.88; g = 0.84; b = 0.88; a = (1 - t) * 0.75; }
        else if (p.kind === 'spray') { r = 0.88; g = 0.97; b = 0.96; a = (1 - t) * 0.85; }
        pushBillboard(p.pos, rad, cam.right, cam.up, r, g, b, a);
      }
  
      if (vfxVertCount > 0) {
        gl.useProgram(vfxProg);
        gl.uniformMatrix4fv(uVfx.viewProj, false, viewProj);
        gl.depthMask(false);
        gl.bindVertexArray(vfxVao);
        gl.bindBuffer(gl.ARRAY_BUFFER, vfxVbo);
        gl.bufferSubData(gl.ARRAY_BUFFER, 0, vfxData.subarray(0, vfxVertCount * 7));
        gl.drawArrays(gl.TRIANGLES, 0, vfxVertCount);
        gl.depthMask(true);
      }
  
      // ---- PASS 4: Composite + 1px dark outline ----
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.disable(gl.DEPTH_TEST);
      gl.useProgram(compProg);
      gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, sceneTex); gl.uniform1i(uComp.sceneTex, 0);
      gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, jetTex); gl.uniform1i(uComp.jetTex, 1);
      gl.uniform2f(uComp.texel, 1.0 / internalW, 1.0 / internalH);
      gl.bindVertexArray(emptyVao);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    }
  
    // =========================================================================
    // CANVAS 2D PIXEL FONT, TARGET LOCK-ON BRACKETS, POPUPS & COCKPIT PANEL
    // =========================================================================
    const FONT3X5 = {
      '0': [7,5,5,5,7], '1': [2,6,2,2,7], '2': [7,1,7,4,7], '3': [7,1,7,1,7], '4': [5,5,7,1,1],
      '5': [7,4,7,1,7], '6': [7,4,7,5,7], '7': [7,1,2,2,2], '8': [7,5,7,5,7], '9': [7,5,7,1,7],
      'A': [2,5,7,5,5], 'B': [6,5,6,5,6], 'C': [3,4,4,4,3], 'D': [6,5,5,5,6], 'E': [7,4,6,4,7],
      'F': [7,4,6,4,4], 'G': [3,4,5,5,3], 'H': [5,5,7,5,5], 'I': [7,2,2,2,7], 'J': [1,1,1,5,2],
      'K': [5,5,6,5,5], 'L': [4,4,4,4,7], 'M': [5,7,7,5,5], 'N': [5,7,7,7,5], 'O': [2,5,5,5,2],
      'P': [6,5,6,4,4], 'Q': [2,5,5,7,3], 'R': [6,5,6,5,5], 'S': [3,4,2,1,6], 'T': [7,2,2,2,2],
      'U': [5,5,5,5,7], 'V': [5,5,5,5,2], 'W': [5,5,7,7,5], 'X': [5,5,2,5,5], 'Y': [5,5,2,2,2],
      'Z': [7,1,2,4,7], '-': [0,0,7,0,0], '+': [0,2,7,2,0], ':': [0,2,0,2,0], '.': [0,0,0,0,2],
      '/': [1,1,2,4,4], ' ': [0,0,0,0,0]
    };
  
    function pxText(ctx, str, x, y, color, align = 'left') {
      const s = String(str).toUpperCase();
      const totalW = s.length * 4 - 1;
      let ox = Math.round(x);
      if (align === 'center') ox = Math.round(x - totalW * 0.5);
      else if (align === 'right') ox = Math.round(x - totalW);
      const oy = Math.round(y);
      ctx.fillStyle = color;
      for (let i = 0; i < s.length; i++) {
        const g = FONT3X5[s[i]] || FONT3X5[' '];
        for (let r = 0; r < 5; r++) {
          const row = g[r];
          if (row & 4) ctx.fillRect(ox, oy + r, 1, 1);
          if (row & 2) ctx.fillRect(ox + 1, oy + r, 1, 1);
          if (row & 1) ctx.fillRect(ox + 2, oy + r, 1, 1);
        }
        ox += 4;
      }
    }
  
    function pxLine(ctx, x0, y0, x1, y1, color) {
      x0 = Math.round(x0); y0 = Math.round(y0); x1 = Math.round(x1); y1 = Math.round(y1);
      ctx.fillStyle = color;
      let dx = Math.abs(x1 - x0), sx = x0 < x1 ? 1 : -1;
      let dy = -Math.abs(y1 - y0), sy = y0 < y1 ? 1 : -1;
      let err = dx + dy;
      for (let g = 0; g < 800; g++) {
        ctx.fillRect(x0, y0, 1, 1);
        if (x0 === x1 && y0 === y1) break;
        const e2 = 2 * err;
        if (e2 >= dy) { err += dy; x0 += sx; }
        if (e2 <= dx) { err += dx; y0 += sy; }
      }
    }
  
    function pxCircleOutline(ctx, cx, cy, r, color) {
      cx = Math.round(cx); cy = Math.round(cy); r = Math.round(r);
      ctx.fillStyle = color;
      let x = r, y = 0, d = 1 - r;
      while (x >= y) {
        ctx.fillRect(cx + x, cy + y, 1, 1); ctx.fillRect(cx + y, cy + x, 1, 1);
        ctx.fillRect(cx - y, cy + x, 1, 1); ctx.fillRect(cx - x, cy + y, 1, 1);
        ctx.fillRect(cx - x, cy - y, 1, 1); ctx.fillRect(cx - y, cy - x, 1, 1);
        ctx.fillRect(cx + y, cy - x, 1, 1); ctx.fillRect(cx + x, cy - y, 1, 1);
        y++;
        if (d <= 0) d += 2 * y + 1;
        else { x--; d += 2 * (y - x) + 1; }
      }
    }
  
    function pxDisc(ctx, cx, cy, r, color) {
      cx = Math.round(cx); cy = Math.round(cy); r = Math.round(r);
      ctx.fillStyle = color;
      for (let dy = -r; dy <= r; dy++) {
        const span = Math.floor(Math.sqrt(r * r - dy * dy));
        ctx.fillRect(cx - span, cy + dy, span * 2 + 1, 1);
      }
    }
  
    function projectWorldPoint(wp) {
      const vp = cam.lastViewProj;
      if (!vp) return null;
      const x = vp[0] * wp[0] + vp[4] * wp[1] + vp[8] * wp[2] + vp[12];
      const y = vp[1] * wp[0] + vp[5] * wp[1] + vp[9] * wp[2] + vp[13];
      const w = vp[3] * wp[0] + vp[7] * wp[1] + vp[11] * wp[2] + vp[15];
      if (w <= 0.1) return null;
      return [
        (x / w * 0.5 + 0.5) * internalW,
        (-y / w * 0.5 + 0.5) * internalH,
        w
      ];
    }
  
    // Amber Ground-Mapping + Target Radar Scope
    const RADAR_R = 22;
    const radarOff = document.createElement('canvas');
    radarOff.width = RADAR_R * 2 + 1;
    radarOff.height = RADAR_R * 2 + 1;
    const radarCtx = radarOff.getContext('2d');
    radarCtx.fillStyle = '#1c0c04';
    radarCtx.fillRect(0, 0, radarOff.width, radarOff.height);
    let radarSweepAng = 0;
  
    function updateRadarSweep(dt) {
      const prev = radarSweepAng;
      radarSweepAng = (radarSweepAng + dt * 2.5) % (Math.PI * 2);
      radarCtx.fillStyle = 'rgba(24, 10, 4, 0.05)';
      radarCtx.fillRect(0, 0, radarOff.width, radarOff.height);
  
      const rangeWorld = 190.0;
      const sy = Math.sin(jet.yaw), cy = Math.cos(jet.yaw);
      for (let s = 0; s < 10; s++) {
        const ang = prev + (s / 10) * (dt * 2.5);
        const lx = Math.sin(ang), lf = Math.cos(ang);
        for (let rr = 2; rr <= RADAR_R - 2; rr++) {
          const dist = (rr / (RADAR_R - 2)) * rangeWorld;
          const wx = jet.pos[0] + (sy * lf + cy * lx) * dist;
          const wz = jet.pos[2] + (-cy * lf + sy * lx) * dist;
          const h = sampleRawHeightCPU(wx, wz);
          let col = '#210e04';
          if (h >= SEA_LEVEL) {
            const e = (h - SEA_LEVEL) / (1 - SEA_LEVEL);
            col = e > 0.50 ? '#ffe082' : (e > 0.24 ? '#f59b2c' : '#9c5114');
          }
          radarCtx.fillStyle = col;
          radarCtx.fillRect(Math.round(RADAR_R + lx * rr), Math.round(RADAR_R - lf * rr), 1, 1);
        }
      }
    }
  
    function renderHUDandCockpit(time, dt) {
      const ctx = hudCtx;
      const W = internalW;
      const H = internalH;
      ctx.clearRect(0, 0, W, H);
  
      // ---- 1. TARGET LOCK-ON BRACKETS, OFF-SCREEN ARROWS & SCORE POPUPS (ALL VIEWS!) ----
      const padX = 14, padY = 26;
      for (const t of targets) {
        if (!t.alive) continue;
        const d = Math.round(dist3(jet.pos, t.hitCenter));
        const sp = projectWorldPoint(t.hitCenter);
        const isLocked = game.lockedTarget === t;
        const isRing = t.kind === 'ring';
  
        if (sp && sp[0] >= 8 && sp[0] <= W - 8 && sp[1] >= 12 && sp[1] <= H - 24) {
          const sx = Math.round(sp[0]), sy = Math.round(sp[1]);
          const col = isRing ? '#5ce6d8' : (isLocked ? '#ff6157' : '#ffcf70');
          const b = isLocked ? 7 : 5;
          // Crisp pixel corner brackets
          ctx.fillStyle = col;
          ctx.fillRect(sx - b, sy - b, 3, 1); ctx.fillRect(sx - b, sy - b, 1, 3);
          ctx.fillRect(sx + b - 2, sy - b, 3, 1); ctx.fillRect(sx + b, sy - b, 1, 3);
          ctx.fillRect(sx - b, sy + b, 3, 1); ctx.fillRect(sx - b, sy + b - 2, 1, 3);
          ctx.fillRect(sx + b - 2, sy + b, 3, 1); ctx.fillRect(sx + b, sy + b - 2, 1, 3);
  
          if (isLocked) {
            // Pulsing lock diamond + LOCK text
            const r = 9 + (Math.floor(time * 10) & 1);
            pxLine(ctx, sx, sy - r, sx + r, sy, '#ff6157');
            pxLine(ctx, sx + r, sy, sx, sy + r, '#ff6157');
            pxLine(ctx, sx, sy + r, sx - r, sy, '#ff6157');
            pxLine(ctx, sx - r, sy, sx, sy - r, '#ff6157');
            pxText(ctx, 'LOCK', sx, sy - r - 7, '#ff877d', 'center');
          }
          if (d < 220) {
            pxText(ctx, `${d}M`, sx, sy + b + 3, col, 'center');
          }
        } else if (!isRing && d < 220 && cam.mode !== 0) {
          // Off-screen directional indicator arrow toward nearby hostile target
          const rel = sub3(t.hitCenter, cam.pos);
          const rx = dot3(rel, cam.right);
          const ry = -dot3(rel, cam.up);
          const ang = Math.atan2(ry, rx);
          const ex = clamp(W * 0.5 + Math.cos(ang) * (W * 0.44), padX, W - padX);
          const ey = clamp(H * 0.5 + Math.sin(ang) * (H * 0.42), padY, H - 36);
          pxDisc(ctx, ex, ey, 2, '#ff6157');
        }
      }
  
      // Floating score popups
      for (const pop of game.popups) {
        const sp = projectWorldPoint(pop.pos);
        if (sp) {
          pxText(ctx, pop.text, sp[0], sp[1], pop.color, 'center');
        }
      }
  
      // Forward nose aim crosshair in Chase view
      if (cam.cockpitAlpha < 0.15 && cam.mode === 1) {
        const aimPt = projectWorldPoint(add3(jet.pos, scale3(jet.fwd, 90)));
        if (aimPt) {
          const ax = Math.round(aimPt[0]), ay = Math.round(aimPt[1]);
          const c = game.lockedTarget ? '#ff6157' : '#5ce6d8';
          ctx.fillStyle = c;
          ctx.fillRect(ax - 6, ay, 3, 1); ctx.fillRect(ax + 4, ay, 3, 1);
          ctx.fillRect(ax, ay - 6, 1, 3); ctx.fillRect(ax, ay + 4, 1, 3);
        }
      }
  
      if (cam.cockpitAlpha <= 0.01) return;
  
      // ---- 2. CONFORMAL COCKPIT HUD & HAND-PLOTTED INSTRUMENT PANEL ----
      updateRadarSweep(dt);
      ctx.save();
      ctx.globalAlpha = cam.cockpitAlpha;
  
      const knots = Math.round(jet.speed * 7.8);
      const altFt = Math.round(jet.pos[1] * 42);
      const raltFt = Math.round(jet.ralt * 42);
      const hdgDeg = ((Math.round(jet.yaw * 180 / Math.PI) % 360) + 360) % 360;
      const readyCount = rails.reduce((a, r) => a + (r.ready ? 1 : 0), 0);
  
      const hudCol = jet.pullUpWarn ? '#ff6e59' : '#7cff96';
      const hudDim = jet.pullUpWarn ? '#9e3e30' : '#3a944e';
      const fPix = (H * 0.5) / Math.tan(cam.fov * 0.5);
      const cx = Math.round(W * 0.5);
      const cy = Math.round(H * 0.44);
      const panelY = Math.round(H * 0.66 + (1.0 - cam.cockpitAlpha) * H * 0.34);
  
      function projectDir(dir) {
        const z = dot3(dir, cam.fwd);
        if (z <= 0.08) return null;
        return [cx + (dot3(dir, cam.right) / z) * fPix, Math.round(H * 0.5) - (dot3(dir, cam.up) / z) * fPix];
      }
  
      ctx.save();
      ctx.beginPath();
      ctx.rect(0, 0, W, panelY - 4);
      ctx.clip();
  
      // True conformal 3D pitch ladder on horizon
      const hFwd = [Math.sin(jet.yaw), 0, -Math.cos(jet.yaw)];
      const hRight = [Math.cos(jet.yaw), 0, Math.sin(jet.yaw)];
      for (let deg = -30; deg <= 30; deg += 10) {
        const rad = deg * Math.PI / 180;
        const dirC = normalize3([hFwd[0] * Math.cos(rad), Math.sin(rad), hFwd[2] * Math.cos(rad)]);
        const span = deg === 0 ? 0.18 : 0.09, gap = 0.025;
        const pL1 = projectDir(normalize3(add3(dirC, scale3(hRight, -span))));
        const pL2 = projectDir(normalize3(add3(dirC, scale3(hRight, -gap))));
        const pR1 = projectDir(normalize3(add3(dirC, scale3(hRight, gap))));
        const pR2 = projectDir(normalize3(add3(dirC, scale3(hRight, span))));
        if (pL1 && pL2 && pR1 && pR2) {
          const col = deg === 0 ? hudCol : hudDim;
          pxLine(ctx, pL1[0], pL1[1], pL2[0], pL2[1], col);
          pxLine(ctx, pR1[0], pR1[1], pR2[0], pR2[1], col);
          if (deg !== 0) pxText(ctx, Math.abs(deg), pR2[0] + 3, pR2[1] - 2, col);
        }
      }
  
      // Center gun-cross
      const midY = Math.round(H * 0.5);
      pxLine(ctx, cx - 7, midY, cx - 3, midY, hudCol);
      pxLine(ctx, cx + 3, midY, cx + 7, midY, hudCol);
      ctx.fillStyle = hudCol; ctx.fillRect(cx, midY, 1, 1);
  
      // Heading Tape
      const tapeW = Math.min(130, W - 70), tapeY = 24;
      pxLine(ctx, cx - tapeW / 2, tapeY, cx + tapeW / 2, tapeY, hudCol);
      for (let off = -30; off <= 30; off += 5) {
        const d = Math.round((hdgDeg + off) / 5) * 5;
        const tx = Math.round(cx + (d - hdgDeg) * 2.0);
        if (tx < cx - tapeW / 2 || tx > cx + tapeW / 2) continue;
        pxLine(ctx, tx, tapeY, tx, tapeY - (d % 10 === 0 ? 4 : 2), hudCol);
        if (d % 30 === 0) {
          const nd = ((d % 360) + 360) % 360;
          const lbl = nd === 0 ? 'N' : nd === 90 ? 'E' : nd === 180 ? 'S' : nd === 270 ? 'W' : String(nd / 10).padStart(2, '0');
          pxText(ctx, lbl, tx, tapeY - 10, hudCol, 'center');
        }
      }
      pxText(ctx, String(hdgDeg).padStart(3, '0'), cx, tapeY + 4, hudCol, 'center');
  
      // Speed, G, Altitude, Radar Alt, Missiles
      const lx = Math.max(12, cx - Math.min(115, Math.floor(W * 0.40)));
      const rx = Math.min(W - 12, cx + Math.min(115, Math.floor(W * 0.40)));
      pxText(ctx, `${String(knots).padStart(3, '0')}KT`, lx, cy, hudCol);
      pxText(ctx, `G ${jet.gLoad.toFixed(1)}`, lx, cy + 9, hudCol);
      pxText(ctx, `MSL ${readyCount}`, lx, cy + 18, readyCount > 0 ? hudCol : '#ff8c66');
  
      pxText(ctx, `${String(altFt).padStart(4, '0')}FT`, rx, cy, hudCol, 'right');
      pxText(ctx, `R ${String(raltFt).padStart(4, '0')}`, rx, cy + 9, jet.lowAltWarn ? '#ffbe55' : hudCol, 'right');
      if (jet.abAmt > 0.25) pxText(ctx, 'BOOST', rx, cy + 18, '#ffd26b', 'right');
  
      if (jet.pullUpWarn && (Math.floor(time * 6) % 2 === 0)) pxText(ctx, 'PULL UP', cx, midY + 22, '#ff5c4d', 'center');
      ctx.restore();
  
      // Canopy frame & panel housing
      ctx.fillStyle = '#151120';
      ctx.fillRect(0, panelY, W, H - panelY);
      ctx.fillStyle = '#312845';
      ctx.fillRect(0, panelY, W, 2);
  
      const compact = W < 360;
      const deckW = Math.min(W - 8, 460);
      const deckX = Math.round((W - deckW) * 0.5);
      const deckY = panelY + 4;
      const deckH = H - deckY - 16;
      ctx.fillStyle = '#221b33';
      ctx.fillRect(deckX, deckY, deckW, deckH);
      ctx.fillStyle = '#3b3154';
      ctx.fillRect(deckX, deckY, deckW, 1);
  
      function drawBezel(gx, gy, r) {
        pxDisc(ctx, gx, gy, r + 1, '#120e1c');
        pxCircleOutline(ctx, gx, gy, r + 1, '#473d61');
        pxDisc(ctx, gx, gy, r, '#171424');
      }
  
      const rG = compact ? 13 : 17;
      const row1Y = deckY + rG + 8;
      const row2Y = deckY + rG * 3 + 16;
  
      // Throttle lever (left)
      const thX = deckX + 12;
      const thTop = deckY + 10, thH = Math.min(54, deckH - 22);
      ctx.fillStyle = '#110d1a'; ctx.fillRect(thX - 4, thTop, 8, thH);
      const levY = Math.round(lerp(thTop + thH * 0.65, thTop + 6, jet.abAmt));
      ctx.fillStyle = jet.abAmt > 0.4 ? '#f5aa4c' : '#857c9e';
      ctx.fillRect(thX - 7, levY - 2, 14, 5);
      pxText(ctx, 'THR', thX, thTop - 7, '#a598ba', 'center');
  
      // Core instruments arranged responsively for desktop & mobile
      const gx0 = deckX + (compact ? 42 : 56);
      const gap = compact ? 32 : 42;
  
      // Airspeed
      drawBezel(gx0, row1Y, rG);
      const asiA = -1.57 + clamp((knots - 150) / 500, 0, 1) * 5.8;
      pxLine(ctx, gx0, row1Y, gx0 + Math.cos(asiA) * (rG - 3), row1Y + Math.sin(asiA) * (rG - 3), '#ffe6b8');
      pxText(ctx, 'IAS', gx0, row1Y - 8, '#8d81a8', 'center');
      pxText(ctx, knots, gx0, row1Y + 4, '#ffe0a8', 'center');
  
      // Artificial Horizon
      const adiX = gx0 + gap;
      drawBezel(adiX, row1Y, rG);
      const cr = Math.cos(-jet.roll - jet.rollAngle), sr = Math.sin(-jet.roll - jet.rollAngle);
      const pShift = clamp(jet.pitch * 18, -10, 10);
      for (let dy = -rG + 1; dy <= rG - 1; dy++) {
        const span = Math.floor(Math.sqrt((rG - 1) * (rG - 1) - dy * dy));
        for (let dx = -span; dx <= span; dx++) {
          const ry = dx * sr + dy * cr + pShift;
          ctx.fillStyle = Math.abs(ry) < 0.7 ? '#ffe7be' : (ry < 0 ? '#466a9c' : '#784836');
          ctx.fillRect(adiX + dx, row1Y + dy, 1, 1);
        }
      }
      pxLine(ctx, adiX - 6, row1Y, adiX + 6, row1Y, '#ffd45e');
  
      // Altimeter with digits
      const altX = gx0 + gap * 2;
      drawBezel(altX, row1Y, rG);
      const altA = -1.57 + ((altFt % 1000) / 1000) * 6.283;
      pxLine(ctx, altX, row1Y, altX + Math.cos(altA) * (rG - 3), row1Y + Math.sin(altA) * (rG - 3), '#f7e5c6');
      pxText(ctx, String(altFt).padStart(4, '0'), altX, row1Y + 3, '#8cff9c', 'center');
  
      // Row 2: Heading, Turn/Slip, VSI/Clock
      drawBezel(gx0, row2Y, rG);
      const hRad = -jet.yaw;
      pxText(ctx, 'N', gx0 + Math.cos(hRad - 1.57) * (rG - 5), row2Y + Math.sin(hRad - 1.57) * (rG - 5) - 2, '#ff6e59', 'center');
      pxText(ctx, 'H', gx0, row2Y - 2, '#ffd45e', 'center');
  
      const vsiX = gx0 + gap;
      drawBezel(vsiX, row2Y, rG);
      const vsiA = Math.PI + clamp(jet.vSpeed / 30, -1, 1) * 2.2;
      pxLine(ctx, vsiX, row2Y, vsiX + Math.cos(vsiA) * (rG - 3), row2Y + Math.sin(vsiA) * (rG - 3), '#ffb969');
      pxText(ctx, 'VSI', vsiX, row2Y - 7, '#8d81a8', 'center');
  
      const clkX = gx0 + gap * 2;
      drawBezel(clkX, row2Y, rG);
      const now = new Date();
      pxText(ctx, `${String(now.getHours()).padStart(2, '0')}:${String(now.getMinutes()).padStart(2, '0')}`, clkX, row2Y - 2, '#ffd485', 'center');
  
      // Amber Ground-Mapping + Target Blip Radar
      const radX = deckX + deckW - (compact ? 42 : 86);
      const radY = deckY + Math.min(34, deckH * 0.45);
      ctx.save();
      ctx.beginPath(); ctx.arc(radX, radY, RADAR_R, 0, 6.283); ctx.clip();
      ctx.drawImage(radarOff, radX - RADAR_R, radY - RADAR_R);
      pxCircleOutline(ctx, radX, radY, 11, '#5e310c');
      pxLine(ctx, radX, radY, radX + Math.sin(radarSweepAng) * (RADAR_R - 1), radY - Math.cos(radarSweepAng) * (RADAR_R - 1), '#ffe07d');
  
      // Live target blips on radar scope!
          // Live target blips on radar scope!
      const yawSin = Math.sin(jet.yaw), yawCos = Math.cos(jet.yaw);
      for (const t of targets) {
        if (!t.alive) continue;
        const dx = t.pos[0] - jet.pos[0], dz = t.pos[2] - jet.pos[2];
        const localFwd = (dx * yawSin - dz * yawCos) / 190.0;
        const localRight = (dx * yawCos + dz * yawSin) / 190.0;
  
        if (Math.hypot(localFwd, localRight) < 0.95) {
          const bx = Math.round(radX + localRight * (RADAR_R - 2));
          const by = Math.round(radY - localFwd * (RADAR_R - 2));
          ctx.fillStyle = t.kind === 'ring' ? '#5ce6d8' : '#ff6157';
          ctx.fillRect(bx - 1, by - 1, 2, 2);
        }
      }
      ctx.restore();
      pxCircleOutline(ctx, radX, radY, RADAR_R, '#945721');
      pxText(ctx, 'RDR', radX, radY + RADAR_R + 4, '#e39a44', 'center');
  
      // Warning lamps (desktop width)
      if (!compact) {
        const lx2 = deckX + deckW - 50;
        const lamps = [
          { txt: 'LOCK', on: !!game.lockedTarget, bg: '#d93838', fg: '#fff' },
          { txt: 'PULL UP', on: jet.pullUpWarn, bg: '#d93838', fg: '#fff' },
          { txt: 'BOOST', on: jet.abAmt > 0.35, bg: '#e8a63c', fg: '#1a1118' },
          { txt: 'MSL RDY', on: readyCount > 0, bg: '#48a85e', fg: '#101c13' }
        ];
        for (let i = 0; i < lamps.length; i++) {
          const ly = deckY + 10 + i * 14;
          ctx.fillStyle = lamps[i].on ? lamps[i].bg : '#181326';
          ctx.fillRect(lx2, ly, 42, 11);
          pxText(ctx, lamps[i].txt, lx2 + 21, ly + 3, lamps[i].on ? lamps[i].fg : '#4d4363', 'center');
        }
      }
  
      ctx.restore();
    }
  
    // =========================================================================
    // MAIN LOOP & ADAPTIVE PERFORMANCE SCALING
    // =========================================================================
    let lastT = 0, simTime = 0, emaMs = 16.6, slowAcc = 0, fastAcc = 0;
    const SCALES = [0.68, 0.82, 1.0];
    let scaleIdx = 2;
  
    function frame(now) {
      requestAnimationFrame(frame);
      if (!lastT) lastT = now;
      const rawMs = now - lastT;
      lastT = now;
      const dt = Math.min(0.05, Math.max(0.001, rawMs / 1000));
      simTime += dt;
  
      emaMs = lerp(emaMs, Math.min(100, rawMs), 0.08);
      if (emaMs > 26.0 && scaleIdx > 0) {
        slowAcc += dt; fastAcc = 0;
        if (slowAcc > 1.5) { slowAcc = 0; resScale = SCALES[--scaleIdx]; rebuildTargets(); }
      } else if (emaMs < 14.5 && scaleIdx < SCALES.length - 1) {
        fastAcc += dt; slowAcc = 0;
        if (fastAcc > 3.0) { fastAcc = 0; resScale = SCALES[++scaleIdx]; rebuildTargets(); }
      } else {
        slowAcc = Math.max(0, slowAcc - dt * 0.5);
      }
  
      updateSim(dt, simTime);
      renderWebGL(simTime);
      renderHUDandCockpit(simTime, dt);
    }
  
    // =========================================================================
    // BOOTSTRAP
    // =========================================================================
    rebuildTargets();
    updateMissileUI();
  
    generateWorldAsync((pct, label) => {
      barFill.style.width = `${Math.round(pct * 100)}%`;
      barLabel.textContent = label;
    }).then(({ packed, heights }) => {
      worldHeights = heights;
  
      worldTex = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D, worldTex);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA16F, MAP_SIZE, MAP_SIZE, 0, gl.RGBA, gl.FLOAT, packed);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT);
  
      maintainTargets();
      loaderEl.classList.add('hidden');
      scoreBar.classList.remove('hidden');
      titleCard.classList.remove('hidden');
      bottomBar.classList.remove('hidden');
  
      requestAnimationFrame(frame);
    });
  })();
  