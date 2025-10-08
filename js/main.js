// main.js
// FINAL TIME — versión actualizada (fix: FBX mapping, diamonds transparency, hearts no suman pts)
import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { FBXLoader } from 'three/addons/loaders/FBXLoader.js';
import { Octree } from 'three/addons/math/Octree.js';
import { Capsule } from 'three/addons/math/Capsule.js';

// ---------- Estado global ----------
let scene, camera, renderer, clock, mixer;
let worldOctree;
let player, playerCollider;
let playerOnFloor = false;
let verticalVelocity = 0;
let lastOnFloorMs = 0;

let activeAction = null, actions = {};
const keyStates = {};
let moving = false;
let lastActionMs = 0;

let gameState = 'paused';

// Físicas y cámara
const SPEED = 10;
const JUMP_VEL = 14;
const GRAVITY = 30;
const STEP_MAX = 0.005;

let camYaw = 0, camPitch = 0;
let CAMERA_DISTANCE = 4.2;
const CAMERA_HEIGHT = 2.0;
const MOUSE_SENS = 0.002;

const CAM_KEY_YAW_STEP = 0.035;
const CAM_KEY_PITCH_STEP = 0.025;
const CAM_KEY_ZOOM_STEP = 0.35;

const PLAYER_VISUAL_OFFSET = 0.35;

// HUD
let lives = 5, score = 0, timeLeft = 60;
let timerInterval = null;

// Diamantes recogidos (HUD)
let diamondsCollected = 0;
let diamondsValueTotal = 0;

// Niveles (más fuego según subes, menos diamantes)
let level = 1;
const levels = (function(){
  // conteos de fuego por nivel (incremento moderado)
  const fireCounts = [3,5,8,11,14,18,22,26,30,34];
  const out = [];
  for (let i=0;i<10;i++){
    const t = i/9;
    const diamondProb = 0.22 - t * (0.22 - 0.03); // 0.22..0.03
    const diamondLimit = Math.round(4 - t * (4 - 1)); // 4..1
    out.push({
      fireCount: fireCounts[i],
      fireSpeed: 1.3 + i*0.25,
      time: 60,
      diamondProb,
      diamondLimit
    });
  }
  return out;
})();

const SPAWN_TICK_MS = 5000;

// Fuegos
let fires = [];
let fireTexture, glowTexture;
let spawnTicker = null;

// Hearts
let heartMesh = null;
let heartTex = null;
const HEART_PROB = 0.03;

// Diamonds
let diamonds = [];
let diamondTex = null;
const DIAMOND_SCORE = 50;

// Scoring
const FIRE_HIT_SCORE = 15;

// Combo
let comboCount = 0;
let comboTimer = 0;
const COMBO_WINDOW = 5.0;
const COMBO_TARGET = 3;

// Audio (nombres claros)
let listener, audioLoader, bgMusic;
let sfxFireHit /* cuando el fuego te quema */, sfxFireBreak /* cuando tú rompes el fuego */,
    sfxLevelUp, sfxPickup, sfxVictory, sfxGameOver;

// Cámara feedback
let cameraShakeT = 0;

// Raycaster
const raycaster = new THREE.Raycaster();
let envRootForRaycast = null;
let envBoundsMin = null, envBoundsMax = null;

// DOM
const $lives = document.getElementById('lives');
const $score = document.getElementById('score');
const $timer = document.getElementById('timer');
const $gameOver = document.getElementById('game-over');
const $final = document.getElementById('final-score');
const $restart = document.getElementById('restartBtn');
const $levelLabel = document.getElementById('level');

// Idle zombie pose
let zombieModel = null, zombieMixer = null, zombieClip = null;
let boneMap = new Map();

// Visual params
const FIRE_SPAWN_HEIGHT_MIN = 3.5;
const FIRE_SPAWN_HEIGHT_MAX = 7.0;
const FIRE_GRAVITY = 18;
const HIT_ANIM_DURATION = 0.35;
const LAND_ANIM_DURATION = 0.28;

const DIAMOND_SPAWN_HEIGHT_MIN = 4.0;
const DIAMOND_SPAWN_HEIGHT_MAX = 8.0;
const DIAMOND_GRAVITY = 12;
const DIAMOND_LAND_DURATION = 0.28;
const DIAMOND_PULSE_FREQ = 3.2;
const DIAMOND_PULSE_AMOUNT = 0.12;

// --- debug helper (se usa solo al iniciar) ---
function dumpActionsDebug() {
  console.log('--- Actions debug ---');
  for (const k in actions) {
    try {
      const a = actions[k];
      if (!a) { console.log(k, '=> MISSING'); continue; }
      const clip = a.getClip ? a.getClip() : (a._clip || null);
      console.log(k, '=> OK', clip ? (`name:${clip.name || '(no name)'} dur:${(clip.duration||0).toFixed(2)}s`) : '');
    } catch (err) {
      console.log(k, '=> ERROR', err);
    }
  }
  console.log('----------------------');
}

// ---------- Inicio ----------
init();

async function init() {
  clock = new THREE.Clock();

  // Escena y renderer
  scene = new THREE.Scene();
  scene.background = new THREE.Color(0x0a0a0a);
  scene.fog = new THREE.Fog(0x0a0a0a, 12, 120);
  renderer = new THREE.WebGLRenderer({ antialias: true });
  renderer.setSize(window.innerWidth, window.innerHeight);
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  document.getElementById('container').appendChild(renderer.domElement);

  // Cámara
  camera = new THREE.PerspectiveCamera(70, window.innerWidth / window.innerHeight, 0.1, 400);
  camera.position.set(0, 3, 10);

  // Luces
  scene.add(new THREE.AmbientLight(0xffffff, 0.6));
  const dir = new THREE.DirectionalLight(0xffe6c3, 1.3);
  dir.position.set(10, 18, 8);
  dir.castShadow = true;
  dir.shadow.mapSize.set(2048, 2048);
  scene.add(dir);

  // Audio
  listener = new THREE.AudioListener();
  camera.add(listener);
  audioLoader = new THREE.AudioLoader();
  const safeAudioLoad = (path, onLoad) =>
    audioLoader.load(path, (b) => { try { onLoad(b); } catch {} }, undefined,
      () => console.warn('⚠️ No se encontró sonido:', path));

  // Mapear sonidos claramente:
  safeAudioLoad('./sounds/firehit.mp3', (b) => { sfxFireHit = new THREE.Audio(listener); sfxFireHit.setBuffer(b); sfxFireHit.setVolume(0.9); });
  safeAudioLoad('./sounds/hit.mp3', (b) => { sfxFireBreak = new THREE.Audio(listener); sfxFireBreak.setBuffer(b); sfxFireBreak.setVolume(0.85); });
  safeAudioLoad('./sounds/levelup.mp3', (b) => { sfxLevelUp = new THREE.Audio(listener); sfxLevelUp.setBuffer(b); sfxLevelUp.setVolume(0.8); });
  safeAudioLoad('./sounds/diamond.mp3', (b) => { sfxPickup = new THREE.Audio(listener); sfxPickup.setBuffer(b); sfxPickup.setVolume(0.8); });
  safeAudioLoad('./sounds/victory.mp3', (b) => { sfxVictory = new THREE.Audio(listener); sfxVictory.setBuffer(b); sfxVictory.setVolume(0.9); });
  safeAudioLoad('./sounds/gameover.mp3', (b) => { sfxGameOver = new THREE.Audio(listener); sfxGameOver.setBuffer(b); sfxGameOver.setVolume(0.95); });

  // Plano de seguridad
  const safety = new THREE.Mesh(new THREE.BoxGeometry(400, 2, 400), new THREE.MeshBasicMaterial({ visible: false }));
  safety.position.set(0, -5, 0);
  scene.add(safety);

  // Carga modelos
  const gltf = new GLTFLoader();
  const fbx = new FBXLoader();

  // --- Ajuste: cargar y mapear en el orden correcto (9 elementos) ---
  const [
    env,
    paladin,
    idlePaladin,
    run,
    bigHitFBX,
    mmaKickFBX,
    mutantPunchFBX,
    swordShieldFBX,
    zombieIdle
  ] = await Promise.all([
    gltf.loadAsync('./models/gltf/Fnafmovie_map.glb'),
    fbx.loadAsync('./models/fbx/Paladin_WProp_J_Nordstrom.fbx'),
    // opcionales (si no existen safeLoad devuelve objeto vacío)
    safeLoad(fbx, './models/fbx/Paladin_Idle.fbx'),
    safeLoad(fbx, './models/fbx/Run.fbx'),
    safeLoad(fbx, './models/fbx/Big_Hit_To_Head.fbx'),           // ArrowLeft
    safeLoad(fbx, './models/fbx/Mma_Kick.fbx'),                 // ArrowRight
    safeLoad(fbx, './models/fbx/Mutant_Punch.fbx'),             // ArrowUp
    safeLoad(fbx, './models/fbx/Sword_And_Shield_Block.fbx'),   // ArrowDown
    safeLoad(fbx, encodeURI('./models/fbx/ZombieIdle.fbx'))
  ]);

  // Escenario
  env.scene.traverse(o => { if (o.isMesh) { o.castShadow = true; o.receiveShadow = true; } });
  env.scene.scale.set(1.6, 1.6, 1.6);
  scene.add(env.scene);
  envRootForRaycast = env.scene;

  // bounding box para fallback
  try {
    const box = new THREE.Box3().setFromObject(env.scene);
    envBoundsMin = box.min.clone();
    envBoundsMax = box.max.clone();
    envBoundsMin.addScalar(-1.0);
    envBoundsMax.addScalar(1.0);
  } catch (err) {
    envBoundsMin = new THREE.Vector3(-20, -2, -20);
    envBoundsMax = new THREE.Vector3(20, 20, 20);
  }

  // Colisiones (Octree)
  worldOctree = new Octree();
  worldOctree.fromGraphNode(env.scene);
  worldOctree.fromGraphNode(safety);

  // Jugador
  player = paladin;
  player.scale.set(0.012, 0.012, 0.012);
  player.traverse(o => o.isMesh && (o.castShadow = true));
  scene.add(player);

  // Mixer y acciones (mapeo correcto)
  mixer = new THREE.AnimationMixer(player);
  actions = {
    idle:  idlePaladin?.animations?.[0] ? mixer.clipAction(idlePaladin.animations[0]) : null,
    run:   run?.animations?.[0]         ? mixer.clipAction(run.animations[0])        : null,
    // ataques mapeados:
    bigHit:      bigHitFBX?.animations?.[0]      ? mixer.clipAction(bigHitFBX.animations[0])      : null, // Flecha IZQ
    mmaKick:     mmaKickFBX?.animations?.[0]     ? mixer.clipAction(mmaKickFBX.animations[0])     : null, // Flecha DER
    mutantPunch: mutantPunchFBX?.animations?.[0] ? mixer.clipAction(mutantPunchFBX.animations[0]) : null, // Flecha ARRIBA
    swordShield: swordShieldFBX?.animations?.[0] ? mixer.clipAction(swordShieldFBX.animations[0]) : null  // Flecha ABAJO
  };

  // Asegurar loop once
  [actions.bigHit, actions.mmaKick, actions.mutantPunch, actions.swordShield].forEach(a => {
    if (a) {
      a.setLoop(THREE.LoopOnce, 0);
      a.clampWhenFinished = true;
    }
  });

  // dump rápido para que veas en consola qué actions están OK
  dumpActionsDebug();

  mixer.addEventListener('finished', (e) => {
    try {
      if (activeAction && e.action === activeAction) activeAction = null;
    } catch {}
  });

  // Zombie pose
  if (zombieIdle && (zombieIdle.animations?.length || zombieIdle.children?.length)) {
    zombieModel = zombieIdle;
    zombieModel.visible = false;
    scene.add(zombieModel);

    if (zombieIdle.animations?.[0]) {
      zombieMixer = new THREE.AnimationMixer(zombieModel);
      zombieClip  = zombieMixer.clipAction(zombieIdle.animations[0]);
      zombieClip.play();
      zombieMixer.setTime(0);
      zombieMixer.update(0);
    }

    boneMap = buildBoneMap(player, zombieModel);

    if (actions.idle) { try { actions.idle.stop(); } catch {} }
    applyZombiePose();
  }

  // Collider & posición inicial
  playerCollider = new Capsule(new THREE.Vector3(0, 10.0, 0), new THREE.Vector3(0, 11.5, 0), 0.35);
  snapPlayerToFloor(new THREE.Vector3(0, 50, 0));
  moving = false;

  // Texturas
  const texLoader = new THREE.TextureLoader();
  fireTexture = texLoader.load('./img/fuego.png', undefined, undefined, () => console.warn('⚠️ No se encontró ./img/fuego.png'));
  glowTexture = makeGlowTexture(64);
  heartTex = makeHeartTexture(64);
  texLoader.load('./img/cristal_azul.png', (t) => { diamondTex = t; }, undefined, () => { diamondTex = makeDiamondTexture(64); });

  // HUD
  ensureHUDDiamondElements();

  // Setup inicial: spawn contenido pero no empezar timer/spawner hasta Play
  setupLevel(1, true);
  updateHUD();

  addInstructionsButton();

  // show intro + instrucciones
  showIntroThenInstructions({ forcePlayOnClose: true });

  // Eventos
  window.addEventListener('resize', onResize);
  document.addEventListener('keydown', handleKeyDown, { passive: false });
  document.addEventListener('keyup', (e) => (keyStates[e.code] = false));
  const canvas = renderer.domElement;
  canvas.addEventListener('click', () => canvas.requestPointerLock());
  document.addEventListener('mousemove', handleMouseMove);

  // Pausa / botones
  const pauseMenu = document.getElementById('pauseMenu');
  const pauseBtn = document.getElementById('pauseBtn');
  const resumeBtn = document.getElementById('resumeBtn');
  const restartBtnPause = document.querySelector('#pauseMenu #restartBtn');
  const exitBtn = document.getElementById('exitBtn');
  const exitGameBtn = document.getElementById('exitGameBtn');
  pauseBtn?.addEventListener('click', () => { if (gameState === 'playing') { gameState='paused'; pauseMenu.style.display='grid'; try{bgMusic?.setVolume(0.15);}catch{} }} );
  resumeBtn?.addEventListener('click', () => { gameState='playing'; pauseMenu.style.display='none'; try{bgMusic?.setVolume(0.25);}catch{} } );
  restartBtnPause?.addEventListener('click', () => { pauseMenu.style.display='none'; restartGame(); });

  // "Salir" abre instrucciones (intro) en vez de recargar
  exitBtn?.addEventListener('click', () => showIntroThenInstructions({ forcePlayOnClose: false }));
  exitGameBtn?.addEventListener('click', () => showIntroThenInstructions({ forcePlayOnClose: false }));

  const restartBtnGO = document.querySelector('#game-over #restartBtn');
  restartBtnGO?.addEventListener('click', restartGame);
  $restart?.addEventListener('click', restartGame);

  document.addEventListener('keydown', (e) => {
    if (e.code === 'KeyP') {
      if (gameState === 'playing') { gameState='paused'; pauseMenu?.style && (pauseMenu.style.display='grid'); try{bgMusic?.setVolume(0.15);}catch{} }
      else { gameState='playing'; pauseMenu?.style && (pauseMenu.style.display='none'); try{bgMusic?.setVolume(0.25);}catch{} }
    }
  });

  animate();
}

// ---------- Utilidades ----------
async function safeLoad(loader, path) {
  try { return await loader.loadAsync(path); }
  catch { console.warn('⚠ No se pudo cargar:', path); return { animations: [], children: [] }; }
}

function makeGlowTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const ctx = c.getContext('2d');
  const g = ctx.createRadialGradient(size/2, size/2, 0, size/2, size/2, size/2);
  g.addColorStop(0, 'rgba(255,180,50,1)');
  g.addColorStop(0.5, 'rgba(255,80,0,0.5)');
  g.addColorStop(1, 'rgba(255,80,0,0)');
  ctx.fillStyle = g; ctx.fillRect(0,0,size,size);
  return new THREE.CanvasTexture(c);
}
function makeHeartTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const ctx = c.getContext('2d');
  ctx.fillStyle = 'transparent'; ctx.fillRect(0,0,size,size);
  ctx.fillStyle = '#ff4d6d';
  ctx.beginPath();
  ctx.moveTo(size/2, size * 0.85);
  ctx.bezierCurveTo(size * 0.1, size * 0.6, 0, size * 0.35, size * 0.25, size * 0.17);
  ctx.bezierCurveTo(size * 0.45, size * 0.02, size * 0.6, size * 0.12, size/2, size * 0.3);
  ctx.bezierCurveTo(size * 0.4, size * 0.12, size * 0.55, size * 0.02, size * 0.75, size * 0.17);
  ctx.bezierCurveTo(size, size * 0.35, size * 0.9, size * 0.6, size/2, size * 0.85);
  ctx.fill();
  return new THREE.CanvasTexture(c);
}
function makeDiamondTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const ctx = c.getContext('2d');
  ctx.clearRect(0,0,size,size);
  const g = ctx.createLinearGradient(0,0,size,size);
  g.addColorStop(0, '#a6f0ff'); g.addColorStop(0.5, '#66d9ff'); g.addColorStop(1, '#0ab7ff');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.moveTo(size/2, size*0.05);
  ctx.lineTo(size*0.9, size/2);
  ctx.lineTo(size/2, size*0.95);
  ctx.lineTo(size*0.1, size/2);
  ctx.closePath();
  ctx.fill();
  ctx.fillStyle = 'rgba(255,255,255,0.35)';
  ctx.beginPath();
  ctx.moveTo(size/2, size*0.12);
  ctx.lineTo(size*0.72, size/2);
  ctx.lineTo(size/2, size*0.88);
  ctx.closePath();
  ctx.fill();
  return new THREE.CanvasTexture(c);
}

function raycastFloorAt(x, z, maxHeight = 120) {
  if (!envRootForRaycast) return null;
  raycaster.set(new THREE.Vector3(x, maxHeight, z), new THREE.Vector3(0, -1, 0));
  const hits = raycaster.intersectObject(envRootForRaycast, true);
  if (!hits || hits.length === 0) return null;
  for (const h of hits) {
    const ny = (h.face?.normal?.y ?? 0);
    if (ny > 0.5) return h.point.y;
  }
  // fallback: return last hit y
  return hits[hits.length - 1].point.y;
}

function snapPlayerToFloor(around = new THREE.Vector3(0, 50, 0)) {
  const y = raycastFloorAt(around.x, around.z, around.y) ?? 0;
  const px = around.x, pz = around.z, py = y + 1.0;
  playerCollider = new Capsule(new THREE.Vector3(px, py, pz), new THREE.Vector3(px, py + 1.5, pz), 0.35);
  player.position.set(px, py - PLAYER_VISUAL_OFFSET, pz);
  verticalVelocity = 0;
  playerOnFloor = true;
  lastOnFloorMs = performance.now();
}

function buildBoneMap(dstRoot, srcRoot) {
  const map = new Map();
  const dstBones = {};
  dstRoot.traverse(o => { if (o.isBone) dstBones[o.name] = o; });
  srcRoot.traverse(o => { if (o.isBone && dstBones[o.name]) map.set(dstBones[o.name], o); });
  return map;
}

function applyZombiePose() {
  if (!boneMap || boneMap.size === 0) return;
  boneMap.forEach((src, dst) => {
    dst.quaternion.copy(src.quaternion);
    dst.position.copy(src.position);
    dst.updateMatrix();
  });
  player.updateMatrixWorld(true);
  player.traverse(o => {
    if (o.isSkinnedMesh) {
      o.skeleton.bones.forEach(b => b.updateMatrixWorld(true));
      o.updateMatrixWorld(true);
    }
  });
}

// ======================================================
// NIVELES + HUD
// ======================================================
function setupLevel(lvl, resetPlayer = false) {
  level = Math.min(Math.max(1, lvl), 10);
  timeLeft = levels[level - 1].time;

  if (resetPlayer) {
    lives = 5;
    score = 0;
    clearInterval(timerInterval);
  }

  resetAllFires();
  resetAllPickups();

  spawnFires(levels[level - 1].fireCount);

  const dLimit = levels[level-1].diamondLimit;
  const initialDiamonds = (level === 1) ? Math.min(3, dLimit) : Math.max(1, Math.round(dLimit/2));
  for (let i=0;i<initialDiamonds;i++) spawnDiamondNearPlayer(true);

  updateHUD();
  if (sfxLevelUp?.buffer && !resetPlayer) sfxLevelUp.play();
  flashLevelUp(level);
}

function tryLevelUp() {
  if (level === 1 && score >= 200) {
    setupLevel(2, true);
    if (sfxLevelUp?.buffer) sfxLevelUp.play();
    return;
  }
  const target = 300 * level;
  if (level < 10 && score >= target) {
    setupLevel(level + 1, true);
    return;
  }
  if (level === 10 && score >= target) {
    showVictory();
  }
}

function flashLevelUp(lv) {
  const note = document.createElement('div');
  note.textContent = `Nivel ${lv}`;
  Object.assign(note.style, {
    position:'fixed', left:'50%', top:'18%', transform:'translate(-50%,-50%)',
    padding:'10px 16px', background:'rgba(0,0,0,0.65)', color:'#fff',
    border:'1px solid #fff2', borderRadius:'10px', fontFamily:'monospace',
    zIndex:9999, fontSize:'22px'
  });
  document.body.appendChild(note);
  setTimeout(() => note.remove(), 1500);
  if ($levelLabel) $levelLabel.textContent = level;
}

function ensureHUDDiamondElements() {
  const hudLeft = document.querySelector('#hud-left');
  if (!hudLeft) return;
  if (!document.getElementById('diamonds-count')) {
    const span = document.createElement('span');
    span.id = 'diamonds-count';
    span.innerHTML = `💎 Diamantes: <b id="diamonds-num">0</b>`;
    hudLeft.appendChild(span);
  }
}

function updateHUD() {
  if ($lives) $lives.textContent = lives;
  if ($score) $score.textContent = score;
  if ($timer) $timer.textContent = timeLeft + 's';
  if ($levelLabel) $levelLabel.textContent = level;
  const dn = document.getElementById('diamonds-num');
  if (dn) dn.textContent = diamondsCollected;
}

function startTimer() {
  clearInterval(timerInterval);
  timerInterval = setInterval(() => {
    if (gameState !== 'playing') return;
    timeLeft--;
    if (timeLeft <= 0) { endGame('⏱ ¡Se acabó el tiempo!'); return; }
    score += 1;
    tryLevelUp();
    updateHUD();
  }, 1000);
}

// ======================================================
// SPAWNER / ROOM sampling (fallback a bounding box)
// ======================================================
function isSameRoom(pos) {
  if (!envRootForRaycast || !player) return true;
  const pFrom = player.position.clone(); pFrom.y += 1.1;
  const pTo = pos.clone(); pTo.y += 1.1;
  const dir = pTo.clone().sub(pFrom);
  const dist = dir.length();
  if (dist < 0.01) return true;
  dir.normalize();
  raycaster.set(pFrom, dir);
  const hits = raycaster.intersectObject(envRootForRaycast, true);
  for (const h of hits) {
    if (h.distance < dist - 0.25) {
      if (Math.abs(h.face?.normal?.y || 0) < 0.5) return false;
    } else break;
  }
  return true;
}

function samplePositionInRoom(center, rMin = 3, rMax = 12, attempts = 32) {
  for (let i = 0; i < attempts; i++) {
    const a = Math.random() * Math.PI * 2;
    const r = rMin + Math.random() * (rMax - rMin);
    const x = center.x + Math.cos(a) * r;
    const z = center.z + Math.sin(a) * r;
    const y = raycastFloorAt(x, z, 120);
    if (y === null) continue;
    const pos = new THREE.Vector3(x, (y ?? 0) + 1.0, z);
    if (isSameRoom(pos)) return pos;
  }

  // fallback: muestreo dentro del bounding box del nivel
  if (envBoundsMin && envBoundsMax) {
    for (let i = 0; i < 48; i++) {
      const x = THREE.MathUtils.lerp(envBoundsMin.x, envBoundsMax.x, Math.random());
      const z = THREE.MathUtils.lerp(envBoundsMin.z, envBoundsMax.z, Math.random());
      const y = raycastFloorAt(x, z, 120);
      if (y === null) continue;
      return new THREE.Vector3(x, y + 1.0, z);
    }
  }

  const fallbackY = raycastFloorAt(center.x, center.z, 60) ?? (center.y - PLAYER_VISUAL_OFFSET);
  return new THREE.Vector3(center.x + THREE.MathUtils.randFloatSpread(4), fallbackY + 1.0, center.z + THREE.MathUtils.randFloatSpread(4));
}

function startSpawnerTick() {
  stopSpawnerTick();
  spawnTicker = setInterval(() => {
    if (gameState !== 'playing') return;
    const cap = levels[level - 1].fireCount;
    const missing = Math.max(0, cap - fires.length);
    if (missing > 0) spawnFires(Math.min(missing, 3));
    ensureLocalFires(3, 16);

    if (!heartMesh && Math.random() < HEART_PROB) spawnHeartNearPlayer();

    const dProb = levels[level-1].diamondProb;
    const dLimit = levels[level-1].diamondLimit;
    if (diamonds.length < dLimit && Math.random() < dProb) spawnDiamondNearPlayer(true);

  }, SPAWN_TICK_MS);
}
function stopSpawnerTick() { if (spawnTicker) clearInterval(spawnTicker); spawnTicker = null; }

function ensureLocalFires(minNear = 3, radius = 16) {
  const c = player.position;
  let near = 0;
  for (const f of fires) if (f.mesh.position.distanceTo(c) <= radius) near++;
  const need = Math.max(0, minNear - near);
  for (let i = 0; i < need; i++) {
    const pos = samplePositionInRoom(player.position, 6, radius);
    spawnFireAt(pos, 1.0, 3.5, true);
  }
}

// ======================================================
// FUEGOS
// ======================================================
function spawnFires(count) {
  for (let i = 0; i < count; i++) {
    const posOnFloor = samplePositionInRoom(player.position, 4, 16);
    spawnFireAt(posOnFloor, 0.8, 1.6, true);

    const levelDP = levels[level-1].diamondProb;
    const p = Math.min(0.5, levelDP * 1.2);
    const dLimit = levels[level-1].diamondLimit;
    if (diamonds.length < dLimit && Math.random() < p) {
      spawnDiamondNearPlayer(true);
    }
  }
}

function spawnFireAt(aroundFloorPos, minOffset = 0.8, maxOffset = 1.6) {
  const a = Math.random() * Math.PI * 2;
  const r = minOffset + Math.random() * (maxOffset - minOffset);
  const x = aroundFloorPos.x + Math.cos(a) * r;
  const z = aroundFloorPos.z + Math.sin(a) * r;
  const floorY = raycastFloorAt(x, z, 120) ?? aroundFloorPos.y - 1.0;
  const spawnHeight = floorY + FIRE_SPAWN_HEIGHT_MIN + Math.random() * (FIRE_SPAWN_HEIGHT_MAX - FIRE_SPAWN_HEIGHT_MIN);

  const mat = new THREE.MeshBasicMaterial({ map: fireTexture, transparent: true, depthWrite: false });
  const geom = new THREE.PlaneGeometry(1, 1);
  const mesh = new THREE.Mesh(geom, mat);
  mesh.rotation.y = Math.random() * Math.PI * 2;
  mesh.position.set(x, spawnHeight, z);
  mesh.userData = {};

  const trailLen = 24;
  const trailPositions = new Float32Array(trailLen * 3);
  const trailGeom = new THREE.BufferGeometry();
  trailGeom.setAttribute('position', new THREE.BufferAttribute(trailPositions, 3));
  const trailMat = new THREE.PointsMaterial({ map: glowTexture, transparent: true, depthWrite: false, size: 0.55 });
  const trail = new THREE.Points(trailGeom, trailMat);

  const f = {
    mesh,
    trail,
    trailPos: trailPositions,
    trailGeom,
    clock: 0,
    vy: 0,
    state: 'falling',
    hitT: 0,
    landT: 0,
    floorY
  };

  mesh.lookAt(camera.position);
  fires.push(f);
  scene.add(mesh, trail);
}

function respawnFire(f) {
  f.state = 'falling';
  f.hitT = 0; f.landT = 0;
  const posOnFloor = samplePositionInRoom(player.position, 4, 16);
  const a = Math.random() * Math.PI * 2;
  const r = 0.8 + Math.random() * 1.2;
  const x = posOnFloor.x + Math.cos(a) * r;
  const z = posOnFloor.z + Math.sin(a) * r;
  const floorY = raycastFloorAt(x, z, 120) ?? posOnFloor.y - 1.0;
  const spawnHeight = floorY + FIRE_SPAWN_HEIGHT_MIN + Math.random() * (FIRE_SPAWN_HEIGHT_MAX - FIRE_SPAWN_HEIGHT_MIN);

  f.mesh.position.set(x, spawnHeight, z);
  f.mesh.scale.set(1, 1, 1);
  if (f.mesh.material) f.mesh.material.opacity = 1.0;
  if (f.trailGeom && f.trailPos) f.trailPos.fill(0);
  if (f.trailGeom) f.trailGeom.attributes.position.needsUpdate = true;
  f.vy = 0;
  f.floorY = floorY;
  f.clock = 0;
}

function updateFireTrail(fire) {
  const arr = fire.trailPos;
  for (let i = arr.length - 3; i >= 3; i--) arr[i] = arr[i - 3];
  arr[0] = fire.mesh.position.x;
  arr[1] = fire.mesh.position.y;
  arr[2] = fire.mesh.position.z;
  fire.trailGeom.attributes.position.needsUpdate = true;
}

// ======================================================
// HEART
// ======================================================
function spawnHeartNearPlayer() {
  const pos = samplePositionInRoom(player.position, 3, 10);
  const a = Math.random() * Math.PI * 2;
  const r = 1.0 + Math.random() * 2.5;
  const x = pos.x + Math.cos(a) * r;
  const z = pos.z + Math.sin(a) * r;
  const floorY = raycastFloorAt(x, z, 120) ?? pos.y - 1.0;
  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(0.9, 0.9), new THREE.MeshBasicMaterial({ map: heartTex, transparent: true, depthWrite: false }));
  mesh.position.set(x, floorY + 0.9, z);
  mesh.lookAt(camera.position);
  heartMesh = mesh;
  scene.add(heartMesh);
}

function checkHeartPickup() {
  if (!heartMesh) return;
  const d = player.position.distanceTo(heartMesh.position);
  if (d < 1.3) {
    // SOLO VIDA — NO sumar score
    lives = Math.min(9, lives + 1);
    try { scene.remove(heartMesh); } catch {}
    heartMesh = null;
    updateHUD();
    try { if (sfxPickup?.buffer) sfxPickup.play(); } catch {}
  }
}

// ======================================================
// DIAMANTES
// ======================================================
function spawnDiamondNearPlayer(asFalling = true) {
  const pos = samplePositionInRoom(player.position, 1, 8);
  const a = Math.random() * Math.PI * 2;
  const r = 0.5 + Math.random() * 2.5;
  const x = pos.x + Math.cos(a) * r;
  const z = pos.z + Math.sin(a) * r;

  let floorY = raycastFloorAt(x, z, 120);
  if (floorY === null) {
    const pf = raycastFloorAt(player.position.x, player.position.z, 120);
    floorY = (pf !== null) ? pf : (player.position.y - PLAYER_VISUAL_OFFSET - 1.0);
  }

  const rawSpawn = floorY + DIAMOND_SPAWN_HEIGHT_MIN + Math.random() * (DIAMOND_SPAWN_HEIGHT_MAX - DIAMOND_SPAWN_HEIGHT_MIN);
  const maxAbovePlayer = player.position.y + 6;
  const spawnHeight = Math.min(rawSpawn, maxAbovePlayer);

  // Material: permitir depthTest para que la cámara no genere artefactos de transparencia.
  const mat = new THREE.MeshBasicMaterial({
    map: diamondTex || makeDiamondTexture(64),
    transparent: true,
    depthWrite: false,
    side: THREE.DoubleSide
  });
  mat.depthTest = true;     // importante: respetar profundidad
  mat.alphaTest = 0.01;     // descarta píxeles con alpha muy bajo (reduce sorting issues)

  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(1.0, 1.0), mat);
  // remover renderOrder forzado para evitar conflictos con la profundidad
  mesh.position.set(x, asFalling ? spawnHeight : (floorY + 0.9), z);
  mesh.lookAt(camera.position);
  mesh.scale.set(0.85, 0.85, 0.85);
  // evitar desapariciones por frustum culling si prefieres, pero si quieres activar frustum culling pon true
  mesh.frustumCulled = false;

  const initialVy = asFalling ? (-2.0 - Math.random() * 3.0) : 0;

  const d = {
    mesh,
    clock: 0,
    vy: initialVy,
    state: asFalling ? 'falling' : 'normal',
    landT: 0,
    floorY
  };
  diamonds.push(d);
  scene.add(mesh);
}

function spawnDiamondReward() {
  const dLimit = levels[level-1].diamondLimit;
  if (diamonds.length >= dLimit) return;
  spawnDiamondNearPlayer(true);
}

function updateDiamonds(dt) {
  for (let i = diamonds.length - 1; i >= 0; i--) {
    const d = diamonds[i];
    d.clock += dt;

    if (d.state === 'falling') {
      d.vy -= DIAMOND_GRAVITY * dt;
      const MAX_FALL_SPEED = -30;
      if (d.vy < MAX_FALL_SPEED) d.vy = MAX_FALL_SPEED;
      d.mesh.position.y += d.vy * dt;

      if (d.floorY === null || d.floorY === undefined) {
        const fy = raycastFloorAt(d.mesh.position.x, d.mesh.position.z, 120);
        if (fy !== null) d.floorY = fy;
      }

      if (d.mesh.position.y > player.position.y + 25) {
        d.vy = Math.min(d.vy, -8);
      }

      if (d.floorY !== null && d.mesh.position.y <= (d.floorY + 0.9)) {
        d.mesh.position.y = d.floorY + 0.9;
        d.state = 'landed';
        d.landT = 0;
        d.mesh.scale.set(0.35, 0.35, 0.35);
        // asegurar que material renderice correctamente al aterrizar
        if (d.mesh.material) { d.mesh.material.transparent = true; d.mesh.material.depthTest = true; d.mesh.material.opacity = 1.0; }
      }
      d.mesh.lookAt(camera.position);
      continue;
    }

    if (d.state === 'landed') {
      d.landT += dt;
      const t = Math.min(1, d.landT / DIAMOND_LAND_DURATION);
      const sBase = 0.8 + (1.0 - Math.pow(1 - t, 3)) * 0.6;
      d.mesh.scale.set(sBase, sBase, sBase);
      if (t >= 1) d.state = 'normal';
      d.mesh.lookAt(camera.position);
      continue;
    }

    // normal (pulso)
    const pulse = 1.0 + Math.sin(d.clock * DIAMOND_PULSE_FREQ * Math.PI * 2) * DIAMOND_PULSE_AMOUNT;
    d.mesh.scale.set(pulse, pulse, pulse);
    d.mesh.lookAt(camera.position);
    d.mesh.visible = true;
  }
}

function checkDiamondPickup() {
  for (let i = diamonds.length - 1; i >= 0; i--) {
    const d = diamonds[i];
    const dist = player.position.distanceTo(d.mesh.position);
    if (dist < 1.3) {
      diamondsCollected++;
      diamondsValueTotal += DIAMOND_SCORE;
      score += DIAMOND_SCORE;
      updateHUD();
      try { scene.remove(d.mesh); } catch {}
      diamonds.splice(i, 1);
      try { if (sfxPickup?.buffer) sfxPickup.play(); } catch {}
    }
  }
}

// ======================================================
// CONTROLES + ATAQUE
// ======================================================
function handleKeyDown(e) {
  if (['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(e.code)) e.preventDefault();
  if (e.code === 'Space') e.preventDefault();
  keyStates[e.code] = true;

  // Mapeo flechas -> animaciones que pediste
  if (e.code === 'ArrowLeft')  doAttack('bigHit');       // ← Big_Hit_To_Head.fbx
  if (e.code === 'ArrowRight') doAttack('mmaKick');      // → Mma_Kick.fbx
  if (e.code === 'ArrowUp')    doAttack('mutantPunch');  // ↑ Mutant_Punch.fbx
  if (e.code === 'ArrowDown')  doAttack('swordShield');  // ↓ Sword_And_Shield_Block.fbx

  if (e.code === 'KeyQ') camYaw += CAM_KEY_YAW_STEP;
  if (e.code === 'KeyE') camYaw -= CAM_KEY_YAW_STEP;
  if (e.code === 'KeyR') camPitch += CAM_KEY_PITCH_STEP;
  if (e.code === 'KeyF') camPitch -= CAM_KEY_PITCH_STEP;
  camPitch = Math.max(-Math.PI / 3, Math.min(Math.PI / 3, camPitch));
  if (e.code === 'Equal') CAMERA_DISTANCE = Math.max(2.5, CAMERA_DISTANCE - CAM_KEY_ZOOM_STEP);
  if (e.code === 'Minus') CAMERA_DISTANCE = Math.min(8.0, CAMERA_DISTANCE + CAM_KEY_ZOOM_STEP);
}

function handleMouseMove(e) {
  if (document.pointerLockElement === renderer.domElement && gameState === 'playing') {
    camYaw -= e.movementX * MOUSE_SENS;
    camPitch -= e.movementY * MOUSE_SENS;
    camPitch = Math.max(-Math.PI / 3, Math.min(Math.PI / 3, camPitch));
  }
}

function spawnHitBurst(pos) {
  const N = 28;
  const g = new THREE.BufferGeometry();
  const pts = new Float32Array(N * 3);
  for (let i = 0; i < N; i++) {
    const v = new THREE.Vector3().randomDirection().multiplyScalar(Math.random() * 0.9);
    pts[i * 3] = pos.x + v.x; pts[i * 3 + 1] = pos.y + v.y; pts[i * 3 + 2] = pos.z + v.z;
  }
  g.setAttribute('position', new THREE.BufferAttribute(pts, 3));
  const m = new THREE.PointsMaterial({ map: glowTexture, size: 0.35, transparent: true, depthWrite: false });
  const p = new THREE.Points(g, m); scene.add(p); setTimeout(() => scene.remove(p), 420);
}

function doAttack(actionName) {
  const a = actions[actionName];
  if (!a) {
    console.warn(`[ATTACK] acción "${actionName}" NO encontrada en actions. Revisa mapeo o clips.` , actions);
  } else {
    a.reset().play();
    activeAction = a;
    lastActionMs = performance.now();
  }

  const R = 1.6;
  let target = null, bestD = Infinity;
  for (const f of fires) {
    const d = player.position.distanceTo(f.mesh.position);
    if (d < R && d < bestD) { bestD = d; target = f; }
  }
  if (target && target.state !== 'hit') {
    target.state = 'hit';
    target.hitT = 0;

    // Cuando TÚ rompes el fuego -> suena sfxFireBreak (hit.mp3)
    try { if (sfxFireBreak?.buffer) sfxFireBreak.play(); } catch {}

    spawnHitBurst(target.mesh.position);

    // scoring + combo
    score += FIRE_HIT_SCORE;
    comboCount++;
    comboTimer = COMBO_WINDOW;
    updateHUD();

    if (comboCount >= COMBO_TARGET) {
      comboCount = 0;
      comboTimer = 0;
      spawnDiamondReward();
      flashComboReward();
    }
  }
}

function flashComboReward() {
  const n = document.createElement('div');
  n.textContent = 'COMBO! Diamante!';
  Object.assign(n.style, {
    position:'fixed', left:'50%', top:'14%', transform:'translate(-50%,-50%)',
    padding:'8px 14px', background:'rgba(0,0,0,0.75)', color:'#ffd', borderRadius:'8px',
    fontFamily:'monospace', zIndex:9999, fontSize:'20px'
  });
  document.body.appendChild(n);
  setTimeout(()=>n.remove(),1200);
}

// ======================================================
// GAME FLOW
// ======================================================
function showVictory() {
  gameState = 'ended';
  clearInterval(timerInterval);
  stopSpawnerTick();
  try { if (sfxVictory?.buffer) sfxVictory.play(); } catch {}
  $final.textContent = score;
  document.getElementById('game-over-text').textContent = '🏆 ¡Victoria! Has completado todos los niveles.';  
  $gameOver.style.display = 'block';
  ensureGameOverButtons();
  try { bgMusic?.setVolume(0.12); } catch {}
}

function endGame(msg) {
  gameState = 'ended';
  clearInterval(timerInterval);
  stopSpawnerTick();
  $final.textContent = score;
  document.getElementById('game-over-text').textContent = msg;
  $gameOver.style.display = 'block';
  try { bgMusic?.setVolume(0.12); } catch {}
  try { if (sfxGameOver?.buffer) sfxGameOver.play(); } catch {}
}

// Asegura que en la pantalla GAME OVER haya botones Reiniciar / Salir / Instrucciones
// === GAME OVER: solo dos botones (Reiniciar y Salir) ===
// === GAME OVER: solo dos botones (Reiniciar y Salir) ===
function ensureGameOverButtons() {
  try {
    const go = document.getElementById('game-over');
    if (!go) return;

    // Eliminar botones antiguos duplicados
    const oldButtons = go.querySelectorAll('button');
    oldButtons.forEach(b => b.remove());

    // Crear contenedor de botones
    let btnWrap = go.querySelector('.game-over-buttons');
    if (!btnWrap) {
      btnWrap = document.createElement('div');
      btnWrap.className = 'game-over-buttons';
      Object.assign(btnWrap.style, {
        display: 'flex',
        gap: '12px',
        justifyContent: 'center',
        marginTop: '16px',
        alignItems: 'center'
      });
      go.appendChild(btnWrap);
    } else {
      btnWrap.innerHTML = '';
    }

    // --- Botón REINICIAR ---
    const r = document.createElement('button');
    r.id = 'restartBtn';
    r.textContent = 'Reiniciar';
    Object.assign(r.style, {
      padding: '10px 16px',
      borderRadius: '8px',
      cursor: 'pointer',
      background: '#1e90ff',
      color: '#fff',
      border: 'none',
      fontWeight: 700
    });
    r.addEventListener('click', () => {
      try { restartGame(); } catch (err) { console.warn('Error al reiniciar:', err); }
    });
    btnWrap.appendChild(r);

    // --- Botón SALIR ---
    const ex = document.createElement('button');
    ex.textContent = 'Salir';
    Object.assign(ex.style, {
      padding: '10px 16px',
      borderRadius: '8px',
      cursor: 'pointer',
      background: '#ff6b6b',
      color: '#fff',
      border: 'none',
      fontWeight: 700
    });

    // Manejo completo de salida -> ir a menú de instrucciones
    ex.addEventListener('click', () => {
      try {
        const go = document.getElementById('game-over');
        if (go) go.style.display = 'none';
        clearInterval(timerInterval);
        stopSpawnerTick();
        bgMusic?.pause?.();
        gameState = 'paused';
      } catch (e) {
        console.warn('Error en botón Salir:', e);
      }

      // Abrir el menú de instrucciones
      try { showIntroThenInstructions({ forcePlayOnClose: false }); } catch (err) {
        console.warn('No se pudo abrir instrucciones:', err);
      }
    });

    btnWrap.appendChild(ex);

  } catch (err) {
    console.warn('ensureGameOverButtons error:', err);
  }
}


function restartGame() {
  // reset básicos
  lives = 5;
  score = 0;
  timeLeft = levels[0].time;
  level = 1;
  diamondsCollected = 0;
  diamondsValueTotal = 0;
  updateHUD();

  // teleport / resync player
  snapPlayerToFloor(new THREE.Vector3(0, 50, 0));
  moving = false;
  activeAction = null;

  // limpiar mundo
  resetAllFires();
  resetAllPickups();

  // preparar nivel 1 y HUD
  setupLevel(1, true);

  // limpiar timers/spawner previos
  clearInterval(timerInterval);
  stopSpawnerTick();

  // cerrar overlays / menus si están visibles
  try { $gameOver.style.display = 'none'; } catch(e){}
  const pauseMenu = document.getElementById('pauseMenu');
  if (pauseMenu) { try { pauseMenu.style.display = 'none'; } catch(e){} }

  // arrancar juego inmediatamente (sin pasar por el menú)
  gameState = 'playing';
  try { bgMusic?.setVolume(0.25); bgMusic?.play(); } catch(e){}

  // iniciar timer y spawner
  startTimer();
  startSpawnerTick();

  // feedback rápido
  showTinyTip('Partida reiniciada', 1300);
}

// ======================================================
// MOVIMIENTO + FÍSICAS
// ======================================================
function updatePlayerPhysics(dt) {
  const steps = Math.max(1, Math.ceil(dt / STEP_MAX));
  const step = dt / steps;
  for (let i = 0; i < steps; i++) {
    const forward = new THREE.Vector3(Math.sin(camYaw), 0, Math.cos(camYaw));
    const right = new THREE.Vector3(forward.z, 0, -forward.x);
    let wishdir = new THREE.Vector3();
    if (keyStates['KeyW']) wishdir.add(forward);
    if (keyStates['KeyS']) wishdir.sub(forward);
    // A = izquierda, D = derecha (ya está correcto)
    if (keyStates['KeyA']) wishdir.sub(right);
    if (keyStates['KeyD']) wishdir.add(right);
    moving = wishdir.lengthSq() > 0;

    const prevStart = playerCollider.start.clone();
    const prevEnd = playerCollider.end.clone();

    if (moving) {
      wishdir.normalize().multiplyScalar(SPEED * step);
      playerCollider.translate(wishdir);
      const yawTo = Math.atan2(wishdir.x, wishdir.z);
      player.rotation.y = yawTo;
      if (actions.run && (!activeAction || activeAction === actions.run)) {
        try {
          if (!actions.run.isRunning || !actions.run.isRunning()) actions.run.reset().play();
        } catch { try { actions.run.reset().play(); } catch {} }
        activeAction = actions.run;
      }
    } else {
      if (actions.run && activeAction === actions.run) {
        try { actions.run.stop(); } catch {}
        activeAction = null;
      }
      const now = performance.now();
      const cooling = (now - lastActionMs) < 350;
      if (!cooling && !activeAction) {
        applyZombiePose();
      }
    }

    const wasOnFloor = playerOnFloor;
    verticalVelocity -= GRAVITY * step;
    if (!(wasOnFloor && verticalVelocity <= 0)) {
      playerCollider.translate(new THREE.Vector3(0, verticalVelocity * step, 0));
    }

    playerOnFloor = false;
    const hit = worldOctree.capsuleIntersect(playerCollider);
    if (hit) {
      playerCollider.translate(hit.normal.multiplyScalar(hit.depth + 1e-4));
      if (hit.normal.y > 0.5) {
        playerOnFloor = true;
        lastOnFloorMs = performance.now();
        verticalVelocity = Math.max(0, verticalVelocity);
      }
    }

    const now2 = performance.now();
    const canCoyote = (now2 - lastOnFloorMs) < 150;
    if ((keyStates['Space'] || keyStates['KeyX']) && (playerOnFloor || canCoyote)) {
      verticalVelocity = JUMP_VEL;
      playerOnFloor = false;
      keyStates['Space'] = false;
      keyStates['KeyX'] = false;
    }

    if (!moving && playerOnFloor) {
      playerCollider.start.x = prevStart.x; playerCollider.start.z = prevStart.z;
      playerCollider.end.x   = prevEnd.x;   playerCollider.end.z   = prevEnd.z;
    }

    player.position.copy(playerCollider.start);
    player.position.y -= PLAYER_VISUAL_OFFSET;
  }
}

// ======================================================
// UPDATE FUEGOS + DIAMANTES + PICKUPS + COMBO timer
// ======================================================
function updateFires(dt) {
  const base = levels[level - 1].fireSpeed;
  const speed = base;

  for (const f of fires) {
    f.clock += dt;

    if (f.state === 'falling') {
      f.vy -= FIRE_GRAVITY * dt;
      f.mesh.position.y += f.vy * dt;
      if (f.mesh.position.y <= (f.floorY + 0.9)) {
        f.mesh.position.y = f.floorY + 0.9;
        f.state = 'landed';
        f.landT = 0;
        f.mesh.scale.set(0.2, 0.2, 0.2);
      }
      updateFireTrail(f);
      continue;
    }

    if (f.state === 'landed') {
      f.landT += dt;
      const t = Math.min(1, f.landT / LAND_ANIM_DURATION);
      const s = 0.8 + (1.0 - Math.pow(1 - t, 3)) * 0.6;
      f.mesh.scale.set(s, s, s);
      if (f.mesh.material) f.mesh.material.opacity = 0.6 + 0.4 * t;
      updateFireTrail(f);
      if (t >= 1) {
        f.state = 'normal';
        f.mesh.scale.set(1, 1, 1);
        if (f.mesh.material) f.mesh.material.opacity = 1.0;
      }
      continue;
    }

    if (f.state === 'hit') {
      f.hitT += dt;
      const tt = Math.min(1, f.hitT / HIT_ANIM_DURATION);
      const scale = 1 + tt * 1.2;
      f.mesh.scale.set(scale, scale, scale);
      if (f.mesh.material) f.mesh.material.opacity = 1 - tt;
      if (f.trail && f.trail.material) f.trail.material.opacity = 1 - tt * 0.9;
      if (f.hitT >= HIT_ANIM_DURATION) {
        respawnFire(f);
      } else {
        updateFireTrail(f);
      }
      continue;
    }

    const dir = new THREE.Vector3().subVectors(player.position, f.mesh.position).normalize();
    f.mesh.position.addScaledVector(dir, speed * dt);
    f.mesh.lookAt(camera.position);
    updateFireTrail(f);

    const dist = player.position.distanceTo(f.mesh.position);
    if (dist < 1.25) {
      // Al ser impactado por fuego, restar una vida (no bajar de 0)
      lives = Math.max(0, lives - 1);
      score = Math.max(0, score - 10);
      updateHUD();

      // Cuando el fuego te quema -> suena sfxFireHit (firehit.mp3)
      try { if (sfxFireHit?.buffer) sfxFireHit.play(); } catch {}

      cameraShakeT = 0.25;
      respawnFire(f);

      if (lives === 0) {
        endGame('🔥 ¡Has sido consumido por el fuego!');
        return;
      }
    }

    if (f.clock > 8.0) respawnFire(f);
  }

  updateDiamonds(dt);
  checkHeartPickup();
  checkDiamondPickup();

  if (comboTimer > 0) {
    comboTimer = Math.max(0, comboTimer - dt);
    if (comboTimer === 0) comboCount = 0;
  }
}

// ======================================================
// CÁMARA, LOOP, RESIZE
// ======================================================
function updateCamera(dt = 0) {
  const dir = new THREE.Vector3(
    Math.cos(camPitch) * Math.sin(camYaw),
    Math.sin(camPitch),
    Math.cos(camPitch) * Math.cos(camYaw)
  );
  const target = player.position.clone().add(new THREE.Vector3(0, CAMERA_HEIGHT, 0));
  const camPos = target.clone().sub(dir.multiplyScalar(CAMERA_DISTANCE));
  if (cameraShakeT > 0) {
    cameraShakeT = Math.max(0, cameraShakeT - dt);
    camPos.x += (Math.random() - 0.5) * 0.2 * cameraShakeT;
    camPos.y += (Math.random() - 0.5) * 0.2 * cameraShakeT;
    camPos.z += (Math.random() - 0.5) * 0.2 * cameraShakeT;
  }
  camera.position.lerp(camPos, 0.18);
  camera.lookAt(target);
}

function animate() {
  const dt = clock.getDelta();
  if (gameState === 'playing') {
    mixer.update(dt);

    if (!moving) {
      const now = performance.now();
      if ((now - lastActionMs) >= 350 && !activeAction) {
        if (zombieMixer && zombieClip) { zombieMixer.setTime(0); }
        applyZombiePose();
      }
    }

    updatePlayerPhysics(dt);
    updateFires(dt);
    tryLevelUp();
  }

  updateCamera(dt);
  renderer.render(scene, camera);
  requestAnimationFrame(animate);
}

function onResize() {
  camera.aspect = window.innerWidth / window.innerHeight;
  camera.updateProjectionMatrix();
  renderer.setSize(window.innerWidth, window.innerHeight);
}

// ======================================================
// helper functions small
// ======================================================
function resetAllFires() {
  for (const f of fires) { try { scene.remove(f.mesh, f.trail); } catch {} }
  fires.length = 0;
}

function resetAllPickups() {
  if (heartMesh) { try { scene.remove(heartMesh); } catch {} heartMesh = null; }
  for (const d of diamonds) { try { scene.remove(d.mesh); } catch {} }
  diamonds.length = 0;
}

// ======================================================
// INSTRUCCIONES PRE-JUEGO: TYPING + DISEÑO "VENDEDOR"
// single JUGAR button; intro breve
// ======================================================
function addInstructionsButton() {
  const hudRight = document.querySelector('#hud-right');
  if (!hudRight) return;
  if (hudRight.querySelector('.instr-btn')) return;

  const btn = document.createElement('button');
  btn.className = 'instr-btn';
  btn.textContent = 'ℹ️ Instrucciones';
  btn.style.fontWeight = '800';
  btn.style.padding = '8px 12px';
  btn.style.borderRadius = '8px';
  btn.style.background = 'linear-gradient(135deg,#1d4eff,#00a2ff)';
  btn.style.color = '#fff';
  btn.style.border = 'none';
  btn.style.cursor = 'pointer';
  btn.style.fontSize = '14px';
  btn.addEventListener('click', () => {
    try { showIntroThenInstructions({ forcePlayOnClose: true }); } catch (err) { console.warn('No se pudo abrir modal:', err); }
  });

  hudRight.insertBefore(btn, hudRight.firstChild);
}

function showIntroThenInstructions(options = {}) {
  const { forcePlayOnClose = false } = options;
  const intro = document.createElement('div');
  Object.assign(intro.style, {
    position: 'fixed', inset:0, display:'grid', placeItems:'center',
    background: 'linear-gradient(180deg, rgba(0,0,0,0.9), rgba(0,0,0,0.6))',
    zIndex: 999999, color:'#fff', fontFamily:'Rajdhani, sans-serif'
  });
  const box = document.createElement('div');
  Object.assign(box.style, {
    padding:'30px 40px', borderRadius:'12px', textAlign:'center',
    background: 'rgba(6,10,18,0.6)', backdropFilter:'blur(4px)', boxShadow:'0 10px 40px rgba(0,0,0,0.6)'
  });
  const h = document.createElement('div');
  h.textContent = 'Final Time';
  Object.assign(h.style, { fontSize:'38px', fontWeight:900, color:'#66b7ff', marginBottom:'6px' });
  const sub = document.createElement('div');
  sub.textContent = 'Prepara tus guantes. Las llamas acechan...';
  Object.assign(sub.style, { fontSize:'16px', opacity:0.95 });

  box.appendChild(h); box.appendChild(sub);
  intro.appendChild(box);
  document.body.appendChild(intro);

  setTimeout(() => {
    try { document.body.removeChild(intro); } catch {}
    showInstructionsModal({ forcePlayOnClose });
  }, 900);
}

function showInstructionsModal(options = {}) {
  const { forcePlayOnClose = false } = options;
  const prevState = gameState;
  gameState = 'paused';
  try { bgMusic?.setVolume(0.12); } catch {}

  const overlay = document.createElement('div');
  Object.assign(overlay.style, {
    position: 'fixed',
    inset: 0,
    display: 'grid',
    placeItems: 'center',
    background: 'linear-gradient(180deg, rgba(2,6,12,0.85), rgba(0,0,0,0.85))',
    zIndex: 99999,
    padding: '28px'
  });

  const box = document.createElement('div');
  Object.assign(box.style, {
    width: 'min(920px, 96%)',
    borderRadius: '14px',
    background: 'linear-gradient(180deg, rgba(8,12,22,0.98), rgba(12,18,34,0.98))',
    padding: '22px',
    color: '#fff',
    boxShadow: '0 20px 60px rgba(0,120,255,0.12)',
    transform: 'translateY(8px)',
    overflow: 'hidden',
    fontFamily: 'Rajdhani, sans-serif'
  });

  const header = document.createElement('div');
  header.style.display = 'flex';
  header.style.justifyContent = 'space-between';
  header.style.alignItems = 'center';
  header.style.gap = '12px';

  const titleWrap = document.createElement('div');
  titleWrap.style.display = 'flex';
  titleWrap.style.flexDirection = 'column';

  const title = document.createElement('div');
  title.style.fontSize = '26px';
  title.style.fontWeight = '900';
  title.style.color = '#66b7ff';
  title.style.letterSpacing = '0.6px';
  title.textContent = '';

  const subtitle = document.createElement('div');
  subtitle.style.fontSize = '13px';
  subtitle.style.opacity = '0.9';
  subtitle.textContent = 'Tu misión: Sobrevive, rompe fuegos y colecciona diamantes.';

  titleWrap.appendChild(title);
  titleWrap.appendChild(subtitle);

  const btns = document.createElement('div');
  btns.style.display = 'flex';
  btns.style.gap = '8px';
  btns.style.alignItems = 'center';

  const bigPlay = document.createElement('button');
  bigPlay.textContent = '▶ JUGAR';
  Object.assign(bigPlay.style, {
    padding: '12px 18px',
    background: 'linear-gradient(90deg,#17c964,#00c27a)',
    color: '#021',
    border: 'none',
    borderRadius: '10px',
    fontWeight: 900,
    cursor: 'pointer',
    boxShadow: '0 8px 30px rgba(23,194,100,0.18)',
    fontSize: '15px'
  });

  btns.appendChild(bigPlay);
  header.appendChild(titleWrap);
  header.appendChild(btns);

  const content = document.createElement('div');
  content.style.display = 'grid';
  content.style.gridTemplateColumns = '1fr 320px';
  content.style.gap = '18px';
  content.style.marginTop = '16px';
  content.style.alignItems = 'start';

  const left = document.createElement('div');
  left.style.fontSize = '15px';
  left.style.lineHeight = '1.45';
  left.style.color = '#e8f6ff';

  const paragraphs = [
    "🔥 ¡Bienvenido a FINAL TIME — CONTRATIEMPO! 🔥",
    "Un roguelite frenético dentro de una casa embrujada: los fuegos aparecen y te persiguen. ¡Rompe fuegos, suma puntos y sobrevive!",
    "Controles: WASD para moverte, SPACE para saltar. Usa las flechas para ataques: ↑ espada, ↓ escudo, ← golpe, → esquiva.",
    "Diamantes = bonificación: cada diamante vale 50 pts. En niveles superiores hay menos diamantes y más fuego.",
    "Consejo: coordina ataques y movimiento, recoge corazones para recuperar vidas y usa el entorno a tu favor."
  ];

  const typedContainer = document.createElement('div');
  typedContainer.style.minHeight = '140px';
  typedContainer.style.padding = '8px 10px';
  typedContainer.style.background = 'linear-gradient(180deg, rgba(255,255,255,0.02), rgba(255,255,255,0.01))';
  typedContainer.style.borderRadius = '10px';
  typedContainer.style.border = '1px solid rgba(255,255,255,0.03)';
  typedContainer.style.overflow = 'hidden';
  typedContainer.style.boxShadow = 'inset 0 1px 0 rgba(255,255,255,0.02)';

  left.appendChild(typedContainer);

  const right = document.createElement('div');
  right.style.background = 'linear-gradient(180deg, rgba(255,255,255,0.02), rgba(255,255,255,0.01))';
  right.style.borderRadius = '10px';
  right.style.padding = '12px';
  right.style.border = '1px solid rgba(255,255,255,0.03)';
  right.style.boxShadow = 'inset 0 1px 0 rgba(255,255,255,0.02)';
  right.style.display = 'flex';
  right.style.flexDirection = 'column';
  right.style.gap = '10px';
  right.style.justifyContent = 'center';

  const quickTitle = document.createElement('div');
  quickTitle.style.fontWeight = 900;
  quickTitle.style.color = '#ffd';
  quickTitle.textContent = 'Recompensas';

  const row1 = document.createElement('div');
  row1.style.display = 'flex';
  row1.style.justifyContent = 'space-between';
  row1.innerHTML = `<div>🔥 Fuego roto</div><div style="font-weight:900">+${FIRE_HIT_SCORE} pts</div>`;

  const row2 = document.createElement('div');
  row2.style.display = 'flex';
  row2.style.justifyContent = 'space-between';
  row2.innerHTML = `<div>💎 Diamante</div><div style="font-weight:900">+${DIAMOND_SCORE} pts</div>`;

  const row3 = document.createElement('div');
  row3.style.display = 'flex';
  row3.style.justifyContent = 'space-between';
  row3.innerHTML = `<div>❤️ Corazón</div><div style="font-weight:900">Tienes 5 vidas</div>`;

  right.appendChild(quickTitle);
  right.appendChild(row1);
  right.appendChild(row2);
  right.appendChild(row3);

  content.appendChild(left);
  content.appendChild(right);

  const footer = document.createElement('div');
  footer.style.marginTop = '14px';
  footer.style.display = 'flex';
  footer.style.justifyContent = 'space-between';
  footer.style.alignItems = 'center';
  footer.style.gap = '12px';

  const footText = document.createElement('div');
  footText.style.opacity = '0.8';
  footText.textContent = 'Pulsa JUGAR para empezar. ¡Buena suerte!';

  footer.appendChild(footText);

  box.appendChild(header);
  box.appendChild(content);
  box.appendChild(footer);
  overlay.appendChild(box);
  document.body.appendChild(overlay);

  try { document.exitPointerLock?.(); } catch {}

  const fullTitle = 'Final Time - Contra Tiempo';
  typeText(title, fullTitle, 26, () => {
    let idx = 0;
    const nextParagraph = () => {
      if (idx >= paragraphs.length) return;
      const p = document.createElement('div');
      p.style.marginBottom = '10px';
      p.style.opacity = '0.98';
      typedContainer.appendChild(p);
      typeText(p, paragraphs[idx], 18, () => {
        idx++;
        setTimeout(nextParagraph, 340);
      });
    };
    setTimeout(nextParagraph, 260);
  });

  // === Iniciar juego desde el menú de instrucciones ===
  function startGameFromModal() {
    try { document.body.removeChild(overlay); } catch {}

    // Reiniciar la partida completamente
    restartGame();

    // Forzar foco en el canvas para capturar teclado/mouse
    try {
      const canvas = document.querySelector('canvas');
      canvas?.requestPointerLock?.();
      canvas?.focus?.();
    } catch {}

    showTinyTip('¡Que comience Final Time!', 1600);
  }

  bigPlay.addEventListener('click', startGameFromModal);
}

function showTinyTip(text, ms = 1200) {
  const n = document.createElement('div');
  n.textContent = text;
  Object.assign(n.style, {
    position:'fixed', left:'50%', top:'12%', transform:'translateX(-50%)',
    zIndex:99999, padding:'8px 14px', borderRadius:'10px',
    background:'linear-gradient(90deg,#071226,#18335a)', color:'#fff', fontWeight:900,
    boxShadow:'0 10px 40px rgba(0,0,0,0.5)'
  });
  document.body.appendChild(n);
  setTimeout(()=> n.remove(), ms);
}

function typeText(element, text, cps = 22, cb = null) {
  element.textContent = '';
  const total = text.length;
  const interval = Math.max(8, Math.floor(1000 / cps));
  let i = 0;
  const timer = setInterval(() => {
    const take = 1;
    element.textContent += text.substr(i, take);
    i += take;
    if (i >= total) {
      clearInterval(timer);
      if (cb) cb();
    }
  }, interval);
}

window.setDiamondTextureFromUrl = function(url) {
  const loader = new THREE.TextureLoader();
  loader.load(url, (t) => { diamondTex = t; }, undefined, () => console.warn('No se pudo cargar diamond texture en', url));
};
