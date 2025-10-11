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


// Acumulador interno de la partida (suma de todos los niveles)
let totalScoreRun = 0;

// Guarda el puntaje que hiciste en cada nivel (1..10) para referencia
const levelScores = Array(11).fill(0); // index 1..10


let activeAction = null, actions = {};
const keyStates = {};
let moving = false;
let lastActionMs = 0;

let gameState = 'paused';

// Físicas y cámara
const BASE_SPEED = 10;                // velocidad base (no modificar directamente)
let SPEED = BASE_SPEED;               // velocidad efectiva (se multiplica por buffs)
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

// Jump buffer (mejora de salto)
let jumpRequestTime = 0;
const JUMP_BUFFER_MS = 120; // ms de tolerancia para salto antes de aterrizar

// ROOM change detection
let lastRoomPos = null;
const ROOM_CHANGE_DIST = 3.5; // cuando el jugador se mueve > dist, consideramos que cambió de "habitación"

// HUD
let lives = 5, score = 0, timeLeft = 60;
let timerInterval = null;

// Diamantes recogidos (HUD)
let diamondsCollected = 0;
let diamondsValueTotal = 0;

// Niveles (más fuego según subes, menos diamantes)
let level = 1;
const levels = (function () {
  const fireCounts = [3, 5, 8, 11, 14, 18, 22, 26, 30, 34];
  const out = [];
  for (let i = 0; i < 10; i++) {
    const t = i / 9;
    const diamondProb = 0.22 - t * (0.22 - 0.03);
    const diamondLimit = Math.round(4 - t * (4 - 1));
    out.push({
      fireCount: fireCounts[i],
      fireSpeed: 1.3 + i * 0.25,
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

// Audio
let listener, audioLoader, bgMusic, introMusic;
let sfxFireHit, sfxFireBreak, sfxLevelUp, sfxPickup, sfxVictory, sfxGameOver;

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

// Pickup speed buff
let speedMultiplier = 1.0;
let speedBuffT = 0;          // tiempo restante del buff (segundos)
const SPEED_BUFF_DURATION = 8; // duración en segundos
const SPEED_BUFF_MULT = 2.2; // cuánto multiplica la velocidad

// player scale pulse state (para animar al recoger)
let basePlayerScale = new THREE.Vector3(0.012, 0.012, 0.012);
let playerPulseT = 0, playerPulseDur = 0.28, playerPulseFrom = 1.0, playerPulseTo = 1.3;

// Damage flash overlay (creado al iniciar)
let damageOverlay = null;

// debug actions helper
function dumpActionsDebug() {
  console.log('--- Actions debug ---');
  for (const k in actions) {
    try {
      const a = actions[k];
      if (!a) { console.log(k, '=> MISSING'); continue; }
      const clip = a.getClip ? a.getClip() : (a._clip || null);
      console.log(k, '=> OK', clip ? (`name:${clip.name || '(no name)'} dur:${(clip.duration || 0).toFixed(2)}s`) : '');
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

  scene = new THREE.Scene();
  scene.background = new THREE.Color(0x0a0a0a);
  scene.fog = new THREE.Fog(0x0a0a0a, 12, 120);
  renderer = new THREE.WebGLRenderer({ antialias: true });
  renderer.setSize(window.innerWidth, window.innerHeight);
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  document.getElementById('container').appendChild(renderer.domElement);

  camera = new THREE.PerspectiveCamera(70, window.innerWidth / window.innerHeight, 0.1, 400);
  camera.position.set(0, 3, 10);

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
    audioLoader.load(path, (b) => { try { onLoad(b); } catch { } }, undefined,
      () => console.warn('⚠️ No se encontró sonido:', path));

  // SFX
  safeAudioLoad('./sounds/firehit.mp3', (b) => { sfxFireHit = new THREE.Audio(listener); sfxFireHit.setBuffer(b); sfxFireHit.setVolume(0.9); });
  safeAudioLoad('./sounds/hit.mp3', (b) => { sfxFireBreak = new THREE.Audio(listener); sfxFireBreak.setBuffer(b); sfxFireBreak.setVolume(0.85); });
  safeAudioLoad('./sounds/levelup.mp3', (b) => { sfxLevelUp = new THREE.Audio(listener); sfxLevelUp.setBuffer(b); sfxLevelUp.setVolume(0.8); });
  safeAudioLoad('./sounds/diamond.mp3', (b) => { sfxPickup = new THREE.Audio(listener); sfxPickup.setBuffer(b); sfxPickup.setVolume(0.8); });
  safeAudioLoad('./sounds/victory.mp3', (b) => { sfxVictory = new THREE.Audio(listener); sfxVictory.setBuffer(b); sfxVictory.setVolume(0.9); });
  safeAudioLoad('./sounds/gameover.mp3', (b) => { sfxGameOver = new THREE.Audio(listener); sfxGameOver.setBuffer(b); sfxGameOver.setVolume(0.95); });

  // Intro music (para modal) y BGM (para la partida)
  safeAudioLoad('./sounds/intro.mp3', (b) => {
    try {
      introMusic = new THREE.Audio(listener);
      introMusic.setBuffer(b);
      introMusic.setLoop(true);
      introMusic.setVolume(0.28);
    } catch (err) { console.warn('No se pudo crear introMusic:', err); }
  });
  safeAudioLoad('./sounds/song.mp3', (b) => {
    try {
      bgMusic = new THREE.Audio(listener);
      bgMusic.setBuffer(b);
      bgMusic.setLoop(true);
      bgMusic.setVolume(0.22);
    } catch (err) { console.warn('No se pudo crear bgMusic:', err); }
  });

  // Plano de seguridad
  const safety = new THREE.Mesh(new THREE.BoxGeometry(400, 2, 400), new THREE.MeshBasicMaterial({ visible: false }));
  safety.position.set(0, -5, 0);
  scene.add(safety);

  // Carga modelos
  const gltf = new GLTFLoader();
  const fbx = new FBXLoader();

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
    safeLoad(fbx, './models/fbx/Baseball_Hit.fbx'),
    safeLoad(fbx, './models/fbx/Double_Dagger_Stab.fbx'),
    safeLoad(fbx, './models/fbx/Big_Hit_To_Head.fbx'),
    safeLoad(fbx, './models/fbx/Mma_Kick.fbx'),
    safeLoad(fbx, './models/fbx/Mutant_Punch.fbx'),
    safeLoad(fbx, './models/fbx/Sword_And_Shield_Block.fbx'),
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
  player.scale.set(basePlayerScale.x, basePlayerScale.y, basePlayerScale.z);
  player.traverse(o => o.isMesh && (o.castShadow = true));
  scene.add(player);

  // Mixer y acciones (mapeo correcto)
  mixer = new THREE.AnimationMixer(player);
  actions = {
    idle: idlePaladin?.animations?.[0] ? mixer.clipAction(idlePaladin.animations[0]) : null,
    run: run?.animations?.[0] ? mixer.clipAction(run.animations[0]) : null,
    bigHit: bigHitFBX?.animations?.[0] ? mixer.clipAction(bigHitFBX.animations[0]) : null,
    mmaKick: mmaKickFBX?.animations?.[0] ? mixer.clipAction(mmaKickFBX.animations[0]) : null,
    mutantPunch: mutantPunchFBX?.animations?.[0] ? mixer.clipAction(mutantPunchFBX.animations[0]) : null,
    swordShield: swordShieldFBX?.animations?.[0] ? mixer.clipAction(swordShieldFBX.animations[0]) : null
  };

  [actions.bigHit, actions.mmaKick, actions.mutantPunch, actions.swordShield].forEach(a => {
    if (a) {
      a.setLoop(THREE.LoopOnce, 0);
      a.clampWhenFinished = true;
    }
  });

  dumpActionsDebug();

  mixer.addEventListener('finished', (e) => {
    try { if (activeAction && e.action === activeAction) activeAction = null; } catch { }
  });

  // Zombie pose
  if (zombieIdle && (zombieIdle.animations?.length || zombieIdle.children?.length)) {
    zombieModel = zombieIdle; zombieModel.visible = false; scene.add(zombieModel);
    if (zombieIdle.animations?.[0]) {
      zombieMixer = new THREE.AnimationMixer(zombieModel);
      zombieClip = zombieMixer.clipAction(zombieIdle.animations[0]);
      zombieClip.play();
      zombieMixer.setTime(0);
      zombieMixer.update(0);
    }
    boneMap = buildBoneMap(player, zombieModel);
    if (actions.idle) { try { actions.idle.stop(); } catch { } }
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

  // create damage overlay once
  createDamageOverlay();

  // show intro + instrucciones (mostrará introMusic)
  showIntroThenInstructions({ forcePlayOnClose: true });

  // Eventos
  window.addEventListener('resize', onResize);
  document.addEventListener('keydown', handleKeyDown, { passive: false });
  document.addEventListener('keyup', (e) => (keyStates[e.code] = false));
  const canvas = renderer.domElement;
  canvas.addEventListener('click', () => {
    // Gesture: intentar arrancar BGM/intro (si corresponde)
    tryStartBgm();
    tryStartIntro(); // si intro está cargado, intenta reproducir (si el usuario hizo click)
    try { canvas.requestPointerLock(); } catch {}
  });
  document.addEventListener('mousemove', handleMouseMove);

  // Pausa / botones
  const pauseMenu = document.getElementById('pauseMenu');
  const pauseBtn = document.getElementById('pauseBtn');
  const resumeBtn = document.getElementById('resumeBtn');
  const restartBtnPause = document.querySelector('#pauseMenu #restartBtn');
  const exitBtn = document.getElementById('exitBtn');
  const exitGameBtn = document.getElementById('exitGameBtn');
  pauseBtn?.addEventListener('click', () => { if (gameState === 'playing') { gameState = 'paused'; pauseMenu.style.display = 'grid'; try { bgMusic?.setVolume(0.15); } catch { } } });
  resumeBtn?.addEventListener('click', () => { gameState = 'playing'; pauseMenu.style.display = 'none'; try { bgMusic?.setVolume(0.25); } catch { } });
  restartBtnPause?.addEventListener('click', () => { pauseMenu.style.display = 'none'; restartGame(); });

  // "Salir" abre instrucciones (intro) en vez de recargar
  exitBtn?.addEventListener('click', () => showIntroThenInstructions({ forcePlayOnClose: false }));
  exitGameBtn?.addEventListener('click', () => showIntroThenInstructions({ forcePlayOnClose: false }));

  const restartBtnGO = document.querySelector('#game-over #restartBtn');
  restartBtnGO?.addEventListener('click', restartGame);
  $restart?.addEventListener('click', restartGame);

  document.addEventListener('keydown', (e) => {
    if (e.code === 'KeyP') {
      if (gameState === 'playing') { gameState = 'paused'; pauseMenu?.style && (pauseMenu.style.display = 'grid'); try { bgMusic?.setVolume(0.15); } catch { } }
      else { gameState = 'playing'; pauseMenu?.style && (pauseMenu.style.display = 'none'); try { bgMusic?.setVolume(0.25); } catch { } }
    }
    // emergency recenter
    if (e.code === 'KeyZ') { try { recenterCamera(); } catch (err) { console.warn('No se pudo recentrar cámara:', err); } }
  });

  // record initial room pos
  lastRoomPos = player.position.clone();

  animate();
}

// ---------- Utilidades ----------
async function safeLoad(loader, path) { try { return await loader.loadAsync(path); } catch { console.warn('⚠ No se pudo cargar:', path); return { animations: [], children: [] }; } }

function makeGlowTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const ctx = c.getContext('2d');
  const g = ctx.createRadialGradient(size / 2, size / 2, 0, size / 2, size / 2, size / 2);
  g.addColorStop(0, 'rgba(255,180,50,1)'); g.addColorStop(0.5, 'rgba(255,80,0,0.5)'); g.addColorStop(1, 'rgba(255,80,0,0)');
  ctx.fillStyle = g; ctx.fillRect(0, 0, size, size);
  return new THREE.CanvasTexture(c);
}
function makeHeartTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size; const ctx = c.getContext('2d');
  ctx.fillStyle = 'transparent'; ctx.fillRect(0, 0, size, size); ctx.fillStyle = '#ff4d6d';
  ctx.beginPath(); ctx.moveTo(size / 2, size * 0.85); ctx.bezierCurveTo(size * 0.1, size * 0.6, 0, size * 0.35, size * 0.25, size * 0.17);
  ctx.bezierCurveTo(size * 0.45, size * 0.02, size * 0.6, size * 0.12, size / 2, size * 0.3);
  ctx.bezierCurveTo(size * 0.4, size * 0.12, size * 0.55, size * 0.02, size * 0.75, size * 0.17);
  ctx.bezierCurveTo(size, size * 0.35, size * 0.9, size * 0.6, size / 2, size * 0.85); ctx.fill();
  return new THREE.CanvasTexture(c);
}
function makeDiamondTexture(size = 64) {
  const c = document.createElement('canvas'); c.width = c.height = size; const ctx = c.getContext('2d');
  ctx.clearRect(0, 0, size, size); const g = ctx.createLinearGradient(0, 0, size, size);
  g.addColorStop(0, '#a6f0ff'); g.addColorStop(0.5, '#66d9ff'); g.addColorStop(1, '#0ab7ff');
  ctx.fillStyle = g; ctx.beginPath(); ctx.moveTo(size / 2, size * 0.05); ctx.lineTo(size * 0.9, size / 2); ctx.lineTo(size / 2, size * 0.95);
  ctx.lineTo(size * 0.1, size / 2); ctx.closePath(); ctx.fill();
  ctx.fillStyle = 'rgba(255,255,255,0.35)'; ctx.beginPath(); ctx.moveTo(size / 2, size * 0.12); ctx.lineTo(size * 0.72, size / 2);
  ctx.lineTo(size / 2, size * 0.88); ctx.closePath(); ctx.fill();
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
  boneMap.forEach((src, dst) => { dst.quaternion.copy(src.quaternion); dst.position.copy(src.position); dst.updateMatrix(); });
  player.updateMatrixWorld(true);
  player.traverse(o => { if (o.isSkinnedMesh) { o.skeleton.bones.forEach(b => b.updateMatrixWorld(true)); o.updateMatrixWorld(true); } });
}

// ======================================================
// NIVELES + HUD
// ======================================================
function setupLevel(lvl, resetPlayer = false) {
  // Si estoy pasando de un nivel a otro (no es reinicio de partida),
  // acumulo el score del nivel que ACABO de terminar.
  if (!resetPlayer && typeof level === 'number' && level >= 1 && level <= 10) {
    levelScores[level] = score;
    totalScoreRun += score;
  }

  // Aseguro rango 1..10
  level = Math.min(Math.max(1, lvl), 10);

  // Reinicio el score visible porque empieza un nivel nuevo
  score = 0;

  // Tu lógica normal de tiempo, spawners, HUD, etc...
  timeLeft = levels[level - 1].time;

  resetAllFires?.();
  resetAllPickups?.();

  spawnFires?.(levels[level - 1].fireCount);

  // Si generas otros ítems, déjalos como estaban…
  // ...

  updateHUD?.();

  // Sonidito de subir nivel (si NO es reinicio de partida)
  if (!resetPlayer) { try { sfxLevelUp?.buffer && sfxLevelUp.play(); } catch {} }

  flashLevelUp?.(level);
}

function tryLevelUp() {
  // Total acumulado de la partida (niveles previos + nivel actual)
  const grandTotal = totalScoreRun + score;

  // Meta acumulada: 200 * nivel (200, 400, ..., 2000)
  const target = 200 * level;

  // Subir de 1..9 a 10
  if (grandTotal >= target && level < 10) {
    // ¡OJO! resetPlayer = false para que se sumen los puntos del nivel que terminas
    setupLevel(level + 1, false);
    try { sfxLevelUp?.buffer && sfxLevelUp.play(); } catch {}
    flashLevelUp(level);
    return;
  }

  // En nivel 10: si ya alcanzaste 2000 acumulados → victoria
  if (level === 10 && grandTotal >= target) {
    showVictory();
  }
}



function flashLevelUp(lv) {
  try {
    const note = document.createElement('div');
    note.textContent = `— NIVEL ${lv} —`;
    Object.assign(note.style, {
      position: 'fixed',
      left: '50%',
      top: '50%',
      transform: 'translate(-50%,-50%)',
      padding: '18px 24px',
      background: 'linear-gradient(90deg,#0b2233,#124a6a)',
      color: '#fff',
      border: '2px solid rgba(255,255,255,0.08)',
      borderRadius: '14px',
      fontFamily: 'Rajdhani, sans-serif',
      zIndex: 99999,
      fontSize: '34px',
      fontWeight: 800,
      letterSpacing: '1.4px',
      textAlign: 'center',
      boxShadow: '0 12px 40px rgba(0,60,120,0.35)'
    });
    document.body.appendChild(note);
    setTimeout(() => note.remove(), 5000); // dura 5 segundos
    if (typeof $levelLabel !== 'undefined' && $levelLabel) $levelLabel.textContent = level;
  } catch (e) { console.warn('flashLevelUp error', e); }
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
    // reducir ligeramente probabilidad de diamantes para que no aparezcan tantos
    const dProb = levels[level - 1].diamondProb * 0.6;
    const dLimit = levels[level - 1].diamondLimit;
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
    const levelDP = levels[level - 1].diamondProb;
    // spawn diamond less often when spawning fires
    const p = Math.min(0.45, levelDP * 0.8);
    const dLimit = levels[level - 1].diamondLimit;
    if (diamonds.length < dLimit && Math.random() < p) spawnDiamondNearPlayer(true);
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

  const f = { mesh, trail, trailPos: trailPositions, trailGeom, clock: 0, vy: 0, state: 'falling', hitT: 0, landT: 0, floorY };
  mesh.lookAt(camera.position);
  fires.push(f);
  scene.add(mesh, trail);
}

function respawnFire(f) {
  f.state = 'falling'; f.hitT = 0; f.landT = 0;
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
  f.vy = 0; f.floorY = floorY; f.clock = 0;
}

function updateFireTrail(fire) {
  const arr = fire.trailPos;
  for (let i = arr.length - 3; i >= 3; i--) arr[i] = arr[i - 3];
  arr[0] = fire.mesh.position.x; arr[1] = fire.mesh.position.y; arr[2] = fire.mesh.position.z;
  fire.trailGeom.attributes.position.needsUpdate = true;
}

// ======================================================
// HEART
// ======================================================
function spawnHeartNearPlayer() {
  const pos = samplePositionInRoom(player.position, 3, 10);
  const a = Math.random() * Math.PI * 2; const r = 1.0 + Math.random() * 2.5;
  const x = pos.x + Math.cos(a) * r; const z = pos.z + Math.sin(a) * r;
  const floorY = raycastFloorAt(x, z, 120) ?? pos.y - 1.0;
  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(0.9, 0.9), new THREE.MeshBasicMaterial({ map: heartTex, transparent: true, depthWrite: false }));
  mesh.position.set(x, floorY + 0.9, z); mesh.lookAt(camera.position); heartMesh = mesh; scene.add(heartMesh);
}

function checkHeartPickup() {
  if (!heartMesh) return;
  const d = player.position.distanceTo(heartMesh.position);
  if (d < 1.3) {
    lives = Math.min(9, lives + 1);
    try { scene.remove(heartMesh); } catch { }
    heartMesh = null;
    updateHUD();
    try { if (sfxPickup?.buffer) sfxPickup.play(); } catch { }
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

  const mat = new THREE.MeshBasicMaterial({ map: diamondTex || makeDiamondTexture(64), transparent: true, depthWrite: false, side: THREE.DoubleSide });
  mat.depthTest = true; mat.alphaTest = 0.01;

  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(1.0, 1.0), mat);
  mesh.position.set(x, asFalling ? spawnHeight : (floorY + 0.9), z);
  mesh.lookAt(camera.position);
  mesh.scale.set(0.85, 0.85, 0.85);
  mesh.frustumCulled = false;

  const initialVy = asFalling ? (-2.0 - Math.random() * 3.0) : 0;

  const d = { mesh, clock: 0, vy: initialVy, state: asFalling ? 'falling' : 'normal', landT: 0, floorY };
  diamonds.push(d);
  scene.add(mesh);
}

function spawnDiamondReward() {
  const dLimit = levels[level - 1].diamondLimit;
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
      if (d.mesh.position.y > player.position.y + 25) { d.vy = Math.min(d.vy, -8); }
      if (d.floorY !== null && d.mesh.position.y <= (d.floorY + 0.9)) {
        d.mesh.position.y = d.floorY + 0.9; d.state = 'landed'; d.landT = 0; d.mesh.scale.set(0.35, 0.35, 0.35);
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
      // efecto visual y buff
      spawnPickupEffect(d.mesh.position, 'diamond');
      applyDiamondBuff();
      try { scene.remove(d.mesh); } catch { }
      diamonds.splice(i, 1);
      try { if (sfxPickup?.buffer) sfxPickup.play(); } catch { }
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

  // JUMP BUFFER: registrar petición con timestamp
  if (e.code === 'Space' || e.code === 'KeyX') {
    jumpRequestTime = performance.now();

    // Intentar salto inmediato si estamos en suelo (feedback instantáneo)
    if (playerOnFloor || (performance.now() - lastOnFloorMs) < 160) {
      verticalVelocity = JUMP_VEL;
      playerOnFloor = false;
      keyStates['Space'] = false;
      keyStates['KeyX'] = false;
      jumpRequestTime = 0;
    }
  }

  // Mapeo flechas -> animaciones
  if (e.code === 'ArrowLeft') doAttack('bigHit');
  if (e.code === 'ArrowRight') doAttack('mmaKick');
  if (e.code === 'ArrowUp') doAttack('mutantPunch');
  if (e.code === 'ArrowDown') doAttack('swordShield');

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
  const p = new THREE.Points(g, m);
  scene.add(p);
  setTimeout(() => scene.remove(p), 420);
}


function doAttack(actionName) {
  // Acción visual
  const a = (typeof actions !== 'undefined') ? actions[actionName] : null;
  if (!a) {
    console.warn(`[ATTACK] acción "${actionName}" NO encontrada.`);
  } else {
    try { a.timeScale = 1.6; } catch (e) { /* ignore */ }
    try { a.reset().play(); } catch (e) { /* ignore */ }
    activeAction = a;
    lastActionMs = performance.now();
  }

  // Hit detection inmediato: aumentar alcance y priorizar enemigos en frente
  try {
    const ATTACK_RANGE = 2.2; // alcance de ataque aumentado
    const FORWARD_DOT_MIN = 0.0; // 0 = cualquier dirección, aumenta para restringir a frente
    // calcular forward a partir de camYaw
    const forward = new THREE.Vector3(Math.sin(camYaw), 0, Math.cos(camYaw)).normalize();
    let target = null;
    let bestD = Infinity;

    for (const f of fires) {
      if (!f || !f.mesh) continue;
      if (f.state === 'hit') continue; // ya golpeado
      const dvec = new THREE.Vector3().subVectors(f.mesh.position, player.position);
      const d = dvec.length();
      if (d > ATTACK_RANGE) continue;
      // opcional: priorizar delante del jugador
      const dirTo = dvec.clone().normalize();
      const dot = forward.dot(dirTo);
      if (dot < FORWARD_DOT_MIN) continue;
      if (d < bestD) { bestD = d; target = f; }
    }

    if (target) {
      target.state = 'hit';
      target.hitT = 0;
      try { if (sfxFireBreak?.buffer) sfxFireBreak.play(); } catch (e) { }
      spawnHitBurst(target.mesh.position);
      score += FIRE_HIT_SCORE;
      comboCount++; comboTimer = COMBO_WINDOW; updateHUD();
      if (comboCount >= COMBO_TARGET) {
        comboCount = 0; comboTimer = 0; spawnDiamondReward(); flashComboReward();
      }
      // Prevent the fire from damaging player this frame by moving it slightly back (safe-guard)
      try {
        target.mesh.position.add(new THREE.Vector3((player.position.x - target.mesh.position.x) * -0.01, 0.04, (player.position.z - target.mesh.position.z) * -0.01));
      } catch (e) {}
    }
  } catch (e) { console.warn('doAttack hit detection error', e); }
}



function flashComboReward() {
  const n = document.createElement('div'); n.textContent = 'COMBO! Diamante!';
  Object.assign(n.style, { position: 'fixed', left: '50%', top: '14%', transform: 'translate(-50%,-50%)', padding: '8px 14px', background: 'rgba(0,0,0,0.75)', color: '#ffd', borderRadius: '8px', fontFamily: 'monospace', zIndex: 9999, fontSize: '20px' });
  document.body.appendChild(n); setTimeout(() => n.remove(), 1200);
}

// ======================================================
// GAME FLOW
// ======================================================
function showVictory() {
  gameState = 'ended';
  clearInterval?.(timerInterval);
  stopSpawnerTick?.();

  // Pausar BGM para que destaque la victoria
  try { bgMusic?.pause?.(); } catch {}

  // Puntos del nivel 10 (lo que esté visible)
  const levelScore = Math.max(0, score);

  // Total de la partida = lo acumulado de niveles anteriores + este nivel
  const grandTotal = totalScoreRun + levelScore;

  // Sonido de victoria
  try { sfxVictory?.buffer && sfxVictory.play(); } catch {}

  // Letrero + puntajes
  const go = document.getElementById('game-over');
  const textEl = document.getElementById('game-over-text');
  if (textEl) {
    textEl.innerHTML = `
      <div style="font-size:18px; font-weight:900;">🎉 ¡Felicidades! Has completado TODOS los niveles</div>
      <div style="margin-top:8px; line-height:1.5">
        <div>⭐ <b>Puntos de este nivel:</b> ${levelScore}</div>
        <div>🏅 <b>Puntaje total de la partida:</b> ${grandTotal}</div>
      </div>
    `;
  }

  // Si usas #final-score en otro lado, lo dejo con el total de la partida
  try { $final && ($final.textContent = grandTotal); } catch {}

  if (go) go.style.display = 'block';

  // Botones "Volver a jugar" y "Salir"
  ensureGameOverButtons?.('victory');
}


function endGame(msg) {
  gameState = 'ended';
  clearInterval(timerInterval);
  stopSpawnerTick();
  $final.textContent = score;
  document.getElementById('game-over-text').textContent = msg;
  $gameOver.style.display = 'block';
  try { bgMusic?.setVolume(0.12); } catch { }
  try { if (sfxGameOver?.buffer) sfxGameOver.play(); } catch { }
}

function ensureGameOverButtons() {
  try {
    const go = document.getElementById('game-over');
    if (!go) return;
    const oldButtons = go.querySelectorAll('button');
    oldButtons.forEach(b => b.remove());
    let btnWrap = go.querySelector('.game-over-buttons');
    if (!btnWrap) {
      btnWrap = document.createElement('div');
      btnWrap.className = 'game-over-buttons';
      Object.assign(btnWrap.style, { display: 'flex', gap: '12px', justifyContent: 'center', marginTop: '16px', alignItems: 'center' });
      go.appendChild(btnWrap);
    } else { btnWrap.innerHTML = ''; }

    const r = document.createElement('button');
    r.id = 'restartBtn';
    r.textContent = 'Reiniciar';
    Object.assign(r.style, { padding: '10px 16px', borderRadius: '8px', cursor: 'pointer', background: '#1e90ff', color: '#fff', border: 'none', fontWeight: 700 });
    r.addEventListener('click', () => { try { restartGame(); } catch (err) { console.warn('Error al reiniciar:', err); } });
    btnWrap.appendChild(r);

    const ex = document.createElement('button');
    ex.textContent = 'Salir';
    Object.assign(ex.style, { padding: '10px 16px', borderRadius: '8px', cursor: 'pointer', background: '#ff6b6b', color: '#fff', border: 'none', fontWeight: 700 });
    ex.addEventListener('click', () => {
      try {
        const go = document.getElementById('game-over');
        if (go) go.style.display = 'none';
        clearInterval(timerInterval);
        stopSpawnerTick();
        bgMusic?.pause?.();
        gameState = 'paused';
      } catch (e) { console.warn('Error en botón Salir:', e); }
      try { showIntroThenInstructions({ forcePlayOnClose: false }); } catch (err) { console.warn('No se pudo abrir instrucciones:', err); }
    });
    btnWrap.appendChild(ex);
  } catch (err) { console.warn('ensureGameOverButtons error:', err); }
}

function restartGame() {
  lives = 5;
  score = 0;
  totalScoreRun = 0;                // <-- limpiar acumulador interno
  levelScores.fill(0);              // <-- limpiar historial de niveles

  timeLeft = levels[0].time;
  level = 1;

  diamondsCollected = 0;
  diamondsValueTotal = 0;

  updateHUD?.();

  snapPlayerToFloor?.(new THREE.Vector3(0, 50, 0));
  moving = false;
  activeAction = null;

  resetAllFires?.();
  resetAllPickups?.();

  setupLevel(1, true);              // <-- resetPlayer = true
  clearInterval?.(timerInterval);
  stopSpawnerTick?.();

  try { $gameOver.style.display = 'none'; } catch {}
  const pauseMenu = document.getElementById('pauseMenu');
  if (pauseMenu) pauseMenu.style.display = 'none';

  gameState = 'playing';
  try { bgMusic?.setVolume?.(0.25); bgMusic?.play?.(); } catch {}
  startTimer?.();
  startSpawnerTick?.();
  showTinyTip?.('Partida reiniciada', 1300);
}

// ======================================================
// MOVIMIENTO + FÍSICAS (MEJORADAS)
// ======================================================
function onRoomChanged() {
  try {
    spawnFires(2);
    ensureLocalFires(3, 14);
    const extra = Math.random() < 0.6 ? 1 : 2;
    for (let i = 0; i < extra; i++) spawnDiamondNearPlayer(true);
  } catch (err) { console.warn('onRoomChanged error:', err); }
}

function updatePlayerPhysics(dt) {
  // actualizar buff de velocidad
  if (speedBuffT > 0) {
    speedBuffT = Math.max(0, speedBuffT - dt);
    speedMultiplier = (speedBuffT > 0) ? SPEED_BUFF_MULT : 1.0;
  } else {
    speedMultiplier = 1.0;
  }
  SPEED = BASE_SPEED * speedMultiplier;

  // player scale pulse (pickup animation)
  if (playerPulseT > 0) {
    playerPulseT = Math.max(0, playerPulseT - dt);
    const tt = 1 - (playerPulseT / playerPulseDur);
    const s = playerPulseFrom + (playerPulseTo - playerPulseFrom) * (1 - Math.pow(1 - tt, 3));
    player.scale.set(basePlayerScale.x * s, basePlayerScale.y * s, basePlayerScale.z * s);
    if (playerPulseT === 0) {
      // volver a escala base
      player.scale.set(basePlayerScale.x, basePlayerScale.y, basePlayerScale.z);
    }
  }

  const steps = Math.max(1, Math.ceil(dt / STEP_MAX));
  const step = dt / steps;
  for (let i = 0; i < steps; i++) {
    const forward = new THREE.Vector3(Math.sin(camYaw), 0, Math.cos(camYaw));
    const right = new THREE.Vector3(forward.z, 0, -forward.x);
    let wishdir = new THREE.Vector3();
    if (keyStates['KeyW']) wishdir.add(forward);
    if (keyStates['KeyS']) wishdir.sub(forward);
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
        try { if (!actions.run.isRunning || !actions.run.isRunning()) actions.run.reset().play(); } catch { try { actions.run.reset().play(); } catch { } }
        activeAction = actions.run;
      }
    } else {
      if (actions.run && activeAction === actions.run) { try { actions.run.stop(); } catch { } activeAction = null; }
      const now = performance.now();
      const cooling = (now - lastActionMs) < 350;
      if (!cooling && !activeAction) applyZombiePose();
    }

    const wasOnFloor = playerOnFloor;
    verticalVelocity -= GRAVITY * step;
    if (!(wasOnFloor && verticalVelocity <= 0)) {
      playerCollider.translate(new THREE.Vector3(0, verticalVelocity * step, 0));
    }

    // Iterative collision resolution
    playerOnFloor = false;
    let iter = 0;
    let hit = worldOctree.capsuleIntersect(playerCollider);
    while (hit && iter < 4) {
      playerCollider.translate(hit.normal.multiplyScalar(hit.depth + 1e-4));
      if (hit.normal.y < -0.5) verticalVelocity = Math.min(verticalVelocity, 0);
      if (hit.normal.y > 0.5) {
        playerOnFloor = true;
        lastOnFloorMs = performance.now();
        verticalVelocity = Math.max(0, verticalVelocity);
      }
      iter++;
      hit = worldOctree.capsuleIntersect(playerCollider);
    }

    // JUMP: usar buffer + tecla
    const now2 = performance.now();
    const canCoyote = (now2 - lastOnFloorMs) < 150;
    const jumpRequested = (jumpRequestTime && (now2 - jumpRequestTime) <= JUMP_BUFFER_MS);
    if ((jumpRequested || keyStates['Space'] || keyStates['KeyX']) && (playerOnFloor || canCoyote)) {
      verticalVelocity = JUMP_VEL;
      playerOnFloor = false;
      jumpRequestTime = 0;
      keyStates['Space'] = false; keyStates['KeyX'] = false;
    }

    if (!moving && playerOnFloor) {
      playerCollider.start.x = prevStart.x; playerCollider.start.z = prevStart.z;
      playerCollider.end.x = prevEnd.x; playerCollider.end.z = prevEnd.z;
    }

    player.position.copy(playerCollider.start);
    player.position.y -= PLAYER_VISUAL_OFFSET;

    try {
      if (lastRoomPos && player.position.distanceTo(lastRoomPos) > ROOM_CHANGE_DIST) {
        lastRoomPos.copy(player.position);
        onRoomChanged();
      }
    } catch (err) { console.warn('room detect error:', err); }
  }
}

// ======================================================
// UPDATE FUEGOS + DIAMANTES + PICKUPS + COMBO timer
// ======================================================
function updateFires(dt) {
  const base = levels[level - 1].fireSpeed;
  const speed = base;
  const nowMs = performance.now();

  for (const f of fires) {
    f.clock += dt;
    if (f.state === 'falling') {
      f.vy -= FIRE_GRAVITY * dt;
      f.mesh.position.y += f.vy * dt;
      if (f.mesh.position.y <= (f.floorY + 0.9)) { f.mesh.position.y = f.floorY + 0.9; f.state = 'landed'; f.landT = 0; f.mesh.scale.set(0.2, 0.2, 0.2); }
      updateFireTrail(f); continue;
    }
    if (f.state === 'landed') {
      f.landT += dt; const t = Math.min(1, f.landT / LAND_ANIM_DURATION); const s = 0.8 + (1.0 - Math.pow(1 - t, 3)) * 0.6; f.mesh.scale.set(s, s, s); if (f.mesh.material) f.mesh.material.opacity = 0.6 + 0.4 * t; updateFireTrail(f); if (t >= 1) { f.state = 'normal'; f.mesh.scale.set(1, 1, 1); if (f.mesh.material) f.mesh.material.opacity = 1.0; } continue;
    }
    if (f.state === 'hit') {
      f.hitT += dt; const tt = Math.min(1, f.hitT / HIT_ANIM_DURATION); const scale = 1 + tt * 1.2; f.mesh.scale.set(scale, scale, scale); if (f.mesh.material) f.mesh.material.opacity = 1 - tt; if (f.trail && f.trail.material) f.trail.material.opacity = 1 - tt * 0.9; if (f.hitT >= HIT_ANIM_DURATION) { respawnFire(f); } else { updateFireTrail(f); } continue;
    }

    // Movimiento del fuego hacia el jugador
    const dir = new THREE.Vector3().subVectors(player.position, f.mesh.position).normalize();
    f.mesh.position.addScaledVector(dir, speed * dt);
    f.mesh.lookAt(camera.position);
    updateFireTrail(f);

    const dist = player.position.distanceTo(f.mesh.position);

    if (dist < 1.25) {
      // Determinar si el jugador está atacando (manteniendo o acción reciente)
      const ATTACK_IMMUNITY_MS = 700; // ventana (ms) en la que consideramos "atacando"
      const holdingAttackKey = keyStates['ArrowLeft'] || keyStates['ArrowRight'] || keyStates['ArrowUp'] || keyStates['ArrowDown'];
      const recentlyAttacked = (activeAction && (nowMs - lastActionMs) < ATTACK_IMMUNITY_MS);
      const isAttackingNow = holdingAttackKey || recentlyAttacked;

      if (isAttackingNow) {
        // Si atacas, rompe/elimina el fuego y reproduce el sonido correspondiente a atacar
        try {
          if (f.state !== 'hit') {
            f.state = 'hit';
            f.hitT = 0;
            spawnHitBurst(f.mesh.position);
            try { if (typeof sfxFireBreak !== 'undefined' && sfxFireBreak?.buffer) sfxFireBreak.play(); } catch {}
            // Recompensa por romper fuego
            if (typeof FIRE_HIT_SCORE !== 'undefined') score += FIRE_HIT_SCORE; else score += 15;
            comboCount++; comboTimer = COMBO_WINDOW; updateHUD();
            if (comboCount >= COMBO_TARGET) { comboCount = 0; comboTimer = 0; spawnDiamondReward(); flashComboReward(); }
          }
        } catch (e) { console.warn('Error aplicando golpe a fuego cercano:', e); }
      } else {
        // No atacas: aplicamos daño al jugador y reproducimos el sonido de impacto (hit)
        lives = Math.max(0, lives - 1);
        score = Math.max(0, score - 10);
        updateHUD();
        try { if (typeof sfxFireHit !== 'undefined' && sfxFireHit?.buffer) sfxFireHit.play(); } catch { }
        cameraShakeT = 0.25;
        triggerDamageFlash();
        pulsePlayerOnHit();
        respawnFire(f);
        if (lives === 0) { endGame('🔥 ¡Has sido consumido por el fuego!'); return; }
      }
    }

    // tiempo máximo reducido para respawn automático (no esperar demasiado)
    if (f.clock > 6.0) respawnFire(f);
  }

  updateDiamonds(dt);
  checkHeartPickup();
  checkDiamondPickup();

  if (comboTimer > 0) { comboTimer = Math.max(0, comboTimer - dt); if (comboTimer === 0) comboCount = 0; }
}

// ======================================================
// CÁMARA, LOOP, RESIZE (camera raycast to avoid clipping)
// ======================================================
function ensureCameraSanity(camPos, target) {
  if (!camPos || !isFinite(camPos.x) || Math.abs(camPos.x) > 1e5 || isNaN(camPos.y)) { recenterCamera(); return true; }
  const dist = camPos.distanceTo(target);
  if (!isFinite(dist) || dist > 120 || dist < 0.1) { recenterCamera(); return true; }
  return false;
}

function recenterCamera() {
  try {
    camYaw = 0; camPitch = 0; CAMERA_DISTANCE = Math.max(2.8, Math.min(6.0, CAMERA_DISTANCE));
    const dir = new THREE.Vector3(Math.cos(camPitch) * Math.sin(camYaw), Math.sin(camPitch), Math.cos(camPitch) * Math.cos(camYaw));
    const target = player.position.clone().add(new THREE.Vector3(0, CAMERA_HEIGHT, 0));
    const safeCam = target.clone().sub(dir.multiplyScalar(CAMERA_DISTANCE));
    camera.position.copy(safeCam);
    camera.lookAt(target);
    camera.position.lerp(safeCam, 1.0);
    console.info('Cámara recentrada');
  } catch (err) { console.warn('recenterCamera error:', err); }
}

function updateCamera(dt = 0) {
  const dir = new THREE.Vector3(Math.cos(camPitch) * Math.sin(camYaw), Math.sin(camPitch), Math.cos(camPitch) * Math.cos(camYaw));
  const target = player.position.clone().add(new THREE.Vector3(0, CAMERA_HEIGHT, 0));
  const desiredCamPos = target.clone().sub(dir.multiplyScalar(CAMERA_DISTANCE));

  if (ensureCameraSanity(desiredCamPos, target)) return;

  const rayDir = desiredCamPos.clone().sub(target).normalize();
  raycaster.set(target, rayDir);
  const hits = raycaster.intersectObject(envRootForRaycast, true);
  if (hits && hits.length > 0) {
    const first = hits[0];
    const distToHit = first.distance;
    const desiredDist = desiredCamPos.distanceTo(target);
    if (distToHit < desiredDist - 0.3) {
      const clampedDist = Math.max(0.6, distToHit - 0.25);
      const safeCam = target.clone().add(rayDir.multiplyScalar(clampedDist));
      if (!ensureCameraSanity(safeCam, target)) camera.position.lerp(safeCam, 0.5);
      camera.lookAt(target);
      return;
    }
  }

  const camPos = desiredCamPos.clone();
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
      if ((now - lastActionMs) >= 180 && !activeAction) { if (zombieMixer && zombieClip) { zombieMixer.setTime(0); } applyZombiePose(); }
    }
    updatePlayerPhysics(dt);
    updateFires(dt);
    tryLevelUp();
  }
  updateCamera(dt);
  renderer.render(scene, camera);
  requestAnimationFrame(animate);
}

function onResize() { camera.aspect = window.innerWidth / window.innerHeight; camera.updateProjectionMatrix(); renderer.setSize(window.innerWidth, window.innerHeight); }

// ======================================================
// helper functions small
// ======================================================
function resetAllFires() { for (const f of fires) { try { scene.remove(f.mesh, f.trail); } catch { } } fires.length = 0; }
function resetAllPickups() { if (heartMesh) { try { scene.remove(heartMesh); } catch { } heartMesh = null; } for (const d of diamonds) { try { scene.remove(d.mesh); } catch { } } diamonds.length = 0; }

// ======================================================
// INSTRUCCIONES PRE-JUEGO + intro music handling
// ======================================================
function addInstructionsButton() {
  const hudRight = document.querySelector('#hud-right'); if (!hudRight) return;
  if (hudRight.querySelector('.instr-btn')) return;
  const btn = document.createElement('button'); btn.className = 'instr-btn'; btn.textContent = 'ℹ️ Instrucciones';
  btn.style.fontWeight = '800'; btn.style.padding = '8px 12px'; btn.style.borderRadius = '8px';
  btn.style.background = 'linear-gradient(135deg,#1d4eff,#00a2ff)'; btn.style.color = '#fff'; btn.style.border = 'none';
  btn.style.cursor = 'pointer'; btn.style.fontSize = '14px';
  btn.addEventListener('click', () => { try { showIntroThenInstructions({ forcePlayOnClose: true }); } catch (err) { console.warn('No se pudo abrir modal:', err); } });
  hudRight.insertBefore(btn, hudRight.firstChild);
}

function showIntroThenInstructions(options = {}) {
  const { forcePlayOnClose = false } = options;
  const intro = document.createElement('div');
  Object.assign(intro.style, { position: 'fixed', inset: 0, display: 'grid', placeItems: 'center', background: 'linear-gradient(180deg, rgba(0,0,0,0.9), rgba(0,0,0,0.6))', zIndex: 999999, color: '#fff', fontFamily: 'Rajdhani, sans-serif' });
  const box = document.createElement('div');
  Object.assign(box.style, { padding: '30px 40px', borderRadius: '12px', textAlign: 'center', background: 'rgba(6,10,18,0.6)', backdropFilter: 'blur(4px)', boxShadow: '0 10px 40px rgba(0,0,0,0.6)' });
  const h = document.createElement('div'); h.textContent = 'Last Time';
  Object.assign(h.style, { fontSize: '38px', fontWeight: 900, color: '#66b7ff', marginBottom: '6px' });
  const sub = document.createElement('div'); sub.textContent = 'Prepara tus guantes. Las llamas acechan...';
  Object.assign(sub.style, { fontSize: '16px', opacity: 0.95 });
  box.appendChild(h); box.appendChild(sub); intro.appendChild(box); document.body.appendChild(intro);

  // start intro music when showing intro (try)
  tryStartIntro();

  setTimeout(() => { try { document.body.removeChild(intro); } catch { } showInstructionsModal({ forcePlayOnClose }); }, 900);
}

function showInstructionsModal(options = {}) {
  const { forcePlayOnClose = false } = options;
  const prevState = gameState;
  gameState = 'paused';
  try { if (bgMusic?.isPlaying) bgMusic.setVolume(0.12); } catch { }

  // show modal
  const overlay = document.createElement('div');
  Object.assign(overlay.style, { position: 'fixed', inset: 0, display: 'grid', placeItems: 'center', background: 'linear-gradient(180deg, rgba(2,6,12,0.85), rgba(0,0,0,0.85))', zIndex: 99999, padding: '28px' });
  const box = document.createElement('div');
  Object.assign(box.style, { width: 'min(920px, 96%)', borderRadius: '14px', background: 'linear-gradient(180deg, rgba(8,12,22,0.98), rgba(12,18,34,0.98))', padding: '22px', color: '#fff', boxShadow: '0 20px 60px rgba(0,120,255,0.12)', transform: 'translateY(8px)', overflow: 'hidden', fontFamily: 'Rajdhani, sans-serif' });

  const header = document.createElement('div');
  header.style.display = 'flex'; header.style.justifyContent = 'space-between'; header.style.alignItems = 'center'; header.style.gap = '12px';

  const titleWrap = document.createElement('div'); titleWrap.style.display = 'flex'; titleWrap.style.flexDirection = 'column';
  const title = document.createElement('div'); title.style.fontSize = '26px'; title.style.fontWeight = '900'; title.style.color = '#66b7ff'; title.style.letterSpacing = '0.6px'; title.textContent = '';
  const subtitle = document.createElement('div'); subtitle.style.fontSize = '13px'; subtitle.style.opacity = '0.9'; subtitle.textContent = 'Tu misión: Sobrevive, rompe fuegos y colecciona diamantes.';
  titleWrap.appendChild(title); titleWrap.appendChild(subtitle);

  const btns = document.createElement('div'); btns.style.display = 'flex'; btns.style.gap = '8px'; btns.style.alignItems = 'center';
  const bigPlay = document.createElement('button'); bigPlay.textContent = '▶ JUGAR';
  Object.assign(bigPlay.style, { padding: '12px 18px', background: 'linear-gradient(90deg,#17c964,#00c27a)', color: '#021', border: 'none', borderRadius: '10px', fontWeight: 900, cursor: 'pointer', boxShadow: '0 8px 30px rgba(23,194,100,0.18)', fontSize: '15px' });

  btns.appendChild(bigPlay);
  header.appendChild(titleWrap);
  header.appendChild(btns);

  const content = document.createElement('div');
  content.style.display = 'grid'; content.style.gridTemplateColumns = '1fr 320px'; content.style.gap = '18px'; content.style.marginTop = '16px'; content.style.alignItems = 'start';

  const left = document.createElement('div'); left.style.fontSize = '15px'; left.style.lineHeight = '1.45'; left.style.color = '#e8f6ff';
  const paragraphs = [
    "⚔️ ¡Bienvenido a LAST TIME — CONTRATIEMPO! ⚔️",
    "Un roguelite frenético dentro de una casa embrujada: los fuegos aparecen y te persiguen. ¡Rompe fuegos, suma puntos y sobrevive!",
    "Controles: WASD para moverte, SPACE para saltar.",
    "Ademas usa las flechas para ataques: ↑ espada, ↓ escudo, ← golpe, → esquiva.",
    "Consejo: coordina ataques y movimiento, recoge corazones para recuperar vidas y usa el entorno a tu favor."
  ];

  const typedContainer = document.createElement('div'); typedContainer.style.minHeight = '140px';
  typedContainer.style.padding = '8px 10px'; typedContainer.style.background = 'linear-gradient(180deg, rgba(255,255,255,0.02), rgba(255,255,255,0.01))';
  typedContainer.style.borderRadius = '10px'; typedContainer.style.border = '1px solid rgba(255,255,255,0.03)';
  typedContainer.style.overflow = 'hidden'; typedContainer.style.boxShadow = 'inset 0 1px 0 rgba(255,255,255,0.02)';
  left.appendChild(typedContainer);

  const right = document.createElement('div');
  right.style.background = 'linear-gradient(180deg, rgba(255,255,255,0.02), rgba(255,255,255,0.01))'; right.style.borderRadius = '10px'; right.style.padding = '12px';
  right.style.border = '1px solid rgba(255,255,255,0.03)'; right.style.boxShadow = 'inset 0 1px 0 rgba(255,255,255,0.02)'; right.style.display = 'flex';
  right.style.flexDirection = 'column'; right.style.gap = '10px'; right.style.justifyContent = 'center';

  const quickTitle = document.createElement('div'); quickTitle.style.fontWeight = 900; quickTitle.style.color = '#ffd'; quickTitle.textContent = 'Recompensas';
  const row1 = document.createElement('div'); row1.style.display = 'flex'; row1.style.justifyContent = 'space-between'; row1.innerHTML = `<div>🔥 Fuego roto</div><div style="font-weight:900">+${FIRE_HIT_SCORE} pts</div>`;
  const row2 = document.createElement('div'); row2.style.display = 'flex'; row2.style.justifyContent = 'space-between'; row2.innerHTML = `<div>💎 Diamante</div><div style="font-weight:900">+${DIAMOND_SCORE} pts</div>`;
  const row3 = document.createElement('div'); row3.style.display = 'flex'; row3.style.justifyContent = 'space-between'; row3.innerHTML = `<div>❤️ Corazón</div><div style="font-weight:900">Tienes 5 vidas</div>`;
  right.appendChild(quickTitle); right.appendChild(row1); right.appendChild(row2); right.appendChild(row3);

  content.appendChild(left); content.appendChild(right);

  const footer = document.createElement('div'); footer.style.marginTop = '14px'; footer.style.display = 'flex'; footer.style.justifyContent = 'space-between'; footer.style.alignItems = 'center'; footer.style.gap = '12px';
  const footText = document.createElement('div'); footText.style.opacity = '0.8'; footText.textContent = 'Pulsa JUGAR para empezar. ¡Buena suerte!';
  footer.appendChild(footText);

  box.appendChild(header); box.appendChild(content); box.appendChild(footer); overlay.appendChild(box); document.body.appendChild(overlay);

  try { document.exitPointerLock?.(); } catch { }

  const fullTitle = 'Last Time - Contra Tiempo';
  typeText(title, fullTitle, 26, () => {
    let idx = 0;
    const nextParagraph = () => {
      if (idx >= paragraphs.length) return;
      const p = document.createElement('div'); p.style.marginBottom = '10px'; p.style.opacity = '0.98';
      typedContainer.appendChild(p);
      typeText(p, paragraphs[idx], 18, () => { idx++; setTimeout(nextParagraph, 340); });
    };
    setTimeout(nextParagraph, 260);
  });

  // === Iniciar juego desde el menú de instrucciones ===
  function startGameFromModal() {
    try { document.body.removeChild(overlay); } catch { }

    // Parar intro y arrancar bgm
    stopIntro();
    tryStartBgm();

    // Reiniciar la partida completamente
    restartGame();

    // Forzar foco en el canvas para capturar teclado/mouse
    try { const canvas = document.querySelector('canvas'); canvas?.requestPointerLock?.(); canvas?.focus?.(); } catch { }

    showTinyTip('¡Que comience Last Time!', 1600);
  }

  bigPlay.addEventListener('click', startGameFromModal);
// Also allow starting with Enter while modal is open
function __onModalKeyDown_start(e){ if(e.code==='Enter'){ e.preventDefault(); startGameFromModal(); }}
document.addEventListener('keydown', __onModalKeyDown_start);

}

function showTinyTip(text, ms = 1200) {
  const n = document.createElement('div'); n.textContent = text;
  Object.assign(n.style, { position: 'fixed', left: '50%', top: '12%', transform: 'translateX(-50%)', zIndex: 99999, padding: '8px 14px', borderRadius: '10px', background: 'linear-gradient(90deg,#071226,#18335a)', color: '#fff', fontWeight: 900, boxShadow: '0 10px 40px rgba(0,0,0,0.5)' });
  document.body.appendChild(n); setTimeout(() => n.remove(), ms);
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

window.setDiamondTextureFromUrl = function (url) { const loader = new THREE.TextureLoader(); loader.load(url, (t) => { diamondTex = t; }, undefined, () => console.warn('No se pudo cargar diamond texture en', url)); };

// ======================================================
// AUDIO HELPERS (BGM & INTRO start respecting user gesture)
// ======================================================
function tryStartBgm() {
  try {
    if (!bgMusic || !bgMusic.buffer) return;
    const ctx = listener.context;
    if (ctx && ctx.state === 'suspended') {
      ctx.resume().then(() => { try { bgMusic.play(); } catch (e) { } });
    } else {
      try { bgMusic.play(); } catch (e) { }
    }
  } catch (err) { console.warn('tryStartBgm error:', err); }
}
function tryStartIntro() {
  try {
    if (!introMusic || !introMusic.buffer) return;
    const ctx = listener.context;
    if (ctx && ctx.state === 'suspended') {
      ctx.resume().then(() => { try { introMusic.play(); } catch (e) { } });
    } else {
      try { introMusic.play(); } catch (e) { }
    }
  } catch (err) { console.warn('tryStartIntro error:', err); }
}
function stopIntro() {
  try { introMusic?.stop?.(); } catch (e) { /* no pasa nada */ }
}

// ======================================================
// PICKUP & DAMAGE VISUALS
// ======================================================
function spawnPickupEffect(pos, type = 'diamond') {
  // simple particle burst (blue-ish)
  const N = 18;
  const g = new THREE.BufferGeometry();
  const pts = new Float32Array(N * 3);
  for (let i = 0; i < N; i++) {
    const v = new THREE.Vector3().randomDirection().multiplyScalar(0.6 + Math.random() * 0.7);
    pts[i * 3] = pos.x + v.x; pts[i * 3 + 1] = pos.y + v.y; pts[i * 3 + 2] = pos.z + v.z;
  }
  g.setAttribute('position', new THREE.BufferAttribute(pts, 3));
  const mat = new THREE.PointsMaterial({ map: glowTexture, size: 0.28, transparent: true, depthWrite: false });
  const ps = new THREE.Points(g, mat);
  scene.add(ps);
  setTimeout(() => { try { scene.remove(ps); } catch { } }, 700);
  // quick player pulse
  startPlayerPulse();
}


function applyDiamondBuff() {
  try {
    // Aumenta la velocidad del jugador temporalmente para que WASD sea mucho más rápido
    if (typeof speedMultiplier === 'undefined') window.speedMultiplier = 1.0;
    if (typeof speedBuffT === 'undefined') window.speedBuffT = 0;
    window.speedMultiplier = 2.2;
    window.speedBuffT = 8.0; // segundos
    // Si tienes una UI que muestra buff, aquí podrías activarla
  } catch (e) { console.warn('applyDiamondBuff error', e); }
}


function startPlayerPulse() {
  playerPulseT = playerPulseDur;
  playerPulseFrom = 1.0; playerPulseTo = 1.28;
}

// Player hit pulse
function pulsePlayerOnHit() {
  // pequeño decremento y vuelta
  const prev = { x: player.scale.x, y: player.scale.y, z: player.scale.z };
  player.scale.set(prev.x * 0.94, prev.y * 0.94, prev.z * 0.94);
  setTimeout(() => {
    player.scale.set(prev.x, prev.y, prev.z);
  }, 160);
}

// Damage flash overlay
function createDamageOverlay() {
  damageOverlay = document.createElement('div');
  Object.assign(damageOverlay.style, { position: 'fixed', inset: 0, pointerEvents: 'none', background: 'rgba(0,0,0,0)', transition: 'background 0.38s ease-out', zIndex: 99990 });
  document.body.appendChild(damageOverlay);
}
function triggerDamageFlash() {
  if (!damageOverlay) createDamageOverlay();
  damageOverlay.style.background = 'rgba(200,20,20,0.35)';
  setTimeout(() => {
    if (damageOverlay) damageOverlay.style.background = 'rgba(0,0,0,0)';
  }, 220);
}




