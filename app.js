/**
 * FitLog PWA - Step 2 Main Script
 * Handles LocalStorage data management, UI tab switching, date navigation,
 * calorie/macro calculation, food log CRUD, daily repeat auto-logging,
 * OFF/USDA food search with country filter, barcode scanner with camera lifecycle,
 * Custom Meal / Recipe Builder, and JSON import/export backup.
 */

const STORAGE_KEY = 'fitlog_data_v1';
const ACTIVE_WORKOUT_STORAGE_KEY = 'fitlog_active_workout_v1';

// Default App State Structure
const defaultData = {
  user: {
    name: 'Jason'
  },
  profile: {
    avatarDataUrl: '',
    currentWeightLbs: null
  },
  weightLogs: {},
  waterLogs: {},
  schedule: {
    name: 'Workout Cycle',
    preset: '5on2off',
    daysOn: 5,
    daysOff: 2,
    startDate: getTodayDateStr(),
    routineIdsByIndex: []
  },
  extraRoutinesByDate: {},
  caloriePlan: {
    active: false,
    manualMacrosLocked: false,
    activityMode: 'manual',
    dailyTargetMode: 'flat',
    weightUnit: 'lbs',
    currentWeightLbs: null,
    goalWeightLbs: null,
    timeframeWeeks: null,
    useManualGoalOffset: false,
    manualGoalOffset: 0,
    calorieAdjustmentOffset: 0,
    lastAdjustmentDate: '',
    weightEntries: {},
    bmr: null
  },
  targets: {
    calories: 2000,
    protein: 150,
    carbs: 200,
    fat: 65
  },
  settings: {
    country: 'United States',
    usdaApiKey: ''
  },
  initializedDates: {},
  repeats: [],
  customMeals: [],
  favorites: [],
  customExercises: [],
  routines: [],
  workoutHistory: [],
  exerciseStats: {},
  exerciseNotes: {},
  logs: {},
  lastBackupAt: '',
  pushPull: {
    goals: { pushUps: 20, pullUps: 20 },
    autoIncrease: false,
    increment: 1,
    logs: {}
  }
};

let appData = {
  ...defaultData,
  profile: normalizeProfileData(defaultData.profile),
  weightLogs: normalizeWeightLogs(defaultData.weightLogs),
  customExercises: normalizeCustomExercises(defaultData.customExercises),
  exerciseNotes: normalizeExerciseNotes(defaultData.exerciseNotes),
  waterLogs: normalizeWaterLogs(defaultData.waterLogs),
  schedule: normalizeScheduleData(defaultData.schedule),
  caloriePlan: normalizeCaloriePlan(defaultData.caloriePlan),
  pushPull: normalizePushPullData(defaultData.pushPull)
};
let currentDateStr = getTodayDateStr();
let pendingCalorieAdjustment = null;
let lastWeeklyCheckInMessage = '';
let displayedGoalWeightUnit = 'lbs';
let dailyWeightSnapshotTimer = null;

// Modal & Selection State
let addFoodModalMode = 'dailyLog'; // 'dailyLog' | 'mealBuilder'
let selectedSearchItem = null;
let selectedBarcodeItem = null;
let currentMealIngredients = [];
let currentEditingIngredientIndex = null;
let currentEditingFoodEntryId = null;
let currentCustomMealToLog = null;
let selectedRepeatFoodSnapshot = null;
const usdaMicrosCache = new Map();
const pendingMicrosBackfills = new WeakMap();
let usdaMicrosCacheApiKey = null;

function createFoodSearchSource(id, label, badgeLabel, search) {
  return {
    id,
    label,
    badgeLabel,
    search: async query => (await search(query)).map(item => ({
      ...item,
      source: id,
      sourceLabel: label,
      sourceBadge: badgeLabel
    }))
  };
}

const FOOD_SEARCH_SOURCES = [
  createFoodSearchSource('usda', 'USDA', 'USDA', searchUSDANormalizedFoods),
  createFoodSearchSource('off', 'Open Food Facts', 'OFF', searchOFFNormalizedFoods)
];

// Scanner state
let html5QrCodeInstance = null;
let isScannerRunning = false;

// Step 3 Workout State
let repdbExerciseLibrary = [];
let animationInterval = null;
let activeWorkout = null;
let activeWorkoutTimerInterval = null;
let restTimerEndTime = null;
let restTimerStartedAt = null;
let restTimerCycleId = null;
let lastNotifiedRestTimerCycleId = null;
let restTimerInterval = null;
let restTimerAudioContext = null;
let savedActiveWorkoutDraft = null;
let isResettingAppData = false;
let currentEditingRoutineId = null;
let currentEditingCustomExerciseId = null;
let currentEditingRoutineExercises = [];
let exercisePickerCallback = null;
let exerciseDetailBackAction = null;
let exerciseDetailAddAction = null;
let calendarYear = new Date().getFullYear();
let calendarMonth = new Date().getMonth();
let selectedCalendarDateStr = null;
let cycleEditorActive = false;
let cycleDraftStates = {};
let cycleDraftRoutineIdsByDate = {};
let cycleDraftName = 'Workout Cycle';

// --- Initialization ---
document.addEventListener('DOMContentLoaded', async () => {
  loadData();
  const weightsMigrated = migrateWeightCheckInsToDailyLogs();
  const profileWeightSynced = syncProfileCurrentWeight();
  if (weightsMigrated || profileWeightSynced) saveData();
  ensureTodayWeightSnapshot();
  scheduleNextDailyWeightSnapshot();
  initDate();
  setupTabNavigation();
  setupDateControls();
  setupMobileKeyboardScrolling();
  setupFormsAndCalculators();
  setupMicrosControls();
  setupProfilePictureControls();
  setupRepeatsAndMyMealsSections();
  setupBackupHandlers();
  setupModals();
  setupModalTabs();
  setupFoodSearch();
  setupBarcodeScanner();
  setupCustomMealBuilder();

  // Step 3 Workout Setup
  await loadExerciseLibrary();
  setupWorkoutSubtabs();
  setupWorkoutHandlers();
  savedActiveWorkoutDraft = loadActiveWorkoutDraft();
  setupProgressReportControls();

  // Initial check & render for current date
  checkAndInitializeDateRepeats(currentDateStr);
  renderAll();
});

function setupMobileKeyboardScrolling() {
  document.addEventListener('focusin', event => {
    const target = event.target;
    if (!target || !target.matches || !target.matches('input, textarea, select')) return;
    const overlay = target.closest('.modal-overlay');
    if (!overlay || overlay.classList.contains('hidden')) return;
    setTimeout(() => {
      if (target.isConnected && document.activeElement === target) {
        target.scrollIntoView({ block: 'nearest', inline: 'nearest' });
      }
    }, 250);
  });
}

// Clean up animations / timers when app becomes hidden
document.addEventListener('visibilitychange', () => {
  if (document.hidden) {
    stopExerciseAnimation();
    saveActiveWorkoutDraft();
  } else {
    if (ensureTodayWeightSnapshot()) renderAll();
    scheduleNextDailyWeightSnapshot();
    refreshTimersOnReturn();
  }
});

window.addEventListener('pageshow', refreshTimersOnReturn);
window.addEventListener('focus', refreshTimersOnReturn);
window.addEventListener('pagehide', saveActiveWorkoutDraft);

// Helper: Format date as YYYY-MM-DD in local time
function getTodayDateStr() {
  const d = new Date();
  return formatDateToStr(d);
}

function formatDateToStr(dateObj) {
  const year = dateObj.getFullYear();
  const month = String(dateObj.getMonth() + 1).padStart(2, '0');
  const day = String(dateObj.getDate()).padStart(2, '0');
  return `${year}-${month}-${day}`;
}

function normalizePushPullData(data) {
  const pushPull = data && typeof data === 'object' ? data : {};
  const goals = pushPull.goals && typeof pushPull.goals === 'object' ? pushPull.goals : {};
  const pushUpsGoal = Number(goals.pushUps);
  const pullUpsGoal = Number(goals.pullUps);
  const increment = Number(pushPull.increment);
  return {
    goals: {
      pushUps: Number.isSafeInteger(pushUpsGoal) && pushUpsGoal > 0 ? pushUpsGoal : 20,
      pullUps: Number.isSafeInteger(pullUpsGoal) && pullUpsGoal > 0 ? pullUpsGoal : 20
    },
    autoIncrease: pushPull.autoIncrease === true,
    increment: Number.isSafeInteger(increment) && increment > 0 ? increment : 1,
    logs: pushPull.logs && typeof pushPull.logs === 'object' && !Array.isArray(pushPull.logs) ? pushPull.logs : {}
  };
}

function normalizeCaloriePlan(data) {
  const plan = data && typeof data === 'object' && !Array.isArray(data) ? data : {};
  const numberOrNull = value => {
    if (value === null || value === undefined || value === '') return null;
    const number = Number(value);
    return Number.isFinite(number) ? number : null;
  };
  const bmr = plan.bmr && typeof plan.bmr === 'object' && !Array.isArray(plan.bmr)
    ? {
        weightLbs: numberOrNull(plan.bmr.weightLbs),
        heightInches: numberOrNull(plan.bmr.heightInches),
        age: numberOrNull(plan.bmr.age),
        sex: plan.bmr.sex === 'female' ? 'female' : 'male',
        manualActivityMultiplier: numberOrNull(plan.bmr.manualActivityMultiplier)
      }
    : null;
  return {
    active: plan.active === true,
    manualMacrosLocked: typeof plan.manualMacrosLocked === 'boolean'
      ? plan.manualMacrosLocked : plan.active !== true,
    activityMode: plan.activityMode === 'calendar' ? 'calendar' : 'manual',
    dailyTargetMode: plan.dailyTargetMode === 'cycle_adjusted' ? 'cycle_adjusted' : 'flat',
    weightUnit: plan.weightUnit === 'kg' ? 'kg' : 'lbs',
    currentWeightLbs: numberOrNull(plan.currentWeightLbs),
    goalWeightLbs: numberOrNull(plan.goalWeightLbs),
    timeframeWeeks: numberOrNull(plan.timeframeWeeks),
    useManualGoalOffset: plan.useManualGoalOffset === true,
    manualGoalOffset: numberOrNull(plan.manualGoalOffset) || 0,
    calorieAdjustmentOffset: numberOrNull(plan.calorieAdjustmentOffset) || 0,
    lastAdjustmentDate: typeof plan.lastAdjustmentDate === 'string' ? plan.lastAdjustmentDate : '',
    weightEntries: plan.weightEntries && typeof plan.weightEntries === 'object' && !Array.isArray(plan.weightEntries)
      ? { ...plan.weightEntries }
      : {},
    bmr
  };
}

function normalizeProfileData(data) {
  const profile = data && typeof data === 'object' && !Array.isArray(data) ? data : {};
  const currentWeightLbs = Number(profile.currentWeightLbs);
  return {
    ...defaultData.profile,
    ...profile,
    currentWeightLbs: Number.isFinite(currentWeightLbs) && currentWeightLbs > 0 ? currentWeightLbs : null
  };
}

function getSecondaryMuscleGroups(exercise) {
  const secondaryMuscles = exercise && Array.isArray(exercise.secondaryMuscles)
    ? exercise.secondaryMuscles
    : exercise && Array.isArray(exercise.secondary_muscles)
      ? exercise.secondary_muscles
      : exercise && typeof exercise.secondaryMuscle === 'string' ? [exercise.secondaryMuscle] : [];
  const primaryMuscles = exercise && Array.isArray(exercise.primary_muscles)
    ? exercise.primary_muscles
    : [];
  const primaryKeys = new Set(primaryMuscles
    .filter(muscle => typeof muscle === 'string')
    .map(muscle => muscle.trim().toLowerCase()));
  const seen = new Set();
  return secondaryMuscles.filter(muscle => {
    if (typeof muscle !== 'string' || !muscle.trim()) return false;
    const key = muscle.trim().toLowerCase();
    if (primaryKeys.has(key) || seen.has(key)) return false;
    seen.add(key);
    return true;
  }).map(muscle => muscle.trim());
}

function normalizeCustomExercises(data) {
  if (!Array.isArray(data)) return [];
  return data.filter(exercise => exercise && typeof exercise === 'object' && !Array.isArray(exercise))
    .map(exercise => ({
      ...exercise,
      secondaryMuscles: getSecondaryMuscleGroups(exercise)
    }));
}

function normalizeWeightLogs(data) {
  if (!data || typeof data !== 'object' || Array.isArray(data)) return {};
  const weightLogs = {};
  Object.keys(data).forEach(date => {
    const weightLbs = Number(data[date]);
    if (Number.isFinite(getUtcDayNumber(date)) && Number.isFinite(weightLbs) && weightLbs > 0) {
      weightLogs[date] = weightLbs;
    }
  });
  return weightLogs;
}

function normalizeWaterLogs(data) {
  if (!data || typeof data !== 'object' || Array.isArray(data)) return {};
  const waterLogs = {};
  Object.keys(data).forEach(date => {
    const waterMl = Number(data[date]);
    if (Number.isFinite(getUtcDayNumber(date)) && Number.isFinite(waterMl) && waterMl >= 0) {
      waterLogs[date] = Math.round(waterMl / 500) * 500;
    }
  });
  return waterLogs;
}

function normalizeExerciseNotes(data) {
  if (!data || typeof data !== 'object' || Array.isArray(data)) return {};
  return Object.keys(data).reduce((notes, key) => {
    if (key.trim() && typeof data[key] === 'string') notes[key] = data[key];
    return notes;
  }, {});
}

function normalizeRoutineTrackingModes(routines) {
  (routines || []).forEach(routine => {
    (routine.exercises || []).forEach(exercise => {
      exercise.trackingMode = exercise.trackingMode === 'time_distance'
        ? 'time_distance'
        : 'weight_reps';
      if (exercise.trackingMode === 'time_distance' &&
          !['m', 'km'].includes(exercise.distanceUnit)) {
        exercise.distanceUnit = 'km';
      }
    });
  });
}

const ROUTINE_TYPE_META = {
  strength: { label: 'Strength', color: '#ef4444' },
  cardio: { label: 'Cardio', color: '#3b82f6' },
  mixed: { label: 'Mixed', color: '#a855f7' }
};

function getRoutineType(routine) {
  return routine && Object.prototype.hasOwnProperty.call(ROUTINE_TYPE_META, routine.type)
    ? routine.type
    : 'strength';
}

function normalizeRoutineTypes(routines) {
  let changed = false;
  (routines || []).forEach(routine => {
    if (!routine || typeof routine !== 'object') return;
    const type = getRoutineType(routine);
    if (routine.type !== type) {
      routine.type = type;
      changed = true;
    }
  });
  return changed;
}

function getRoutineTypeForWorkout(session) {
  if (session && Object.prototype.hasOwnProperty.call(ROUTINE_TYPE_META, session.routineType)) {
    return session.routineType;
  }
  const routine = (appData.routines || []).find(item =>
    (session && session.routineId && item.id === session.routineId) ||
    (session && session.routineName && item.name === session.routineName)
  );
  return getRoutineType(routine);
}

function getRoutineTypeBadgeHtml(type) {
  const routineType = Object.prototype.hasOwnProperty.call(ROUTINE_TYPE_META, type) ? type : 'strength';
  const meta = ROUTINE_TYPE_META[routineType];
  return `<span class="routine-type-pill routine-type-${routineType}"><span class="routine-type-dot"></span>${meta.label}</span>`;
}

function normalizeScheduleData(data) {
  const source = data && typeof data === 'object' && !Array.isArray(data) ? data : {};
  const schedule = { ...defaultData.schedule, ...source };
  schedule.name = typeof schedule.name === 'string' && schedule.name.trim()
    ? schedule.name.trim()
    : 'Workout Cycle';
  schedule.routineIdsByIndex = Array.isArray(schedule.routineIdsByIndex)
    ? schedule.routineIdsByIndex.map(value => {
      const routineIds = Array.isArray(value) ? value : [value && typeof value === 'object' ? value.routineId : value];
      return [...new Set(routineIds.filter(routineId => typeof routineId === 'string' && routineId.trim()))];
    })
    : [];
  if (!schedule.routineIdsByIndex.some(routineIds => routineIds.length) &&
      typeof source.routineId === 'string' && source.routineId.trim()) {
    const pattern = Array.isArray(source.pattern) ? source.pattern : [];
    const workoutIndex = pattern.findIndex(day => day === 'workout');
    schedule.routineIdsByIndex[workoutIndex >= 0 ? workoutIndex : 0] = [source.routineId];
  }
  return schedule;
}

function normalizeExtraRoutinesByDate(data) {
  const source = data && typeof data === 'object' && !Array.isArray(data) ? data : {};
  return Object.keys(source).reduce((normalized, dateKey) => {
    const routineIds = source[dateKey];
    if (!/^\d{4}-\d{2}-\d{2}$/.test(dateKey) ||
        !Number.isFinite(getUtcDayNumber(dateKey)) ||
        !Array.isArray(routineIds)) return normalized;
    normalized[dateKey] = [...new Set(routineIds.filter(routineId =>
      typeof routineId === 'string' && routineId.trim()
    ))];
    return normalized;
  }, {});
}

// Format date string for user friendly display
function getFriendlyDateLabel(dateStr) {
  const today = getTodayDateStr();
  const d = new Date(dateStr + 'T00:00:00');
  
  // Calculate relative day diff
  const todayDate = new Date(today + 'T00:00:00');
  const diffTime = d.getTime() - todayDate.getTime();
  const diffDays = Math.round(diffTime / (1000 * 3600 * 24));

  const options = { weekday: 'short', month: 'short', day: 'numeric' };
  const formatted = d.toLocaleDateString(undefined, options);

  if (diffDays === 0) return `Today, ${formatted}`;
  if (diffDays === -1) return `Yesterday, ${formatted}`;
  if (diffDays === 1) return `Tomorrow, ${formatted}`;
  return formatted;
}

// Helper: Parse rest seconds value (returns positive integer number or null for Off)
function parseRestSeconds(val) {
  if (val === null || val === undefined || val === 'off' || val === 0 || val === '0') {
    return null;
  }
  const num = parseInt(val, 10);
  return isNaN(num) || num <= 0 ? null : num;
}

// --- Data Persistence ---
function loadData() {
  try {
    const raw = localStorage.getItem(STORAGE_KEY);
    if (raw) {
      const parsed = JSON.parse(raw);
      const sourceSchedule = parsed.schedule && typeof parsed.schedule === 'object'
        ? parsed.schedule
        : {};
      appData = {
        user: { ...defaultData.user, ...(parsed.user || {}) },
        profile: normalizeProfileData(parsed.profile),
        weightLogs: normalizeWeightLogs(parsed.weightLogs),
        waterLogs: normalizeWaterLogs(parsed.waterLogs),
        schedule: normalizeScheduleData(parsed.schedule),
        extraRoutinesByDate: normalizeExtraRoutinesByDate(parsed.extraRoutinesByDate),
        caloriePlan: normalizeCaloriePlan(parsed.caloriePlan),
        targets: { ...defaultData.targets, ...parsed.targets },
        settings: { ...defaultData.settings, ...parsed.settings },
        initializedDates: parsed.initializedDates || {},
        repeats: parsed.repeats || [],
        customMeals: parsed.customMeals || [],
        favorites: normalizeFavorites(parsed.favorites),
        customExercises: normalizeCustomExercises(parsed.customExercises),
        routines: parsed.routines || [],
        workoutHistory: parsed.workoutHistory || [],
        exerciseStats: parsed.exerciseStats || {},
        exerciseNotes: normalizeExerciseNotes(parsed.exerciseNotes),
        logs: parsed.logs || {},
        lastBackupAt: normalizeLastBackupAt(parsed.lastBackupAt),
        pushPull: normalizePushPullData(parsed.pushPull)
      };
      // Migrate / ensure restSeconds for existing routine exercises
      if (appData.routines) {
        appData.routines.forEach(rt => {
          if (rt.exercises) {
            rt.exercises.forEach(ex => {
              if (ex.restSeconds === undefined) {
                ex.restSeconds = 90;
              }
            });
          }
        });
      }
      normalizeRoutineTrackingModes(appData.routines);
      const routineTypesMigrated = normalizeRoutineTypes(appData.routines);
      const customExercisesNeedMigration =
        JSON.stringify(appData.customExercises) !== JSON.stringify(parsed.customExercises);
      const exerciseNotesNeedMigration =
        JSON.stringify(appData.exerciseNotes) !== JSON.stringify(parsed.exerciseNotes);
      const favoritesNeedMigration =
        JSON.stringify(appData.favorites) !== JSON.stringify(parsed.favorites);
      const schedulePattern = getSchedulePattern();
      const scheduleNeedsMigration =
        typeof sourceSchedule.name !== 'string' ||
        !sourceSchedule.name.trim() ||
        !Array.isArray(sourceSchedule.pattern) ||
        sourceSchedule.pattern.length !== schedulePattern.length ||
        !Array.isArray(sourceSchedule.routineIdsByIndex) ||
        sourceSchedule.routineIdsByIndex.length !== schedulePattern.length ||
        sourceSchedule.routineIdsByIndex.some(routineIds => !Array.isArray(routineIds)) ||
        !parsed.extraRoutinesByDate ||
        typeof parsed.extraRoutinesByDate !== 'object' ||
        Array.isArray(parsed.extraRoutinesByDate);
      const waterLogsNeedMigration = JSON.stringify(appData.waterLogs) !== JSON.stringify(parsed.waterLogs);
      if (routineTypesMigrated || customExercisesNeedMigration || exerciseNotesNeedMigration || favoritesNeedMigration ||
          scheduleNeedsMigration || waterLogsNeedMigration) saveData();
    } else {
      appData = {
        ...defaultData,
        profile: normalizeProfileData(defaultData.profile),
        weightLogs: normalizeWeightLogs(defaultData.weightLogs),
        favorites: normalizeFavorites(defaultData.favorites),
        customExercises: normalizeCustomExercises(defaultData.customExercises),
        exerciseNotes: normalizeExerciseNotes(defaultData.exerciseNotes),
        waterLogs: normalizeWaterLogs(defaultData.waterLogs),
        schedule: normalizeScheduleData(defaultData.schedule),
        extraRoutinesByDate: normalizeExtraRoutinesByDate(defaultData.extraRoutinesByDate),
        caloriePlan: normalizeCaloriePlan(defaultData.caloriePlan),
        pushPull: normalizePushPullData(defaultData.pushPull)
      };
      getSchedulePattern();
      saveData();
    }
  } catch (e) {
    console.error('Failed to load local storage data:', e);
    appData = {
      ...defaultData,
      profile: normalizeProfileData(defaultData.profile),
      weightLogs: normalizeWeightLogs(defaultData.weightLogs),
      favorites: normalizeFavorites(defaultData.favorites),
      customExercises: normalizeCustomExercises(defaultData.customExercises),
      exerciseNotes: normalizeExerciseNotes(defaultData.exerciseNotes),
      waterLogs: normalizeWaterLogs(defaultData.waterLogs),
      schedule: normalizeScheduleData(defaultData.schedule),
      extraRoutinesByDate: normalizeExtraRoutinesByDate(defaultData.extraRoutinesByDate),
      caloriePlan: normalizeCaloriePlan(defaultData.caloriePlan),
      pushPull: normalizePushPullData(defaultData.pushPull)
    };
  }
}

function saveData() {
  try {
    localStorage.setItem(STORAGE_KEY, JSON.stringify(appData));
  } catch (e) {
    console.error('Failed to save to local storage:', e);
    showToast('Failed to save data. LocalStorage might be full.');
  }
}

// --- Date Repeats Logic ---
function checkAndInitializeDateRepeats(dateStr) {
  if (!appData.initializedDates[dateStr]) {
    if (!appData.logs[dateStr]) {
      appData.logs[dateStr] = [];
    }

    // Auto-insert all active repeat items into this day's log ONCE
    if (appData.repeats && appData.repeats.length > 0) {
      appData.repeats.forEach(rep => {
        appData.logs[dateStr].push({
          id: 'food_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
          name: rep.name,
          mealSlot: rep.mealSlot || 'Snacks',
          calories: Number(rep.calories) || 0,
          protein: Number(rep.protein) || 0,
          carbs: Number(rep.carbs) || 0,
          fat: Number(rep.fat) || 0,
          micros: normalizeMicros(rep.micros),
          ...(rep.microsSource ? { microsSource: rep.microsSource } : {}),
          grams: Number(rep.grams) || 0,
          gramsOverride: Boolean(rep.gramsOverride),
          quantityInput: rep.quantityInput || '',
          unit: rep.unit || '',
          unitGramWeight: Number(rep.unitGramWeight) || null,
          densityGPerMl: Number(rep.densityGPerMl) || null,
          isRepeat: true,
          ...(rep.source ? {
            source: rep.source,
            sourceId: rep.sourceId,
            foodSnapshot: rep.foodSnapshot
          } : {})
        });
      });
    }

    appData.initializedDates[dateStr] = true;
    saveData();
  }
}

// --- Date Switcher ---
function initDate() {
  const datePickerInput = document.getElementById('date-picker-input');
  if (datePickerInput) {
    datePickerInput.value = currentDateStr;
  }
}

function setupDateControls() {
  const prevBtn = document.getElementById('prev-date-btn');
  const nextBtn = document.getElementById('next-date-btn');
  const datePickerInput = document.getElementById('date-picker-input');
  const todayJumpBtn = document.getElementById('today-jump-btn');

  prevBtn.addEventListener('click', () => {
    changeDateOffset(-1);
  });

  nextBtn.addEventListener('click', () => {
    changeDateOffset(1);
  });

  todayJumpBtn.addEventListener('click', () => {
    currentDateStr = getTodayDateStr();
    onDateChanged();
  });

  datePickerInput.addEventListener('change', (e) => {
    if (e.target.value) {
      currentDateStr = e.target.value;
      onDateChanged();
    }
  });
}

function changeDateOffset(offsetDays) {
  const cur = new Date(currentDateStr + 'T00:00:00');
  cur.setDate(cur.getDate() + offsetDays);
  currentDateStr = formatDateToStr(cur);
  onDateChanged();
}

function onDateChanged() {
  document.getElementById('date-picker-input').value = currentDateStr;
  checkAndInitializeDateRepeats(currentDateStr);
  renderAll();
}

// --- Tab Navigation & Home Dashboard ---
function setupTabNavigation() {
  const homeBackBtn = document.getElementById('home-back-btn');

  // Home Back Button listener
  if (homeBackBtn) {
    homeBackBtn.addEventListener('click', () => {
      switchTab('home-tab');
    });
  }

  // Home Dashboard Card Click Handlers
  document.getElementById('card-nav-workouts')?.addEventListener('click', () => switchTab('workouts-tab'));
  document.getElementById('card-nav-nutrition')?.addEventListener('click', () => switchTab('nutrition-tab'));
  document.getElementById('card-nav-calendar')?.addEventListener('click', () => switchTab('calendar-tab'));
  document.getElementById('home-settings-btn')?.addEventListener('click', () => switchTab('settings-tab'));
  document.getElementById('home-push-pull-btn')?.addEventListener('click', () => switchTab('push-pull-tab'));

  const cycleCard = document.getElementById('home-window-card');
  if (!cycleCard) return;
  const routinePreview = document.getElementById('home-routine-preview');
  const previewStart = document.getElementById('home-routine-preview-start');
  let previewReturnFocus = null;
  const closeRoutinePreview = (restoreFocus = true) => {
    routinePreview.classList.add('hidden');
    if (restoreFocus && previewReturnFocus && previewReturnFocus.isConnected) previewReturnFocus.focus();
  };
  document.getElementById('home-routine-preview-back').addEventListener('click', () => closeRoutinePreview());
  routinePreview.addEventListener('keydown', event => {
    if (event.key === 'Escape') closeRoutinePreview();
  });
  previewStart.addEventListener('click', () => {
    const routineId = previewStart.dataset.routineId;
    if (!(appData.routines || []).some(routine => routine.id === routineId)) {
      showToast('This routine is no longer available.');
      return;
    }
    const previousWorkout = activeWorkout;
    startWorkout(routineId);
    if (activeWorkout && activeWorkout !== previousWorkout) closeRoutinePreview(false);
  });
  cycleCard.addEventListener('click', event => {
    if (event.target.closest('.home-cycle-start-routine')) return;
    const routines = getScheduleStatusForDate(getTodayDateStr()).routines;
    const selected = event.target.closest('.home-cycle-routine-link');
    let routine = selected && routines.find(item => item.id === selected.dataset.routineId);
    if (!selected) {
      const today = getTodayDateStr();
      routine = routines.find(item => !(appData.workoutHistory || []).some(session =>
        session.date === today &&
        (session.routineId === item.id || (!session.routineId && session.routineName === item.name))
      )) || routines[0];
    }
    if (!routine) return;

    document.getElementById('home-routine-preview-title').textContent = routine.name;
    document.getElementById('home-routine-preview-type').innerHTML = getRoutineTypeBadgeHtml(getRoutineType(routine));
    const exercises = routine.exercises || [];
    document.getElementById('home-routine-preview-exercises').innerHTML = exercises.length
      ? exercises.map(item => `<li class="food-item"><span class="food-main">${escapeHtml(getExerciseById(item.exerciseId).name)}</span><span class="food-sub">${Number(item.targetSets) || 3} sets</span></li>`).join('')
      : '<li class="section-desc">No exercises in this routine.</li>';
    previewStart.dataset.routineId = routine.id;
    previewReturnFocus = selected || cycleCard.querySelector('.gta-window-header');
    routinePreview.classList.remove('hidden');
    previewStart.focus();
  });
  cycleCard.addEventListener('keydown', event => {
    if ((event.key === 'Enter' || event.key === ' ') &&
        event.target.matches('.gta-window-header[role="button"], .home-cycle-routine-link')) {
      event.preventDefault();
      event.target.click();
    }
  });
}

function switchTab(targetTabId) {
  const headerTitle = document.getElementById('header-title');
  const homeBackBtn = document.getElementById('home-back-btn');
  const fabBtn = document.getElementById('home-settings-btn');
  const pushPullFab = document.getElementById('home-push-pull-btn');

  document.querySelectorAll('.tab-content').forEach(tab => {
    tab.classList.remove('active');
  });

  const targetContent = document.getElementById(targetTabId);
  if (targetContent) {
    targetContent.classList.add('active');
  }

  if (targetTabId === 'home-tab') {
    if (homeBackBtn) homeBackBtn.classList.add('hidden');
    if (fabBtn) fabBtn.classList.remove('hidden');
    if (pushPullFab) pushPullFab.classList.remove('hidden');
    if (headerTitle) headerTitle.textContent = 'Home';
    renderHomeDashboard();
  } else {
    if (homeBackBtn) homeBackBtn.classList.remove('hidden');
    if (fabBtn) fabBtn.classList.add('hidden');
    if (pushPullFab) pushPullFab.classList.add('hidden');
    if (targetTabId === 'nutrition-tab') headerTitle.textContent = 'Nutrition';
    else if (targetTabId === 'workouts-tab') headerTitle.textContent = 'Workouts';
    else if (targetTabId === 'calendar-tab') {
      headerTitle.textContent = 'Calendar';
      selectedCalendarDateStr = getTodayDateStr();
      const [year, month] = selectedCalendarDateStr.split('-').map(Number);
      calendarYear = year;
      calendarMonth = month - 1;
      renderWorkoutCalendar();
      showDayLog(selectedCalendarDateStr);
    } else if (targetTabId === 'settings-tab') headerTitle.textContent = 'Settings';
    else if (targetTabId === 'push-pull-tab') {
      headerTitle.textContent = 'Push/Pull';
      renderPushPullTracker();
    }
  }

  window.scrollTo({ top: 0, behavior: 'smooth' });
}

// --- Render Functions ---
function renderAll() {
  ensureTodayWeightSnapshot();
  renderHomeDashboard();
  renderWorkoutResumeBanner();
  renderDateDisplay();
  renderDashboard();
  renderMealLists();
  renderRepeatsList();
  renderMyMealsList();
  renderFavoritesList();
  renderSettingsInputs();
  renderPushPullTracker();

  // Step 3 Render Workouts
  renderRoutinesList();
  renderWorkoutCalendar();
  renderRecentWorkoutsList();
}

function renderHomeDashboard() {
  const user = appData.user || { name: 'Jason' };

  // Set user name
  const nameEl = document.getElementById('home-user-name');
  if (nameEl) nameEl.textContent = user.name || 'Jason';
  renderProfileAvatar();
  renderCurrentWeightBadge();

  const scheduleDateStr = getTodayDateStr();
  const scheduleStatus = getScheduleStatusForDate(scheduleDateStr);
  renderCycleStreakBadges(scheduleDateStr);
  const cycleSummary = getCurrentCycleWorkoutSummary(scheduleDateStr);
  const workoutLoggedToday = (appData.workoutHistory || []).some(w => w.date === scheduleDateStr);
  const cycleTitleEl = document.getElementById('home-window-title');
  if (cycleTitleEl) cycleTitleEl.textContent = scheduleStatus.cycleName;

  const statusEl = document.getElementById('home-user-status');
  if (statusEl) {
    if (scheduleStatus.isWorkoutDay) {
      if (workoutLoggedToday) {
        statusEl.textContent = 'On Schedule • Workout Completed';
        statusEl.style.color = 'var(--primary)';
      } else {
        statusEl.textContent = `Workout Due • Day ${scheduleStatus.cycleDay} of ${scheduleStatus.patternLength}`;
        statusEl.style.color = '#f59e0b';
      }
    } else if (scheduleStatus.routines.length) {
      statusEl.textContent = workoutLoggedToday ? 'Extra Workout Completed' : 'Extra Workout Scheduled';
      statusEl.style.color = workoutLoggedToday ? 'var(--primary)' : '#f59e0b';
    } else {
      statusEl.textContent = `Rest Day • Day ${scheduleStatus.cycleDay} of ${scheduleStatus.patternLength}`;
      statusEl.style.color = '#3b82f6';
    }
  }

  // Workouts Card Subtitle & Ring
  const workoutsSubEl = document.getElementById('home-workouts-sub');
  if (workoutsSubEl) workoutsSubEl.textContent = `${cycleSummary.completed}/${cycleSummary.scheduled} Completed`;

  const workoutsPct = cycleSummary.completionPercent;
  setRingProgress('ring-workouts', workoutsPct);

  // Nutrition Card Subtitle & Ring
  const logs = appData.logs[currentDateStr] || [];
  let totalCal = 0;
  logs.forEach(item => { totalCal += Number(item.calories) || 0; });

  const targetCal = getDailyTargets(currentDateStr).calories;
  const nutSubEl = document.getElementById('home-nutrition-sub');
  if (nutSubEl) nutSubEl.textContent = `${Math.round(totalCal).toLocaleString()} / ${targetCal.toLocaleString()} kcal`;

  const nutPct = Math.min(100, Math.round((totalCal / targetCal) * 100));
  setRingProgress('ring-nutrition', nutPct);

  // Workout Window Compact Bar
  const windowSubEl = document.getElementById('home-cycle-text');
  if (windowSubEl) {
    const dayLabel = scheduleStatus.isWorkoutDay
      ? 'Workout Day'
      : scheduleStatus.routines.length ? 'Extra Workout' : 'Rest Day';
    windowSubEl.textContent = `Day ${scheduleStatus.cycleDay} of ${scheduleStatus.patternLength} • ${dayLabel}`;
  }

  const assignmentLabel = document.getElementById('home-cycle-assignment-label');
  const routinesContainer = document.getElementById('home-cycle-routines');
  const cycleCard = document.getElementById('home-window-card');
  const cycleHeader = cycleCard && cycleCard.querySelector('.gta-window-header');
  if (cycleCard && cycleHeader) {
    cycleCard.classList.toggle('is-clickable', scheduleStatus.routines.length > 0);
    if (scheduleStatus.routines.length) {
      cycleHeader.setAttribute('role', 'button');
      cycleHeader.setAttribute('tabindex', '0');
      cycleHeader.setAttribute('aria-label', 'Open a scheduled routine');
    } else {
      cycleHeader.removeAttribute('role');
      cycleHeader.removeAttribute('tabindex');
      cycleHeader.removeAttribute('aria-label');
    }
  }
  if (assignmentLabel && routinesContainer) {
    assignmentLabel.textContent = scheduleStatus.routines.length
      ? 'Scheduled routines'
      : scheduleStatus.isWorkoutDay ? 'No routine assigned' : 'Rest Day';
    routinesContainer.innerHTML = scheduleStatus.routines.map(routine => {
      const routineType = getRoutineType(routine);
      return `<span class="home-cycle-routine-item routine-type-${routineType}">
        <span class="routine-type-pill routine-type-${routineType} home-cycle-routine-link" role="button" tabindex="0" data-routine-id="${escapeHtml(routine.id)}" aria-label="Open ${escapeHtml(routine.name)}"><span class="routine-type-dot"></span>${escapeHtml(routine.name)}</span>
        <button type="button" class="btn btn-xs btn-outline home-cycle-start-routine" data-routine-id="${escapeHtml(routine.id)}" aria-label="Start ${escapeHtml(routine.name)}">Start</button>
      </span>`;
    }).join('');
    routinesContainer.querySelectorAll('.home-cycle-start-routine').forEach(button => {
      button.addEventListener('click', () => startWorkout(button.dataset.routineId));
    });
  }

  const cyclePct = Math.round((scheduleStatus.cycleDay / scheduleStatus.patternLength) * 100);
  const windowBarEl = document.getElementById('home-cycle-bar');
  if (windowBarEl) windowBarEl.style.width = `${cyclePct}%`;

  // Calendar Card Subtitle & Ring
  const streak = calculateCurrentStreak();

  const calSubEl = document.getElementById('home-calendar-sub');
  if (calSubEl) calSubEl.textContent = `${cycleSummary.completed}/${cycleSummary.scheduled} Completed`;
  const calDetailEl = document.getElementById('home-calendar-detail');
  if (calDetailEl) calDetailEl.textContent = `Current Cycle • ${streak} Day Streak`;

  setRingProgress('ring-calendar', workoutsPct);
}

function getSchedulePattern() {
  if (!appData.schedule || typeof appData.schedule !== 'object') {
    appData.schedule = normalizeScheduleData(defaultData.schedule);
  }
  const schedule = appData.schedule;
  if (Array.isArray(schedule.pattern) && schedule.pattern.length > 0) {
    const pattern = schedule.pattern.filter(day => day === 'workout' || day === 'rest');
    if (pattern.length > 0) {
      schedule.pattern = pattern;
      const currentRoutineIds = Array.isArray(schedule.routineIdsByIndex) ? schedule.routineIdsByIndex : [];
      schedule.routineIdsByIndex = pattern.map((day, index) =>
        day === 'workout' && Array.isArray(currentRoutineIds[index])
          ? currentRoutineIds[index]
          : []
      );
      return pattern;
    }
  }

  const daysOnValue = Number(schedule.daysOn);
  const daysOffValue = Number(schedule.daysOff);
  const daysOn = Number.isSafeInteger(daysOnValue) && daysOnValue > 0 ? daysOnValue : 5;
  const daysOff = Number.isSafeInteger(daysOffValue) && daysOffValue >= 0 ? daysOffValue : 2;
  const pattern = [
    ...Array(daysOn).fill('workout'),
    ...Array(daysOff).fill('rest')
  ];
  schedule.pattern = pattern;
  const currentRoutineIds = Array.isArray(schedule.routineIdsByIndex) ? schedule.routineIdsByIndex : [];
  schedule.routineIdsByIndex = pattern.map((day, index) =>
    day === 'workout' && Array.isArray(currentRoutineIds[index])
      ? currentRoutineIds[index]
      : []
  );
  return pattern;
}

function getUtcDayNumber(dateStr) {
  const match = /^(\d{4})-(\d{2})-(\d{2})$/.exec(String(dateStr || ''));
  if (!match) return NaN;
  const year = Number(match[1]);
  const month = Number(match[2]) - 1;
  const day = Number(match[3]);
  const timestamp = Date.UTC(year, month, day);
  const date = new Date(timestamp);
  if (date.getUTCFullYear() !== year || date.getUTCMonth() !== month || date.getUTCDate() !== day) return NaN;
  return Math.floor(timestamp / 86400000);
}

function getDateStringFromUtcDay(dayNumber) {
  const date = new Date(dayNumber * 86400000);
  return `${date.getUTCFullYear()}-${String(date.getUTCMonth() + 1).padStart(2, '0')}-${String(date.getUTCDate()).padStart(2, '0')}`;
}

function getScheduleStatusForDate(dateStr) {
  const pattern = getSchedulePattern();
  const schedule = appData.schedule;
  const anchorDate = Number.isFinite(getUtcDayNumber(schedule.startDate))
    ? schedule.startDate
    : getTodayDateStr();
  const dateDay = getUtcDayNumber(dateStr);
  const anchorDay = getUtcDayNumber(anchorDate);
  const safeDateDay = Number.isFinite(dateDay) ? dateDay : anchorDay;
  const diffDays = safeDateDay - anchorDay;
  const cycleIndex = Math.floor(diffDays / pattern.length);
  const cycleDayIndex = ((diffDays % pattern.length) + pattern.length) % pattern.length;
  const cycleStartDay = anchorDay + cycleIndex * pattern.length;
  const isWorkoutDay = pattern[cycleDayIndex] === 'workout';
  const cycleRoutineIds = isWorkoutDay ? schedule.routineIdsByIndex[cycleDayIndex] || [] : [];
  const cycleRoutines = cycleRoutineIds
    .map(routineId => (appData.routines || []).find(item => item.id === routineId))
    .filter(Boolean);
  const resolvedDateStr = Number.isFinite(dateDay) ? dateStr : anchorDate;
  const extraRoutines = ((appData.extraRoutinesByDate || {})[resolvedDateStr] || [])
    .map(routineId => (appData.routines || []).find(item => item.id === routineId))
    .filter(Boolean);
  const routines = [...new Map([...cycleRoutines, ...extraRoutines].map(routine => [routine.id, routine])).values()];
  return {
    dateStr: resolvedDateStr,
    status: isWorkoutDay ? 'workout' : 'rest',
    isWorkoutDay,
    cycleDay: cycleDayIndex + 1,
    cycleDayIndex,
    cycleIndex: cycleDayIndex,
    cycleNumber: cycleIndex,
    patternLength: pattern.length,
    routineIds: cycleRoutines.map(routine => routine.id),
    routineId: cycleRoutines.length ? cycleRoutines[0].id : null,
    routine: cycleRoutines[0] || null,
    cycleRoutines,
    extraRoutines,
    routines,
    cycleName: schedule.name || 'Workout Cycle',
    cycleStartDate: getDateStringFromUtcDay(cycleStartDay),
    cycleEndDate: getDateStringFromUtcDay(cycleStartDay + pattern.length)
  };
}

function getCycleStreakSchedules() {
  const primarySchedule = appData.schedule;
  const candidates = primarySchedule ? [primarySchedule] : [];
  if (primarySchedule && Array.isArray(primarySchedule.cycles)) candidates.push(...primarySchedule.cycles);
  if (Array.isArray(appData.cycles)) candidates.push(...appData.cycles);
  if (Array.isArray(appData.schedules)) candidates.push(...appData.schedules);

  const seen = new Set();
  return candidates.filter(cycle => {
    if (!cycle || typeof cycle !== 'object' || Array.isArray(cycle)) return false;
    const pattern = cycle === primarySchedule ? getSchedulePattern() : getCycleStreakPattern(cycle);
    if (!pattern.length) return false;
    const signature = `${cycle.name || ''}|${cycle.startDate || ''}|${pattern.join(',')}`;
    const idKey = cycle.id ? `id:${cycle.id}` : '';
    if (seen.has(signature) || (idKey && seen.has(idKey))) return false;
    seen.add(signature);
    if (idKey) seen.add(idKey);
    return true;
  });
}

function getCycleStreakPattern(cycle) {
  if (Array.isArray(cycle.pattern)) {
    return cycle.pattern.filter(day => day === 'workout' || day === 'rest');
  }
  const daysOn = Number(cycle.daysOn);
  const daysOff = Number(cycle.daysOff);
  if (!Number.isSafeInteger(daysOn) || daysOn < 1 ||
      !Number.isSafeInteger(daysOff) || daysOff < 0) return [];
  return [...Array(daysOn).fill('workout'), ...Array(daysOff).fill('rest')];
}

function getCycleStreakCount(cycle, todayStr, completedDates) {
  const todayDay = getUtcDayNumber(todayStr);
  const anchorDay = Number.isFinite(getUtcDayNumber(cycle.startDate))
    ? getUtcDayNumber(cycle.startDate)
    : cycle === appData.schedule ? todayDay : NaN;
  const pattern = cycle === appData.schedule ? getSchedulePattern() : getCycleStreakPattern(cycle);
  if (!Number.isFinite(todayDay) || !Number.isFinite(anchorDay) || anchorDay > todayDay || !pattern.length) {
    return null;
  }

  let streak = 0;
  for (let day = todayDay; day >= anchorDay; day--) {
    const dateStr = getDateStringFromUtcDay(day);
    const isWorkoutDay = cycle === appData.schedule
      ? getScheduleStatusForDate(dateStr).isWorkoutDay
      : pattern[((day - anchorDay) % pattern.length + pattern.length) % pattern.length] === 'workout';
    const completed = completedDates.has(dateStr);
    if (day === todayDay && isWorkoutDay && !completed) continue;
    if (!isWorkoutDay || completed) streak++;
    else break;
  }
  return streak;
}

function renderCycleStreakBadges(todayStr = getTodayDateStr()) {
  const container = document.getElementById('home-cycle-streaks');
  if (!container) return;
  const schedules = getCycleStreakSchedules();
  const completedDates = new Set((appData.workoutHistory || [])
    .filter(session => session && Number.isFinite(getUtcDayNumber(session.date)))
    .map(session => session.date));
  const colors = ['#ef4444', '#3b82f6', '#a855f7', '#f59e0b', '#06b6d4', '#10b981'];
  const badges = schedules.map((cycle, index) => {
    const streak = getCycleStreakCount(cycle, todayStr, completedDates);
    if (streak === null) return '';
    const name = typeof cycle.name === 'string' && cycle.name.trim()
      ? cycle.name.trim()
      : `Cycle ${index + 1}`;
    const color = colors[index % colors.length];
    return `<span class="cycle-streak-badge" style="--cycle-streak-color:${color}" title="${escapeHtml(name)} streak"
      aria-label="${escapeHtml(name)} streak: ${streak} days"><span aria-hidden="true">🔥</span><strong>${streak}</strong></span>`;
  }).join('');
  container.innerHTML = badges;
  container.classList.toggle('hidden', !badges);
}

function getCurrentCycleWorkoutSummary(dateStr) {
  const scheduleStatus = getScheduleStatusForDate(dateStr);
  const workoutDates = new Set((appData.workoutHistory || []).map(workout => workout.date));
  let scheduled = 0;
  let completed = 0;
  const cycleStartDay = getUtcDayNumber(scheduleStatus.cycleStartDate);

  for (let offset = 0; offset < scheduleStatus.patternLength; offset++) {
    const cycleDate = getDateStringFromUtcDay(cycleStartDay + offset);
    if (!getScheduleStatusForDate(cycleDate).isWorkoutDay) continue;
    scheduled++;
    if (workoutDates.has(cycleDate)) completed++;
  }

  return {
    completed,
    scheduled,
    completionPercent: scheduled ? Math.min(100, Math.round((completed / scheduled) * 100)) : 0
  };
}

function weightToLbs(weight, unit) {
  return unit === 'kg' ? weight / 0.45359237 : weight;
}

function weightFromLbs(weightLbs, unit) {
  return unit === 'kg' ? weightLbs * 0.45359237 : weightLbs;
}

function getWorkoutWeightUnit() {
  return appData.caloriePlan && appData.caloriePlan.weightUnit === 'kg' ? 'kg' : 'lbs';
}

function formatWorkoutWeightValue(weightLbs, unit = getWorkoutWeightUnit()) {
  if (weightLbs === '' || weightLbs === null || weightLbs === undefined) return '';
  const value = Number(weightFromLbs(Number(weightLbs), unit));
  return Number.isFinite(value) ? String(Number(value.toFixed(unit === 'kg' ? 1 : 2))) : '';
}

function getExerciseNoteKey(exercise) {
  const exerciseId = exercise && typeof exercise.exerciseId === 'string'
    ? exercise.exerciseId.trim()
    : '';
  if (exerciseId) return exerciseId;
  const normalizedName = normalizeExerciseNameForMatching(exercise && exercise.name);
  return normalizedName ? `name:${normalizedName}` : '';
}

function formatWeightDisplay(weightLbs, unit = appData.caloriePlan.weightUnit) {
  const displayUnit = unit === 'kg' ? 'kg' : 'lb';
  return `${weightFromLbs(weightLbs, unit).toFixed(1)} ${displayUnit}`;
}

function getLatestWeightEntry() {
  const entries = appData.caloriePlan.weightEntries || {};
  const dates = Object.keys(entries).sort().reverse();
  for (const date of dates) {
    const weightLbs = Number(entries[date] && entries[date].weightLbs);
    if (Number.isFinite(getUtcDayNumber(date)) && Number.isFinite(weightLbs) && weightLbs > 0) {
      return { date, weightLbs };
    }
  }
  return null;
}

function getLatestWeightLogEntry() {
  const dates = Object.keys(appData.weightLogs || {}).sort().reverse();
  for (const date of dates) {
    const weightLbs = Number(appData.weightLogs[date]);
    if (Number.isFinite(getUtcDayNumber(date)) && Number.isFinite(weightLbs) && weightLbs > 0) {
      return { date, weightLbs };
    }
  }
  return null;
}

function getLatestLoggedWeightEntry() {
  const dailyEntry = getLatestWeightLogEntry();
  const checkInEntry = getLatestWeightEntry();
  if (dailyEntry && checkInEntry) {
    return dailyEntry.date >= checkInEntry.date ? dailyEntry : checkInEntry;
  }
  return dailyEntry || checkInEntry;
}

function getLatestKnownWeightLbs() {
  const latestLoggedEntry = getLatestLoggedWeightEntry();
  if (latestLoggedEntry) return latestLoggedEntry.weightLbs;

  const profileWeightLbs = Number(appData.profile && appData.profile.currentWeightLbs);
  if (Number.isFinite(profileWeightLbs) && profileWeightLbs > 0) return profileWeightLbs;
  const plan = appData.caloriePlan;
  if (Number.isFinite(plan.currentWeightLbs) && plan.currentWeightLbs > 0) return plan.currentWeightLbs;
  return plan.bmr && Number.isFinite(plan.bmr.weightLbs) && plan.bmr.weightLbs > 0
    ? plan.bmr.weightLbs
    : null;
}

function syncProfileCurrentWeight() {
  const latestLoggedEntry = getLatestLoggedWeightEntry();
  if (!latestLoggedEntry || appData.profile.currentWeightLbs === latestLoggedEntry.weightLbs) return false;
  appData.profile.currentWeightLbs = latestLoggedEntry.weightLbs;
  return true;
}

function getWeightForDate(dateStr) {
  const weightLog = Number(appData.weightLogs[dateStr]);
  if (Number.isFinite(weightLog) && weightLog > 0) return weightLog;
  const checkIn = appData.caloriePlan.weightEntries[dateStr];
  const checkInWeight = Number(checkIn && checkIn.weightLbs);
  return Number.isFinite(checkInWeight) && checkInWeight > 0 ? checkInWeight : null;
}

function migrateWeightCheckInsToDailyLogs() {
  const entries = appData.caloriePlan.weightEntries || {};
  let migrated = false;
  Object.keys(entries).forEach(date => {
    const existingWeight = Number(appData.weightLogs[date]);
    if (!Number.isFinite(getUtcDayNumber(date)) ||
        (Number.isFinite(existingWeight) && existingWeight > 0)) return;
    const weightLbs = Number(entries[date] && entries[date].weightLbs);
    if (Number.isFinite(weightLbs) && weightLbs > 0) {
      appData.weightLogs[date] = weightLbs;
      migrated = true;
    }
  });
  return migrated;
}

function ensureTodayWeightSnapshot() {
  const today = getTodayDateStr();
  if (Number.isFinite(Number(appData.weightLogs[today])) && Number(appData.weightLogs[today]) > 0) return false;
  const latestWeightLbs = getLatestKnownWeightLbs();
  if (!Number.isFinite(latestWeightLbs) || latestWeightLbs <= 0) return false;
  appData.weightLogs[today] = latestWeightLbs;
  saveData();
  return true;
}

function scheduleNextDailyWeightSnapshot() {
  if (dailyWeightSnapshotTimer !== null) window.clearTimeout(dailyWeightSnapshotTimer);
  const now = new Date();
  const nextMidnight = new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1);
  dailyWeightSnapshotTimer = window.setTimeout(() => {
    if (ensureTodayWeightSnapshot()) renderAll();
    scheduleNextDailyWeightSnapshot();
  }, Math.max(1000, nextMidnight.getTime() - now.getTime()));
}

function saveTodaysWeight(weight, unit, persist = true) {
  const numericWeight = Number(weight);
  if (!Number.isFinite(numericWeight) || numericWeight <= 0) return false;
  const today = getTodayDateStr();
  const weightLbs = weightToLbs(numericWeight, unit);
  appData.weightLogs[today] = weightLbs;
  appData.profile.currentWeightLbs = weightLbs;
  appData.caloriePlan.currentWeightLbs = weightLbs;
  appData.caloriePlan.weightEntries[today] = { weight: numericWeight, unit, weightLbs };
  if (appData.caloriePlan.bmr) appData.caloriePlan.bmr.weightLbs = weightLbs;
  appData.targets.calories = getDailyCalorieTarget(currentDateStr);
  if (appData.caloriePlan.active) syncMacroTargetsToCalories(appData.targets.calories);
  if (persist) saveData();
  return true;
}

function getCurrentGoalWeightLbs() {
  return getLatestKnownWeightLbs();
}

function calculateGoalPlanMetrics(currentWeightLbs, goalWeightLbs, timeframeWeeks) {
  const plan = appData.caloriePlan;
  const current = currentWeightLbs === undefined ? getCurrentGoalWeightLbs() : currentWeightLbs;
  const goal = goalWeightLbs === undefined ? plan.goalWeightLbs : goalWeightLbs;
  const weeks = timeframeWeeks === undefined ? plan.timeframeWeeks : timeframeWeeks;
  if (!Number.isFinite(current) || current <= 0 ||
      !Number.isFinite(goal) || goal <= 0 ||
      !Number.isFinite(weeks) || weeks <= 0) {
    return { valid: false, weeklyRateLbs: 0, autoGoalOffset: 0, isAggressive: false };
  }
  const weeklyRateLbs = (goal - current) / weeks;
  return {
    valid: true,
    weeklyRateLbs,
    autoGoalOffset: Math.round(weeklyRateLbs * 500),
    isAggressive: weeklyRateLbs > 1 || weeklyRateLbs < -2
  };
}

function formatWeeklyWeightRate(rateLbs, unit) {
  const rateInSelectedUnit = weightFromLbs(rateLbs, unit);
  const selectedUnitText = `${rateInSelectedUnit >= 0 ? '+' : ''}${rateInSelectedUnit.toFixed(2)} ${unit}/week`;
  if (unit !== 'kg') return selectedUnitText;
  return `${selectedUnitText} (${rateLbs >= 0 ? '+' : ''}${rateLbs.toFixed(2)} lb/week)`;
}

function getAutoGoalOffset() {
  const metrics = calculateGoalPlanMetrics();
  return metrics.valid ? metrics.autoGoalOffset : 0;
}

function calculateBmr(bmrInputs) {
  if (!bmrInputs || !Number.isFinite(bmrInputs.weightLbs) || bmrInputs.weightLbs <= 0 ||
      !Number.isFinite(bmrInputs.heightInches) || bmrInputs.heightInches <= 0 ||
      !Number.isFinite(bmrInputs.age) || bmrInputs.age <= 0) {
    return null;
  }
  const weightKg = bmrInputs.weightLbs * 0.45359237;
  const heightCm = bmrInputs.heightInches * 2.54;
  return 10 * weightKg + 6.25 * heightCm - 5 * bmrInputs.age +
    (bmrInputs.sex === 'female' ? -161 : 5);
}

function getCalorieTargetBreakdown(dateStr = currentDateStr) {
  const plan = appData.caloriePlan;
  const bmrInputs = plan.active && plan.bmr
    ? { ...plan.bmr, weightLbs: getCurrentGoalWeightLbs() || plan.bmr.weightLbs }
    : null;
  const bmr = calculateBmr(bmrInputs);
  if (bmr === null) return null;

  let activityMultiplier = Number(plan.bmr.manualActivityMultiplier) || 1.2;
  if (plan.activityMode === 'calendar') {
    const pattern = getSchedulePattern();
    const workoutDays = pattern.filter(day => day === 'workout').length;
    const workoutRatio = workoutDays / pattern.length;
    activityMultiplier = 1.2 + workoutRatio * 0.55;
    if (plan.dailyTargetMode === 'cycle_adjusted') {
      activityMultiplier = getScheduleStatusForDate(dateStr).isWorkoutDay ? 1.75 : 1.2;
    }
  }

  const goalOffset = plan.useManualGoalOffset
    ? plan.manualGoalOffset
    : getAutoGoalOffset();
  const adjustmentOffset = Number(plan.calorieAdjustmentOffset) || 0;
  const calories = Math.max(1200, Math.round(
    bmr * activityMultiplier + goalOffset + adjustmentOffset
  ));
  return { bmr, activityMultiplier, goalOffset, adjustmentOffset, calories };
}

function getDailyCalorieTarget(dateStr = currentDateStr) {
  const breakdown = getCalorieTargetBreakdown(dateStr);
  return breakdown ? breakdown.calories : Number(appData.targets.calories) || 2000;
}

function calculateMacrosFromCalories(targetCalories) {
  const calories = Number(targetCalories);
  const protein = Math.round(calories * 0.25 / 4 * 100) / 100;
  const fat = Math.round(calories * 0.25 / 9 * 100) / 100;
  const carbs = Math.round((calories - protein * 4 - fat * 9) / 4 * 100) / 100;
  return { protein, carbs, fat };
}

function getDailyTargets(dateStr = currentDateStr) {
  const calories = getDailyCalorieTarget(dateStr);
  const macros = !appData.caloriePlan.manualMacrosLocked
    ? calculateMacrosFromCalories(calories)
    : {
        protein: Number(appData.targets.protein) || 0,
        carbs: Number(appData.targets.carbs) || 0,
        fat: Number(appData.targets.fat) || 0
      };
  return {
    calories,
    ...macros,
    microsGoals: { fiber: calories * 0.014, saturatedFat: calories * 0.1 / 9 }
  };
}

function syncMacroTargetsToCalories(targetCalories) {
  if (!appData.caloriePlan.manualMacrosLocked) {
    Object.assign(appData.targets, calculateMacrosFromCalories(targetCalories));
  }
}

function updateCycleCaloriePreview() {
  const preview = document.getElementById('cycle-calorie-preview');
  if (!preview) return;
  const pattern = getSchedulePattern();
  const workoutDays = pattern.filter(day => day === 'workout').length;
  const workoutRatio = workoutDays / pattern.length;
  const baseline = 1.2 + workoutRatio * 0.55;
  preview.textContent = `Calendar pattern: ${workoutDays}/${pattern.length} workout days • Baseline multiplier ${baseline.toFixed(2)}. Cycle-adjusted uses 1.75 on workout days and 1.20 on rest days.`;
}

function updateGoalPlanPreview() {
  const ratePreview = document.getElementById('goal-plan-rate-preview');
  const offsetPreview = document.getElementById('goal-plan-offset-preview');
  const warning = document.getElementById('goal-plan-warning');
  if (!ratePreview || !offsetPreview || !warning) return;

  const unit = document.getElementById('goal-weight-unit').value;
  const currentRaw = document.getElementById('goal-current-weight').value.trim();
  const goalRaw = document.getElementById('goal-target-weight').value.trim();
  const weeksRaw = document.getElementById('goal-timeframe-weeks').value.trim();
  const metrics = calculateGoalPlanMetrics(
    currentRaw ? weightToLbs(Number(currentRaw), unit) : null,
    goalRaw ? weightToLbs(Number(goalRaw), unit) : null,
    weeksRaw ? Number(weeksRaw) : null
  );
  if (!metrics.valid) {
    ratePreview.textContent = 'Enter a current weight, goal weight, and timeframe';
    offsetPreview.textContent = '—';
    warning.classList.add('hidden');
    return;
  }

  const rateInSelectedUnit = weightFromLbs(metrics.weeklyRateLbs, unit);
  const sign = rateInSelectedUnit > 0 ? '+' : '';
  ratePreview.textContent = `${sign}${rateInSelectedUnit.toFixed(2)} ${unit}/week` +
    (unit === 'kg' ? ` (${metrics.weeklyRateLbs >= 0 ? '+' : ''}${metrics.weeklyRateLbs.toFixed(2)} lb/week)` : '');
  offsetPreview.textContent = `${metrics.autoGoalOffset >= 0 ? '+' : ''}${metrics.autoGoalOffset} kcal/day`;

  if (metrics.isAggressive) {
    warning.textContent = 'This pace may be aggressive. Consider a more gradual timeframe; the calculator will not block this goal.';
    warning.classList.remove('hidden');
  } else {
    warning.classList.add('hidden');
  }
}

function getWeeklyWeightTrend() {
  const todayDay = getUtcDayNumber(getTodayDateStr());
  const entries = appData.caloriePlan.weightEntries || {};
  const currentWeights = [];
  const previousWeights = [];

  Object.keys(entries).forEach(date => {
    const day = getUtcDayNumber(date);
    const weightLbs = Number(entries[date] && entries[date].weightLbs);
    if (!Number.isFinite(day) || !Number.isFinite(weightLbs) || weightLbs <= 0) return;
    if (day >= todayDay - 6 && day <= todayDay) currentWeights.push(weightLbs);
    else if (day >= todayDay - 13 && day <= todayDay - 7) previousWeights.push(weightLbs);
  });

  if (!currentWeights.length || !previousWeights.length) {
    return { valid: false, currentAverage: null, previousAverage: null };
  }
  const average = values => values.reduce((total, value) => total + value, 0) / values.length;
  const currentAverage = average(currentWeights);
  const previousAverage = average(previousWeights);
  return {
    valid: true,
    currentAverage,
    previousAverage,
    actualWeeklyRateLbs: currentAverage - previousAverage
  };
}

function renderWeeklyCheckInResult() {
  const result = document.getElementById('weekly-checkin-result');
  const message = document.getElementById('weekly-checkin-message');
  const confirmButton = document.getElementById('confirm-checkin-adjustment-btn');
  const adjustmentLabel = document.getElementById('weekly-checkin-adjustment');
  if (!result || !message || !confirmButton || !adjustmentLabel) return;

  adjustmentLabel.textContent = `Current check-in adjustment: ${appData.caloriePlan.calorieAdjustmentOffset >= 0 ? '+' : ''}${appData.caloriePlan.calorieAdjustmentOffset} kcal/day`;
  if (!lastWeeklyCheckInMessage) {
    result.classList.add('hidden');
    return;
  }
  result.classList.remove('hidden');
  message.textContent = lastWeeklyCheckInMessage;
  if (pendingCalorieAdjustment) {
    confirmButton.textContent = `Confirm ${pendingCalorieAdjustment > 0 ? '+' : ''}${pendingCalorieAdjustment} kcal/day adjustment`;
    confirmButton.classList.remove('hidden');
  } else {
    confirmButton.classList.add('hidden');
  }
}

function setRingProgress(ringId, pct) {
  const ring = document.getElementById(ringId);
  if (!ring) return;
  const circumference = 138.23; // 2 * pi * 22
  const offset = circumference * (1 - Math.max(0, Math.min(100, pct)) / 100);
  ring.style.strokeDashoffset = offset;
}

function calculate30DayAdherence() {
  const today = new Date();
  let daysWithLogs = 0;
  for (let i = 0; i < 30; i++) {
    const d = new Date(today);
    d.setDate(d.getDate() - i);
    const dStr = formatDateToStr(d);
    const hasWorkout = (appData.workoutHistory || []).some(w => w.date === dStr);
    const hasNutrition = (appData.logs[dStr] || []).length > 0;
    if (hasWorkout || hasNutrition) daysWithLogs++;
  }
  return Math.round((daysWithLogs / 30) * 100);
}

function calculateCurrentStreak() {
  const today = new Date();
  let streak = 0;
  for (let i = 0; i < 365; i++) {
    const d = new Date(today);
    d.setDate(d.getDate() - i);
    const dStr = formatDateToStr(d);
    const hasWorkout = (appData.workoutHistory || []).some(w => w.date === dStr);
    const hasNutrition = (appData.logs[dStr] || []).length > 0;
    if (hasWorkout || hasNutrition) {
      streak++;
    } else if (i === 0) {
      continue;
    } else {
      break;
    }
  }
  return streak;
}

function renderDateDisplay() {
  const dateText = document.getElementById('date-text');
  if (dateText) {
    dateText.textContent = getFriendlyDateLabel(currentDateStr);
  }
}

function parseFoodQuantity(input) {
  const value = String(input || '').trim();
  const numberPattern = '(?:\\d+(?:\\.\\d*)?|\\.\\d+)';
  let quantity = null;
  let match = value.match(new RegExp(`^(${numberPattern})$`));

  if (match) {
    quantity = Number(match[1]);
  } else {
    match = value.match(new RegExp(`^(${numberPattern})\\s+(${numberPattern})\\/(${numberPattern})$`));
    if (match) {
      const denominator = Number(match[3]);
      if (denominator > 0) quantity = Number(match[1]) + Number(match[2]) / denominator;
    } else {
      match = value.match(new RegExp(`^(${numberPattern})\\/(${numberPattern})$`));
      if (match) {
        const denominator = Number(match[2]);
        if (denominator > 0) quantity = Number(match[1]) / denominator;
      }
    }
  }

  return Number.isFinite(quantity) && quantity > 0 ? quantity : null;
}

function calculateFoodAmount(quantityInput, unit, servingGrams, densityGPerMl = 1) {
  const quantity = parseFoodQuantity(quantityInput);
  if (!quantity) return null;

  const savedServingGrams = Number(servingGrams);
  const density = Number(densityGPerMl);
  const effectiveDensity = Number.isFinite(density) && density > 0 ? density : 1;
  let grams;

  switch (unit) {
    case 'mL':
      grams = quantity * effectiveDensity;
      break;
    case 'cup':
      grams = quantity * 240 * effectiveDensity;
      break;
    case 'tbsp':
      grams = quantity * 15 * effectiveDensity;
      break;
    case 'tsp':
      grams = quantity * 5 * effectiveDensity;
      break;
    case 'unit':
      grams = quantity * (Number.isFinite(savedServingGrams) && savedServingGrams > 0 ? savedServingGrams : 100);
      break;
    case 'g':
    default:
      grams = quantity;
      break;
  }

  if (!Number.isFinite(grams) || grams <= 0) return null;
  return { quantity, grams, factor: grams / 100 };
}

function positiveFoodNumber(value) {
  const number = Number(value);
  return Number.isFinite(number) && number > 0 ? number : null;
}

// Daily Values for adults and children 4+: U.S. Nutrition Facts labeling.
const MICRO_NUTRIENTS = {
  General: {
    fiber: ['Fiber', 'g', 28, '1079', 'fiber', ['fiber, total dietary']],
    sugar: ['Total sugar', 'g', null, '2000', 'sugars', ['sugars, total including nlea', 'sugars, total']],
    saturatedFat: ['Saturated fat', 'g', 20, '1258', 'saturated-fat', ['fatty acids, total saturated']],
    cholesterol: ['Cholesterol', 'mg', 300, '1253', 'cholesterol', ['cholesterol']]
  },
  Vitamins: {
    vitaminA: ['Vitamin A', 'mcg', 900, '1106', 'vitamin-a', ['vitamin a, rae']],
    vitaminB1: ['Vitamin B1', 'mg', 1.2, '1165', 'vitamin-b1', ['thiamin']],
    vitaminB2: ['Vitamin B2', 'mg', 1.3, '1166', 'vitamin-b2', ['riboflavin']],
    vitaminB3: ['Vitamin B3', 'mg', 16, '1167', 'vitamin-pp', ['niacin']],
    vitaminB6: ['Vitamin B6', 'mg', 1.7, '1175', 'vitamin-b6', ['vitamin b-6']],
    folate: ['Folate', 'mcg', 400, '1177', 'vitamin-b9', ['folate, dfe']],
    vitaminB12: ['Vitamin B12', 'mcg', 2.4, '1178', 'vitamin-b12', ['vitamin b-12']],
    vitaminC: ['Vitamin C', 'mg', 90, '1162', 'vitamin-c', ['vitamin c, total ascorbic acid']],
    vitaminD: ['Vitamin D', 'mcg', 20, '1114', 'vitamin-d', ['vitamin d (d2 + d3)']],
    vitaminE: ['Vitamin E', 'mg', 15, '1109', 'vitamin-e', ['vitamin e (alpha-tocopherol)']],
    vitaminK: ['Vitamin K', 'mcg', 120, '1185', 'vitamin-k', ['vitamin k (phylloquinone)']]
  },
  Minerals: {
    sodium: ['Sodium', 'mg', 2300, '1093', 'sodium', ['sodium, na']],
    potassium: ['Potassium', 'mg', 4700, '1092', 'potassium', ['potassium, k']],
    calcium: ['Calcium', 'mg', 1300, '1087', 'calcium', ['calcium, ca']],
    iron: ['Iron', 'mg', 18, '1089', 'iron', ['iron, fe']],
    magnesium: ['Magnesium', 'mg', 420, '1090', 'magnesium', ['magnesium, mg']],
    zinc: ['Zinc', 'mg', 11, '1095', 'zinc', ['zinc, zn']]
  }
};

const MICRO_FIELDS = Object.assign({}, ...Object.values(MICRO_NUTRIENTS));
const USDA_MICRO_NUMBERS = {
  fiber: '291', sugar: '269', saturatedFat: '606', cholesterol: '601',
  vitaminA: '320', vitaminB1: '404', vitaminB2: '405', vitaminB3: '406',
  vitaminB6: '415', folate: '435', vitaminB12: '418', vitaminC: '401',
  vitaminD: '328', vitaminE: '323', vitaminK: '430', sodium: '307',
  potassium: '306', calcium: '301', iron: '303', magnesium: '304', zinc: '309'
};

function normalizeMicros(micros) {
  const result = {};
  if (!micros || typeof micros !== 'object' || Array.isArray(micros)) return result;
  Object.keys(MICRO_FIELDS).forEach(key => {
    const value = micros[key];
    if (value !== null && value !== '' && value !== undefined && Number.isFinite(Number(value)) && Number(value) >= 0) {
      result[key] = Number(value);
    }
  });
  return result;
}

function scaleMicros(micros, factor) {
  const result = {};
  if (!Number.isFinite(factor) || factor < 0) return result;
  Object.entries(normalizeMicros(micros)).forEach(([key, value]) => { result[key] = value * factor; });
  return result;
}

function sumMicros(items) {
  const result = {};
  items.forEach(item => {
    Object.entries(normalizeMicros(item && item.micros)).forEach(([key, value]) => {
      result[key] = (result[key] || 0) + value;
    });
  });
  return result;
}

function rescaleEntryMicros(item, amount, unit) {
  if (!item) return {};
  const original = calculateFoodAmount(
    item.quantityInput || (item.grams ? String(item.grams) : '1'),
    item.unit || 'g', item.unitGramWeight, item.densityGPerMl
  );
  if (!original) return normalizeMicros(item.micros);
  const snapshot = item.foodSnapshot || {};
  const serving = snapshot.serving || {};
  const basis = { macroBasis: snapshot.macroBasis, servingQuantity: serving.quantity, servingGrams: serving.servingGrams || serving.grams };
  const factor = getFoodMacroFactor(basis, { ...amount, unit }) /
    getFoodMacroFactor(basis, { ...original, unit: item.unit || 'g' });
  return scaleMicros(item.micros, factor);
}

function extractOffMicros(nutriments) {
  const result = {};
  Object.entries(MICRO_FIELDS).forEach(([key, info]) => {
    const raw = nutriments[`${info[4]}_100g`];
    if (raw === null || raw === undefined || raw === '' || !Number.isFinite(Number(raw)) || Number(raw) < 0) return;
    result[key] = Number(raw) * (info[1] === 'g' ? 1 : info[1] === 'mg' ? 1000 : 1000000);
  });
  return result;
}

function extractUsdaMicros(nutrients) {
  const result = {};
  Object.entries(MICRO_FIELDS).forEach(([key, info]) => {
    const nutrient = (Array.isArray(nutrients) ? nutrients : []).find(item => {
      const id = String(item.nutrientId || (item.nutrient && item.nutrient.id) || '');
      const number = String(item.nutrientNumber || (item.nutrient && item.nutrient.number) || '');
      const name = String(item.nutrientName || (item.nutrient && item.nutrient.name) || '').toLowerCase().trim();
      return id === info[3] || number === USDA_MICRO_NUMBERS[key] || info[5].includes(name);
    });
    if (!nutrient) return;
    const raw = nutrient.value ?? nutrient.amount;
    const unit = String(nutrient.unitName || (nutrient.nutrient && nutrient.nutrient.unitName) || '').toLowerCase().replace('µ', 'u').replace('μ', 'u');
    const unitInGrams = { g: 1, mg: 0.001, ug: 0.000001, mcg: 0.000001 }[unit];
    if (raw === null || raw === undefined || raw === '' || !Number.isFinite(Number(raw)) || Number(raw) < 0 || !unitInGrams) return;
    const targetInGrams = { g: 1, mg: 0.001, mcg: 0.000001 }[info[1]];
    result[key] = Number(raw) * unitInGrams / targetInGrams;
  });
  return result;
}

function renderMicrosBreakdown(micros, goals = getDailyTargets().microsGoals) {
  const values = normalizeMicros(micros);
  const format = value => new Intl.NumberFormat(undefined, { maximumFractionDigits: 2 }).format(value);
  return Object.entries(MICRO_NUTRIENTS).map(([group, nutrients]) => `
    <section class="micros-group"><h4>${group}</h4>
      ${Object.entries(nutrients).map(([key, [label, unit, dv]]) => {
        const value = values[key] || 0;
        const isGoal = Object.prototype.hasOwnProperty.call(goals, key);
        const target = isGoal ? goals[key] : dv;
        const percentage = target ? Math.round(value / target * 100) : null;
        return `<div class="micros-row"><div class="micros-label"><span>${label}</span><span>${format(value)}${target ? ` / ${format(target)}` : ''} ${unit} • ${target ? `${percentage}% ${isGoal ? 'goal' : 'DV'}` : 'No DV'}</span></div>
          ${target ? `<div class="progress-bar-bg small"><div class="progress-bar-fill cal-fill" style="width:${Math.min(100, percentage)}%"></div></div>` : ''}</div>`;
      }).join('')}
    </section>`).join('') +
    '<p class="section-desc">Fiber and saturated fat use calorie-based daily goals (14 g per 1,000 kcal and 10% of calories). Other values use U.S. Daily Values for adults and children 4+. Missing nutrient data is counted as zero; OFF packaged items only include micronutrients listed on the label unless supplemented by USDA.</p>';
}

function renderMicrosSourceBadge(item) {
  const sources = new Set();
  const collect = value => {
    if (!value) return;
    if (value.microsSource) sources.add(value.microsSource);
    if (Array.isArray(value.ingredients)) value.ingredients.forEach(collect);
  };
  collect(item);
  collect(item && item.foodSnapshot);
  return [['usda_barcode', 'USDA barcode'], ['usda_estimate', 'USDA est.']]
    .filter(([source]) => sources.has(source))
    .map(([, label]) => `<span class="badge micros-source-badge" title="Some micronutrients were filled from USDA">${label}</span>`)
    .join(' ');
}

function getDatesMicros(dates) {
  return sumMicros(dates.flatMap(date => Array.isArray(appData.logs[date]) ? appData.logs[date] : []));
}

function setupMicrosControls() {
  const trigger = document.getElementById('open-micros-btn');
  const modal = document.getElementById('micros-modal');
  const open = () => {
    const sources = (appData.logs[currentDateStr] || []).filter(item => renderMicrosSourceBadge(item));
    document.getElementById('micros-modal-content').innerHTML =
      (sources.length ? `<p class="section-desc">Micronutrient sources: ${sources.map(item =>
        `${escapeHtml(item.name)} ${renderMicrosSourceBadge(item)}`).join(', ')}</p>` : '') +
      renderMicrosBreakdown(getDatesMicros([currentDateStr]), getDailyTargets(currentDateStr).microsGoals);
    modal.classList.remove('hidden');
    document.getElementById('close-micros-btn').focus();
  };
  const close = () => {
    modal.classList.add('hidden');
    trigger.focus();
  };
  trigger.addEventListener('click', open);
  trigger.addEventListener('keydown', event => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      open();
    }
  });
  document.getElementById('close-micros-btn').addEventListener('click', close);
  modal.addEventListener('keydown', event => { if (event.key === 'Escape') close(); });
}

function foodAmountLabel(item) {
  if (item.quantityInput && item.unit) {
    const unitLabel = item.unit === 'unit' ? 'unit' : item.unit;
    return `${item.quantityInput} ${unitLabel}`;
  }
  return item.grams ? `${item.grams}g` : '';
}

function foodDisplayName(item) {
  if (item.quantityInput && item.unit === 'unit') {
    return `${item.quantityInput} ${item.name}`;
  }
  const amount = foodAmountLabel(item);
  return amount ? `${item.name} (${amount})` : item.name;
}

function getStableFoodSourceId(item) {
  const providedId = item && (item.sourceId || item.fdcId || item.code || item.id);
  if (providedId !== undefined && providedId !== null && String(providedId).trim()) {
    return String(providedId).trim();
  }
  const identity = `${item && item.name || ''}|${item && (item.brand || item.subtitle) || ''}`
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-|-$/g, '');
  return `name-${identity || 'food'}`;
}

function normalizeFavorites(data) {
  if (!Array.isArray(data)) return [];
  const favorites = [];
  data.forEach(item => {
    if (!item || typeof item !== 'object' || Array.isArray(item)) return;
    const source = ['usda', 'off', 'custom'].includes(item.source) ? item.source : null;
    const name = typeof item.name === 'string' ? item.name.trim() : '';
    if (!source || !name) return;
    const idSource = typeof item.id === 'string' && item.id.startsWith(`${source}:`)
      ? item.id.slice(source.length + 1)
      : '';
    const sourceId = String(item.sourceId || idSource || getStableFoodSourceId(item)).trim();
    const originalServing = item.serving && typeof item.serving === 'object' ? item.serving : {};
    const macros = item.macros && typeof item.macros === 'object' ? item.macros : {};
    const servingGrams = positiveFoodNumber(originalServing.servingGrams) ||
      positiveFoodNumber(originalServing.grams) ||
      positiveFoodNumber(item.servingGrams);
    const quantity = String(originalServing.quantity || item.quantityInput ||
      (item.macroBasis === '100g' ? '100' : '1'));
    const unit = String(originalServing.unit || item.unit ||
      (item.macroBasis === '100g' ? 'g' : 'unit'));
    const addedAt = typeof item.addedAt === 'string' && Number.isFinite(Date.parse(item.addedAt))
      ? item.addedAt
      : new Date().toISOString();
    const macroBasis = ['100g', 'serving', 'entry'].includes(item.macroBasis)
      ? item.macroBasis
      : source === 'custom' ? 'serving' : '100g';
    const numberOrZero = value => Number.isFinite(Number(value)) ? Number(value) : 0;
    favorites.push({
      ...item,
      id: `${source}:${sourceId}`,
      source,
      sourceId,
      name,
      ...(typeof item.brand === 'string' && item.brand.trim() ? { brand: item.brand.trim() } : {}),
      serving: {
        ...originalServing,
        quantity,
        unit,
        grams: servingGrams,
        servingGrams,
        densityGPerMl: positiveFoodNumber(originalServing.densityGPerMl) ||
          positiveFoodNumber(item.densityGPerMl)
      },
      macros: {
        ...macros,
        kcal: numberOrZero(macros.kcal ?? item.kcal),
        protein: numberOrZero(macros.protein ?? item.protein),
        carbs: numberOrZero(macros.carbs ?? item.carbs),
        fat: numberOrZero(macros.fat ?? item.fat)
      },
      macroBasis,
      micros: normalizeMicros(item.micros),
      addedAt
    });
  });
  return [...new Map(favorites.map(favorite => [favorite.id, favorite])).values()];
}

function createFoodFavoriteSnapshot(item, addedAt = new Date().toISOString()) {
  const source = ['usda', 'off'].includes(item && item.source) ? item.source : 'off';
  const sourceId = getStableFoodSourceId(item);
  const servingGrams = positiveFoodNumber(item && item.servingGrams);
  return normalizeFavorites([{
    id: `${source}:${sourceId}`,
    source,
    sourceId,
    name: item && item.name || 'Food',
    brand: item && (item.brand || (source === 'off' ? item.subtitle : '')),
    serving: {
      quantity: servingGrams ? '1' : '100',
      unit: servingGrams ? 'unit' : 'g',
      grams: servingGrams || 100,
      servingGrams,
      densityGPerMl: positiveFoodNumber(item && item.densityGPerMl)
    },
    macros: {
      kcal: Number(item && item.cal100g) || 0,
      protein: Number(item && item.protein100g) || 0,
      carbs: Number(item && item.carbs100g) || 0,
      fat: Number(item && item.fat100g) || 0
    },
    macroBasis: '100g',
    micros: normalizeMicros(item && item.micros),
    ...(item && item.microsSource ? { microsSource: item.microsSource } : {}),
    ...(item && item.usdaLookupName ? { usdaLookupName: item.usdaLookupName } : {}),
    addedAt
  }])[0];
}

function createCustomMealFavoriteSnapshot(meal, addedAt = new Date().toISOString()) {
  const servingGrams = positiveFoodNumber(meal && meal.servingGrams);
  return normalizeFavorites([{
    id: `custom:${meal.id}`,
    source: 'custom',
    sourceId: meal.id,
    name: meal.name,
    serving: {
      quantity: '1',
      unit: 'unit',
      grams: servingGrams,
      servingGrams,
      densityGPerMl: positiveFoodNumber(meal.densityGPerMl)
    },
    macros: {
      kcal: Number(meal.perServingCal) || 0,
      protein: Number(meal.perServingProtein) || 0,
      carbs: Number(meal.perServingCarbs) || 0,
      fat: Number(meal.perServingFat) || 0
    },
    macroBasis: 'serving',
    micros: scaleMicros(meal.micros, 1 / (Number(meal.servings) || 1)),
    ingredients: Array.isArray(meal.ingredients) ? meal.ingredients.map(ingredient => ({ ...ingredient })) : [],
    micronutrients: meal.micronutrients || meal.micros || {},
    addedAt
  }])[0];
}

function createLoggedFoodFavoriteSnapshot(item) {
  if (item && item.foodSnapshot) {
    const snapshot = normalizeFavorites([item.foodSnapshot])[0];
    if (snapshot) return { ...snapshot, addedAt: new Date().toISOString() };
  }
  const source = ['usda', 'off', 'custom'].includes(item && item.source) ? item.source : 'custom';
  const sourceId = String(item && (item.sourceId || item.id) || getStableFoodSourceId(item));
  const grams = positiveFoodNumber(item && item.grams);
  return normalizeFavorites([{
    id: `${source}:${sourceId}`,
    source,
    sourceId,
    name: item && item.name || 'Food',
    brand: item && item.brand,
    serving: {
      quantity: String(item && item.quantityInput || '1'),
      unit: String(item && item.unit || 'unit'),
      grams,
      servingGrams: positiveFoodNumber(item && item.unitGramWeight) || grams,
      densityGPerMl: positiveFoodNumber(item && item.densityGPerMl)
    },
    macros: {
      kcal: Number(item && item.calories) || 0,
      protein: Number(item && item.protein) || 0,
      carbs: Number(item && item.carbs) || 0,
      fat: Number(item && item.fat) || 0
    },
    macroBasis: 'entry',
    micros: normalizeMicros(item && item.micros),
    addedAt: new Date().toISOString()
  }])[0];
}

function getResolvedFavorite(favorite) {
  if (favorite.source !== 'custom') return favorite;
  const meal = (appData.customMeals || []).find(item => item.id === favorite.sourceId);
  return meal ? createCustomMealFavoriteSnapshot(meal, favorite.addedAt) : favorite;
}

function getFoodMacroFactor(item, amount) {
  if (!item || item.macroBasis === '100g' || !item.macroBasis) return amount.factor;
  if (amount.unit === 'unit') {
    const baseQuantity = parseFoodQuantity(item.servingQuantity) || 1;
    return amount.quantity / baseQuantity;
  }
  const servingGrams = positiveFoodNumber(item.servingGrams);
  return amount.grams / (servingGrams || 100);
}

function getRecommendedDailyWaterGoal() {
  const profile = appData.profile || {};
  const bmr = (appData.caloriePlan && appData.caloriePlan.bmr) || {};
  const weightLbs = getLatestKnownWeightLbs();
  const profileWeightKg = Number(profile.weightKg);
  const weightKg = Number.isFinite(weightLbs) && weightLbs > 0
    ? weightLbs * 0.45359237
    : Number.isFinite(profileWeightKg) && profileWeightKg > 0 ? profileWeightKg : 70;
  const ageValue = Number(bmr.age || profile.age);
  const age = Number.isFinite(ageValue) && ageValue > 0 ? ageValue : 30;
  const heightInchesValue = Number(bmr.heightInches || profile.heightInches);
  const heightCmValue = Number(profile.heightCm);
  const heightCm = Number.isFinite(heightInchesValue) && heightInchesValue > 0
    ? heightInchesValue * 2.54
    : Number.isFinite(heightCmValue) && heightCmValue > 0 ? heightCmValue : 170;
  const sex = String(bmr.sex || profile.sex || 'male').toLowerCase();
  let recommendedMl = weightKg * 35;
  if (sex === 'male') recommendedMl += 250;
  if (heightCm >= 180) recommendedMl += 150;
  else if (heightCm < 160) recommendedMl -= 100;
  if (age >= 55) recommendedMl -= 150;
  const recommendedBottles = Math.max(3, Math.min(10, Math.round(recommendedMl / 500)));
  const recommendedMlRounded = recommendedBottles * 500;
  return { recommendedMl: recommendedMlRounded, recommendedBottles };
}

function getWaterLogMl(dateStr) {
  const waterMl = Number((appData.waterLogs || {})[dateStr]);
  return Number.isFinite(waterMl) && waterMl > 0 ? waterMl : 0;
}

function formatWaterLiters(waterMl) {
  return `${(waterMl / 1000).toFixed(1)} L`;
}

function renderWaterTracker(targetId, dateStr, editable) {
  const container = document.getElementById(targetId);
  if (!container) return;
  const waterMl = getWaterLogMl(dateStr);
  const { recommendedMl, recommendedBottles } = getRecommendedDailyWaterGoal();
  const waterBottles = Math.floor(waterMl / 500);
  const bottleCount = Math.max(recommendedBottles, waterBottles);
  const bottleIcons = Array.from({ length: bottleCount }, (_, index) => {
    const filled = index < waterBottles;
    return `<span class="water-bottle ${filled ? 'is-filled' : ''}" aria-hidden="true">
      <svg viewBox="0 0 20 42" focusable="false">
        <path class="water-bottle-fill" d="M5 17h10v18.5a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2z"/>
        <path class="water-bottle-outline" d="M7 2h6v6l3 4v23.5a3 3 0 0 1-3 3H7a3 3 0 0 1-3-3V12l3-4z"/>
        <path class="water-bottle-cap" d="M7 2h6v3H7z"/>
      </svg>
    </span>`;
  }).join('');
  const controls = editable
    ? `<div class="water-tracker-controls">
        <button type="button" class="btn btn-xs btn-outline water-adjust-button" data-delta="-1" aria-label="Remove 500 milliliters" ${waterMl <= 0 ? 'disabled' : ''}>-</button>
        <button type="button" class="btn btn-xs btn-outline water-adjust-button" data-delta="1" aria-label="Add 500 milliliters">+</button>
      </div>`
    : '';
  container.innerHTML = `
    <div class="water-tracker-heading">
      <strong>Water • 500 ml Bottles</strong>
      ${controls}
    </div>
    <div class="water-bottles" role="img" aria-label="${waterBottles} of ${recommendedBottles} recommended bottles logged">
      ${bottleIcons}
    </div>
    <div class="water-tracker-readout">${formatWaterLiters(waterMl)} / ${formatWaterLiters(recommendedMl)} goal
      <span>${waterBottles} / ${recommendedBottles} bottles</span>
    </div>
  `;
  if (!editable) return;
  container.querySelectorAll('.water-adjust-button').forEach(button => {
    button.addEventListener('click', () => {
      const delta = Number(button.dataset.delta) * 500;
      appData.waterLogs[dateStr] = Math.max(0, getWaterLogMl(dateStr) + delta);
      saveData();
      renderWaterTracker(targetId, dateStr, editable);
    });
  });
}

function renderDashboard() {
  const logs = appData.logs[currentDateStr] || [];
  const targets = getDailyTargets(currentDateStr);
  const calorieTarget = targets.calories;

  let totalCal = 0;
  let totalProtein = 0;
  let totalCarbs = 0;
  let totalFat = 0;

  logs.forEach(item => {
    totalCal += Number(item.calories) || 0;
    totalProtein += Number(item.protein) || 0;
    totalCarbs += Number(item.carbs) || 0;
    totalFat += Number(item.fat) || 0;
  });

  // Round totals
  totalCal = Math.round(totalCal);
  totalProtein = Math.round(totalProtein * 10) / 10;
  totalCarbs = Math.round(totalCarbs * 10) / 10;
  totalFat = Math.round(totalFat * 10) / 10;

  // Calories Progress
  const calSummaryText = document.getElementById('cal-summary-text');
  const calProgressBar = document.getElementById('cal-progress-bar');
  const calStatusText = document.getElementById('cal-status-text');

  calSummaryText.textContent = `${totalCal} / ${calorieTarget} kcal`;
  const calPct = Math.min(Math.round((totalCal / calorieTarget) * 100), 100);
  calProgressBar.style.width = `${calPct}%`;
  
  if (totalCal > calorieTarget) {
    calProgressBar.classList.add('exceeded-fill');
    calStatusText.textContent = `${totalCal - calorieTarget} kcal over target`;
    calStatusText.style.color = 'var(--danger)';
  } else {
    calProgressBar.classList.remove('exceeded-fill');
    calStatusText.textContent = `${calorieTarget - totalCal} kcal left`;
    calStatusText.style.color = 'var(--text-muted)';
  }

  // Helper macro bar updater
  updateMacroProgress('protein', totalProtein, targets.protein, 'g');
  updateMacroProgress('carbs', totalCarbs, targets.carbs, 'g');
  updateMacroProgress('fat', totalFat, targets.fat, 'g');
  renderWaterTracker('nutrition-water-tracker', currentDateStr, true);
}

function updateMacroProgress(macroName, val, target, unit) {
  const valText = document.getElementById(`${macroName}-val-text`);
  const progressBar = document.getElementById(`${macroName}-progress-bar`);
  const statusText = document.getElementById(`${macroName}-status-text`);

  valText.textContent = `${val} / ${target}${unit}`;
  const pct = target > 0 ? Math.min(Math.round((val / target) * 100), 100) : (val > 0 ? 100 : 0);
  progressBar.style.width = `${pct}%`;

  if (val > target) {
    progressBar.classList.add('exceeded-fill');
    statusText.textContent = `${formatReportNumber(val - target, 2)}${unit} over`;
    statusText.style.color = 'var(--danger)';
  } else {
    progressBar.classList.remove('exceeded-fill');
    statusText.textContent = `${formatReportNumber(target - val, 2)}${unit} left`;
    statusText.style.color = 'var(--text-muted)';
  }
}

function renderMealLists() {
  const logs = appData.logs[currentDateStr] || [];
  const meals = ['Breakfast', 'Lunch', 'Dinner', 'Snacks'];

  meals.forEach(meal => {
    const listEl = document.getElementById(`${meal.toLowerCase()}-food-list`);
    const totalCalEl = document.getElementById(`${meal.toLowerCase()}-cal-total`);
    if (!listEl) return;

    listEl.innerHTML = '';
    const mealItems = logs.filter(item => (item.mealSlot || 'Snacks') === meal);
    let mealCalSum = 0;

    mealItems.forEach(item => {
      mealCalSum += Number(item.calories) || 0;
      const foodFavorite = createLoggedFoodFavoriteSnapshot(item);
      const isFavorite = foodFavorite && (appData.favorites || []).some(favorite => favorite.id === foodFavorite.id);

      const li = document.createElement('li');
      li.className = 'food-item';
      li.innerHTML = `
        <div class="food-details">
          <div class="food-main">
            <span>${escapeHtml(foodDisplayName(item))}</span>
            ${renderMicrosSourceBadge(item)}
          </div>
          <div class="food-sub">
            <span>P: ${item.protein}g</span>
            <span>C: ${item.carbs}g</span>
            <span>F: ${item.fat}g</span>
          </div>
        </div>
        <div class="food-right">
          <span class="food-cal">${Math.round(item.calories)} kcal</span>
          <button type="button" class="food-favorite-toggle" aria-pressed="${isFavorite}" aria-label="${isFavorite ? 'Remove from' : 'Add to'} favorites">${isFavorite ? '★' : '☆'}</button>
          <button type="button" class="btn btn-xs btn-outline food-edit-btn" data-id="${item.id}" aria-label="Edit food entry">Edit</button>
          <button class="delete-btn" data-id="${item.id}" aria-label="Delete item">
            <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
              <polyline points="3 6 5 6 21 6"></polyline>
              <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
            </svg>
          </button>
        </div>
      `;

      // Single item delete click handler
      li.querySelector('.delete-btn').addEventListener('click', () => {
        deleteFoodEntry(item.id);
      });
      li.querySelector('.food-edit-btn').addEventListener('click', () => editFoodEntry(item.id));
      li.querySelector('.food-favorite-toggle').addEventListener('click', event => {
        const favorited = toggleFoodFavorite(foodFavorite);
        event.currentTarget.textContent = favorited ? '★' : '☆';
        event.currentTarget.setAttribute('aria-pressed', String(favorited));
        event.currentTarget.setAttribute('aria-label', `${favorited ? 'Remove from' : 'Add to'} favorites`);
      });

      listEl.appendChild(li);
    });

    totalCalEl.textContent = `${Math.round(mealCalSum)} kcal`;
  });
}

function renderRepeatsList() {
  const repeatsList = document.getElementById('repeats-list');
  const countBadge = document.getElementById('repeats-count-badge');
  if (!repeatsList) return;

  const repeats = appData.repeats || [];
  countBadge.textContent = repeats.length;
  repeatsList.innerHTML = '';

  if (repeats.length === 0) {
    repeatsList.innerHTML = '<p class="section-desc" style="font-style: italic;">No daily repeat templates configured yet.</p>';
    return;
  }

  repeats.forEach(rep => {
    const row = document.createElement('div');
    row.className = 'repeat-item-row';
    row.innerHTML = `
      <div class="repeat-info">
        <span class="repeat-name">${escapeHtml(rep.name)} (${rep.mealSlot || 'Snacks'})</span>
        <span class="repeat-meta">${rep.calories} kcal | P: ${rep.protein}g C: ${rep.carbs}g F: ${rep.fat}g ${foodAmountLabel(rep) ? `| ${escapeHtml(foodAmountLabel(rep))}` : (rep.grams ? `| ${rep.grams}g` : '')}</span>
      </div>
      <button class="delete-btn" data-id="${rep.id}" aria-label="Delete repeat template">
        <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
          <polyline points="3 6 5 6 21 6"></polyline>
          <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
        </svg>
      </button>
    `;

    row.querySelector('.delete-btn').addEventListener('click', () => {
      deleteRepeatTemplate(rep.id);
    });

    repeatsList.appendChild(row);
  });
}

function renderMyMealsList() {
  const mainList = document.getElementById('mymeals-list');
  const modalList = document.getElementById('modal-mymeals-list');
  const badge = document.getElementById('mymeals-count-badge');
  const customMeals = appData.customMeals || [];

  if (badge) badge.textContent = customMeals.length;

  const renderContainer = (container) => {
    if (!container) return;
    container.innerHTML = '';

    if (customMeals.length === 0) {
      container.innerHTML = '<p class="section-desc" style="font-style: italic;">No custom recipes/meals created yet.</p>';
      return;
    }

    customMeals.forEach(meal => {
      const row = document.createElement('div');
      row.className = 'repeat-item-row custom-meal-row';
      row.innerHTML = `
        <div class="repeat-info">
          <span class="repeat-name">${escapeHtml(meal.name)} (${meal.servings} serv batch)</span>
          <span class="repeat-meta">Per Serv: ${meal.perServingCal} kcal | P: ${meal.perServingProtein}g C: ${meal.perServingCarbs}g F: ${meal.perServingFat}g</span>
        </div>
        <div class="custom-meal-actions">
          <button type="button" class="food-favorite-toggle" aria-pressed="${(appData.favorites || []).some(favorite => favorite.id === `custom:${meal.id}`)}" aria-label="Toggle favorite">${(appData.favorites || []).some(favorite => favorite.id === `custom:${meal.id}`) ? '★' : '☆'}</button>
          <button class="btn btn-xs btn-primary log-meal-btn" data-id="${meal.id}">Log</button>
          <button type="button" class="btn btn-xs btn-outline edit-meal-btn" aria-label="Edit ${escapeHtml(meal.name)}">Edit</button>
          <button class="delete-btn" data-id="${meal.id}" aria-label="Delete meal">
            <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
              <polyline points="3 6 5 6 21 6"></polyline>
              <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
            </svg>
          </button>
        </div>
      `;

      row.querySelector('.log-meal-btn').addEventListener('click', () => {
        logCustomMeal(meal.id);
      });
      row.querySelector('.edit-meal-btn').addEventListener('click', () => {
        document.getElementById('add-food-modal').classList.add('hidden');
        stopBarcodeScanner();
        openCustomMealModal(meal);
      });
      row.querySelector('.food-favorite-toggle').addEventListener('click', event => {
        const favorited = toggleFoodFavorite(createCustomMealFavoriteSnapshot(meal));
        event.currentTarget.textContent = favorited ? '★' : '☆';
        event.currentTarget.setAttribute('aria-pressed', String(favorited));
        event.currentTarget.setAttribute('aria-label', `${favorited ? 'Remove from' : 'Add to'} favorites`);
      });

      row.querySelector('.delete-btn').addEventListener('click', () => {
        deleteCustomMeal(meal.id);
      });

      container.appendChild(row);
    });
  };

  renderContainer(mainList);
  renderContainer(modalList);
}

function toggleFoodFavorite(snapshot) {
  if (!snapshot) return false;
  const favorites = normalizeFavorites(appData.favorites);
  const index = favorites.findIndex(favorite => favorite.id === snapshot.id);
  let favorited = false;
  if (index >= 0) {
    favorites.splice(index, 1);
  } else {
    favorites.push({ ...snapshot, addedAt: new Date().toISOString() });
    favorited = true;
  }
  appData.favorites = normalizeFavorites(favorites);
  saveData();
  renderFavoritesList();
  return favorited;
}

function getFoodSourceBadge(source) {
  if (source === 'usda') return 'USDA';
  if (source === 'off') return 'OFF';
  return 'Custom';
}

function getFoodPreviewItemFromFavorite(favorite) {
  const resolved = getResolvedFavorite(favorite);
  const serving = resolved.serving || {};
  return {
    name: resolved.name,
    brand: resolved.brand || '',
    subtitle: resolved.brand || getFoodSourceBadge(resolved.source),
    source: resolved.source,
    sourceId: resolved.sourceId,
    sourceLabel: getFoodSourceBadge(resolved.source),
    sourceBadge: getFoodSourceBadge(resolved.source),
    cal100g: resolved.macros.kcal,
    protein100g: resolved.macros.protein,
    carbs100g: resolved.macros.carbs,
    fat100g: resolved.macros.fat,
    servingGrams: serving.servingGrams || serving.grams || null,
    densityGPerMl: serving.densityGPerMl || null,
    macroBasis: resolved.macroBasis,
    micros: normalizeMicros(resolved.micros),
    microsSource: resolved.microsSource,
    usdaLookupName: resolved.usdaLookupName,
    servingQuantity: serving.quantity || '1',
    servingUnit: serving.unit || 'unit',
    foodSnapshot: resolved,
    favoriteId: resolved.id
  };
}

function openFavoriteFoodPreview(favorite) {
  selectedSearchItem = getFoodPreviewItemFromFavorite(favorite);
  switchModalTab('search-tab');
  document.getElementById('preview-item-title').textContent = selectedSearchItem.name;
  document.getElementById('preview-item-source-badge').textContent = selectedSearchItem.sourceBadge;
  setFoodPreviewDefaults('preview-item', selectedSearchItem);
  document.getElementById('search-item-preview').classList.remove('hidden');
  updateSearchPreviewCalculations();
  startOffMicrosBackfill(selectedSearchItem, 'preview-item', () => selectedSearchItem);
}

function renderFavoritesList() {
  const container = document.getElementById('favorites-list');
  const favorites = normalizeFavorites(appData.favorites);
  const resolvedFavorites = favorites.map(getResolvedFavorite);
  if (JSON.stringify(resolvedFavorites) !== JSON.stringify(appData.favorites)) {
    appData.favorites = resolvedFavorites;
    saveData();
  }
  if (!container) return;
  container.innerHTML = '';
  if (resolvedFavorites.length === 0) {
    container.innerHTML = '<p class="section-desc favorite-empty-state">No favorites yet. Tap ☆ beside a food or meal to save it here.</p>';
    return;
  }

  resolvedFavorites.forEach(favorite => {
    const row = document.createElement('div');
    row.className = 'favorite-food-row';
    const basisLabel = favorite.macroBasis === '100g'
      ? ' / 100g'
      : favorite.macroBasis === 'entry' ? ' / saved portion' : ' / serving';
    row.innerHTML = `
      <div class="favorite-food-info">
        <div class="favorite-food-name">${escapeHtml(favorite.name)} <span class="badge favorite-source-badge">${getFoodSourceBadge(favorite.source)}</span></div>
        <div class="favorite-food-macros">${Math.round(favorite.macros.kcal)} kcal${basisLabel} • P: ${favorite.macros.protein}g • C: ${favorite.macros.carbs}g • F: ${favorite.macros.fat}g</div>
      </div>
      <div class="favorite-food-actions">
        <button type="button" class="btn btn-xs btn-primary favorite-log-btn">Add / Log</button>
        <button type="button" class="food-favorite-toggle is-favorited" aria-pressed="true" aria-label="Remove ${escapeHtml(favorite.name)} from favorites">★</button>
      </div>
    `;
    row.querySelector('.favorite-log-btn').addEventListener('click', () => openFavoriteFoodPreview(favorite));
    row.querySelector('.food-favorite-toggle').addEventListener('click', () => {
      toggleFoodFavorite(favorite);
    });
    container.appendChild(row);
  });
}

function renderSettingsInputs() {
  // Target manual inputs
  const targets = getDailyTargets(currentDateStr);
  document.getElementById('target-calories').value = targets.calories;
  document.getElementById('target-protein').value = targets.protein;
  document.getElementById('target-carbs').value = targets.carbs;
  document.getElementById('target-fat').value = targets.fat;
  document.getElementById('manual-macros-lock').checked = appData.caloriePlan.manualMacrosLocked === true;
  document.getElementById('micronutrient-target-preview').textContent =
    `Daily goals: fiber ${formatReportNumber(targets.microsGoals.fiber, 2)} g; saturated fat limit ${formatReportNumber(targets.microsGoals.saturatedFat, 2)} g. Vitamins and minerals use FDA Daily Values.`;

  // Preferences
  document.getElementById('country-select').value = appData.settings.country || 'United States';
  document.getElementById('usda-api-key').value = appData.settings.usdaApiKey || '';

  // Profile
  const user = appData.user || { name: 'Jason' };
  renderProfileAvatar();

  const nameInput = document.getElementById('user-name-input');
  if (nameInput) nameInput.value = user.name || 'Jason';

  const caloriePlan = appData.caloriePlan;
  const weightUnit = caloriePlan.weightUnit;
  const currentWeightLbs = getCurrentGoalWeightLbs();
  const bmrInputs = caloriePlan.bmr;
  displayedGoalWeightUnit = weightUnit;

  document.getElementById('calc-weight').value = currentWeightLbs || '';
  document.getElementById('calc-weight').readOnly = Boolean(getLatestWeightEntry());
  document.getElementById('calc-height').value = bmrInputs && bmrInputs.heightInches || '';
  document.getElementById('calc-age').value = bmrInputs && bmrInputs.age || '';
  document.getElementById('calc-sex').value = bmrInputs && bmrInputs.sex || 'male';
  document.getElementById('calc-activity-mode').value = caloriePlan.activityMode;
  document.getElementById('calc-activity').value = String(bmrInputs && bmrInputs.manualActivityMultiplier || 1.55);
  document.getElementById('calc-manual-activity-group').classList.toggle('hidden', caloriePlan.activityMode === 'calendar');
  document.getElementById('cycle-calorie-mode-group').classList.toggle('hidden', caloriePlan.activityMode !== 'calendar');
  document.querySelectorAll('input[name="calorie-distribution"]').forEach(input => {
    input.checked = input.value === caloriePlan.dailyTargetMode;
  });

  document.getElementById('goal-weight-unit').value = weightUnit;
  const goalCurrentWeightInput = document.getElementById('goal-current-weight');
  goalCurrentWeightInput.value = currentWeightLbs
    ? weightFromLbs(currentWeightLbs, weightUnit).toFixed(1)
    : '';
  goalCurrentWeightInput.readOnly = Boolean(getLatestWeightEntry());
  document.getElementById('goal-current-weight-note').classList.toggle('hidden', !getLatestWeightEntry());
  document.getElementById('goal-target-weight').value = Number.isFinite(caloriePlan.goalWeightLbs) && caloriePlan.goalWeightLbs > 0
    ? weightFromLbs(caloriePlan.goalWeightLbs, weightUnit).toFixed(1)
    : '';
  document.getElementById('goal-timeframe-weeks').value = caloriePlan.timeframeWeeks || '';
  document.getElementById('manual-goal-offset-toggle').checked = caloriePlan.useManualGoalOffset;
  document.getElementById('manual-goal-offset').value = caloriePlan.manualGoalOffset;
  document.getElementById('manual-goal-offset-group').classList.toggle('hidden', !caloriePlan.useManualGoalOffset);
  document.getElementById('checkin-weight').value = currentWeightLbs
    ? weightFromLbs(currentWeightLbs, weightUnit).toFixed(1)
    : '';
  document.getElementById('checkin-weight-unit-label').textContent = weightUnit;
  updateGoalPlanPreview();
  updateCycleCaloriePreview();
  renderWeeklyCheckInResult();

  const pushPull = appData.pushPull;
  document.getElementById('push-pull-goal-pushUps').value = pushPull.goals.pushUps;
  document.getElementById('push-pull-goal-pullUps').value = pushPull.goals.pullUps;
  document.getElementById('push-pull-auto-increase').checked = pushPull.autoIncrease;
  document.getElementById('push-pull-increment').value = String(pushPull.increment);
}

function renderProfileAvatar() {
  const avatarDataUrl = appData.profile && appData.profile.avatarDataUrl;
  const homeImage = document.getElementById('home-user-avatar-image');
  const homePlaceholder = document.getElementById('home-user-avatar-placeholder');
  const previewImage = document.getElementById('profile-picture-preview-image');
  const previewPlaceholder = document.getElementById('profile-picture-placeholder');
  const removeButton = document.getElementById('remove-profile-picture-btn');

  [homeImage, previewImage].forEach(image => {
    if (!image) return;
    if (avatarDataUrl) {
      image.src = avatarDataUrl;
      image.classList.remove('hidden');
    } else {
      image.removeAttribute('src');
      image.classList.add('hidden');
    }
  });

  [homePlaceholder, previewPlaceholder].forEach(placeholder => {
    if (placeholder) placeholder.classList.toggle('hidden', Boolean(avatarDataUrl));
  });
  if (removeButton) removeButton.classList.toggle('hidden', !avatarDataUrl);
}

function renderCurrentWeightBadge() {
  const badge = document.getElementById('home-current-weight');
  if (!badge) return;
  const currentWeightLbs = getCurrentGoalWeightLbs();
  if (!Number.isFinite(currentWeightLbs) || currentWeightLbs <= 0) {
    badge.textContent = 'Current weight not set';
    badge.classList.add('is-empty');
    return;
  }
  const goalWeightLbs = appData.caloriePlan.goalWeightLbs;
  const goalLabel = Number.isFinite(goalWeightLbs) && goalWeightLbs > 0
    ? ` / ${formatWeightDisplay(goalWeightLbs)} goal`
    : '';
  badge.textContent = `Weight ${formatWeightDisplay(currentWeightLbs)}${goalLabel}`;
  badge.classList.remove('is-empty');
}

// --- CRUD Actions ---
function deleteFoodEntry(id) {
  if (!appData.logs[currentDateStr]) return;
  appData.logs[currentDateStr] = appData.logs[currentDateStr].filter(item => item.id !== id);
  saveData();
  renderAll();
  showToast('Entry removed');
}

function editFoodEntry(id) {
  const item = (appData.logs[currentDateStr] || []).find(entry => entry.id === id);
  if (!item) return;

  openAddFoodModal('dailyLog', item.mealSlot || 'Snacks');
  currentEditingFoodEntryId = id;
  document.getElementById('food-name').value = item.name;
  document.getElementById('food-calories').value = item.calories;
  document.getElementById('food-grams').value = item.gramsOverride || !item.quantityInput ? (item.grams || '') : '';
  document.getElementById('food-protein').value = item.protein;
  document.getElementById('food-carbs').value = item.carbs;
  document.getElementById('food-fat').value = item.fat;
  document.getElementById('food-quantity').value = item.quantityInput || (item.grams ? String(item.grams) : '1');
  document.getElementById('food-unit').value = item.unit || 'g';
  document.getElementById('food-serving-grams').value = item.unitGramWeight || '';
  document.getElementById('food-density').value = item.densityGPerMl || '';
  document.getElementById('food-form-submit-btn').textContent = 'Save Changes';
  switchModalTab('manual-tab');
}

function deleteRepeatTemplate(id) {
  appData.repeats = appData.repeats.filter(rep => rep.id !== id);
  saveData();
  renderAll();
  showToast('Repeat template removed');
}

function deleteCustomMeal(id) {
  appData.customMeals = appData.customMeals.filter(m => m.id !== id);
  saveData();
  renderAll();
  showToast('Custom meal removed');
}

function logCustomMeal(mealId) {
  const meal = appData.customMeals.find(m => m.id === mealId);
  if (!meal) return;

  currentCustomMealToLog = meal;
  document.getElementById('custom-meal-log-title').textContent = `Log ${meal.name}`;
  document.getElementById('custom-meal-log-quantity').value = '1';
  document.getElementById('custom-meal-log-unit').value = 'unit';
  document.getElementById('custom-meal-log-serving-grams').value = meal.servingGrams || '';
  document.getElementById('custom-meal-log-density').value = meal.densityGPerMl || '';
  document.getElementById('custom-meal-log-modal').classList.remove('hidden');
}

// --- Collapsible Sections ---
function setupRepeatsAndMyMealsSections() {
  const setupToggle = (btnId, sectionId, contentId) => {
    const toggleBtn = document.getElementById(btnId);
    if (!toggleBtn) return;
    const section = document.getElementById(sectionId) || toggleBtn.closest('.repeats-section');
    const content = document.getElementById(contentId);

    toggleBtn.addEventListener('click', () => {
      section.classList.toggle('open');
      content.classList.toggle('hidden');
    });
  };

  setupToggle('repeats-toggle-btn', 'repeats-section', 'repeats-content');
  setupToggle('mymeals-toggle-btn', 'mymeals-section', 'mymeals-content');
}

// --- Forms & Calculators ---
function setupFormsAndCalculators() {
  // Calculator Form
  const calcForm = document.getElementById('calculator-form');
  calcForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const enteredWeightLbs = parseFloat(document.getElementById('calc-weight').value);
    const heightInches = parseFloat(document.getElementById('calc-height').value);
    const age = parseInt(document.getElementById('calc-age').value, 10);
    const sex = document.getElementById('calc-sex').value;
    const activityMult = parseFloat(document.getElementById('calc-activity').value);

    if (!enteredWeightLbs || !heightInches || !age) {
      showToast('Please fill out all calculator fields.');
      return;
    }

    const latestWeightEntry = getLatestWeightEntry();
    const currentWeightLbs = latestWeightEntry ? latestWeightEntry.weightLbs : enteredWeightLbs;
    const plan = appData.caloriePlan;
    plan.currentWeightLbs = currentWeightLbs;
    appData.profile.currentWeightLbs = currentWeightLbs;
    appData.weightLogs[getTodayDateStr()] = currentWeightLbs;
    plan.activityMode = document.getElementById('calc-activity-mode').value === 'calendar' ? 'calendar' : 'manual';
    plan.dailyTargetMode = document.querySelector('input[name="calorie-distribution"]:checked').value;
    plan.bmr = {
      weightLbs: currentWeightLbs,
      heightInches,
      age,
      sex,
      manualActivityMultiplier: activityMult
    };
    plan.active = true;
    const targetCal = getDailyCalorieTarget(currentDateStr);
    const macros = plan.manualMacrosLocked ? {
      protein: appData.targets.protein,
      carbs: appData.targets.carbs,
      fat: appData.targets.fat
    } : calculateMacrosFromCalories(targetCal);

    // Save calculated targets
    appData.targets = {
      calories: targetCal,
      ...macros
    };

    saveData();
    renderAll();
    showToast(`Goals applied: ${targetCal} kcal, ${macros.protein}g P, ${macros.carbs}g C, ${macros.fat}g F`);
  });

  // Manual Overrides Form
  const targetsForm = document.getElementById('targets-form');
  const manualCaloriesInput = document.getElementById('target-calories');
  const manualMacrosLock = document.getElementById('manual-macros-lock');
  const manualMacroInputs = ['target-protein', 'target-carbs', 'target-fat']
    .map(id => document.getElementById(id));
  const previewAutomaticMacros = () => {
    if (manualMacrosLock.checked) return;
    const calories = Number(manualCaloriesInput.value);
    if (!Number.isFinite(calories) || calories <= 0) return;
    const macros = calculateMacrosFromCalories(calories);
    document.getElementById('target-protein').value = macros.protein;
    document.getElementById('target-carbs').value = macros.carbs;
    document.getElementById('target-fat').value = macros.fat;
  };
  manualCaloriesInput.addEventListener('input', previewAutomaticMacros);
  manualMacrosLock.addEventListener('change', previewAutomaticMacros);
  manualMacroInputs.forEach(input => {
    input.addEventListener('input', () => {
      manualMacrosLock.checked = true;
    });
  });
  targetsForm.addEventListener('submit', (e) => {
    e.preventDefault();
    appData.caloriePlan.active = false;
    appData.caloriePlan.manualMacrosLocked = manualMacrosLock.checked;
    appData.targets.calories = Number(manualCaloriesInput.value) || 2000;
    if (!manualMacrosLock.checked) {
      syncMacroTargetsToCalories(appData.targets.calories);
    } else {
      appData.targets.protein = Number(document.getElementById('target-protein').value);
      appData.targets.carbs = Number(document.getElementById('target-carbs').value);
      appData.targets.fat = Number(document.getElementById('target-fat').value);
    }

    saveData();
    renderAll();
    showToast('Custom macro goals saved');
  });

  // Preference Country Selector
  const countrySelect = document.getElementById('country-select');
  countrySelect.addEventListener('change', (e) => {
    appData.settings.country = e.target.value;
    saveData();
    showToast(`Country updated to ${e.target.value}`);
  });

  // USDA API Key Input
  const usdaApiKeyInput = document.getElementById('usda-api-key');
  usdaApiKeyInput.addEventListener('change', (e) => {
    appData.settings.usdaApiKey = e.target.value.trim();
    saveData();
    showToast('USDA API Key updated');
  });

  // Profile Settings
  setupProfileSettings();
  setupPushPullTracker();
  setupCaloriePlanControls();
}

function setupCaloriePlanControls() {
  const activityModeSelect = document.getElementById('calc-activity-mode');
  const manualActivityGroup = document.getElementById('calc-manual-activity-group');
  const cycleModeGroup = document.getElementById('cycle-calorie-mode-group');
  activityModeSelect.addEventListener('change', () => {
    const fromCalendar = activityModeSelect.value === 'calendar';
    manualActivityGroup.classList.toggle('hidden', fromCalendar);
    cycleModeGroup.classList.toggle('hidden', !fromCalendar);
    updateCycleCaloriePreview();
  });
  document.querySelectorAll('input[name="calorie-distribution"]').forEach(input => {
    input.addEventListener('change', updateCycleCaloriePreview);
  });

  const goalPlanForm = document.getElementById('goal-plan-form');
  ['goal-current-weight', 'goal-target-weight', 'goal-timeframe-weeks'].forEach(id => {
    document.getElementById(id).addEventListener('input', updateGoalPlanPreview);
  });
  document.getElementById('goal-weight-unit').addEventListener('change', event => {
    const nextUnit = event.target.value;
    const currentInput = document.getElementById('goal-current-weight');
    const targetInput = document.getElementById('goal-target-weight');
    const checkinInput = document.getElementById('checkin-weight');
    [currentInput, targetInput, checkinInput].forEach(input => {
      const value = Number(input.value);
      if (Number.isFinite(value) && value > 0) {
        input.value = weightFromLbs(weightToLbs(value, displayedGoalWeightUnit), nextUnit).toFixed(1);
      }
    });
    displayedGoalWeightUnit = nextUnit;
    appData.caloriePlan.weightUnit = nextUnit;
    saveData();
    document.getElementById('checkin-weight-unit-label').textContent = nextUnit;
    updateGoalPlanPreview();
  });
  document.getElementById('manual-goal-offset-toggle').addEventListener('change', event => {
    document.getElementById('manual-goal-offset-group').classList.toggle('hidden', !event.target.checked);
  });

  goalPlanForm.addEventListener('submit', event => {
    event.preventDefault();
    const unit = document.getElementById('goal-weight-unit').value;
    const currentValue = Number(document.getElementById('goal-current-weight').value);
    const goalValue = Number(document.getElementById('goal-target-weight').value);
    const weeks = Number(document.getElementById('goal-timeframe-weeks').value);
    if (!Number.isFinite(currentValue) || currentValue <= 0 ||
        !Number.isFinite(goalValue) || goalValue <= 0 ||
        !Number.isFinite(weeks) || weeks <= 0) {
      showToast('Enter valid current and goal weights and a timeframe.');
      return;
    }

    const plan = appData.caloriePlan;
    plan.weightUnit = unit;
    const latestWeightEntry = getLatestWeightEntry();
    plan.currentWeightLbs = latestWeightEntry ? latestWeightEntry.weightLbs : weightToLbs(currentValue, unit);
    plan.goalWeightLbs = weightToLbs(goalValue, unit);
    plan.timeframeWeeks = weeks;
    appData.profile.currentWeightLbs = plan.currentWeightLbs;
    appData.weightLogs[getTodayDateStr()] = plan.currentWeightLbs;
    plan.useManualGoalOffset = document.getElementById('manual-goal-offset-toggle').checked;
    plan.manualGoalOffset = Number(document.getElementById('manual-goal-offset').value) || 0;
    if (plan.bmr) plan.bmr.weightLbs = plan.currentWeightLbs;
    const canActivatePlan = calculateBmr(plan.bmr) !== null;
    plan.active = canActivatePlan;
    appData.targets.calories = getDailyCalorieTarget(currentDateStr);
    if (plan.active) syncMacroTargetsToCalories(appData.targets.calories);
    saveData();
    renderAll();
    showToast(canActivatePlan ? 'Goal Plan saved' : 'Goal Plan saved. Complete the calorie calculator to activate it.');
  });

  document.getElementById('weekly-checkin-form').addEventListener('submit', event => {
    event.preventDefault();
    runWeeklyCheckIn();
  });
  document.getElementById('confirm-checkin-adjustment-btn').addEventListener('click', () => {
    if (!pendingCalorieAdjustment) return;
    appData.caloriePlan.calorieAdjustmentOffset += pendingCalorieAdjustment;
    appData.caloriePlan.lastAdjustmentDate = getTodayDateStr();
    appData.targets.calories = getDailyCalorieTarget(currentDateStr);
    if (appData.caloriePlan.active) syncMacroTargetsToCalories(appData.targets.calories);
    lastWeeklyCheckInMessage = `Applied ${pendingCalorieAdjustment > 0 ? '+' : ''}${pendingCalorieAdjustment} kcal/day. Run another check-in after adding more weigh-ins to reassess.`;
    pendingCalorieAdjustment = null;
    saveData();
    renderAll();
    showToast('Weekly calorie adjustment applied');
  });
}

function runWeeklyCheckIn() {
  const rawWeight = Number(document.getElementById('checkin-weight').value);
  const unit = appData.caloriePlan.weightUnit;
  if (!Number.isFinite(rawWeight) || rawWeight <= 0) {
    showToast('Enter a valid weigh-in.');
    return;
  }

  const today = getTodayDateStr();
  if (!saveTodaysWeight(rawWeight, unit, false)) {
    showToast('Enter a valid weigh-in.');
    return;
  }
  pendingCalorieAdjustment = null;

  const trend = getWeeklyWeightTrend();
  const goalMetrics = calculateGoalPlanMetrics();
  if (!trend.valid) {
    lastWeeklyCheckInMessage = 'Weigh-in saved. Add at least one entry in both the latest 7 days and the previous 7 days to compare your trend.';
  } else if (!goalMetrics.valid) {
    lastWeeklyCheckInMessage = 'Weigh-in saved. Set current weight, goal weight, and timeframe in Goal Plan to compare against your target rate.';
  } else if (appData.caloriePlan.lastAdjustmentDate === today) {
    lastWeeklyCheckInMessage = 'Weigh-in saved. A calorie adjustment was already applied today; wait until your next weekly check-in to adjust again.';
  } else {
    const rateDifference = goalMetrics.weeklyRateLbs - trend.actualWeeklyRateLbs;
    const tolerance = 0.1;
    const actualText = formatWeeklyWeightRate(trend.actualWeeklyRateLbs, unit);
    const targetText = formatWeeklyWeightRate(goalMetrics.weeklyRateLbs, unit);
    if (Math.abs(rateDifference) <= tolerance) {
      lastWeeklyCheckInMessage = `On track: your 7-day average changed ${actualText}; target rate is ${targetText}. No calorie adjustment suggested.`;
    } else {
      pendingCalorieAdjustment = rateDifference > 0 ? 100 : -100;
      lastWeeklyCheckInMessage = `Your 7-day average changed ${actualText}; target rate is ${targetText}. Review the suggested ${pendingCalorieAdjustment > 0 ? '+' : ''}${pendingCalorieAdjustment} kcal/day adjustment.`;
    }
  }

  appData.targets.calories = getDailyCalorieTarget(currentDateStr);
  if (appData.caloriePlan.active) syncMacroTargetsToCalories(appData.targets.calories);
  saveData();
  renderAll();
  showToast('Weigh-in saved');
}

function setupPushPullTracker() {
  const list = document.getElementById('push-pull-list');
  if (list) {
    list.addEventListener('click', event => {
      const button = event.target.closest('button[data-push-pull-action]');
      if (!button) return;
      const exercise = button.dataset.exercise;
      const amount = button.dataset.pushPullAction === 'undo' ? -1 : Number(button.dataset.amount);
      addPushPullReps(exercise, amount);
    });
  }

  document.querySelectorAll('.push-pull-custom-form').forEach(form => {
    form.addEventListener('submit', event => {
      event.preventDefault();
      const input = form.querySelector('input');
      const reps = Number(input.value);
      if (!Number.isSafeInteger(reps) || reps <= 0) {
        showToast('Enter a whole number of reps greater than zero');
        return;
      }
      addPushPullReps(form.dataset.exercise, reps);
      input.value = '';
    });
  });

  const goalsForm = document.getElementById('push-pull-goals-form');
  if (goalsForm) {
    goalsForm.addEventListener('submit', event => {
      event.preventDefault();
      const pushUpsGoal = Number(document.getElementById('push-pull-goal-pushUps').value);
      const pullUpsGoal = Number(document.getElementById('push-pull-goal-pullUps').value);
      const increment = Number(document.getElementById('push-pull-increment').value);
      if (!Number.isSafeInteger(pushUpsGoal) || pushUpsGoal < 1 ||
          !Number.isSafeInteger(pullUpsGoal) || pullUpsGoal < 1 ||
          !Number.isSafeInteger(increment) || increment < 1) {
        showToast('Goals and increments must be whole numbers greater than zero');
        return;
      }

      appData.pushPull.goals = { pushUps: pushUpsGoal, pullUps: pullUpsGoal };
      appData.pushPull.autoIncrease = document.getElementById('push-pull-auto-increase').checked;
      appData.pushPull.increment = increment;
      saveData();
      renderAll();
      showToast('Push/Pull goals saved');
    });
  }
}

function getPushPullDay(dateKey) {
  const day = appData.pushPull.logs[dateKey];
  if (!day || typeof day !== 'object') return { pushUps: 0, pullUps: 0 };
  return {
    pushUps: Math.max(0, Number(day.pushUps) || 0),
    pullUps: Math.max(0, Number(day.pullUps) || 0)
  };
}

function getPushPullPersonalBest(exercise) {
  return Object.values(appData.pushPull.logs).reduce((best, day) => {
    return Math.max(best, Math.max(0, Number(day && day[exercise]) || 0));
  }, 0);
}

function renderPushPullTracker() {
  const pushPull = appData.pushPull;
  if (!pushPull) return;

  const today = getTodayDateStr();
  const yesterdayDate = new Date(`${today}T00:00:00`);
  yesterdayDate.setDate(yesterdayDate.getDate() - 1);
  const yesterday = getPushPullDay(formatDateToStr(yesterdayDate));
  const todayTotals = getPushPullDay(today);
  const dateLabel = document.getElementById('push-pull-date-label');
  if (dateLabel) dateLabel.textContent = getFriendlyDateLabel(today);

  ['pushUps', 'pullUps'].forEach(exercise => {
    const totalEl = document.getElementById(`push-pull-total-${exercise}`);
    const yesterdayEl = document.getElementById(`push-pull-yesterday-${exercise}`);
    const pbEl = document.getElementById(`push-pull-pb-${exercise}`);
    if (totalEl) totalEl.textContent = `${todayTotals[exercise]} / ${pushPull.goals[exercise]}`;
    if (yesterdayEl) yesterdayEl.textContent = `Yesterday: ${yesterday[exercise]}`;
    if (pbEl) pbEl.textContent = `PB: ${getPushPullPersonalBest(exercise)}`;
  });
}

function addPushPullReps(exercise, amount) {
  if (!['pushUps', 'pullUps'].includes(exercise) || !Number.isSafeInteger(amount) || amount === 0) return;

  const today = getTodayDateStr();
  const day = appData.pushPull.logs[today] || {
    pushUps: 0,
    pullUps: 0,
    goals: {},
    goalIncreased: {}
  };
  day.goals = day.goals || {};
  day.goalIncreased = day.goalIncreased || {};
  day[exercise] = Math.max(0, (Number(day[exercise]) || 0) + amount);
  day.goals[exercise] = appData.pushPull.goals[exercise];

  if (amount > 0 && appData.pushPull.autoIncrease && !day.goalIncreased[exercise] &&
      day[exercise] >= appData.pushPull.goals[exercise]) {
    appData.pushPull.goals[exercise] += appData.pushPull.increment;
    day.goals[exercise] = appData.pushPull.goals[exercise];
    day.goalIncreased[exercise] = true;
  }

  appData.pushPull.logs[today] = day;
  saveData();
  renderPushPullTracker();
  renderWorkoutCalendar();
  if (selectedCalendarDateStr === today) showDayLog(today);
}

function setupProfileSettings() {
  const profileForm = document.getElementById('profile-form');
  if (profileForm) {
    profileForm.addEventListener('submit', (e) => {
      e.preventDefault();
      const userName = document.getElementById('user-name-input').value.trim() || 'Jason';
      appData.user = { name: userName };
      saveData();
      renderAll();
      showToast('Profile settings saved!');
    });
  }
}

function resizeProfileImage(file) {
  return new Promise((resolve, reject) => {
    const image = new Image();
    const objectUrl = URL.createObjectURL(file);

    image.onload = () => {
      try {
        const cropSize = Math.min(image.naturalWidth, image.naturalHeight);
        if (!cropSize) throw new Error('Image has no dimensions');

        const canvas = document.createElement('canvas');
        canvas.width = 256;
        canvas.height = 256;
        const context = canvas.getContext('2d');
        if (!context) throw new Error('Canvas is unavailable');

        const cropX = (image.naturalWidth - cropSize) / 2;
        const cropY = (image.naturalHeight - cropSize) / 2;
        context.drawImage(image, cropX, cropY, cropSize, cropSize, 0, 0, 256, 256);
        resolve(canvas.toDataURL('image/jpeg', 0.8));
      } catch (error) {
        reject(error);
      } finally {
        URL.revokeObjectURL(objectUrl);
      }
    };

    image.onerror = () => {
      URL.revokeObjectURL(objectUrl);
      reject(new Error('Image could not be decoded'));
    };
    image.src = objectUrl;
  });
}

function setupProfilePictureControls() {
  const uploadButton = document.getElementById('upload-profile-picture-btn');
  const removeButton = document.getElementById('remove-profile-picture-btn');
  const fileInput = document.getElementById('profile-picture-input');

  uploadButton.addEventListener('click', () => fileInput.click());
  fileInput.addEventListener('change', async () => {
    const file = fileInput.files && fileInput.files[0];
    if (!file) return;
    if (file.type && !file.type.startsWith('image/')) {
      showToast('Choose an image file.');
      fileInput.value = '';
      return;
    }

    uploadButton.disabled = true;
    try {
      const avatarDataUrl = await resizeProfileImage(file);
      if (!appData.profile) appData.profile = { avatarDataUrl: '' };
      appData.profile.avatarDataUrl = avatarDataUrl;
      saveData();
      renderProfileAvatar();
      showToast('Profile picture updated.');
    } catch (error) {
      console.error('Profile picture processing failed:', error);
      showToast('Could not process that photo. Try another image.');
    } finally {
      uploadButton.disabled = false;
      fileInput.value = '';
    }
  });

  removeButton.addEventListener('click', () => {
    if (!appData.profile || !appData.profile.avatarDataUrl) return;
    appData.profile.avatarDataUrl = '';
    saveData();
    renderProfileAvatar();
    showToast('Profile picture removed.');
  });
}

// --- Backup Export & Import ---
function normalizeLastBackupAt(value) {
  return typeof value === 'string' && value.trim() && Number.isFinite(Date.parse(value))
    ? value
    : '';
}

function updateBackupReminder() {
  const reminder = document.getElementById('backup-reminder');
  if (!reminder) return;

  const lastBackupAt = normalizeLastBackupAt(appData.lastBackupAt);
  if (!lastBackupAt) {
    reminder.textContent = 'Last backup: Never';
    reminder.classList.add('stale');
    return;
  }

  const backupDate = new Date(lastBackupAt);
  const today = new Date();
  const backupDay = Date.UTC(backupDate.getFullYear(), backupDate.getMonth(), backupDate.getDate());
  const todayDay = Date.UTC(today.getFullYear(), today.getMonth(), today.getDate());
  const daysAgo = Math.max(0, Math.floor((todayDay - backupDay) / 86400000));
  const label = daysAgo === 0 ? 'Today' : `${daysAgo} day${daysAgo === 1 ? '' : 's'} ago`;
  reminder.textContent = `Last backup: ${label}`;
  reminder.classList.toggle('stale', daysAgo > 14);
}

function setupBackupHandlers() {
  const exportBtn = document.getElementById('export-btn');
  const importBtn = document.getElementById('import-btn');
  const fileInput = document.getElementById('import-file-input');
  const resetButton = document.getElementById('reset-all-data-btn');
  const resetConfirmation = document.getElementById('reset-data-confirmation');
  const resetInput = document.getElementById('reset-data-input');
  const confirmResetButton = document.getElementById('confirm-reset-data-btn');
  const cancelResetButton = document.getElementById('cancel-reset-data-btn');

  exportBtn.addEventListener('click', () => {
    appData.lastBackupAt = new Date().toISOString();
    saveData();
    updateBackupReminder();
    const jsonStr = JSON.stringify(appData, null, 2);
    const blob = new Blob([jsonStr], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    
    const a = document.createElement('a');
    a.href = url;
    a.download = `fitlog_backup_${getTodayDateStr()}.json`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);

    showToast('Backup exported successfully');
  });

  importBtn.addEventListener('click', () => {
    fileInput.click();
  });

  fileInput.addEventListener('change', (e) => {
    const file = e.target.files[0];
    if (!file) return;

    const reader = new FileReader();
    reader.onload = (event) => {
      try {
        const imported = JSON.parse(event.target.result);
        if (!imported || typeof imported !== 'object' || !imported.targets) {
          throw new Error('Invalid backup file structure');
        }

        appData = {
          user: { ...defaultData.user, ...(imported.user || {}) },
          profile: normalizeProfileData(imported.profile),
          weightLogs: normalizeWeightLogs(imported.weightLogs),
          waterLogs: normalizeWaterLogs(imported.waterLogs),
          schedule: normalizeScheduleData(imported.schedule),
          extraRoutinesByDate: normalizeExtraRoutinesByDate(imported.extraRoutinesByDate),
          caloriePlan: normalizeCaloriePlan(imported.caloriePlan),
          targets: { ...defaultData.targets, ...imported.targets },
          settings: { ...defaultData.settings, ...imported.settings },
          initializedDates: imported.initializedDates || {},
          repeats: imported.repeats || [],
          customMeals: imported.customMeals || [],
          favorites: normalizeFavorites(imported.favorites),
          customExercises: normalizeCustomExercises(imported.customExercises),
          routines: imported.routines || [],
          workoutHistory: imported.workoutHistory || [],
          exerciseStats: imported.exerciseStats || {},
          exerciseNotes: normalizeExerciseNotes(imported.exerciseNotes),
          logs: imported.logs || {},
          lastBackupAt: normalizeLastBackupAt(imported.lastBackupAt) || new Date().toISOString(),
          pushPull: normalizePushPullData(imported.pushPull)
        };

        normalizeRoutineTrackingModes(appData.routines);
        normalizeRoutineTypes(appData.routines);
        migrateWeightCheckInsToDailyLogs();
        syncProfileCurrentWeight();
        ensureTodayWeightSnapshot();

        saveData();
        updateBackupReminder();
        renderAll();
        showToast('Data imported and restored successfully!');
      } catch (err) {
        console.error('Import error:', err);
        showToast('Failed to import backup: invalid file');
      }
      fileInput.value = '';
    };

    reader.readAsText(file);
  });

  resetButton.addEventListener('click', () => {
    resetInput.value = '';
    confirmResetButton.disabled = true;
    resetConfirmation.classList.remove('hidden');
    resetInput.focus();
  });
  resetInput.addEventListener('input', () => {
    confirmResetButton.disabled = resetInput.value !== 'RESET';
  });
  cancelResetButton.addEventListener('click', () => {
    resetConfirmation.classList.add('hidden');
    resetInput.value = '';
    confirmResetButton.disabled = true;
  });
  confirmResetButton.addEventListener('click', () => {
    if (resetInput.value !== 'RESET') return;
    confirmResetButton.disabled = true;
    confirmResetButton.textContent = 'Resetting...';
    resetAllFitLogData(confirmResetButton);
  });

  updateBackupReminder();
}

function removeFitLogStorageKeys(storage) {
  const keysToRemove = [];
  for (let index = 0; index < storage.length; index++) {
    const key = storage.key(index);
    if (key && key.startsWith('fitlog_')) keysToRemove.push(key);
  }
  keysToRemove.forEach(key => storage.removeItem(key));
}

function resetAllFitLogData(confirmButton) {
  isResettingAppData = true;

  try {
    stopExerciseAnimation();
    if (activeWorkoutTimerInterval) {
      clearInterval(activeWorkoutTimerInterval);
      activeWorkoutTimerInterval = null;
    }
    stopRestTimer(false);
    if (dailyWeightSnapshotTimer !== null) {
      clearTimeout(dailyWeightSnapshotTimer);
      dailyWeightSnapshotTimer = null;
    }
    if (toastTimeout) {
      clearTimeout(toastTimeout);
      toastTimeout = null;
    }
    if (restTimerAudioContext && restTimerAudioContext.state !== 'closed') {
      restTimerAudioContext.close().catch(error => {
        console.warn('Rest timer audio context could not be closed:', error);
      });
    }

    activeWorkout = null;
    savedActiveWorkoutDraft = null;
    restTimerEndTime = null;
    restTimerStartedAt = null;
    restTimerCycleId = null;
    lastNotifiedRestTimerCycleId = null;
    restTimerAudioContext = null;

    removeFitLogStorageKeys(localStorage);
    removeFitLogStorageKeys(sessionStorage);
  } catch (error) {
    isResettingAppData = false;
    console.error('Failed to reset FitLog data:', error);
    confirmButton.disabled = false;
    confirmButton.textContent = 'Confirm Wipe';
    showToast('Reset failed. Some app data could not be removed.');
    return;
  }

  window.location.reload();
}

// --- Modals & Sub-tabs Setup ---
function openAddFoodModal(mode = 'dailyLog', mealSlot = 'Snacks') {
  addFoodModalMode = mode;
  currentEditingFoodEntryId = null;
  currentEditingIngredientIndex = null;
  document.getElementById('food-meal-slot').value = mealSlot;

  const titleEl = document.getElementById('food-modal-title');
  const myMealsTabBtn = document.querySelector('.seg-tab[data-modal-tab="mymeals-tab"]');
  const favoritesTabBtn = document.getElementById('modal-favorites-tab');
  const barcodeTabBtn = document.querySelector('.seg-tab[data-modal-tab="barcode-tab"]');
  const manualTabBtn = document.querySelector('.seg-tab[data-modal-tab="manual-tab"]');
  const searchLogBtn = document.getElementById('log-search-item-btn');
  const barcodeLogBtn = document.getElementById('log-barcode-item-btn');
  const manualSubmitBtn = document.getElementById('food-form-submit-btn');

  if (mode === 'mealBuilder') {
    if (titleEl) titleEl.textContent = 'Add Ingredient to Recipe';
    if (myMealsTabBtn) myMealsTabBtn.classList.add('hidden');
    if (searchLogBtn) searchLogBtn.textContent = 'Add Ingredient to Recipe';
    if (barcodeLogBtn) barcodeLogBtn.textContent = 'Add Ingredient to Recipe';
    if (manualSubmitBtn) manualSubmitBtn.textContent = 'Add Ingredient to Recipe';
    if (favoritesTabBtn) favoritesTabBtn.classList.add('hidden');
    if (barcodeTabBtn) barcodeTabBtn.classList.remove('hidden');
    if (manualTabBtn) manualTabBtn.classList.remove('hidden');
  } else if (mode === 'repeatBuilder') {
    if (titleEl) titleEl.textContent = 'Search Food for Daily Repeat';
    if (myMealsTabBtn) myMealsTabBtn.classList.add('hidden');
    if (favoritesTabBtn) favoritesTabBtn.classList.add('hidden');
    if (barcodeTabBtn) barcodeTabBtn.classList.add('hidden');
    if (manualTabBtn) manualTabBtn.classList.add('hidden');
    if (searchLogBtn) searchLogBtn.textContent = 'Save as Daily Repeat';
  } else {
    if (titleEl) titleEl.textContent = `Add Food to ${mealSlot}`;
    if (myMealsTabBtn) myMealsTabBtn.classList.remove('hidden');
    if (favoritesTabBtn) favoritesTabBtn.classList.remove('hidden');
    if (barcodeTabBtn) barcodeTabBtn.classList.remove('hidden');
    if (manualTabBtn) manualTabBtn.classList.remove('hidden');
    if (searchLogBtn) searchLogBtn.textContent = 'Log to Selected Meal';
    if (barcodeLogBtn) barcodeLogBtn.textContent = 'Log to Selected Meal';
    if (manualSubmitBtn) manualSubmitBtn.textContent = 'Add Entry';
  }

  document.getElementById('food-form').reset();
  document.getElementById('food-form-submit-btn').textContent = mode === 'mealBuilder' ? 'Add Ingredient to Recipe' : 'Add Entry';
  document.getElementById('search-item-preview').classList.add('hidden');
  document.getElementById('barcode-item-preview').classList.add('hidden');
  selectedSearchItem = null;
  selectedBarcodeItem = null;
  switchModalTab('search-tab');
  renderFavoritesList();
  document.getElementById('add-food-modal').classList.remove('hidden');
}

function setupModals() {
  const addFoodModal = document.getElementById('add-food-modal');
  const addRepeatModal = document.getElementById('add-repeat-modal');
  const foodForm = document.getElementById('food-form');
  const repeatForm = document.getElementById('repeat-form');

  // Open Add Food modal from meal buttons
  document.querySelectorAll('.add-food-btn').forEach(btn => {
    btn.addEventListener('click', () => {
      const meal = btn.dataset.meal;
      openAddFoodModal('dailyLog', meal);
    });
  });

  // Close Food Modal & stop camera
  const closeFoodModal = () => {
    addFoodModal.classList.add('hidden');
    stopBarcodeScanner();
    currentEditingFoodEntryId = null;
    currentEditingIngredientIndex = null;
    document.getElementById('food-form-submit-btn').textContent = 'Add Entry';
  };

  document.getElementById('close-food-modal-btn').addEventListener('click', closeFoodModal);
  document.getElementById('cancel-food-modal-btn').addEventListener('click', closeFoodModal);

  // Submit Food Form (Manual mode)
  foodForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const mealSlot = document.getElementById('food-meal-slot').value || 'Snacks';
    const name = document.getElementById('food-name').value.trim();
    const calories = Number(document.getElementById('food-calories').value) || 0;
    const quantityInput = document.getElementById('food-quantity').value.trim();
    const unit = document.getElementById('food-unit').value;
    const unitGramWeight = positiveFoodNumber(document.getElementById('food-serving-grams').value);
    const densityRaw = document.getElementById('food-density').value.trim();
    const densityInput = densityRaw ? positiveFoodNumber(densityRaw) : null;
    const editedFoodItem = currentEditingFoodEntryId
      ? (appData.logs[currentDateStr] || []).find(item => item.id === currentEditingFoodEntryId)
      : null;
    const densityGPerMl = densityRaw ? densityInput : (editedFoodItem ? editedFoodItem.densityGPerMl : null);
    const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
    if (!amount) {
      showToast('Enter a valid quantity (decimal, fraction, or mixed fraction).');
      return;
    }
    const gramsInput = positiveFoodNumber(document.getElementById('food-grams').value);
    const gramsOverride = gramsInput !== null;
    const grams = gramsOverride ? gramsInput : amount.grams;
    const protein = Number(document.getElementById('food-protein').value) || 0;
    const carbs = Number(document.getElementById('food-carbs').value) || 0;
    const fat = Number(document.getElementById('food-fat').value) || 0;

    if (!name) return;

    if (addFoodModalMode === 'mealBuilder') {
      const existingIngredient = currentEditingIngredientIndex !== null
        ? currentMealIngredients[currentEditingIngredientIndex]
        : null;
      const ingredient = {
        ...(existingIngredient || {}),
        id: existingIngredient ? existingIngredient.id : 'ing_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        name,
        calories,
        grams,
        gramsOverride,
        protein,
        carbs,
        fat,
        micros: rescaleEntryMicros(existingIngredient, amount, unit),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl
      };
      if (existingIngredient) currentMealIngredients[currentEditingIngredientIndex] = ingredient;
      else currentMealIngredients.push(ingredient);
      renderBuilderIngredientsList();
      closeFoodModal();
      showToast(`${existingIngredient ? 'Updated' : 'Added'} ${name} ${existingIngredient ? 'in' : 'to'} recipe`);
    } else {
      if (!appData.logs[currentDateStr]) {
        appData.logs[currentDateStr] = [];
      }

      const newItem = {
        id: currentEditingFoodEntryId || ('food_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5)),
        name,
        mealSlot,
        calories,
        grams,
        gramsOverride,
        protein,
        carbs,
        fat,
        micros: rescaleEntryMicros(editedFoodItem, amount, unit),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl: densityGPerMl || null
      };

      if (currentEditingFoodEntryId) {
        const index = appData.logs[currentDateStr].findIndex(item => item.id === currentEditingFoodEntryId);
        if (index >= 0) appData.logs[currentDateStr][index] = { ...appData.logs[currentDateStr][index], ...newItem };
        currentEditingFoodEntryId = null;
      } else {
        appData.logs[currentDateStr].push({ ...newItem, isRepeat: false });
      }
      saveData();
      renderAll();
      closeFoodModal();
      showToast(`Saved ${name} to ${mealSlot}`);
    }
  });

  ['food-quantity', 'food-unit', 'food-serving-grams', 'food-density'].forEach(id => {
    const input = document.getElementById(id);
    input.addEventListener('input', updateIngredientEditMacros);
    input.addEventListener('change', updateIngredientEditMacros);
  });

  // Open Add Repeat Modal
  document.getElementById('open-add-repeat-modal-btn').addEventListener('click', () => {
    repeatForm.reset();
    selectedRepeatFoodSnapshot = null;
    document.getElementById('repeat-source-status').textContent =
      'Search results and favorites are saved as offline snapshots.';
    renderRepeatFoodSourceOptions();
    addRepeatModal.classList.remove('hidden');
  });

  document.getElementById('repeat-use-source-btn').addEventListener('click', () => {
    const sourceValue = document.getElementById('repeat-source-select').value;
    if (!sourceValue) {
      showToast('Choose a custom meal or favorite first.');
      return;
    }
    let snapshot = null;
    if (sourceValue.startsWith('favorite:')) {
      const favoriteId = sourceValue.slice('favorite:'.length);
      const favorite = normalizeFavorites(appData.favorites).find(item => item.id === favoriteId);
      if (favorite) snapshot = getResolvedFavorite(favorite);
    } else if (sourceValue.startsWith('custom-meal:')) {
      const mealId = sourceValue.slice('custom-meal:'.length);
      const meal = (appData.customMeals || []).find(item => item.id === mealId);
      if (meal) snapshot = createCustomMealFavoriteSnapshot(meal);
    }
    if (!snapshot) {
      showToast('That saved food is no longer available.');
      renderRepeatFoodSourceOptions();
      return;
    }
    populateRepeatFormFromFavorite(snapshot);
  });

  document.getElementById('repeat-search-source-btn').addEventListener('click', () => {
    openAddFoodModal('repeatBuilder', document.getElementById('repeat-meal-slot').value || 'Snacks');
  });

  ['repeat-quantity', 'repeat-unit', 'repeat-serving-grams', 'repeat-density'].forEach(id => {
    const input = document.getElementById(id);
    input.addEventListener('input', updateRepeatSourceMacros);
    input.addEventListener('change', updateRepeatSourceMacros);
  });

  // Close Repeat Modal
  document.getElementById('close-repeat-modal-btn').addEventListener('click', () => {
    addRepeatModal.classList.add('hidden');
  });
  document.getElementById('cancel-repeat-modal-btn').addEventListener('click', () => {
    addRepeatModal.classList.add('hidden');
  });

  // Submit Repeat Form
  repeatForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const name = document.getElementById('repeat-name').value.trim();
    const mealSlot = document.getElementById('repeat-meal-slot').value;
    const calories = Number(document.getElementById('repeat-calories').value) || 0;
    const grams = positiveFoodNumber(document.getElementById('repeat-grams').value);
    const quantityInput = document.getElementById('repeat-quantity').value.trim();
    const unit = document.getElementById('repeat-unit').value;
    const unitGramWeight = positiveFoodNumber(document.getElementById('repeat-serving-grams').value);
    const densityGPerMl = positiveFoodNumber(document.getElementById('repeat-density').value);
    const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
    if (!amount) {
      showToast('Enter a valid quantity (decimal, fraction, or mixed fraction).');
      return;
    }
    const gramsOverride = grams !== null;
    const protein = Number(document.getElementById('repeat-protein').value) || 0;
    const carbs = Number(document.getElementById('repeat-carbs').value) || 0;
    const fat = Number(document.getElementById('repeat-fat').value) || 0;

    if (!name) return;

    const newRepeat = {
      id: 'rep_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
      name,
      mealSlot,
      calories,
      grams: gramsOverride ? grams : amount.grams,
      gramsOverride,
      protein,
      carbs,
      fat,
      micros: selectedRepeatFoodSnapshot
        ? scaleMicros(selectedRepeatFoodSnapshot.micros, getFoodMacroFactor(
          getFoodPreviewItemFromFavorite(selectedRepeatFoodSnapshot), { ...amount, unit }
        )) : {},
      quantityInput,
      unit,
      unitGramWeight,
      densityGPerMl,
      ...(selectedRepeatFoodSnapshot ? {
        source: selectedRepeatFoodSnapshot.source,
        sourceId: selectedRepeatFoodSnapshot.sourceId,
        foodSnapshot: selectedRepeatFoodSnapshot
      } : {})
    };

    if (!appData.repeats) appData.repeats = [];
    appData.repeats.push(newRepeat);
    selectedRepeatFoodSnapshot = null;
    saveData();
    renderAll();
    addRepeatModal.classList.add('hidden');
    showToast(`Added repeat template for ${name}`);
  });
}

function renderRepeatFoodSourceOptions() {
  const select = document.getElementById('repeat-source-select');
  if (!select) return;
  const previousValue = select.value;
  select.innerHTML = '<option value="">Choose a custom meal or favorite...</option>';

  const customMeals = Array.isArray(appData.customMeals) ? appData.customMeals : [];
  if (customMeals.length) {
    const group = document.createElement('optgroup');
    group.label = 'Custom Meals';
    customMeals.forEach(meal => {
      const option = document.createElement('option');
      option.value = `custom-meal:${meal.id}`;
      option.textContent = `${meal.name} • ${Math.round(Number(meal.perServingCal) || 0)} kcal`;
      group.appendChild(option);
    });
    select.appendChild(group);
  }

  const favorites = normalizeFavorites(appData.favorites);
  if (favorites.length) {
    const group = document.createElement('optgroup');
    group.label = 'Favorites';
    favorites.forEach(favorite => {
      const resolved = getResolvedFavorite(favorite);
      const option = document.createElement('option');
      option.value = `favorite:${favorite.id}`;
      option.textContent = `${getFoodSourceBadge(resolved.source)} • ${resolved.name} • ${Math.round(resolved.macros.kcal)} kcal`;
      group.appendChild(option);
    });
    select.appendChild(group);
  }
  if (Array.from(select.options).some(option => option.value === previousValue)) {
    select.value = previousValue;
  }
}

function populateRepeatFormFromFavorite(snapshot) {
  const item = getFoodPreviewItemFromFavorite(snapshot);
  selectedRepeatFoodSnapshot = snapshot;
  document.getElementById('repeat-name').value = item.name;
  document.getElementById('repeat-quantity').value = item.servingQuantity || '1';
  const unitSelect = document.getElementById('repeat-unit');
  unitSelect.value = Array.from(unitSelect.options).some(option => option.value === item.servingUnit)
    ? item.servingUnit
    : 'unit';
  document.getElementById('repeat-serving-grams').value = positiveFoodNumber(item.servingGrams) || '';
  document.getElementById('repeat-density').value = positiveFoodNumber(item.densityGPerMl) || '';
  document.getElementById('repeat-grams').value = '';
  document.getElementById('repeat-source-status').textContent =
    `${getFoodSourceBadge(snapshot.source)} snapshot selected. You can adjust the amount before saving.`;
  updateRepeatSourceMacros();
}

function updateRepeatSourceMacros() {
  if (!selectedRepeatFoodSnapshot) return;
  const item = getFoodPreviewItemFromFavorite(selectedRepeatFoodSnapshot);
  const quantityInput = document.getElementById('repeat-quantity').value.trim();
  const unit = document.getElementById('repeat-unit').value;
  const unitGramWeight = positiveFoodNumber(document.getElementById('repeat-serving-grams').value) ||
    item.servingGrams || null;
  const densityRaw = document.getElementById('repeat-density').value.trim();
  const densityGPerMl = densityRaw ? positiveFoodNumber(densityRaw) : item.densityGPerMl || null;
  const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
  if (!amount) return;
  const factor = getFoodMacroFactor(item, { ...amount, unit, quantityInput });
  document.getElementById('repeat-calories').value = Math.round(item.cal100g * factor);
  document.getElementById('repeat-protein').value = (item.protein100g * factor).toFixed(1);
  document.getElementById('repeat-carbs').value = (item.carbs100g * factor).toFixed(1);
  document.getElementById('repeat-fat').value = (item.fat100g * factor).toFixed(1);
}

function saveRepeatTemplateFromSearch(item, amount, macros) {
  const snapshot = item.foodSnapshot || createFoodFavoriteSnapshot(item);
  appData.repeats = Array.isArray(appData.repeats) ? appData.repeats : [];
  appData.repeats.push({
    id: 'rep_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
    name: item.name,
    mealSlot: document.getElementById('food-meal-slot').value || 'Snacks',
    calories: macros.calories,
    grams: amount.grams,
    gramsOverride: false,
    protein: macros.protein,
    carbs: macros.carbs,
    fat: macros.fat,
    micros: scaleMicros(item.micros, getFoodMacroFactor(item, amount)),
    ...(item.microsSource ? { microsSource: item.microsSource } : {}),
    quantityInput: amount.quantityInput,
    unit: amount.unit,
    unitGramWeight: amount.unitGramWeight,
    densityGPerMl: amount.densityGPerMl,
    source: snapshot.source,
    sourceId: snapshot.sourceId,
    foodSnapshot: snapshot
  });
  saveData();
  renderAll();
  document.getElementById('add-food-modal').classList.add('hidden');
  document.getElementById('add-repeat-modal').classList.add('hidden');
  selectedRepeatFoodSnapshot = null;
  showToast(`Added repeat template for ${item.name}`);
}

// --- Segmented Modal Tabs Navigation ---
function setupModalTabs() {
  const tabButtons = document.querySelectorAll('.seg-tab');
  tabButtons.forEach(btn => {
    btn.addEventListener('click', () => {
      const tabTarget = btn.dataset.modalTab;
      switchModalTab(tabTarget);
    });
  });
}

function switchModalTab(tabTarget) {
  document.querySelectorAll('.seg-tab').forEach(b => {
    b.classList.toggle('active', b.dataset.modalTab === tabTarget);
  });
  document.querySelectorAll('.modal-tab-panel').forEach(p => {
    p.classList.toggle('active', p.id === `modal-tab-${tabTarget}`);
  });

  // Stop camera scanner when navigating away from Barcode tab
  if (tabTarget !== 'barcode-tab') {
    stopBarcodeScanner();
  }
}

// --- Step 2: OFF & USDA Food Search ---
function setupFoodSearch() {
  const searchForm = document.getElementById('food-search-form');
  const searchInput = document.getElementById('food-search-input');
  const searchStatusMsg = document.getElementById('search-status-msg');
  const searchResultsList = document.getElementById('search-results-list');
  const previewCard = document.getElementById('search-item-preview');
  const previewQuantityInput = document.getElementById('preview-item-quantity');
  const previewUnitInput = document.getElementById('preview-item-unit');
  const previewServingGramsInput = document.getElementById('preview-item-serving-grams');
  const previewDensityInput = document.getElementById('preview-item-density');
  const logSearchBtn = document.getElementById('log-search-item-btn');

  searchForm.addEventListener('submit', async (e) => {
    e.preventDefault();
    const query = searchInput.value.trim();
    if (!query) return;

    const selectedSourceId = document.querySelector('input[name="search-source"]:checked').value;
    const sources = selectedSourceId === 'all'
      ? FOOD_SEARCH_SOURCES
      : FOOD_SEARCH_SOURCES.filter(source => source.id === selectedSourceId);
    searchStatusMsg.classList.remove('hidden');
    searchStatusMsg.classList.remove('search-warning');
    searchStatusMsg.textContent = `Searching ${sources.map(source => source.label).join(' and ')}...`;
    searchResultsList.innerHTML = '';
    previewCard.classList.add('hidden');

    const outcomes = await Promise.allSettled(sources.map(source => source.search(query)));
    const results = [];
    const availableSources = [];
    const failedSources = [];

    outcomes.forEach((outcome, index) => {
      const source = sources[index];
      if (outcome.status === 'fulfilled') {
        availableSources.push(source);
        results.push(...outcome.value);
      } else {
        failedSources.push(source);
        console.warn(`${source.label} food search failed:`, outcome.reason);
      }
    });

    renderFoodSearchResults(interleaveFoodSearchResults(results, sources));
    if (failedSources.length > 0) {
      searchStatusMsg.classList.add('search-warning');
      const unavailableMessage = `${failedSources.map(source => source.label).join(' and ')} unavailable`;
      const availableMessage = availableSources.length > 0
        ? `; showing ${availableSources.map(source => source.label).join(' and ')} results`
        : '; no results available';
      searchStatusMsg.textContent = `${unavailableMessage}${availableMessage}.`;
    } else {
      searchStatusMsg.textContent = results.length > 0
        ? `Found ${results.length} food results.`
        : 'No foods found.';
    }
  });

  [previewQuantityInput, previewUnitInput, previewServingGramsInput, previewDensityInput].forEach(input => {
    input.addEventListener('input', updateSearchPreviewCalculations);
    input.addEventListener('change', updateSearchPreviewCalculations);
  });

  logSearchBtn.addEventListener('click', async () => {
    if (!selectedSearchItem) return;
    const item = selectedSearchItem;
    const mode = addFoodModalMode;
    const date = currentDateStr;
    const pending = pendingMicrosBackfills.get(item);
    if (pending) {
      logSearchBtn.disabled = true;
      try { await pending; } finally { logSearchBtn.disabled = false; }
      if (selectedSearchItem !== item || addFoodModalMode !== mode || currentDateStr !== date ||
          document.getElementById('add-food-modal').classList.contains('hidden')) return;
    }
    const quantityInput = previewQuantityInput.value.trim();
    const unit = previewUnitInput.value;
    const unitGramWeight = positiveFoodNumber(previewServingGramsInput.value) || selectedSearchItem.servingGrams || null;
    const densityRaw = previewDensityInput.value.trim();
    const densityGPerMl = densityRaw ? positiveFoodNumber(densityRaw) : selectedSearchItem.densityGPerMl || null;
    const calculatedAmount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
    if (!calculatedAmount) {
      showToast('Enter a valid quantity (decimal, fraction, or mixed fraction).');
      return;
    }
    const amount = { ...calculatedAmount, quantityInput, unit, unitGramWeight, densityGPerMl };
    const grams = amount.grams;
    const factor = getFoodMacroFactor(selectedSearchItem, amount);

    const cal = Math.round(selectedSearchItem.cal100g * factor);
    const p = Math.round(selectedSearchItem.protein100g * factor * 10) / 10;
    const c = Math.round(selectedSearchItem.carbs100g * factor * 10) / 10;
    const f = Math.round(selectedSearchItem.fat100g * factor * 10) / 10;
    const displayName = `${selectedSearchItem.name} (${selectedSearchItem.sourceBadge})`;

    if (addFoodModalMode === 'repeatBuilder') {
      saveRepeatTemplateFromSearch(selectedSearchItem, amount, { calories: cal, protein: p, carbs: c, fat: f });
      return;
    }

    if (addFoodModalMode === 'mealBuilder') {
      currentMealIngredients.push({
        id: 'ing_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        name: displayName,
        calories: cal,
        grams,
        gramsOverride: false,
        protein: p,
        carbs: c,
        fat: f,
        micros: scaleMicros(selectedSearchItem.micros, factor),
        ...(selectedSearchItem.microsSource ? { microsSource: selectedSearchItem.microsSource } : {}),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl,
        source: selectedSearchItem.source,
        sourceId: selectedSearchItem.sourceId,
        foodSnapshot: selectedSearchItem.foodSnapshot || createFoodFavoriteSnapshot(selectedSearchItem)
      });
      renderBuilderIngredientsList();
      document.getElementById('add-food-modal').classList.add('hidden');
      showToast(`Added ${selectedSearchItem.name} to recipe`);
    } else {
      const mealSlot = document.getElementById('food-meal-slot').value || 'Snacks';
      if (!appData.logs[currentDateStr]) {
        appData.logs[currentDateStr] = [];
      }

      appData.logs[currentDateStr].push({
        id: 'food_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        name: selectedSearchItem.name,
        mealSlot,
        calories: cal,
        grams,
        gramsOverride: false,
        protein: p,
        carbs: c,
        fat: f,
        micros: scaleMicros(selectedSearchItem.micros, factor),
        ...(selectedSearchItem.microsSource ? { microsSource: selectedSearchItem.microsSource } : {}),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl,
        source: selectedSearchItem.source,
        sourceId: selectedSearchItem.sourceId,
        foodSnapshot: selectedSearchItem.foodSnapshot || createFoodFavoriteSnapshot(selectedSearchItem),
        isRepeat: false
      });

      saveData();
      renderAll();
      document.getElementById('add-food-modal').classList.add('hidden');
      showToast(`Logged ${selectedSearchItem.name} (${quantityInput} ${unit})`);
    }
  });
}

function interleaveFoodSearchResults(items, sources) {
  const groups = sources.map(source => items.filter(item => item.source === source.id));
  const positions = groups.map(() => 0);
  const merged = [];
  let hasResults = true;

  while (hasResults) {
    hasResults = false;
    groups.forEach((group, index) => {
      if (positions[index] < group.length) {
        merged.push(group[positions[index]]);
        positions[index]++;
        hasResults = true;
      }
    });
  }

  return merged;
}

function renderFoodSearchResults(items) {
  const searchResultsList = document.getElementById('search-results-list');
  searchResultsList.innerHTML = '';

  items.forEach(item => {
    const itemEl = document.createElement('div');
    itemEl.className = 'api-result-item';
    const favoriteSnapshot = createFoodFavoriteSnapshot(item);
    const isFavorite = (appData.favorites || []).some(favorite => favorite.id === favoriteSnapshot.id);
    itemEl.innerHTML = `
      <div class="api-item-info">
        <span class="api-item-title">${escapeHtml(item.name)} <span class="badge" style="background:#2563eb; color:white;">${escapeHtml(item.sourceBadge || item.sourceLabel)}</span></span>
        <span class="api-item-sub">${escapeHtml(item.subtitle || item.sourceLabel)} • ${Math.round(item.cal100g)} kcal / 100g</span>
      </div>
      <button type="button" class="food-favorite-toggle" aria-pressed="${isFavorite}" aria-label="${isFavorite ? 'Remove from' : 'Add to'} favorites">${isFavorite ? '★' : '☆'}</button>
    `;

    itemEl.querySelector('.food-favorite-toggle').addEventListener('click', event => {
      event.stopPropagation();
      const snapshot = itemEl.classList.contains('selected') && selectedSearchItem
        ? createFoodFavoriteSnapshot(selectedSearchItem) : favoriteSnapshot;
      const favorited = toggleFoodFavorite(snapshot);
      event.currentTarget.textContent = favorited ? '★' : '☆';
      event.currentTarget.setAttribute('aria-pressed', String(favorited));
      event.currentTarget.setAttribute('aria-label', `${favorited ? 'Remove from' : 'Add to'} favorites`);
    });

    itemEl.addEventListener('click', () => {
      document.querySelectorAll('.api-result-item').forEach(result => result.classList.remove('selected'));
      itemEl.classList.add('selected');
      selectedSearchItem = { ...item };
      document.getElementById('preview-item-title').textContent = item.name;
      document.getElementById('preview-item-source-badge').textContent = item.sourceBadge || item.sourceLabel;
      setFoodPreviewDefaults('preview-item', selectedSearchItem);
      document.getElementById('search-item-preview').classList.remove('hidden');
      updateSearchPreviewCalculations();
      startOffMicrosBackfill(selectedSearchItem, 'preview-item', () => selectedSearchItem);
    });

    searchResultsList.appendChild(itemEl);
  });
}

function setFoodPreviewDefaults(prefix, item) {
  const quantityInput = document.getElementById(`${prefix}-quantity`);
  const unitInput = document.getElementById(`${prefix}-unit`);
  quantityInput.value = item.servingQuantity || '100';
  const servingUnit = item.servingUnit || 'g';
  unitInput.value = Array.from(unitInput.options).some(option => option.value === servingUnit)
    ? servingUnit
    : 'g';
  document.getElementById(`${prefix}-serving-grams`).value = positiveFoodNumber(item.servingGrams) || '';
  document.getElementById(`${prefix}-density`).value = positiveFoodNumber(item.densityGPerMl) || '';
}

function getFoodPreviewAmount(prefix, item) {
  const quantityInput = document.getElementById(`${prefix}-quantity`).value.trim();
  const unit = document.getElementById(`${prefix}-unit`).value;
  const unitGramWeight = positiveFoodNumber(document.getElementById(`${prefix}-serving-grams`).value) || item.servingGrams || null;
  const densityRaw = document.getElementById(`${prefix}-density`).value.trim();
  const densityGPerMl = densityRaw ? positiveFoodNumber(densityRaw) : item.densityGPerMl || null;
  const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
  return amount ? { ...amount, quantityInput, unit, unitGramWeight, densityGPerMl } : null;
}

function parseServingGrams(servingText) {
  const match = String(servingText || '').match(/(\d+(?:\.\d+)?)\s*g\b/i);
  return match ? Number(match[1]) : null;
}

async function fetchFoodSearchJson(url) {
  const controller = new AbortController();
  const timeoutId = setTimeout(() => controller.abort(), 15000);

  try {
    const response = await fetch(url, { signal: controller.signal });
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    return await response.json();
  } catch (error) {
    if (controller.signal.aborted) throw new Error('Search request timed out');
    throw error;
  } finally {
    clearTimeout(timeoutId);
  }
}

async function searchOFFNormalizedFoods(query) {
  const userCountry = (appData.settings.country || 'United States').toLowerCase();
  const countrySlug = userCountry.replace(/\s+/g, '-');
  const subDomain = userCountry.includes('canada') ? 'ca' : 'us';
  const url = `https://${subDomain}.openfoodfacts.org/cgi/search.pl?search_terms=${encodeURIComponent(query)}&search_simple=1&action=process&json=1&page_size=25&user_agent=FitLogPWA/1.0`;
  const data = await fetchFoodSearchJson(url);
  if (!data || !Array.isArray(data.products)) {
    throw new Error('Invalid response from Open Food Facts');
  }

  // Filter products by country tags with flexible country matching
  let products = data.products.filter(p => {
    if (!p.countries_tags || p.countries_tags.length === 0) return true;
    const tagsStr = p.countries_tags.join(' ').toLowerCase();
    return tagsStr.includes(userCountry) ||
           tagsStr.includes(countrySlug) ||
           (countrySlug === 'united-states' && (tagsStr.includes('us') || tagsStr.includes('usa') || tagsStr.includes('en:us') || tagsStr.includes('en:united-states')));
  });

  if (products.length === 0) products = data.products.slice(0, 15);

  return products.slice(0, 15).map(prod => {
    const name = prod.product_name || prod.product_name_en || prod.abbreviated_product_name || prod.generic_name || prod.brands || 'Packaged Product';
    const brand = prod.brands || 'Open Food Facts';
    const nut = prod.nutriments || {};

    const cal100g = Number(nut['energy-kcal_100g'] || nut['energy-kcal_value'] || nut['energy-kcal'] || (nut['energy-kj_100g'] ? nut['energy-kj_100g'] / 4.184 : 0) || (nut['energy_100g'] ? nut['energy_100g'] / 4.184 : 0)) || 0;
    const protein100g = Number(nut['proteins_100g'] || nut['proteins_value'] || nut['proteins'] || 0) || 0;
    const carbs100g = Number(nut['carbohydrates_100g'] || nut['carbohydrates_value'] || nut['carbohydrates'] || 0) || 0;
    const fat100g = Number(nut['fat_100g'] || nut['fat_value'] || nut['fat'] || 0) || 0;
    const servingGrams = parseServingGrams(prod.serving_size) || null;
    const densityGPerMl = Number.parseFloat(prod.density || nut.density || nut.density_value || nut['density_value']) || null;

    return {
      name,
      brand,
      sourceId: prod.code || prod.id,
      subtitle: brand,
      cal100g,
      protein100g,
      carbs100g,
      fat100g,
      micros: extractOffMicros(nut),
      servingGrams,
      densityGPerMl
    };
  });
}

async function searchUSDANormalizedFoods(query, options = {}) {
  const apiKey = appData.settings.usdaApiKey || 'DEMO_KEY';
  const url = `https://api.nal.usda.gov/fdc/v1/foods/search?api_key=${encodeURIComponent(apiKey)}&query=${encodeURIComponent(query)}&pageSize=${options.pageSize || 15}${options.dataType ? `&dataType=${encodeURIComponent(options.dataType)}` : ''}`;
  const data = await fetchFoodSearchJson(url);
  if (data && data.error) throw new Error(data.error.message || 'USDA search failed');
  if (!data || !Array.isArray(data.foods)) throw new Error('Invalid response from USDA');

  return data.foods.slice(0, options.pageSize || 15).map(food => {
    const name = food.description || 'USDA Food Item';
    const category = food.foodCategory || food.brandOwner || 'Whole Food';

    let cal100g = 0;
    let protein100g = 0;
    let carbs100g = 0;
    let fat100g = 0;
    const servingGrams = (food.foodPortions || []).map(portion => Number(portion.gramWeight)).find(weight => Number.isFinite(weight) && weight > 0) || null;

    if (food.foodNutrients) {
      food.foodNutrients.forEach(n => {
        const nName = (n.nutrientName || '').toLowerCase();
        const nVal = Number(n.value) || 0;
        if (nName.includes('energy') && (n.unitName === 'KCAL' || n.nutrientId === 1008)) {
          cal100g = nVal;
        } else if (nName.includes('protein') || n.nutrientId === 1003) {
          protein100g = nVal;
        } else if (nName.includes('carbohydrate') || n.nutrientId === 1005) {
          carbs100g = nVal;
        } else if ((nName.includes('fat') || nName.includes('lipid')) && n.nutrientId === 1004) {
          fat100g = nVal;
        }
      });
    }

    return {
      name,
      brand: food.brandOwner || food.brandName || '',
      sourceId: food.fdcId || food.id,
      gtinUpc: food.gtinUpc,
      subtitle: category,
      cal100g,
      protein100g,
      carbs100g,
      fat100g,
      micros: extractUsdaMicros(food.foodNutrients),
      servingGrams,
      densityGPerMl: null
    };
  });
}

function cleanUsdaLookupName(name) {
  return String(name || '').replace(/\b(?:\d+\s*[x×]\s*)?\d+(?:[.,]\d+)?\s*(?:fl\s*oz|kg|mg|ml|g|l|oz|lbs?)\b/gi, ' ')
    .replace(/\s+/g, ' ').trim();
}

function isReasonableUsdaMatch(name, candidate) {
  const tokens = value => String(value).toLowerCase().normalize('NFKD').replace(/[\u0300-\u036f]/g, '')
    .match(/[a-z0-9]+/g)?.filter(word => word.length > 1 && !['the', 'and', 'with', 'of'].includes(word)) || [];
  const expected = [...new Set(tokens(name))];
  const actual = [...new Set(tokens(candidate))];
  if (!expected.length || !actual.length) return false;
  const shared = expected.filter(word => actual.includes(word)).length;
  if (expected.length === 1) return actual.length === 1 && shared === 1;
  return shared >= 2 && shared / expected.length >= 0.8 && shared / actual.length >= 0.5;
}

async function lookupUsdaMicros(item) {
  const apiKey = appData.settings.usdaApiKey || 'DEMO_KEY';
  if (usdaMicrosCacheApiKey !== apiKey) {
    usdaMicrosCache.clear();
    usdaMicrosCacheApiKey = apiKey;
  }
  const barcode = String(item.code || item.sourceId || '').trim();
  const name = cleanUsdaLookupName(item.usdaLookupName || item.name);
  const key = /^\d{8,14}$/.test(barcode) ? `barcode:${barcode}` : `name:${name.toLowerCase()}`;
  if (!usdaMicrosCache.has(key)) {
    const lookup = (async () => {
      if (/^\d{8,14}$/.test(barcode)) {
        const branded = await searchUSDANormalizedFoods(barcode, { dataType: 'Branded', pageSize: 25 });
        const exact = branded.find(food => String(food.gtinUpc || '') === barcode);
        if (exact) return { micros: exact.micros, source: 'usda_barcode' };
      }
      if (!name) return null;
      const results = await searchUSDANormalizedFoods(name, { dataType: 'Foundation,SR Legacy', pageSize: 1 });
      return results[0] && isReasonableUsdaMatch(name, results[0].name)
        ? { micros: results[0].micros, source: 'usda_estimate' } : null;
    })().catch(error => {
      console.warn('USDA micronutrient lookup failed:', error);
      return null;
    });
    usdaMicrosCache.set(key, lookup);
  }
  return usdaMicrosCache.get(key);
}

function startOffMicrosBackfill(item, prefix, getSelected) {
  const badge = document.getElementById(`${prefix}-micros-source`);
  if (badge) badge.innerHTML = renderMicrosSourceBadge(item);
  if (!item || item.source !== 'off') return;
  const original = normalizeMicros(item.micros);
  if (Object.keys(MICRO_FIELDS).every(key => original[key] !== undefined)) return;
  if (badge) badge.textContent = 'Checking USDA micros…';
  const pending = lookupUsdaMicros(item).then(result => {
    if (!result) return;
    let factor = 1;
    if (item.macroBasis && item.macroBasis !== '100g') {
      const amount = calculateFoodAmount(item.servingQuantity || '1', item.servingUnit || 'unit',
        item.servingGrams, item.densityGPerMl);
      if (!amount || (item.servingUnit === 'unit' && !positiveFoodNumber(item.servingGrams))) return;
      factor = amount.grams / 100;
    }
    const micros = { ...original };
    Object.entries(scaleMicros(result.micros, factor)).forEach(([key, value]) => {
      if (micros[key] === undefined) micros[key] = value;
    });
    if (Object.keys(micros).length === Object.keys(original).length) return;
    item.micros = micros;
    item.microsSource = item.microsSource === 'usda_estimate' ? 'usda_estimate' : result.source;
    if (item.foodSnapshot) item.foodSnapshot = { ...item.foodSnapshot, micros, microsSource: item.microsSource };
  }).finally(() => {
    pendingMicrosBackfills.delete(item);
    if (badge && getSelected() === item) badge.innerHTML = renderMicrosSourceBadge(item);
  });
  pendingMicrosBackfills.set(item, pending);
}

function updateSearchPreviewCalculations() {
  if (!selectedSearchItem) return;
  const amount = getFoodPreviewAmount('preview-item', selectedSearchItem);
  if (!amount) {
    document.getElementById('preview-calculated-cal').textContent = 'Enter a valid quantity';
    document.getElementById('preview-protein').textContent = 'Protein: --';
    document.getElementById('preview-carbs').textContent = 'Carbs: --';
    document.getElementById('preview-fat').textContent = 'Fat: --';
    return;
  }
  const factor = getFoodMacroFactor(selectedSearchItem, amount);

  const cal = Math.round(selectedSearchItem.cal100g * factor);
  const p = (selectedSearchItem.protein100g * factor).toFixed(1);
  const c = (selectedSearchItem.carbs100g * factor).toFixed(1);
  const f = (selectedSearchItem.fat100g * factor).toFixed(1);

  document.getElementById('preview-calculated-cal').textContent = `${cal} kcal`;
  document.getElementById('preview-protein').textContent = `Protein: ${p}g`;
  document.getElementById('preview-carbs').textContent = `Carbs: ${c}g`;
  document.getElementById('preview-fat').textContent = `Fat: ${f}g`;
}

// --- Step 2: Barcode Scanner & Lookup ---
function setupBarcodeScanner() {
  const startCameraBtn = document.getElementById('start-camera-btn');
  const stopCameraBtn = document.getElementById('stop-camera-btn');
  const manualBarcodeForm = document.getElementById('manual-barcode-form');
  const barcodeInput = document.getElementById('manual-barcode-input');
  const barcodePreviewQuantity = document.getElementById('barcode-preview-quantity');
  const barcodePreviewUnit = document.getElementById('barcode-preview-unit');
  const barcodePreviewServingGrams = document.getElementById('barcode-preview-serving-grams');
  const barcodePreviewDensity = document.getElementById('barcode-preview-density');
  const logBarcodeBtn = document.getElementById('log-barcode-item-btn');

  startCameraBtn.addEventListener('click', () => {
    startBarcodeScanner();
  });

  stopCameraBtn.addEventListener('click', () => {
    stopBarcodeScanner();
  });

  manualBarcodeForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const barcode = barcodeInput.value.trim();
    if (barcode) {
      lookupBarcode(barcode);
    }
  });

  [barcodePreviewQuantity, barcodePreviewUnit, barcodePreviewServingGrams, barcodePreviewDensity].forEach(input => {
    input.addEventListener('input', updateBarcodePreviewCalculations);
    input.addEventListener('change', updateBarcodePreviewCalculations);
  });

  logBarcodeBtn.addEventListener('click', async () => {
    if (!selectedBarcodeItem) return;
    const item = selectedBarcodeItem;
    const mode = addFoodModalMode;
    const date = currentDateStr;
    const pending = pendingMicrosBackfills.get(item);
    if (pending) {
      logBarcodeBtn.disabled = true;
      try { await pending; } finally { logBarcodeBtn.disabled = false; }
      if (selectedBarcodeItem !== item || addFoodModalMode !== mode || currentDateStr !== date ||
          document.getElementById('add-food-modal').classList.contains('hidden')) return;
    }
    const amount = getFoodPreviewAmount('barcode-preview', selectedBarcodeItem);
    if (!amount) {
      showToast('Enter a valid quantity (decimal, fraction, or mixed fraction).');
      return;
    }
    const { grams, factor, quantityInput, unit, unitGramWeight, densityGPerMl } = amount;

    const cal = Math.round(selectedBarcodeItem.cal100g * factor);
    const p = Math.round(selectedBarcodeItem.protein100g * factor * 10) / 10;
    const c = Math.round(selectedBarcodeItem.carbs100g * factor * 10) / 10;
    const f = Math.round(selectedBarcodeItem.fat100g * factor * 10) / 10;

    if (addFoodModalMode === 'mealBuilder') {
      currentMealIngredients.push({
        id: 'ing_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        name: selectedBarcodeItem.name,
        calories: cal,
        grams,
        gramsOverride: false,
        protein: p,
        carbs: c,
        fat: f,
        micros: scaleMicros(selectedBarcodeItem.micros, factor),
        ...(selectedBarcodeItem.microsSource ? { microsSource: selectedBarcodeItem.microsSource } : {}),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl,
        source: selectedBarcodeItem.source,
        sourceId: selectedBarcodeItem.sourceId,
        foodSnapshot: createFoodFavoriteSnapshot(selectedBarcodeItem)
      });
      renderBuilderIngredientsList();
      document.getElementById('add-food-modal').classList.add('hidden');
      stopBarcodeScanner();
      showToast(`Added ${selectedBarcodeItem.name} to recipe`);
    } else {
      const mealSlot = document.getElementById('food-meal-slot').value || 'Snacks';

      if (!appData.logs[currentDateStr]) {
        appData.logs[currentDateStr] = [];
      }

      appData.logs[currentDateStr].push({
        id: 'food_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        name: selectedBarcodeItem.name,
        mealSlot,
        calories: cal,
        grams,
        gramsOverride: false,
        protein: p,
        carbs: c,
        fat: f,
        micros: scaleMicros(selectedBarcodeItem.micros, factor),
        ...(selectedBarcodeItem.microsSource ? { microsSource: selectedBarcodeItem.microsSource } : {}),
        quantityInput,
        unit,
        unitGramWeight,
        densityGPerMl,
        source: selectedBarcodeItem.source,
        sourceId: selectedBarcodeItem.sourceId,
        foodSnapshot: createFoodFavoriteSnapshot(selectedBarcodeItem),
        isRepeat: false
      });

      saveData();
      renderAll();
      document.getElementById('add-food-modal').classList.add('hidden');
      stopBarcodeScanner();
      showToast(`Logged ${selectedBarcodeItem.name} (${quantityInput} ${unit})`);
    }
  });
}

function startBarcodeScanner() {
  if (typeof Html5Qrcode === 'undefined') {
    showToast('Html5Qrcode library not loaded.');
    return;
  }

  const startBtn = document.getElementById('start-camera-btn');
  const stopBtn = document.getElementById('stop-camera-btn');
  const statusMsg = document.getElementById('barcode-status-msg');

  statusMsg.classList.remove('hidden');
  statusMsg.textContent = 'Initializing camera stream...';

  if (!html5QrCodeInstance) {
    html5QrCodeInstance = new Html5Qrcode("barcode-reader");
  }

  html5QrCodeInstance.start(
    { facingMode: "environment" },
    { fps: 10, qrbox: { width: 250, height: 150 } },
    (decodedText) => {
      // Success scan
      showToast(`Scanned: ${decodedText}`);
      lookupBarcode(decodedText);
      stopBarcodeScanner();
    },
    (errorMessage) => {
      // Ignored per frame failure
    }
  ).then(() => {
    isScannerRunning = true;
    startBtn.classList.add('hidden');
    stopBtn.classList.remove('hidden');
    statusMsg.textContent = 'Camera active. Point at a food barcode.';
  }).catch((err) => {
    console.error('Failed to start camera scanner:', err);
    statusMsg.textContent = 'Unable to access rear camera. Try entering barcode digits manually.';
    startBtn.classList.remove('hidden');
    stopBtn.classList.add('hidden');
  });
}

function stopBarcodeScanner() {
  const startBtn = document.getElementById('start-camera-btn');
  const stopBtn = document.getElementById('stop-camera-btn');
  const statusMsg = document.getElementById('barcode-status-msg');

  if (isScannerRunning && html5QrCodeInstance) {
    html5QrCodeInstance.stop().then(() => {
      html5QrCodeInstance.clear();
      isScannerRunning = false;
      if (startBtn) startBtn.classList.remove('hidden');
      if (stopBtn) stopBtn.classList.add('hidden');
      if (statusMsg) statusMsg.textContent = 'Camera stopped.';
    }).catch(err => {
      console.error('Error stopping scanner:', err);
      isScannerRunning = false;
    });
  } else {
    if (startBtn) startBtn.classList.remove('hidden');
    if (stopBtn) stopBtn.classList.add('hidden');
  }
}

async function lookupBarcode(barcode) {
  const statusMsg = document.getElementById('barcode-status-msg');
  const previewCard = document.getElementById('barcode-item-preview');

  statusMsg.classList.remove('hidden');
  statusMsg.textContent = `Looking up barcode ${barcode}...`;
  previewCard.classList.add('hidden');

  try {
    const url = `https://world.openfoodfacts.org/api/v2/product/${barcode}.json`;
    const res = await fetch(url);
    const data = await res.json();

    // Verify product exists with status === 1
    if (data.status !== 1 || !data.product) {
      statusMsg.textContent = `Product not found for barcode ${barcode} in Open Food Facts.`;
      return;
    }

    const prod = data.product;
    const name = prod.product_name || prod.product_name_en || prod.abbreviated_product_name || 'Scanned Barcode Product';
    const brand = prod.brands || 'Open Food Facts';
    const nut = prod.nutriments || {};

    const cal100g = Number(nut['energy-kcal_100g'] || nut['energy-kcal_value'] || (nut['energy-kj_100g'] ? nut['energy-kj_100g'] / 4.184 : 0)) || 0;
    const protein100g = Number(nut['proteins_100g'] || nut['proteins_value']) || 0;
    const carbs100g = Number(nut['carbohydrates_100g'] || nut['carbohydrates_value']) || 0;
    const fat100g = Number(nut['fat_100g'] || nut['fat_value']) || 0;
    const servingGrams = parseServingGrams(prod.serving_size) || null;
    const densityGPerMl = Number.parseFloat(prod.density || nut.density || nut.density_value || nut['density_value']) || null;

    selectedBarcodeItem = {
      name: `${name} (${brand})`,
      brand,
      source: 'off',
      sourceId: barcode,
      usdaLookupName: name,
      sourceBadge: 'OFF',
      subtitle: brand,
      cal100g,
      protein100g,
      carbs100g,
      fat100g,
      micros: extractOffMicros(nut),
      servingGrams,
      densityGPerMl
    };

    document.getElementById('barcode-preview-title').textContent = selectedBarcodeItem.name;
    setFoodPreviewDefaults('barcode-preview', selectedBarcodeItem);
    statusMsg.textContent = 'Product found!';
    previewCard.classList.remove('hidden');
    updateBarcodePreviewCalculations();
    startOffMicrosBackfill(selectedBarcodeItem, 'barcode-preview', () => selectedBarcodeItem);
  } catch (err) {
    console.error('Barcode API error:', err);
    statusMsg.textContent = 'Error connecting to barcode database.';
  }
}

function updateBarcodePreviewCalculations() {
  if (!selectedBarcodeItem) return;
  const amount = getFoodPreviewAmount('barcode-preview', selectedBarcodeItem);
  if (!amount) {
    document.getElementById('barcode-calculated-cal').textContent = 'Enter a valid quantity';
    document.getElementById('barcode-preview-protein').textContent = 'Protein: --';
    document.getElementById('barcode-preview-carbs').textContent = 'Carbs: --';
    document.getElementById('barcode-preview-fat').textContent = 'Fat: --';
    return;
  }
  const factor = amount.factor;

  const cal = Math.round(selectedBarcodeItem.cal100g * factor);
  const p = (selectedBarcodeItem.protein100g * factor).toFixed(1);
  const c = (selectedBarcodeItem.carbs100g * factor).toFixed(1);
  const f = (selectedBarcodeItem.fat100g * factor).toFixed(1);

  document.getElementById('barcode-calculated-cal').textContent = `${cal} kcal`;
  document.getElementById('barcode-preview-protein').textContent = `Protein: ${p}g`;
  document.getElementById('barcode-preview-carbs').textContent = `Carbs: ${c}g`;
  document.getElementById('barcode-preview-fat').textContent = `Fat: ${f}g`;
}

// --- Step 2: Custom Meal / Recipe Builder ---
function openCustomMealModal(meal = null) {
  const form = document.getElementById('custom-meal-form');
  form.reset();
  document.getElementById('custom-meal-id').value = meal ? meal.id : '';
  document.getElementById('custom-meal-modal-title').textContent = meal ? 'Edit Meal' : 'Create Meal';
  document.getElementById('custom-meal-submit-btn').textContent = meal ? 'Save Changes' : 'Create Meal';
  document.getElementById('meal-builder-name').value = meal ? meal.name : '';
  document.getElementById('meal-builder-servings').value = meal ? meal.servings : 1;
  const servingGramsInput = document.getElementById('meal-builder-serving-grams');
  servingGramsInput.step = meal ? 'any' : '0.1';
  servingGramsInput.value = meal && meal.servingGrams || '';
  currentMealIngredients = meal && Array.isArray(meal.ingredients)
    ? meal.ingredients.map(ingredient => ({ ...ingredient }))
    : [];
  renderBuilderIngredientsList();
  document.getElementById('custom-meal-modal').classList.remove('hidden');
}

function editMealIngredient(index) {
  const ingredient = currentMealIngredients[index];
  if (!ingredient) return;
  const originalAmount = calculateFoodAmount(
    ingredient.quantityInput || (ingredient.grams ? String(ingredient.grams) : '1'),
    ingredient.unit || 'g', ingredient.unitGramWeight, ingredient.densityGPerMl
  );
  if (!originalAmount && !positiveFoodNumber(ingredient.grams)) {
    showToast('Cannot determine this ingredient amount. Remove and add it again.');
    return;
  }
  openAddFoodModal('mealBuilder');
  currentEditingIngredientIndex = index;
  document.getElementById('food-name').value = ingredient.name;
  document.getElementById('food-calories').value = ingredient.calories;
  document.getElementById('food-grams').value = ingredient.gramsOverride || !ingredient.quantityInput ? (ingredient.grams || '') : '';
  document.getElementById('food-protein').value = ingredient.protein;
  document.getElementById('food-carbs').value = ingredient.carbs;
  document.getElementById('food-fat').value = ingredient.fat;
  document.getElementById('food-quantity').value = ingredient.quantityInput || (ingredient.grams ? String(ingredient.grams) : '1');
  document.getElementById('food-unit').value = ingredient.unit || 'g';
  document.getElementById('food-serving-grams').value = ingredient.unitGramWeight || '';
  document.getElementById('food-density').value = ingredient.densityGPerMl || '';
  document.getElementById('food-modal-title').textContent = 'Edit Ingredient';
  document.getElementById('food-form-submit-btn').textContent = 'Save Changes';
  switchModalTab('manual-tab');
}

function updateIngredientEditMacros() {
  if (addFoodModalMode !== 'mealBuilder' || currentEditingIngredientIndex === null) return;
  const ingredient = currentMealIngredients[currentEditingIngredientIndex];
  const originalAmount = calculateFoodAmount(
    ingredient.quantityInput || (ingredient.grams ? String(ingredient.grams) : '1'),
    ingredient.unit || 'g', ingredient.unitGramWeight, ingredient.densityGPerMl
  ) || (positiveFoodNumber(ingredient.grams) ? { grams: Number(ingredient.grams) } : null);
  const amount = calculateFoodAmount(
    document.getElementById('food-quantity').value.trim(),
    document.getElementById('food-unit').value,
    document.getElementById('food-serving-grams').value,
    document.getElementById('food-density').value
  );
  if (!originalAmount || !amount) return;
  const snapshot = ingredient.foodSnapshot;
  const serving = snapshot && snapshot.serving || {};
  const basis = snapshot && snapshot.macroBasis;
  const food = {
    macroBasis: basis,
    servingQuantity: serving.quantity,
    servingGrams: serving.servingGrams || serving.grams
  };
  const factor = originalAmount.quantity
    ? getFoodMacroFactor(food, { ...amount, unit: document.getElementById('food-unit').value }) /
      getFoodMacroFactor(food, { ...originalAmount, unit: ingredient.unit || 'g' })
    : amount.grams / originalAmount.grams;
  document.getElementById('food-calories').value = Math.round((Number(ingredient.calories) || 0) * factor);
  ['protein', 'carbs', 'fat'].forEach(macro => {
    document.getElementById(`food-${macro}`).value = (Math.round((Number(ingredient[macro]) || 0) * factor * 10) / 10).toFixed(1);
  });
}

function updateMealRepeatTemplates(oldMeal, meal) {
  const snapshot = createCustomMealFavoriteSnapshot(meal);
  const updatedRepeats = [];
  for (const repeat of appData.repeats || []) {
    const savedSnapshot = repeat.foodSnapshot || {};
    const matchesSource = repeat.source === 'custom' && String(repeat.sourceId) === String(meal.id);
    const matchesSnapshot = savedSnapshot.source === 'custom' &&
      (String(savedSnapshot.sourceId || '') === String(meal.id) || savedSnapshot.id === `custom:${meal.id}`);
    if (!matchesSource && !matchesSnapshot) {
      updatedRepeats.push(repeat);
      continue;
    }

    const quantityInput = repeat.quantityInput || (repeat.grams ? String(repeat.grams) : '1');
    const unit = repeat.unit || (repeat.grams ? 'g' : 'unit');
    const unitGramWeight = positiveFoodNumber(repeat.unitGramWeight) === positiveFoodNumber(oldMeal.servingGrams)
      ? positiveFoodNumber(meal.servingGrams)
      : positiveFoodNumber(repeat.unitGramWeight) || positiveFoodNumber(meal.servingGrams);
    const densityGPerMl = positiveFoodNumber(repeat.densityGPerMl) === positiveFoodNumber(oldMeal.densityGPerMl)
      ? positiveFoodNumber(meal.densityGPerMl)
      : positiveFoodNumber(repeat.densityGPerMl) || positiveFoodNumber(meal.densityGPerMl);
    const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
    if (!amount) {
      showToast(`Cannot update repeat "${repeat.name}": remove or recreate it with a valid quantity.`);
      return null;
    }
    const factor = getFoodMacroFactor({
      macroBasis: 'serving',
      servingQuantity: '1',
      servingGrams: meal.servingGrams
    }, { ...amount, unit });
    updatedRepeats.push({
      ...repeat,
      name: meal.name,
      calories: Math.round(meal.perServingCal * factor),
      protein: Math.round(meal.perServingProtein * factor * 10) / 10,
      carbs: Math.round(meal.perServingCarbs * factor * 10) / 10,
      fat: Math.round(meal.perServingFat * factor * 10) / 10,
      micros: scaleMicros(snapshot.micros, factor),
      quantityInput,
      unit,
      grams: repeat.gramsOverride ? repeat.grams : amount.grams,
      unitGramWeight,
      densityGPerMl,
      foodSnapshot: { ...savedSnapshot, ...snapshot, addedAt: savedSnapshot.addedAt || snapshot.addedAt }
    });
  }
  return updatedRepeats;
}

function setupCustomMealBuilder() {
  const customMealModal = document.getElementById('custom-meal-modal');
  const customMealForm = document.getElementById('custom-meal-form');
  const servingsInput = document.getElementById('meal-builder-servings');
  const customMealLogModal = document.getElementById('custom-meal-log-modal');
  const customMealLogForm = document.getElementById('custom-meal-log-form');

  document.getElementById('open-create-meal-modal-btn').addEventListener('click', () => openCustomMealModal());
  document.getElementById('modal-open-builder-btn').addEventListener('click', () => {
    document.getElementById('add-food-modal').classList.add('hidden');
    stopBarcodeScanner();
    openCustomMealModal();
  });

  // Close Custom Meal Modal
  document.getElementById('close-custom-meal-modal-btn').addEventListener('click', () => {
    customMealModal.classList.add('hidden');
  });
  document.getElementById('cancel-custom-meal-modal-btn').addEventListener('click', () => {
    customMealModal.classList.add('hidden');
  });

  const closeCustomMealLogModal = () => {
    customMealLogModal.classList.add('hidden');
    currentCustomMealToLog = null;
  };
  document.getElementById('close-custom-meal-log-btn').addEventListener('click', closeCustomMealLogModal);
  document.getElementById('cancel-custom-meal-log-btn').addEventListener('click', closeCustomMealLogModal);

  customMealLogForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const meal = currentCustomMealToLog;
    if (!meal) return;

    const quantityInput = document.getElementById('custom-meal-log-quantity').value.trim();
    const unit = document.getElementById('custom-meal-log-unit').value;
    const unitGramWeight = positiveFoodNumber(document.getElementById('custom-meal-log-serving-grams').value) || meal.servingGrams || null;
    const densityRaw = document.getElementById('custom-meal-log-density').value.trim();
    const densityGPerMl = densityRaw ? positiveFoodNumber(densityRaw) : meal.densityGPerMl || null;
    const amount = calculateFoodAmount(quantityInput, unit, unitGramWeight, densityGPerMl);
    if (!amount) {
      showToast('Enter a valid quantity (decimal, fraction, or mixed fraction).');
      return;
    }

    const factor = unit === 'unit'
      ? amount.quantity
      : amount.grams / (Number(unitGramWeight) > 0 ? Number(unitGramWeight) : 100);
    const targetMealSlot = document.getElementById('food-meal-slot').value || 'Snacks';
    if (!appData.logs[currentDateStr]) appData.logs[currentDateStr] = [];
    appData.logs[currentDateStr].push({
      id: 'food_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
      name: meal.name,
      mealSlot: targetMealSlot,
      calories: Math.round(meal.perServingCal * factor),
      protein: Math.round(meal.perServingProtein * factor * 10) / 10,
      carbs: Math.round(meal.perServingCarbs * factor * 10) / 10,
      fat: Math.round(meal.perServingFat * factor * 10) / 10,
      micros: scaleMicros(meal.micros, factor / (Number(meal.servings) || 1)),
      grams: amount.grams,
      gramsOverride: false,
      quantityInput,
      unit,
      unitGramWeight,
      densityGPerMl,
      source: 'custom',
      sourceId: meal.id,
      foodSnapshot: createCustomMealFavoriteSnapshot(meal)
    });

    saveData();
    renderAll();
    closeCustomMealLogModal();
    document.getElementById('add-food-modal').classList.add('hidden');
    showToast(`Logged ${quantityInput} ${unit} of ${meal.name}`);
  });

  // Servings change listener
  servingsInput.addEventListener('input', calculateBuilderTotals);

  // Open Add Food Modal in 'mealBuilder' mode for adding ingredients
  document.getElementById('open-add-ingredient-submodal-btn').addEventListener('click', () => {
    openAddFoodModal('mealBuilder');
  });

  // Save Custom Meal Submit
  customMealForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const name = document.getElementById('meal-builder-name').value.trim();
    const mealId = document.getElementById('custom-meal-id').value;
    const mealIndex = mealId ? (appData.customMeals || []).findIndex(meal => meal.id === mealId) : -1;
    if (mealId && mealIndex < 0) {
      showToast('This meal is no longer available.');
      return;
    }
    const oldMeal = mealIndex >= 0 ? appData.customMeals[mealIndex] : null;
    const servings = parseFloat(servingsInput.value) || 1;

    if (!name) {
      showToast('Please enter a meal name.');
      return;
    }
    if (currentMealIngredients.length === 0) {
      showToast('Add at least 1 ingredient to save a meal.');
      return;
    }

    let batchCal = 0, batchP = 0, batchC = 0, batchF = 0;
    let batchGrams = 0;
    currentMealIngredients.forEach(ing => {
      batchCal += Number(ing.calories) || 0;
      batchP += Number(ing.protein) || 0;
      batchC += Number(ing.carbs) || 0;
      batchF += Number(ing.fat) || 0;
      batchGrams += Number(ing.grams) || 0;
    });
    const explicitServingGrams = Number(document.getElementById('meal-builder-serving-grams').value) || null;

    const newMeal = {
      ...(oldMeal || {}),
      id: oldMeal ? oldMeal.id : 'meal_' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
      name,
      servings,
      servingGrams: explicitServingGrams || (batchGrams > 0 ? batchGrams / servings : null),
      ingredients: [...currentMealIngredients],
      micros: sumMicros(currentMealIngredients),
      batchCal: Math.round(batchCal),
      batchProtein: Math.round(batchP * 10) / 10,
      batchCarbs: Math.round(batchC * 10) / 10,
      batchFat: Math.round(batchF * 10) / 10,
      perServingCal: Math.round(batchCal / servings),
      perServingProtein: Math.round((batchP / servings) * 10) / 10,
      perServingCarbs: Math.round((batchC / servings) * 10) / 10,
      perServingFat: Math.round((batchF / servings) * 10) / 10
    };

    if (oldMeal) {
      const repeats = updateMealRepeatTemplates(oldMeal, newMeal);
      if (!repeats) return;
      appData.customMeals[mealIndex] = newMeal;
      appData.repeats = repeats;
      appData.favorites = (appData.favorites || []).map(favorite =>
        favorite.source === 'custom' && String(favorite.sourceId) === String(mealId)
          ? { ...favorite, ...createCustomMealFavoriteSnapshot(newMeal, favorite.addedAt) }
          : favorite
      );
    } else {
      if (!appData.customMeals) appData.customMeals = [];
      appData.customMeals.push(newMeal);
    }
    saveData();
    renderAll();
    customMealModal.classList.add('hidden');
    showToast(`Saved recipe: ${name}`);
  });
}

function renderBuilderIngredientsList() {
  const listEl = document.getElementById('builder-ingredients-list');
  if (!listEl) return;
  listEl.innerHTML = '';

  currentMealIngredients.forEach((ing, index) => {
    const li = document.createElement('li');
    li.className = 'food-item';
    li.innerHTML = `
      <div class="food-details">
        <div class="food-main">
          <span>${escapeHtml(foodDisplayName(ing))}</span>
          ${renderMicrosSourceBadge(ing)}
        </div>
        <div class="food-sub">
          <span>P: ${ing.protein}g</span>
          <span>C: ${ing.carbs}g</span>
          <span>F: ${ing.fat}g</span>
        </div>
      </div>
      <div class="food-right">
        <span class="food-cal">${Math.round(ing.calories)} kcal</span>
        ${document.getElementById('custom-meal-id').value ? '<button type="button" class="btn btn-xs btn-outline edit-ingredient-btn" aria-label="Edit ingredient">Edit</button>' : ''}
        <button type="button" class="delete-btn" data-id="${ing.id}" aria-label="Remove ingredient">
          <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
            <polyline points="3 6 5 6 21 6"></polyline>
            <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
          </svg>
        </button>
      </div>
    `;

    const editButton = li.querySelector('.edit-ingredient-btn');
    if (editButton) editButton.addEventListener('click', () => editMealIngredient(index));
    li.querySelector('.delete-btn').addEventListener('click', () => {
      if (document.getElementById('custom-meal-id').value) currentMealIngredients.splice(index, 1);
      else currentMealIngredients = currentMealIngredients.filter(i => i.id !== ing.id);
      renderBuilderIngredientsList();
    });

    listEl.appendChild(li);
  });

  calculateBuilderTotals();
}

function calculateBuilderTotals() {
  const servings = parseFloat(document.getElementById('meal-builder-servings').value) || 1;
  let totalCal = 0, totalP = 0, totalC = 0, totalF = 0;

  currentMealIngredients.forEach(ing => {
    totalCal += Number(ing.calories) || 0;
    totalP += Number(ing.protein) || 0;
    totalC += Number(ing.carbs) || 0;
    totalF += Number(ing.fat) || 0;
  });

  const perCal = Math.round(totalCal / servings);
  const perP = (totalP / servings).toFixed(1);
  const perC = (totalC / servings).toFixed(1);
  const perF = (totalF / servings).toFixed(1);

  document.getElementById('builder-per-serving-cal').textContent = `${perCal} kcal`;
  document.getElementById('builder-per-serving-protein').textContent = `P: ${perP}g`;
  document.getElementById('builder-per-serving-carbs').textContent = `C: ${perC}g`;
  document.getElementById('builder-per-serving-fat').textContent = `F: ${perF}g`;
}

// Utility: HTML Escape
function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

// Utility: Toast Notification
let toastTimeout;
function showToast(message) {
  const toast = document.getElementById('toast');
  if (!toast) return;

  toast.textContent = message;
  toast.classList.remove('hidden');

  clearTimeout(toastTimeout);
  toastTimeout = setTimeout(() => {
    toast.classList.add('hidden');
  }, 2500);
}

// ==========================================
// STEP 3: WORKOUTS, REVIEWS & CALENDAR ENGINE
// ==========================================

// --- Load RepDB Exercise Database ---
async function loadExerciseLibrary() {
  try {
    const res = await fetch('./free.en.json');
    if (res.ok) {
      const data = await res.json();
      repdbExerciseLibrary = data.exercises || [];
    } else {
      const res2 = await fetch('./exercises.json');
      if (res2.ok) {
        const data2 = await res2.json();
        repdbExerciseLibrary = data2.exercises || [];
      }
    }
  } catch (e) {
    console.warn('Could not load free.en.json, falling back to exercises.json:', e);
    try {
      const res2 = await fetch('./exercises.json');
      if (res2.ok) {
        const data2 = await res2.json();
        repdbExerciseLibrary = data2.exercises || [];
      }
    } catch (err) {
      console.error('Failed to load exercise database:', err);
    }
  }

  populateMuscleFilterOptions();
}

function populateMuscleFilterOptions() {
  const muscleSelect = document.getElementById('exercise-muscle-filter');
  if (!muscleSelect) return;

  const muscles = new Set();
  repdbExerciseLibrary.forEach(ex => {
    if (ex.primary_muscles) {
      ex.primary_muscles.forEach(m => muscles.add(formatMuscleName(m)));
    } else if (ex.body_part) {
      muscles.add(formatMuscleName(ex.body_part));
    }
  });

  muscleSelect.innerHTML = '<option value="">All Muscles</option>';
  Array.from(muscles).sort().forEach(m => {
    const opt = document.createElement('option');
    opt.value = m;
    opt.textContent = m;
    muscleSelect.appendChild(opt);
  });
}

function formatMuscleName(str) {
  if (!str) return 'General';
  return str.replace(/_/g, ' ').replace(/\b\w/g, c => c.toUpperCase());
}

function getExerciseById(id) {
  const custom = (appData.customExercises || []).find(e => e.id === id);
  if (custom) {
    return {
      ...custom,
      secondary_muscles: getSecondaryMuscleGroups(custom)
    };
  }

  const repdb = repdbExerciseLibrary.find(e => e.id === id || e.slug === id);
  if (repdb) {
    return {
      id: repdb.id || repdb.slug,
      name: repdb.name || repdb.name_en,
      category: repdb.category || 'strength',
      primary_muscles: repdb.primary_muscles || (repdb.body_part ? [repdb.body_part] : ['general']),
      secondary_muscles: repdb.secondary_muscles || [],
      images: repdb.images || { flat: ['start', 'peak'] },
      instructions: repdb.instructions || []
    };
  }

  return { id, name: id, category: 'strength', primary_muscles: ['general'], secondary_muscles: [] };
}

function getExerciseImages(ex) {
  if (!ex) return [];
  if (ex.startImgUrl || ex.peakImgUrl) {
    return [ex.startImgUrl, ex.peakImgUrl].filter(Boolean);
  }

  const id = ex.id;
  const flatList = ex.images?.flat || ['start', 'peak'];
  return flatList.map(frame => `./flat/${id}-${frame}.webp`);
}

// 1-Second Image Animation Switcher
function startExerciseAnimation(ex) {
  stopExerciseAnimation();
  const imgEl = document.getElementById('exercise-animation-img');
  if (!imgEl) return;

  const frames = getExerciseImages(ex);
  if (!frames || frames.length === 0) {
    imgEl.src = '';
    return;
  }

  let frameIdx = 0;
  imgEl.src = frames[0];

  if (frames.length > 1) {
    animationInterval = setInterval(() => {
      frameIdx = (frameIdx + 1) % frames.length;
      imgEl.src = frames[frameIdx];
    }, 1000);
  }
}

function stopExerciseAnimation() {
  if (animationInterval) {
    clearInterval(animationInterval);
    animationInterval = null;
  }
}

// Global Exercise Stats Engine
function getExerciseStats(exerciseId) {
  if (!appData.exerciseStats) appData.exerciseStats = {};
  return {
    lastSession: 'None',
    maxWeight: 0,
    bestSet: 'None',
    ...(appData.exerciseStats[exerciseId] || {})
  };
}

function formatTimeDistancePace(distance, timeSeconds, unit) {
  const distanceValue = Number(distance);
  const timeValue = Number(timeSeconds);
  if (!Number.isFinite(distanceValue) || distanceValue <= 0 ||
      !Number.isFinite(timeValue) || timeValue <= 0) return '';

  if (unit === 'm') {
    return `${(distanceValue / timeValue).toFixed(2)} m/s`;
  }

  return `${formatSetTime(Math.round(timeValue / distanceValue))} /km`;
}

function formatSetTime(totalSeconds) {
  const total = Math.max(0, Math.floor(Number(totalSeconds) || 0));
  const minutes = Math.floor(total / 60);
  const seconds = String(total % 60).padStart(2, '0');
  return `${minutes}:${seconds}`;
}

function formatDistanceLabel(distance, unit) {
  const value = Number(distance) || 0;
  return unit === 'm'
    ? `${new Intl.NumberFormat(undefined, { maximumFractionDigits: 1 }).format(value)} m`
    : `${value.toFixed(1)} km`;
}

function formatTimeDistanceSet(set, unit) {
  const distance = Number(set.distance) || 0;
  const timeSeconds = Number(set.timeSeconds) || 0;
  const distanceLabel = formatDistanceLabel(distance, unit);
  const pace = formatTimeDistancePace(distance, timeSeconds, unit);
  return `${distanceLabel} • ${formatSetTime(timeSeconds)}${pace ? ` (${pace})` : ''}`;
}

function formatWorkoutSet(exercise, set) {
  if (exercise.trackingMode === 'time_distance') {
    return formatTimeDistanceSet(set, exercise.distanceUnit === 'm' ? 'm' : 'km');
  }
  return `${set.weight ?? ''}lbs x ${set.reps ?? ''}`;
}

function formatWorkoutSessionOverview(session, separator) {
  const hasStrengthSets = (session.exercises || []).some(exercise =>
    (exercise.trackingMode || 'weight_reps') === 'weight_reps' &&
    (exercise.sets || []).length > 0
  );
  return `Duration: ${session.durationStr}${hasStrengthSets ? ` ${separator} Vol: ${session.totalVolume} lbs` : ''}`;
}

function estimateWorkoutBurn(session, weightKg = weightFromLbs(getLatestKnownWeightLbs(), 'kg') || 70) {
  let volumeLbs = 0;
  let cardioKcal = 0;
  (session.exercises || []).forEach(exercise => {
    const isCardio = exercise.trackingMode === 'time_distance';
    const name = String(exercise.name || '').toLowerCase();
    const distanceFactor = name.includes('walk') ? 0.65
      : name.includes('run') || name.includes('sprint') ? 1 : 0.9;
    (exercise.sets || []).forEach(set => {
      if (!isReportSetCompleted(set)) return;
      if (isCardio) {
        const distance = Number(set.distance);
        const seconds = Number(set.timeSeconds);
        if (Number.isFinite(distance) && distance > 0) {
          const distanceKm = exercise.distanceUnit === 'm' ? distance / 1000 : distance;
          cardioKcal += distanceFactor * weightKg * distanceKm;
        } else if (Number.isFinite(seconds) && seconds > 0) {
          cardioKcal += 6 * weightKg * seconds / 3600;
        }
      } else {
        const weightLbs = Number(set.weight);
        const reps = Number(set.reps);
        if (Number.isFinite(weightLbs) && weightLbs > 0 && Number.isFinite(reps) && reps > 0) {
          volumeLbs += weightLbs * reps;
        }
      }
    });
  });
  return Math.round(volumeLbs * 0.015) + Math.round(cardioKcal);
}

function estimatePushPullBurn(dateKey) {
  const { pushUps, pullUps } = getPushPullDay(dateKey);
  const weightScale = (getLatestKnownWeightLbs() || 150) / 150;
  return Math.round((pushUps * 0.35 + pullUps * 0.85) * weightScale);
}

function formatWorkoutBurn(kcal) {
  return `~${formatReportNumber(kcal, 0)} kcal`;
}

function updateTimeDistanceExerciseStats(exerciseId, completedSets, unit) {
  const validSets = completedSets.filter(set =>
    Number(set.distance) > 0 && Number(set.timeSeconds) > 0
  );
  if (validSets.length === 0) return;
  if (!appData.exerciseStats) appData.exerciseStats = {};

  const previous = appData.exerciseStats[exerciseId] || {};
  const previousStats = previous.timeDistanceStats || {};
  let longestDistanceMeters = Number(previousStats.longestDistanceMeters) || 0;
  let bestPaceSecondsPerKm = Number(previousStats.bestPaceSecondsPerKm) || 0;

  validSets.forEach(set => {
    const distance = Number(set.distance);
    const timeSeconds = Number(set.timeSeconds);
    const distanceMeters = unit === 'km' ? distance * 1000 : distance;
    const paceSecondsPerKm = timeSeconds / (distanceMeters / 1000);
    longestDistanceMeters = Math.max(longestDistanceMeters, distanceMeters);
    if (!bestPaceSecondsPerKm || paceSecondsPerKm < bestPaceSecondsPerKm) {
      bestPaceSecondsPerKm = paceSecondsPerKm;
    }
  });

  const lastSet = validSets[validSets.length - 1];
  appData.exerciseStats[exerciseId] = {
    ...previous,
    timeDistanceStats: {
      ...previousStats,
      lastDistance: Number(lastSet.distance),
      lastTimeSeconds: Number(lastSet.timeSeconds),
      lastDistanceUnit: unit,
      lastSetSummaries: validSets.map(set => formatTimeDistanceSet(set, unit)),
      longestDistanceMeters,
      bestPaceSecondsPerKm
    }
  };
}

function getTimeDistanceStatsSummary(stats, unit) {
  const timeStats = stats.timeDistanceStats;
  if (!timeStats) return 'No time/distance records yet';

  const lastDistance = Number(timeStats.lastDistance) || 0;
  const lastTimeSeconds = Number(timeStats.lastTimeSeconds) || 0;
  const lastUnit = timeStats.lastDistanceUnit === 'm' ? 'm' : 'km';
  const longestDistanceMeters = Number(timeStats.longestDistanceMeters) || 0;
  const longestDistance = unit === 'km' ? longestDistanceMeters / 1000 : longestDistanceMeters;
  const bestPaceSecondsPerKm = Number(timeStats.bestPaceSecondsPerKm) || 0;
  const bestPace = bestPaceSecondsPerKm
    ? (unit === 'm'
      ? `${(1000 / bestPaceSecondsPerKm).toFixed(2)} m/s`
      : `${formatSetTime(Math.round(bestPaceSecondsPerKm))} /km`)
    : 'None';

  return `Last: ${formatTimeDistanceSet({ distance: lastDistance, timeSeconds: lastTimeSeconds }, lastUnit)} | Longest: ${formatDistanceLabel(longestDistance, unit)} | Best: ${bestPace}`;
}

function updateExerciseStats(exerciseId, completedSets) {
  if (!completedSets || completedSets.length === 0) return;
  if (!appData.exerciseStats) appData.exerciseStats = {};

  let maxW = 0;
  let bestVal = 0;
  let bestSetStr = 'None';
  let setSummaries = [];

  completedSets.forEach(s => {
    const w = Number(s.weight) || 0;
    const r = Number(s.reps) || 0;
    setSummaries.push(`${w}lbs x ${r}`);

    if (w > maxW) maxW = w;

    const val = w * r;
    if (val > bestVal) {
      bestVal = val;
      bestSetStr = `${w} lbs x ${r}`;
    }
  });

  const lastSummary = setSummaries.join(', ');
  const prev = appData.exerciseStats[exerciseId] || {};

  appData.exerciseStats[exerciseId] = {
    ...prev,
    lastSession: lastSummary,
    maxWeight: Math.max(prev.maxWeight || 0, maxW),
    bestSet: bestVal > (prev.bestVal || 0) ? bestSetStr : (prev.bestSet || bestSetStr),
    bestVal: Math.max(prev.bestVal || 0, bestVal)
  };
}

// --- Subtab Switching ---
function setupWorkoutSubtabs() {
  const tabButtons = document.querySelectorAll('.seg-tab[data-workout-subtab]');
  tabButtons.forEach(btn => {
    btn.addEventListener('click', () => {
      const subtabTarget = btn.dataset.workoutSubtab;
      tabButtons.forEach(b => b.classList.toggle('active', b === btn));
      document.querySelectorAll('.workout-subtab-panel').forEach(panel => {
        panel.classList.toggle('active', panel.id === `workout-subtab-${subtabTarget}`);
      });
    });
  });
}

// --- Handlers & Listeners ---
function updateCustomExerciseSecondaryOptions() {
  const primarySelect = document.getElementById('custom-ex-muscle');
  const secondarySelect = document.getElementById('custom-ex-secondary-muscle');
  Array.from(secondarySelect.options).forEach(option => {
    option.disabled = Boolean(option.value && option.value === primarySelect.value);
  });
  if (secondarySelect.value && secondarySelect.value === primarySelect.value) {
    secondarySelect.value = '';
  }
}

function openCustomExerciseForm(customExercise = null) {
  const form = document.getElementById('custom-exercise-form');
  const existingExercise = customExercise
    ? (appData.customExercises || []).find(exercise => exercise.id === customExercise.id) || customExercise
    : null;
  form.reset();
  currentEditingCustomExerciseId = existingExercise ? existingExercise.id : null;
  document.getElementById('custom-exercise-modal-title').textContent =
    existingExercise ? 'Edit Custom Exercise' : 'Create Custom Exercise';
  document.getElementById('custom-ex-name').value = existingExercise ? existingExercise.name : '';
  const primaryMuscle = existingExercise && existingExercise.primary_muscles && existingExercise.primary_muscles[0]
    ? formatMuscleName(existingExercise.primary_muscles[0])
    : 'Chest';
  document.getElementById('custom-ex-muscle').value = primaryMuscle;
  const secondaryMuscle = existingExercise
    ? getSecondaryMuscleGroups(existingExercise)
      .map(formatMuscleName)
      .find(muscle => muscle !== document.getElementById('custom-ex-muscle').value)
    : '';
  document.getElementById('custom-ex-secondary-muscle').value = secondaryMuscle || '';
  document.getElementById('custom-ex-category').value = existingExercise ? existingExercise.category || 'strength' : 'strength';
  updateCustomExerciseSecondaryOptions();
  document.getElementById('custom-exercise-modal').classList.remove('hidden');
}

function setupWorkoutHandlers() {
  document.getElementById('resume-workout-btn').addEventListener('click', resumeActiveWorkout);
  document.getElementById('discard-workout-draft-btn').addEventListener('click', discardSavedWorkoutDraft);

  // Start Empty Workout
  document.getElementById('start-empty-workout-btn').addEventListener('click', () => {
    startWorkout(null);
  });

  // Open Routine Creator
  document.getElementById('open-routine-editor-btn').addEventListener('click', () => {
    openRoutineEditor(null);
  });

  // Open Exercise Library Button
  document.getElementById('open-exercise-library-btn').addEventListener('click', () => {
    openExercisePicker((selectedEx) => {
      openExerciseDetailModal(selectedEx.id, 'weight_reps', 'km', { returnToPicker: true });
    });
  });

  // Active Workout Buttons
  document.getElementById('finish-workout-btn').addEventListener('click', finishActiveWorkout);
  document.getElementById('cancel-workout-btn').addEventListener('click', cancelActiveWorkout);
  document.getElementById('manual-workout-rest-btn')?.addEventListener('click', () => {
    startRestTimer(90);
  });
  document.getElementById('active-add-exercise-btn').addEventListener('click', () => {
    openExercisePicker((selectedEx) => {
      openExerciseDetailModal(selectedEx.id, 'weight_reps', 'km', {
        returnToPicker: true,
        onAdd: () => {
          if (!activeWorkout) return;
          activeWorkout.exercises.push({
            exerciseId: selectedEx.id,
            name: selectedEx.name,
            restSeconds: 90,
            trackingMode: 'weight_reps',
            distanceUnit: 'km',
            sets: [
              { setNum: 1, weight: '', reps: '', completed: false },
              { setNum: 2, weight: '', reps: '', completed: false },
              { setNum: 3, weight: '', reps: '', completed: false }
            ]
          });
          renderActiveWorkout();
        }
      });
    });
  });

  // Rest Timer Controls
  document.getElementById('rest-minus-15').addEventListener('click', () => adjustRestTimer(-15));
  document.getElementById('rest-plus-15').addEventListener('click', () => adjustRestTimer(15));
  document.getElementById('rest-preset-60').addEventListener('click', () => startRestTimer(60));
  document.getElementById('rest-preset-90').addEventListener('click', () => startRestTimer(90));
  document.getElementById('rest-preset-120').addEventListener('click', () => startRestTimer(120));
  document.getElementById('rest-skip').addEventListener('click', stopRestTimer);

  // Calendar Navigation
  document.getElementById('prev-month-btn').addEventListener('click', () => {
    calendarMonth--;
    if (calendarMonth < 0) {
      calendarMonth = 11;
      calendarYear--;
    }
    renderWorkoutCalendar();
  });

  document.getElementById('next-month-btn').addEventListener('click', () => {
    calendarMonth++;
    if (calendarMonth > 11) {
      calendarMonth = 0;
      calendarYear++;
    }
    renderWorkoutCalendar();
  });

  setupCycleEditorControls();

  document.getElementById('close-selected-log-btn').addEventListener('click', () => {
    document.getElementById('selected-day-log').classList.add('hidden');
  });

  // Routine Form Submit
  const routineForm = document.getElementById('routine-editor-form');
  document.getElementById('close-routine-editor-btn').addEventListener('click', () => {
    document.getElementById('routine-editor-modal').classList.add('hidden');
  });
  document.getElementById('cancel-routine-editor-btn').addEventListener('click', () => {
    document.getElementById('routine-editor-modal').classList.add('hidden');
  });

  document.getElementById('routine-add-exercise-btn').addEventListener('click', () => {
    openExercisePicker((selectedEx) => {
      openExerciseDetailModal(selectedEx.id, 'weight_reps', 'km', {
        returnToPicker: true,
        onAdd: () => {
          currentEditingRoutineExercises.push({
            exerciseId: selectedEx.id,
            targetSets: 3,
            restSeconds: 90,
            trackingMode: 'weight_reps'
          });
          renderRoutineEditorExercisesList();
        }
      });
    });
  });

  routineForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const name = document.getElementById('routine-name-input').value.trim();
    const type = document.getElementById('routine-type-select').value;
    if (!name) return;

    if (currentEditingRoutineExercises.length === 0) {
      showToast('Add at least 1 exercise to the routine.');
      return;
    }

    if (currentEditingRoutineId) {
      const routine = appData.routines.find(r => r.id === currentEditingRoutineId);
      if (routine) {
        routine.name = name;
        routine.type = type;
        routine.exercises = [...currentEditingRoutineExercises];
      }
    } else {
      const newRoutine = {
        id: 'routine_' + Date.now(),
        name,
        type,
        exercises: [...currentEditingRoutineExercises]
      };
      if (!appData.routines) appData.routines = [];
      appData.routines.push(newRoutine);
    }

    saveData();
    renderAll();
    document.getElementById('routine-editor-modal').classList.add('hidden');
    showToast(`Saved routine "${name}"`);
  });

  // Exercise Picker Modal Controls
  document.getElementById('close-exercise-picker-btn').addEventListener('click', () => {
    document.getElementById('exercise-picker-modal').classList.add('hidden');
  });

  document.getElementById('exercise-search-input').addEventListener('input', renderExercisePickerList);
  document.getElementById('exercise-muscle-filter').addEventListener('change', renderExercisePickerList);
  document.getElementById('exercise-category-filter').addEventListener('change', renderExercisePickerList);

  document.getElementById('open-custom-exercise-modal-btn').addEventListener('click', () => {
    openCustomExerciseForm();
  });

  // Exercise Detail Modal Close
  document.getElementById('close-exercise-detail-btn').addEventListener('click', () => {
    stopExerciseAnimation();
    document.getElementById('exercise-detail-modal').classList.add('hidden');
    exerciseDetailBackAction = null;
    exerciseDetailAddAction = null;
  });
  document.getElementById('exercise-detail-back-btn').addEventListener('click', () => {
    if (!exerciseDetailBackAction) return;
    stopExerciseAnimation();
    exerciseDetailBackAction();
    exerciseDetailBackAction = null;
    exerciseDetailAddAction = null;
  });

  // Custom Exercise Form Submit
  const customExForm = document.getElementById('custom-exercise-form');
  document.getElementById('custom-ex-muscle').addEventListener('change', updateCustomExerciseSecondaryOptions);
  document.getElementById('close-custom-exercise-btn').addEventListener('click', () => {
    document.getElementById('custom-exercise-modal').classList.add('hidden');
    currentEditingCustomExerciseId = null;
  });
  document.getElementById('cancel-custom-exercise-btn').addEventListener('click', () => {
    document.getElementById('custom-exercise-modal').classList.add('hidden');
    currentEditingCustomExerciseId = null;
  });

  customExForm.addEventListener('submit', async (e) => {
    e.preventDefault();
    const name = document.getElementById('custom-ex-name').value.trim();
    const muscle = document.getElementById('custom-ex-muscle').value;
    const selectedSecondaryMuscle = document.getElementById('custom-ex-secondary-muscle').value;
    const secondaryMuscles = selectedSecondaryMuscle &&
      selectedSecondaryMuscle.toLowerCase() !== muscle.toLowerCase()
      ? [selectedSecondaryMuscle]
      : [];
    const category = document.getElementById('custom-ex-category').value;
    const existingIndex = currentEditingCustomExerciseId
      ? (appData.customExercises || []).findIndex(exercise => exercise.id === currentEditingCustomExerciseId)
      : -1;
    const existingExercise = existingIndex >= 0 ? appData.customExercises[existingIndex] : null;

    const startFile = document.getElementById('custom-ex-start-img').files[0];
    const peakFile = document.getElementById('custom-ex-peak-img').files[0];

    const startImgUrl = startFile
      ? await compressImageFile(startFile)
      : existingExercise ? existingExercise.startImgUrl || null : null;
    const peakImgUrl = peakFile
      ? await compressImageFile(peakFile)
      : existingExercise ? existingExercise.peakImgUrl || null : null;

    const customEx = {
      ...(existingExercise || {}),
      id: existingExercise ? existingExercise.id : 'custom_ex_' + Date.now(),
      name,
      category,
      primary_muscles: [muscle],
      secondaryMuscles,
      startImgUrl,
      peakImgUrl,
      isCustom: true
    };

    if (!appData.customExercises) appData.customExercises = [];
    if (existingIndex >= 0) appData.customExercises[existingIndex] = customEx;
    else appData.customExercises.push(customEx);
    saveData();

    document.getElementById('custom-exercise-modal').classList.add('hidden');
    currentEditingCustomExerciseId = null;
    showToast(existingExercise ? `Custom exercise "${name}" updated!` : `Custom exercise "${name}" created!`);

    // Refresh picker list if open
    renderExercisePickerList();
  });
}

// Client-side image compression via canvas
function compressImageFile(file, maxWidth = 400, quality = 0.7) {
  return new Promise((resolve) => {
    if (!file) return resolve(null);
    const reader = new FileReader();
    reader.onload = (e) => {
      const img = new Image();
      img.onload = () => {
        const canvas = document.createElement('canvas');
        let width = img.width;
        let height = img.height;
        if (width > maxWidth) {
          height = Math.round((height * maxWidth) / width);
          width = maxWidth;
        }
        canvas.width = width;
        canvas.height = height;
        const ctx = canvas.getContext('2d');
        ctx.drawImage(img, 0, 0, width, height);
        resolve(canvas.toDataURL('image/jpeg', quality));
      };
      img.onerror = () => resolve(null);
      img.src = e.target.result;
    };
    reader.onerror = () => resolve(null);
    reader.readAsDataURL(file);
  });
}

// --- Routines List ---
function renderRoutinesList() {
  const container = document.getElementById('routines-list');
  if (!container) return;
  container.innerHTML = '';

  const routines = appData.routines || [];
  if (routines.length === 0) {
    container.innerHTML = '<p class="section-desc" style="font-style: italic; text-align: center; padding: 12px;">No saved routines. Click "+ New Routine" to create one!</p>';
    return;
  }

  routines.forEach(rt => {
    const card = document.createElement('div');
    const routineType = getRoutineType(rt);
    card.className = `card meal-card routine-card routine-type-${routineType}`;
    card.style.setProperty('--routine-accent', ROUTINE_TYPE_META[routineType].color);
    const exNames = (rt.exercises || []).map(item => getExerciseById(item.exerciseId).name).slice(0, 4).join(', ');

    card.innerHTML = `
      <div class="meal-header">
        <div class="meal-title-group">
          <h3>${escapeHtml(rt.name)} ${getRoutineTypeBadgeHtml(routineType)}</h3>
          <span class="meal-calories">${rt.exercises ? rt.exercises.length : 0} exercises</span>
        </div>
        <div style="display: flex; gap: 6px;">
          <button class="btn btn-xs btn-primary start-rt-btn" data-id="${rt.id}">Start Workout</button>
          <button class="btn btn-xs btn-outline edit-rt-btn" data-id="${rt.id}">Edit</button>
          <button class="delete-btn delete-rt-btn" data-id="${rt.id}" aria-label="Delete routine">
            <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
              <polyline points="3 6 5 6 21 6"></polyline>
              <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
            </svg>
          </button>
        </div>
      </div>
      <p class="section-desc" style="margin: 0;">${escapeHtml(exNames)}${rt.exercises && rt.exercises.length > 4 ? '...' : ''}</p>
    `;

    card.querySelector('.start-rt-btn').addEventListener('click', () => startWorkout(rt.id));
    card.querySelector('.edit-rt-btn').addEventListener('click', () => openRoutineEditor(rt.id));
    card.querySelector('.delete-rt-btn').addEventListener('click', () => deleteRoutine(rt.id));

    container.appendChild(card);
  });
}

function deleteRoutine(id) {
  appData.routines = appData.routines.filter(r => r.id !== id);
  if (Array.isArray(appData.schedule.routineIdsByIndex)) {
    appData.schedule.routineIdsByIndex = appData.schedule.routineIdsByIndex.map(routineIds =>
      routineIds.filter(routineId => routineId !== id)
    );
  }
  Object.keys(appData.extraRoutinesByDate || {}).forEach(dateKey => {
    appData.extraRoutinesByDate[dateKey] = appData.extraRoutinesByDate[dateKey].filter(routineId => routineId !== id);
    if (!appData.extraRoutinesByDate[dateKey].length) delete appData.extraRoutinesByDate[dateKey];
  });
  saveData();
  renderAll();
  showToast('Routine deleted');
}

// --- Routine Editor Modal ---
function openRoutineEditor(routineId = null) {
  currentEditingRoutineId = routineId;
  const nameInput = document.getElementById('routine-name-input');
  const typeSelect = document.getElementById('routine-type-select');
  const titleEl = document.getElementById('routine-editor-title');

  if (routineId) {
    const routine = appData.routines.find(r => r.id === routineId);
    if (routine) {
      titleEl.textContent = 'Edit Routine';
      nameInput.value = routine.name;
      typeSelect.value = getRoutineType(routine);
      currentEditingRoutineExercises = routine.exercises ? routine.exercises.map(ex => ({
        exerciseId: ex.exerciseId,
        targetSets: ex.targetSets || 3,
        restSeconds: ex.restSeconds !== undefined ? ex.restSeconds : 90,
        trackingMode: ex.trackingMode === 'time_distance' ? 'time_distance' : 'weight_reps',
        ...(ex.trackingMode === 'time_distance'
          ? { distanceUnit: ex.distanceUnit === 'm' ? 'm' : 'km' }
          : {})
      })) : [];
    }
  } else {
    titleEl.textContent = 'Create Routine';
    nameInput.value = '';
    typeSelect.value = 'strength';
    currentEditingRoutineExercises = [];
  }

  renderRoutineEditorExercisesList();
  document.getElementById('routine-editor-modal').classList.remove('hidden');
}

function renderRoutineEditorExercisesList() {
  const listEl = document.getElementById('routine-exercises-list');
  if (!listEl) return;
  listEl.innerHTML = '';

  currentEditingRoutineExercises.forEach((item, idx) => {
    const exObj = getExerciseById(item.exerciseId);
    const li = document.createElement('li');
    li.className = 'food-item routine-exercise-item';

    const currentRest = parseRestSeconds(item.restSeconds);
    const stdOptions = [60, 90, 120, 180];
    const isCustom = currentRest !== null && !stdOptions.includes(currentRest);
    const trackingMode = item.trackingMode === 'time_distance' ? 'time_distance' : 'weight_reps';
    const distanceUnit = item.distanceUnit === 'm' ? 'm' : 'km';

    li.innerHTML = `
      <div class="food-details" style="flex: 1; min-width: 120px;">
        <span class="food-main">${escapeHtml(exObj.name)}</span>
        <span class="food-sub">${exObj.primary_muscles ? exObj.primary_muscles.join(', ') : 'General'}</span>
      </div>
      <div style="display: flex; align-items: center; gap: 8px; flex-wrap: wrap; justify-content: flex-end;">
        <div style="display: flex; align-items: center; gap: 4px;">
          <label style="font-size: 0.75rem; color: var(--text-muted);">Sets:</label>
          <input type="number" class="set-input sets-count-input" value="${item.targetSets || 3}" min="1" max="15" inputmode="numeric" style="width: 44px; text-align: center;">
        </div>
        <div style="display: flex; align-items: center; gap: 4px;">
          <label style="font-size: 0.75rem; color: var(--text-muted);">Rest:</label>
          <select class="routine-rest-select">
            <option value="off" ${currentRest === null ? 'selected' : ''}>Off</option>
            <option value="60" ${currentRest === 60 ? 'selected' : ''}>60s</option>
            <option value="90" ${currentRest === 90 ? 'selected' : ''}>90s</option>
            <option value="120" ${currentRest === 120 ? 'selected' : ''}>120s</option>
            <option value="180" ${currentRest === 180 ? 'selected' : ''}>180s</option>
            ${isCustom ? `<option value="${currentRest}" selected>${currentRest}s</option>` : ''}
            <option value="custom">Custom...</option>
          </select>
        </div>
        <button type="button" class="delete-btn remove-ex-btn" aria-label="Remove exercise">
          <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
            <polyline points="3 6 5 6 21 6"></polyline>
            <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2 2v2"></path>
          </svg>
        </button>
      </div>
      <div class="exercise-tracking-controls">
        <div class="exercise-mode-toggle" role="group" aria-label="Exercise tracking mode">
          <button type="button" class="exercise-mode-btn ${trackingMode === 'weight_reps' ? 'selected' : ''}" data-mode="weight_reps">Weight &amp; Reps</button>
          <button type="button" class="exercise-mode-btn ${trackingMode === 'time_distance' ? 'selected' : ''}" data-mode="time_distance">Time &amp; Distance</button>
        </div>
        ${trackingMode === 'time_distance' ? `
          <div class="exercise-unit-toggle" role="group" aria-label="Distance unit">
            <button type="button" class="exercise-unit-btn ${distanceUnit === 'm' ? 'selected' : ''}" data-unit="m">m</button>
            <button type="button" class="exercise-unit-btn ${distanceUnit === 'km' ? 'selected' : ''}" data-unit="km">km</button>
          </div>
        ` : ''}
      </div>
    `;

    li.querySelector('.sets-count-input').addEventListener('input', (e) => {
      item.targetSets = parseInt(e.target.value, 10) || 3;
    });

    const restSelect = li.querySelector('.routine-rest-select');
    restSelect.addEventListener('change', (e) => {
      const val = e.target.value;
      if (val === 'custom') {
        const customInput = prompt('Enter rest time in seconds:', item.restSeconds || 90);
        const parsed = parseInt(customInput, 10);
        if (!isNaN(parsed) && parsed > 0) {
          item.restSeconds = parsed;
        } else if (customInput !== null) {
          item.restSeconds = null;
        }
        renderRoutineEditorExercisesList();
      } else if (val === 'off') {
        item.restSeconds = null;
      } else {
        item.restSeconds = parseInt(val, 10);
      }
    });

    li.querySelectorAll('.exercise-mode-btn').forEach(button => {
      button.addEventListener('click', () => {
        item.trackingMode = button.dataset.mode;
        if (!item.distanceUnit) item.distanceUnit = 'km';
        renderRoutineEditorExercisesList();
      });
    });

    li.querySelectorAll('.exercise-unit-btn').forEach(button => {
      button.addEventListener('click', () => {
        item.distanceUnit = button.dataset.unit;
        renderRoutineEditorExercisesList();
      });
    });

    li.querySelector('.remove-ex-btn').addEventListener('click', () => {
      currentEditingRoutineExercises.splice(idx, 1);
      renderRoutineEditorExercisesList();
    });

    listEl.appendChild(li);
  });
}

// --- Exercise Picker Modal ---
function getExerciseYouTubeSearchUrl(exerciseName) {
  return `https://www.youtube.com/results?search_query=${encodeURIComponent(String(exerciseName || '').trim())}`;
}

function openExercisePicker(callback) {
  exercisePickerCallback = callback;
  document.getElementById('exercise-search-input').value = '';
  document.getElementById('exercise-muscle-filter').value = '';
  document.getElementById('exercise-category-filter').value = '';
  renderExercisePickerList();
  document.getElementById('exercise-picker-modal').classList.remove('hidden');
}

function renderExercisePickerList() {
  const container = document.getElementById('exercise-picker-list');
  if (!container) return;
  container.innerHTML = '';

  const query = document.getElementById('exercise-search-input').value.toLowerCase().trim();
  const muscleFilter = document.getElementById('exercise-muscle-filter').value;
  const categoryFilter = document.getElementById('exercise-category-filter').value;

  // Merge custom + repdb
  const allExercises = [
    ...(appData.customExercises || []).map(exercise => ({
      ...exercise,
      primary_muscles: (exercise.primary_muscles || []).map(formatMuscleName),
      secondary_muscles: getSecondaryMuscleGroups(exercise).map(formatMuscleName)
    })),
    ...repdbExerciseLibrary.map(r => ({
      id: r.id || r.slug,
      name: r.name || r.name_en,
      category: r.category || 'strength',
      primary_muscles: r.primary_muscles ? r.primary_muscles.map(formatMuscleName) : [formatMuscleName(r.body_part)],
      secondary_muscles: (r.secondary_muscles || []).map(formatMuscleName),
      images: r.images
    }))
  ];

  const filtered = allExercises.filter(ex => {
    const matchQuery = !query || ex.name.toLowerCase().includes(query);
    const matchMuscle = !muscleFilter || (ex.primary_muscles && ex.primary_muscles.includes(muscleFilter));
    const matchCategory = !categoryFilter || ex.category === categoryFilter;
    return matchQuery && matchMuscle && matchCategory;
  }).slice(0, 30);

  if (filtered.length === 0) {
    container.innerHTML = '<p class="section-desc" style="text-align: center; padding: 12px;">No exercises found.</p>';
    return;
  }

  filtered.forEach(ex => {
    const item = document.createElement('div');
    item.className = 'api-result-item';
    const muscleStr = ex.primary_muscles ? ex.primary_muscles.join(', ') : 'General';
    const secondaryMuscleStr = (ex.secondary_muscles || []).join(', ');

    item.innerHTML = `
      <div class="api-item-info">
        <span class="api-item-title">${escapeHtml(ex.name)} ${ex.isCustom ? '<span class="badge">Custom</span>' : ''}</span>
        <span class="api-item-sub">${escapeHtml(muscleStr)} • ${escapeHtml(ex.category || 'strength')}</span>
        ${secondaryMuscleStr ? `<span class="api-item-secondary">Secondary: ${escapeHtml(secondaryMuscleStr)}</span>` : ''}
      </div>
      <a class="exercise-youtube-link" href="${escapeHtml(getExerciseYouTubeSearchUrl(ex.name))}" target="_blank" rel="noopener noreferrer">YouTube</a>
      ${ex.isCustom ? '<button type="button" class="btn btn-xs btn-outline edit-custom-exercise-btn">Edit</button>' : ''}
    `;

    item.querySelector('.exercise-youtube-link').addEventListener('click', event => {
      event.stopPropagation();
    });
    const editButton = item.querySelector('.edit-custom-exercise-btn');
    if (editButton) {
      editButton.setAttribute('aria-label', `Edit ${ex.name}`);
      editButton.addEventListener('click', event => {
        event.stopPropagation();
        openCustomExerciseForm(ex);
      });
    }

    item.addEventListener('click', () => {
      document.getElementById('exercise-picker-modal').classList.add('hidden');
      if (exercisePickerCallback) {
        exercisePickerCallback(getExerciseById(ex.id));
      }
    });

    container.appendChild(item);
  });
}

function getExerciseTrendMatches(exerciseId, exerciseName) {
  const targetId = typeof exerciseId === 'string' ? exerciseId.trim() : '';
  const targetName = normalizeExerciseNameForMatching(exerciseName);
  return (appData.workoutHistory || [])
    .filter(session => session && Number.isFinite(getUtcDayNumber(session.date)))
    .flatMap(session => (session.exercises || [])
      .filter(exercise => {
        const loggedId = typeof exercise.exerciseId === 'string' ? exercise.exerciseId.trim() : '';
        if (targetId && loggedId) return targetId === loggedId;
        const loggedName = normalizeExerciseNameForMatching(exercise.name);
        return Boolean(targetName && loggedName && targetName === loggedName);
      })
      .map(exercise => ({ session, exercise })))
    .sort((a, b) => a.session.date.localeCompare(b.session.date) ||
      (Number(a.session.timestamp) || 0) - (Number(b.session.timestamp) || 0));
}

function getExerciseTrendTrackingMode(matches, fallbackMode) {
  for (let index = matches.length - 1; index >= 0; index--) {
    const exercise = matches[index].exercise;
    if (exercise.trackingMode === 'time_distance') return 'time_distance';
    if (exercise.trackingMode === 'weight_reps') return 'weight_reps';
    if ((exercise.sets || []).some(set => set && (set.distance !== undefined || set.timeSeconds !== undefined))) {
      return 'time_distance';
    }
  }
  return fallbackMode === 'time_distance' ? 'time_distance' : 'weight_reps';
}

function collectExerciseTrendPoints(matches, trackingMode, distanceUnit) {
  const sessions = new Map();
  matches.forEach(match => {
    if (!sessions.has(match.session)) sessions.set(match.session, []);
    sessions.get(match.session).push(match.exercise);
  });

  const points = [];
  sessions.forEach((exercises, session) => {
    if (trackingMode === 'time_distance') {
      let distanceMeters = 0;
      let timeSeconds = 0;
      exercises.forEach(exercise => {
        const unit = exercise.distanceUnit === 'm' ? 'm' : 'km';
        (exercise.sets || []).forEach(set => {
          if (!isReportSetCompleted(set)) return;
          const distance = Math.max(0, Number(set.distance) || 0);
          const duration = Math.max(0, Number(set.timeSeconds) || 0);
          distanceMeters += distance * (unit === 'km' ? 1000 : 1);
          timeSeconds += duration;
        });
      });
      if (!distanceMeters && !timeSeconds) return;
      points.push({
        date: session.date,
        timestamp: Number(session.timestamp) || 0,
        distance: distanceUnit === 'km' ? distanceMeters / 1000 : distanceMeters,
        timeSeconds
      });
      return;
    }

    const sets = exercises.flatMap(exercise => (exercise.sets || [])
      .filter(isReportSetCompleted)
      .map(set => ({
        weightLbs: Math.max(0, Number(set.weight) || 0),
        reps: Math.max(0, Number(set.reps) || 0)
      }))
      .filter(set => set.weightLbs > 0 && set.reps > 0)
      .map(set => ({
        ...set,
        volumeLbs: set.weightLbs * set.reps,
        estimated1RmLbs: set.weightLbs * (1 + set.reps / 30)
      })));
    if (!sets.length) return;

    const bestFor = key => sets.reduce((best, set) => set[key] > best[key] ? set : best, sets[0]);
    points.push({
      date: session.date,
      timestamp: Number(session.timestamp) || 0,
      bestSetByMetric: {
        estimated1Rm: bestFor('estimated1RmLbs'),
        topWeight: bestFor('weightLbs'),
        bestSetVolume: bestFor('volumeLbs')
      },
      values: {
        estimated1Rm: bestFor('estimated1RmLbs').estimated1RmLbs,
        topWeight: bestFor('weightLbs').weightLbs,
        bestSetVolume: bestFor('volumeLbs').volumeLbs
      }
    });
  });
  return points.sort((a, b) => a.date.localeCompare(b.date) || a.timestamp - b.timestamp);
}

function formatExerciseTrendValue(value, metric, distanceUnit) {
  if (metric === 'distance') {
    return `${formatReportNumber(value, distanceUnit === 'km' ? 2 : 0)} ${distanceUnit}`;
  }
  if (metric === 'duration') return formatSetTime(value);
  const weightUnit = getWorkoutWeightUnit();
  const unitLabel = weightUnit === 'kg' ? 'kg' : 'lb';
  const converted = weightFromLbs(value, weightUnit);
  return metric === 'bestSetVolume'
    ? `${formatReportNumber(converted, 0)} ${unitLabel}·reps`
    : `${formatReportNumber(converted, 1)} ${unitLabel}`;
}

function formatExerciseTrendTooltip(point, trackingMode, metric, distanceUnit) {
  const date = formatReportShortDate(point.date);
  if (trackingMode === 'time_distance') {
    const parts = [date];
    if (point.distance > 0) parts.push(`${formatExerciseTrendValue(point.distance, 'distance', distanceUnit)}`);
    if (point.timeSeconds > 0) parts.push(formatSetTime(point.timeSeconds));
    if (point.distance > 0 && point.timeSeconds > 0) {
      const pace = formatTimeDistancePace(point.distance, point.timeSeconds, distanceUnit);
      if (pace) parts.push(pace);
    }
    return parts.join(' • ');
  }

  const set = point.bestSetByMetric[metric] || point.bestSetByMetric.estimated1Rm;
  const unit = getWorkoutWeightUnit();
  const setWeight = formatWorkoutWeightValue(set.weightLbs, unit);
  const unitLabel = unit === 'kg' ? 'kg' : 'lb';
  const oneRm = formatExerciseTrendValue(point.values.estimated1Rm, 'estimated1Rm');
  return `${date} • ${setWeight} ${unitLabel} × ${set.reps} • 1RM ${oneRm}`;
}

function renderExerciseTrendChart(container, exerciseId, exerciseName, fallbackMode, fallbackDistanceUnit, selectedMetric = '') {
  const matches = getExerciseTrendMatches(exerciseId, exerciseName);
  const trackingMode = getExerciseTrendTrackingMode(matches, fallbackMode);
  const latestExercise = matches.length ? matches[matches.length - 1].exercise : null;
  const distanceUnit = latestExercise && latestExercise.distanceUnit === 'm'
    ? 'm'
    : latestExercise && latestExercise.distanceUnit === 'km'
      ? 'km'
      : fallbackDistanceUnit === 'm' ? 'm' : 'km';
  const metricOptions = trackingMode === 'time_distance'
    ? [
      { key: 'distance', label: 'Distance' },
      { key: 'duration', label: 'Duration' }
    ]
    : [
      { key: 'estimated1Rm', label: 'Est. 1RM' },
      { key: 'topWeight', label: 'Top Weight' },
      { key: 'bestSetVolume', label: 'Best Set Volume' }
    ];
  const metric = metricOptions.some(option => option.key === selectedMetric)
    ? selectedMetric
    : metricOptions.some(option => option.key === container.dataset.metric)
      ? container.dataset.metric
      : metricOptions[0].key;
  container.dataset.metric = metric;

  const allPoints = collectExerciseTrendPoints(matches, trackingMode, distanceUnit);
  const points = trackingMode === 'time_distance'
    ? allPoints.filter(point => metric === 'distance' ? point.distance > 0 : point.timeSeconds > 0)
    : allPoints.filter(point => Number.isFinite(point.values[metric]));
  const controls = metricOptions.map(option => `
    <button type="button" class="exercise-trend-metric${option.key === metric ? ' selected' : ''}"
      data-metric="${option.key}" aria-pressed="${option.key === metric}">${option.label}</button>
  `).join('');
  let chartMarkup = '<p class="exercise-trend-empty">Log at least 2 sessions to see your trend chart.</p>';

  if (points.length >= 2) {
    const values = points.map(point => trackingMode === 'time_distance'
      ? metric === 'distance' ? point.distance : point.timeSeconds
      : point.values[metric]);
    const minValue = Math.min(...values);
    const maxValue = Math.max(...values);
    const range = maxValue - minValue || Math.max(1, Math.abs(maxValue) * 0.1);
    const left = 60;
    const right = 618;
    const top = 24;
    const bottom = 178;
    const coordinates = points.map((point, index) => ({
      point,
      value: values[index],
      x: points.length === 1 ? (left + right) / 2 : left + index / (points.length - 1) * (right - left),
      y: maxValue === minValue
        ? (top + bottom) / 2
        : bottom - (values[index] - minValue) / range * (bottom - top)
    }));
    const maxIndex = values.indexOf(maxValue);
    const line = coordinates.map((coordinate, index) =>
      `${index === 0 ? 'M' : 'L'} ${coordinate.x.toFixed(1)} ${coordinate.y.toFixed(1)}`
    ).join(' ');
    const yTicks = [maxValue, (maxValue + minValue) / 2, minValue];
    const grid = yTicks.map((value, index) => {
      const y = top + index * (bottom - top) / 2;
      return `<line x1="${left}" y1="${y}" x2="${right}" y2="${y}" class="exercise-trend-grid"/>
        <text x="${left - 8}" y="${y + 4}" text-anchor="end" class="exercise-trend-axis-label">${escapeHtml(formatExerciseTrendValue(value, metric, distanceUnit))}</text>`;
    }).join('');
    const dots = coordinates.map((coordinate, index) => `
      <circle class="exercise-trend-point${index === maxIndex ? ' is-pb' : ''}" cx="${coordinate.x.toFixed(1)}"
        cy="${coordinate.y.toFixed(1)}" r="${index === maxIndex ? 6 : 4.5}" data-point-index="${index}"
        tabindex="0" role="button" aria-label="${escapeHtml(formatExerciseTrendTooltip(coordinate.point, trackingMode, metric, distanceUnit))}"></circle>
    `).join('');
    const startDate = escapeHtml(formatReportShortDate(points[0].date, true));
    const endDate = escapeHtml(formatReportShortDate(points[points.length - 1].date, true));
    chartMarkup = `
      <svg class="exercise-trend-svg" viewBox="0 0 640 218" role="img" aria-label="${escapeHtml(exerciseName)} ${escapeHtml(metricOptions.find(option => option.key === metric).label)} trend">
        ${grid}
        <path d="${line}" class="exercise-trend-line"/>
        ${dots}
        <text x="${left}" y="210" class="exercise-trend-date">${startDate}</text>
        <text x="${right}" y="210" text-anchor="end" class="exercise-trend-date">${endDate}</text>
      </svg>
      <div class="exercise-trend-range">
        <span>Min ${escapeHtml(formatExerciseTrendValue(minValue, metric, distanceUnit))}</span>
        <span>Max ${escapeHtml(formatExerciseTrendValue(maxValue, metric, distanceUnit))}</span>
      </div>
      <p class="exercise-trend-tooltip" aria-live="polite">Tap or hover a point for details.</p>
    `;
  }

  container.innerHTML = `
    <div class="exercise-trend-heading">
      <div>
        <h3>Exercise Trend</h3>
        <span class="exercise-trend-unit">${trackingMode === 'time_distance' ? distanceUnit : getWorkoutWeightUnit()}</span>
      </div>
      <div class="exercise-trend-controls" role="group" aria-label="Exercise trend metric">${controls}</div>
    </div>
    ${chartMarkup}
  `;

  container.querySelectorAll('.exercise-trend-metric').forEach(button => {
    button.addEventListener('click', () => renderExerciseTrendChart(
      container,
      exerciseId,
      exerciseName,
      trackingMode,
      distanceUnit,
      button.dataset.metric
    ));
  });
  container.querySelectorAll('.exercise-trend-point').forEach(pointElement => {
    const showTooltip = () => {
      const point = points[Number(pointElement.dataset.pointIndex)];
      const tooltip = container.querySelector('.exercise-trend-tooltip');
      if (point && tooltip) tooltip.textContent = formatExerciseTrendTooltip(point, trackingMode, metric, distanceUnit);
    };
    pointElement.addEventListener('mouseenter', showTooltip);
    pointElement.addEventListener('focus', showTooltip);
    pointElement.addEventListener('click', showTooltip);
  });
}

// --- Exercise Detail Modal ---
function openExerciseDetailModal(exerciseId, trackingMode = 'weight_reps', distanceUnit = 'km', navigation = {}) {
  const foundExercise = getExerciseById(exerciseId);
  const ex = navigation.exerciseName ? { ...foundExercise, name: navigation.exerciseName } : foundExercise;
  document.getElementById('exercise-detail-title').textContent = ex.name;
  const backButton = document.getElementById('exercise-detail-back-btn');
  const hasBackAction = navigation.returnToPicker || typeof navigation.backAction === 'function';
  backButton.classList.toggle('hidden', !hasBackAction);
  backButton.textContent = navigation.backLabel || '← Back';
  exerciseDetailBackAction = typeof navigation.backAction === 'function'
    ? navigation.backAction
    : navigation.returnToPicker
    ? () => {
      document.getElementById('exercise-detail-modal').classList.add('hidden');
      document.getElementById('exercise-picker-modal').classList.remove('hidden');
    }
    : null;
  exerciseDetailAddAction = typeof navigation.onAdd === 'function' ? navigation.onAdd : null;

  const bodyEl = document.getElementById('exercise-detail-body');
  const stats = getExerciseStats(exerciseId);
  const personalRecords = trackingMode === 'time_distance'
    ? `<h4 style="font-size: 0.85rem; color: var(--text-muted);">Time &amp; Distance Records</h4>
      <div style="font-size: 0.85rem; font-weight: 700; margin-top: 4px;">${escapeHtml(getTimeDistanceStatsSummary(stats, distanceUnit))}</div>`
    : `<h4 style="font-size: 0.85rem; color: var(--text-muted);">Personal Records</h4>
      <div style="font-size: 0.85rem; font-weight: 700; margin-top: 4px;">Max Weight: ${stats.maxWeight} lbs | Best Set: ${stats.bestSet}</div>`;

  // Format muscle names for display text
  const primaryNames = (ex.primary_muscles || []).map(formatMuscleName).join(', ');
  const secondaryNames = (ex.secondary_muscles || []).map(formatMuscleName).join(', ');

  // Get muscle diagram image URLs
  const primaryMuscleKey = ex.primary_muscles && ex.primary_muscles[0] ? ex.primary_muscles[0].toLowerCase().replace(/_/g, '-') : null;
  const secondaryMuscleKeys = (ex.secondary_muscles || []).map(m => m.toLowerCase().replace(/_/g, '-'));

  const primaryImgUrl = primaryMuscleKey ? `./muscles/${primaryMuscleKey}.webp` : null;

  const detailMarkup = `
    <!-- Muscle Diagrams Grid -->
    <div class="muscle-diagrams-container">
      <div class="muscle-diagram-card">
        <span class="badge" style="background: rgba(16, 185, 129, 0.2); color: var(--primary); border: 1px solid var(--primary); align-self: flex-start;">Primary: ${primaryNames || 'General'}</span>
        ${primaryImgUrl ? `<img src="${primaryImgUrl}" alt="${primaryNames}" class="muscle-diagram-img" onerror="this.style.display='none'">` : ''}
      </div>
      ${secondaryMuscleKeys.length > 0 ? `
        <div class="muscle-diagram-card">
          <span class="badge" style="background: rgba(59, 130, 246, 0.2); color: #3b82f6; border: 1px solid #3b82f6; align-self: flex-start;">Secondary: ${secondaryNames}</span>
          <div class="secondary-muscles-grid">
            ${secondaryMuscleKeys.map(secKey => `
              <img src="./muscles/${secKey}.webp" alt="${secKey}" class="muscle-diagram-img" onerror="this.style.display='none'">
            `).join('')}
          </div>
        </div>
      ` : ''}
    </div>

    <div class="preview-macros-row" style="margin-top: 8px;">
      <span>Target: ${primaryNames}</span>
      <span>Category: ${ex.category || 'strength'}</span>
    </div>

    <a class="exercise-youtube-link exercise-detail-youtube" href="${escapeHtml(getExerciseYouTubeSearchUrl(ex.name))}" target="_blank" rel="noopener noreferrer">▶ Watch on YouTube</a>

    <div id="exercise-trend-chart" class="exercise-trend-card"></div>

    <div class="card" style="background: #09090b; padding: 10px;">
      ${personalRecords}
    </div>

    ${ex.instructions && ex.instructions.length > 0 ? `
      <div>
        <h4 style="font-size: 0.85rem; color: var(--text-muted); margin-bottom: 4px;">Instructions</h4>
        <ol style="font-size: 0.82rem; padding-left: 18px; color: var(--text-main);">
          ${ex.instructions.map(inst => `<li style="margin-bottom: 4px;">${escapeHtml(inst)}</li>`).join('')}
        </ol>
      </div>
    ` : ''}
  `;
  bodyEl.innerHTML = navigation.trendOnly
    ? `<div id="exercise-trend-chart" class="exercise-trend-card"></div>`
    : detailMarkup;

  renderExerciseTrendChart(
    document.getElementById('exercise-trend-chart'),
    exerciseId,
    ex.name,
    trackingMode,
    distanceUnit
  );

  if (exerciseDetailAddAction) {
    const addButton = document.createElement('button');
    addButton.type = 'button';
    addButton.className = 'btn btn-primary btn-full';
    addButton.textContent = 'Add Exercise';
    addButton.addEventListener('click', () => {
      if (!exerciseDetailAddAction) return;
      exerciseDetailAddAction();
      stopExerciseAnimation();
      document.getElementById('exercise-detail-modal').classList.add('hidden');
      document.getElementById('exercise-picker-modal').classList.remove('hidden');
      exerciseDetailBackAction = null;
      exerciseDetailAddAction = null;
    });
    bodyEl.appendChild(addButton);
  }

  const animationContainer = document.getElementById('exercise-animation-container');
  animationContainer.classList.toggle('hidden', Boolean(navigation.trendOnly));
  if (navigation.trendOnly) stopExerciseAnimation();
  else startExerciseAnimation(ex);
  document.getElementById('exercise-detail-modal').classList.remove('hidden');
}

// --- Active Workout Engine ---
let activeWorkoutDraftSaveFailed = false;

function loadActiveWorkoutDraft() {
  try {
    const raw = localStorage.getItem(ACTIVE_WORKOUT_STORAGE_KEY);
    if (!raw) return null;

    const parsed = JSON.parse(raw);
    const startTime = Date.parse(parsed.sessionStartedAt);
    if (!parsed || typeof parsed !== 'object' ||
        typeof parsed.routineName !== 'string' ||
        !Array.isArray(parsed.exercises) ||
        !Number.isFinite(startTime)) {
      throw new Error('Invalid active workout draft');
    }

    return {
      ...parsed,
      routineId: typeof parsed.routineId === 'string' ? parsed.routineId : null,
      routineType: typeof parsed.routineType === 'string' ? parsed.routineType : 'strength',
      notes: typeof parsed.notes === 'string' ? parsed.notes : '',
      startTime
    };
  } catch (error) {
    console.error('Failed to load active workout draft:', error);
    try {
      localStorage.removeItem(ACTIVE_WORKOUT_STORAGE_KEY);
    } catch (removeError) {
      console.error('Failed to clear invalid active workout draft:', removeError);
    }
    return null;
  }
}

function saveActiveWorkoutDraft() {
  if (isResettingAppData || !activeWorkout) return;

  const draft = {
    id: activeWorkout.id,
    routineId: activeWorkout.routineId || null,
    routineName: activeWorkout.routineName,
    routineType: activeWorkout.routineType || 'strength',
    exercises: activeWorkout.exercises,
    notes: activeWorkout.notes || '',
    sessionStartedAt: new Date(activeWorkout.startTime).toISOString(),
    restTimer: {
      endTimestamp: restTimerEndTime,
      startedAt: restTimerStartedAt,
      cycleId: restTimerCycleId
    }
  };

  try {
    localStorage.setItem(ACTIVE_WORKOUT_STORAGE_KEY, JSON.stringify(draft));
    activeWorkoutDraftSaveFailed = false;
  } catch (error) {
    console.error('Failed to save active workout draft:', error);
    if (!activeWorkoutDraftSaveFailed) {
      showToast('Could not save workout progress on this device.');
      activeWorkoutDraftSaveFailed = true;
    }
  }
}

function clearActiveWorkoutDraft() {
  try {
    localStorage.removeItem(ACTIVE_WORKOUT_STORAGE_KEY);
    activeWorkoutDraftSaveFailed = false;
  } catch (error) {
    console.error('Failed to clear active workout draft:', error);
    showToast('Could not clear the saved workout draft.');
  }
}

function renderWorkoutResumeBanner() {
  const banner = document.getElementById('workout-resume-banner');
  const routineName = document.getElementById('workout-resume-name');
  if (!banner || !routineName) return;
  if (!savedActiveWorkoutDraft || activeWorkout) {
    banner.classList.add('hidden');
    return;
  }
  routineName.textContent = savedActiveWorkoutDraft.routineName;
  banner.classList.remove('hidden');
}

function discardSavedWorkoutDraft() {
  clearActiveWorkoutDraft();
  savedActiveWorkoutDraft = null;
  renderWorkoutResumeBanner();
  showToast('Workout draft discarded.');
}

function resumeActiveWorkout() {
  if (!savedActiveWorkoutDraft || activeWorkout) return;
  const draft = savedActiveWorkoutDraft;
  activeWorkout = {
    id: typeof draft.id === 'string' ? draft.id : `workout_${draft.startTime}`,
    routineName: draft.routineName,
    routineId: draft.routineId,
    routineType: draft.routineType,
    startTime: draft.startTime,
    exercises: draft.exercises,
    notes: draft.notes
  };
  savedActiveWorkoutDraft = null;

  document.getElementById('active-workout-title').textContent = activeWorkout.routineName;
  document.getElementById('active-workout-view').classList.remove('hidden');
  document.getElementById('workout-resume-banner').classList.add('hidden');
  unlockRestTimerAudio();

  const timer = draft.restTimer;
  if (timer && Number.isFinite(Number(timer.endTimestamp)) && Number(timer.endTimestamp) > 0) {
    restTimerEndTime = Number(timer.endTimestamp);
    restTimerStartedAt = Number(timer.startedAt) || null;
    restTimerCycleId = timer.cycleId || `rest_${restTimerStartedAt || restTimerEndTime}`;
  }

  if (activeWorkoutTimerInterval) clearInterval(activeWorkoutTimerInterval);
  activeWorkoutTimerInterval = setInterval(updateActiveWorkoutTimer, 1000);
  updateActiveWorkoutTimer();
  renderActiveWorkout();

  if (restTimerEndTime) {
    updateRestTimerDisplay();
    if (restTimerEndTime && !restTimerInterval) {
      restTimerInterval = setInterval(updateRestTimerDisplay, 500);
    }
  }
  saveActiveWorkoutDraft();
}

function startWorkout(routineId = null) {
  if (savedActiveWorkoutDraft) {
    showToast('Resume or discard your saved workout before starting another.');
    return;
  }

  let routineName = 'Empty Workout';
  let routineType = 'strength';
  let assignedRoutineId = null;
  let initialExercises = [];

  if (routineId) {
    const rt = appData.routines.find(r => r.id === routineId);
    if (rt) {
      routineName = rt.name;
      routineType = getRoutineType(rt);
      assignedRoutineId = rt.id;
      initialExercises = (rt.exercises || []).map(item => {
        const exObj = getExerciseById(item.exerciseId);
        const targetSetsCount = Number(item.targetSets) || 3;
        const trackingMode = item.trackingMode === 'time_distance' ? 'time_distance' : 'weight_reps';
        const sets = [];
        for (let i = 1; i <= targetSetsCount; i++) {
          sets.push(trackingMode === 'time_distance'
            ? { setNum: i, distance: '', timeSeconds: '', completed: false }
            : { setNum: i, weight: '', reps: '', completed: false });
        }
        return {
          exerciseId: item.exerciseId,
          name: exObj.name,
          restSeconds: item.restSeconds !== undefined ? item.restSeconds : 90,
          trackingMode,
          distanceUnit: item.distanceUnit === 'm' ? 'm' : 'km',
          sets
        };
      });
    }
  }

  activeWorkout = {
    id: 'workout_' + Date.now(),
    routineName,
    routineId: assignedRoutineId,
    routineType,
    startTime: Date.now(),
    exercises: initialExercises,
    notes: ''
  };

  document.getElementById('active-workout-title').textContent = routineName;
  document.getElementById('active-workout-view').classList.remove('hidden');
  document.getElementById('workout-resume-banner').classList.add('hidden');

  if (activeWorkoutTimerInterval) clearInterval(activeWorkoutTimerInterval);
  activeWorkoutTimerInterval = setInterval(updateActiveWorkoutTimer, 1000);
  updateActiveWorkoutTimer();

  renderActiveWorkout();
}

function updateActiveWorkoutTimer() {
  if (!activeWorkout) return;
  const elapsedSec = Math.floor((Date.now() - activeWorkout.startTime) / 1000);
  const timerEl = document.getElementById('active-workout-timer');
  if (timerEl) {
    timerEl.textContent = formatDurationString(elapsedSec);
  }
}

function formatDurationString(totalSec) {
  const hrs = Math.floor(totalSec / 3600);
  const mins = Math.floor((totalSec % 3600) / 60);
  const secs = totalSec % 60;

  const pMins = String(mins).padStart(2, '0');
  const pSecs = String(secs).padStart(2, '0');

  if (hrs > 0) {
    const pHrs = String(hrs).padStart(2, '0');
    return `${pHrs}:${pMins}:${pSecs}`;
  }
  return `${pMins}:${pSecs}`;
}

function normalizeExerciseNameForMatching(name) {
  return String(name || '')
    .normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, ' ')
    .trim();
}

function getWorkoutHistoryTimestamp(session, index) {
  const timestamp = Number(session && session.timestamp);
  if (Number.isFinite(timestamp) && timestamp > 0) return timestamp;
  const dateTimestamp = Date.parse(`${session && session.date || ''}T00:00:00`);
  return Number.isFinite(dateTimestamp) ? dateTimestamp : index;
}

function getPreviousWorkoutExercise(exercise) {
  const exerciseId = typeof exercise.exerciseId === 'string' ? exercise.exerciseId.trim() : '';
  const exerciseName = normalizeExerciseNameForMatching(exercise.name);
  const activeStartTime = activeWorkout ? activeWorkout.startTime : Date.now();
  const sessions = (appData.workoutHistory || [])
    .map((session, index) => ({
      session,
      index,
      timestamp: getWorkoutHistoryTimestamp(session, index)
    }))
    .filter(entry =>
      entry.session &&
      Array.isArray(entry.session.exercises) &&
      entry.timestamp <= activeStartTime
    )
    .sort((a, b) => b.timestamp - a.timestamp || b.index - a.index);

  for (const entry of sessions) {
    const previousExercise = entry.session.exercises.slice().reverse().find(item => {
      if (!item || !Array.isArray(item.sets)) return false;
      const previousId = typeof item.exerciseId === 'string' ? item.exerciseId.trim() : '';
      if (exerciseId && previousId) return exerciseId === previousId;
      const previousName = normalizeExerciseNameForMatching(item.name);
      return Boolean(exerciseName && previousName && exerciseName === previousName);
    });
    if (previousExercise) return { exercise: previousExercise, session: entry.session };
  }
  return null;
}

function getPreviousWorkoutSet(previousWorkoutExercise, trackingMode, setIndex) {
  if (!previousWorkoutExercise) return null;
  const previousExercise = previousWorkoutExercise.exercise;
  const previousMode = previousExercise.trackingMode === 'time_distance'
    ? 'time_distance'
    : 'weight_reps';
  if (previousMode !== trackingMode) return null;
  const numberedSet = previousExercise.sets.find(set => Number(set && set.setNum) === setIndex + 1);
  if (numberedSet) return numberedSet;
  const hasSetNumbers = previousExercise.sets.some(set =>
    set && set.setNum !== undefined && set.setNum !== null && set.setNum !== '' &&
    Number.isFinite(Number(set.setNum))
  );
  return hasSetNumbers ? null : previousExercise.sets[setIndex] || null;
}

function convertWorkoutDistance(distance, fromUnit, toUnit) {
  const value = Number(distance);
  if (!Number.isFinite(value)) return '';
  const meters = value * (fromUnit === 'km' ? 1000 : 1);
  return Number((meters / (toUnit === 'km' ? 1000 : 1)).toFixed(3));
}

function renderActiveWorkout() {
  const container = document.getElementById('active-workout-exercises-container');
  if (!container || !activeWorkout) return;
  saveActiveWorkoutDraft();
  container.innerHTML = '';

  if (activeWorkout.exercises.length === 0) {
    container.innerHTML = '<p class="section-desc" style="text-align: center; padding: 20px;">No exercises added yet. Click "+ Add Exercise" below to start!</p>';
    return;
  }

  activeWorkout.exercises.forEach((exItem, exIdx) => {
    const card = document.createElement('div');
    card.className = 'active-exercise-card';
    const stats = getExerciseStats(exItem.exerciseId);
    const trackingMode = exItem.trackingMode === 'time_distance' ? 'time_distance' : 'weight_reps';
    const distanceUnit = exItem.distanceUnit === 'm' ? 'm' : 'km';
    const weightUnit = getWorkoutWeightUnit();
    const previousWorkoutExercise = getPreviousWorkoutExercise(exItem);
    const noteKey = getExerciseNoteKey(exItem);
    const exerciseNote = noteKey && appData.exerciseNotes ? appData.exerciseNotes[noteKey] || '' : '';
    const bestSetMatch = String(stats.bestSet).match(/^(-?[\d.]+)\s*lbs?\s*x\s*(.+)$/i);
    const strengthStatsSummary = `Max: ${formatWorkoutWeightValue(stats.maxWeight, weightUnit)} ${weightUnit} | Best: ${
      bestSetMatch
        ? `${formatWorkoutWeightValue(bestSetMatch[1], weightUnit)} ${weightUnit} x ${bestSetMatch[2]}`
        : stats.bestSet
    }`;
    const statsSummary = trackingMode === 'time_distance'
      ? getTimeDistanceStatsSummary(stats, distanceUnit)
      : strengthStatsSummary;
    const setTableHtml = trackingMode === 'time_distance' ? `
      <table class="set-table time-distance-set-table">
        <thead>
          <tr>
            <th>Set</th>
            <th>Previous</th>
            <th>Distance (${distanceUnit})</th>
            <th>Time</th>
            <th>Pace</th>
            <th>✓</th>
          </tr>
        </thead>
        <tbody>
          ${exItem.sets.map((set, setIdx) => {
            const hasTime = set.timeSeconds !== '' && set.timeSeconds !== undefined && set.timeSeconds !== null;
            const timeValue = Number(set.timeSeconds) || 0;
            const minutes = hasTime ? Math.floor(timeValue / 60) : '';
            const seconds = hasTime ? timeValue % 60 : '';
            const previousSet = getPreviousWorkoutSet(previousWorkoutExercise, trackingMode, setIdx);
            const previousDistanceUnit = previousWorkoutExercise &&
              previousWorkoutExercise.exercise.distanceUnit === 'm' ? 'm' : 'km';
            const hasPreviousDistance = previousSet &&
              previousSet.distance !== '' && previousSet.distance !== undefined && previousSet.distance !== null;
            const hasPreviousTime = previousSet &&
              previousSet.timeSeconds !== '' && previousSet.timeSeconds !== undefined && previousSet.timeSeconds !== null;
            const previousDistance = hasPreviousDistance
              ? convertWorkoutDistance(previousSet.distance, previousDistanceUnit, distanceUnit)
              : '';
            const previousLabel = previousSet
              ? `Prev: ${hasPreviousDistance ? `${previousDistance} ${distanceUnit}` : '—'} • ${hasPreviousTime ? formatSetTime(previousSet.timeSeconds) : '—'}`
              : '';
            const pace = formatTimeDistancePace(set.distance, set.timeSeconds, distanceUnit);
            return `
              <tr class="set-row ${set.completed ? 'completed-set' : ''}">
                <td class="set-num-badge">${set.setNum}</td>
                <td class="set-last-value">
                  ${previousSet
                    ? `<button type="button" class="previous-set-copy" data-set="${setIdx}" aria-label="Copy previous set ${setIdx + 1}: ${escapeHtml(previousLabel)}">${escapeHtml(previousLabel)}</button>`
                    : '<span class="previous-set-empty">—</span>'}
                </td>
                <td>
                  <input type="number" min="0" step="0.1" inputmode="decimal" class="form-group input set-input set-distance-input" data-set="${setIdx}" value="${escapeHtml(String(set.distance ?? ''))}" placeholder="${hasPreviousDistance ? escapeHtml(String(previousDistance)) : ''}" aria-label="Distance in ${distanceUnit}">
                </td>
                <td>
                  <div class="set-time-inputs">
                    <input type="number" min="0" inputmode="numeric" class="form-group input set-input set-time-min-input" data-set="${setIdx}" value="${minutes}" placeholder="${hasPreviousTime ? Math.floor(Number(previousSet.timeSeconds) / 60) : ''}" aria-label="Minutes">
                    <span>:</span>
                    <input type="number" min="0" max="59" inputmode="numeric" class="form-group input set-input set-time-sec-input" data-set="${setIdx}" value="${seconds}" placeholder="${hasPreviousTime ? String(Number(previousSet.timeSeconds) % 60).padStart(2, '0') : ''}" aria-label="Seconds">
                  </div>
                </td>
                <td><span class="set-pace-display" data-set="${setIdx}">${pace || '—'}</span></td>
                <td>
                  <button class="set-check-btn ${set.completed ? 'checked' : ''}" data-ex="${exIdx}" data-set="${setIdx}">
                    ${set.completed ? '✓' : ''}
                  </button>
                </td>
              </tr>
            `;
          }).join('')}
        </tbody>
      </table>
    ` : `
      <table class="set-table">
        <thead>
          <tr>
            <th>Set</th>
            <th>Previous</th>
            <th>${weightUnit === 'kg' ? 'Kg' : 'Lbs'}</th>
            <th>Reps</th>
            <th>✓</th>
          </tr>
        </thead>
        <tbody>
          ${exItem.sets.map((set, setIdx) => {
            const previousSet = getPreviousWorkoutSet(previousWorkoutExercise, trackingMode, setIdx);
            const hasPreviousWeight = previousSet &&
              previousSet.weight !== '' && previousSet.weight !== undefined && previousSet.weight !== null;
            const hasPreviousReps = previousSet &&
              previousSet.reps !== '' && previousSet.reps !== undefined && previousSet.reps !== null;
            const previousWeight = hasPreviousWeight
              ? formatWorkoutWeightValue(previousSet.weight, weightUnit)
              : '';
            const previousLabel = previousSet
              ? `Prev: ${hasPreviousWeight ? previousWeight : '—'} × ${hasPreviousReps ? previousSet.reps : '—'}`
              : '';
            return `
              <tr class="set-row ${set.completed ? 'completed-set' : ''}">
                <td class="set-num-badge">${set.setNum}</td>
                <td class="set-last-value">
                  ${previousSet
                    ? `<button type="button" class="previous-set-copy" data-set="${setIdx}" aria-label="Copy previous set ${setIdx + 1}: ${escapeHtml(previousLabel)}">${escapeHtml(previousLabel)}</button>`
                    : '<span class="previous-set-empty">—</span>'}
                </td>
                <td>
                  <input type="number" inputmode="decimal" class="form-group input set-input set-weight-input" data-ex="${exIdx}" data-set="${setIdx}" value="${escapeHtml(formatWorkoutWeightValue(set.weight, weightUnit))}" placeholder="${hasPreviousWeight ? escapeHtml(previousWeight) : '135'}">
                </td>
                <td>
                  <input type="number" inputmode="numeric" class="form-group input set-input set-reps-input" data-ex="${exIdx}" data-set="${setIdx}" value="${escapeHtml(String(set.reps ?? ''))}" placeholder="${hasPreviousReps ? escapeHtml(String(previousSet.reps)) : '10'}">
                </td>
                <td>
                  <button class="set-check-btn ${set.completed ? 'checked' : ''}" data-ex="${exIdx}" data-set="${setIdx}">
                    ${set.completed ? '✓' : ''}
                  </button>
                </td>
              </tr>
            `;
          }).join('')}
        </tbody>
      </table>
    `;

    const currentRest = parseRestSeconds(exItem.restSeconds);
    const stdOptions = [60, 90, 120, 180];
    const isCustom = currentRest !== null && !stdOptions.includes(currentRest);

    card.innerHTML = `
      <div class="exercise-card-header">
        <div class="exercise-title-group">
          <span class="exercise-title-clickable" data-id="${exItem.exerciseId}">
            ${escapeHtml(exItem.name)} ℹ️
          </span>
          <span class="exercise-stats-sub">${escapeHtml(statsSummary)}</span>
        </div>
        <div style="display: flex; align-items: center; gap: 6px;">
          <button type="button" class="btn btn-xs btn-outline manual-rest-btn" data-ex="${exIdx}" title="Start manual rest break">⏱️ Rest</button>
          <button class="delete-btn remove-workout-ex-btn" data-idx="${exIdx}">
            <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
              <polyline points="3 6 5 6 21 6"></polyline>
              <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
            </svg>
          </button>
        </div>
      </div>

      <div class="exercise-sticky-note">
        <button type="button" class="exercise-note-toggle" aria-expanded="false">
          <span class="exercise-note-preview">${exerciseNote
            ? `📌 Note: ${escapeHtml(exerciseNote.trim().replace(/\s+/g, ' ').slice(0, 80))}`
            : '+ Add note'}</span>
          <span class="exercise-note-chevron" aria-hidden="true">▾</span>
        </button>
        <div class="exercise-note-editor hidden">
          <textarea class="exercise-note-input" rows="2" placeholder="Add a note for this exercise..." aria-label="Note for ${escapeHtml(exItem.name)}">${escapeHtml(exerciseNote)}</textarea>
        </div>
      </div>

      <div class="active-tracking-controls">
        <div class="exercise-mode-toggle" role="group" aria-label="Exercise tracking mode">
          <button type="button" class="exercise-mode-btn ${trackingMode === 'weight_reps' ? 'selected' : ''}" data-active-mode="weight_reps">Weight &amp; Reps</button>
          <button type="button" class="exercise-mode-btn ${trackingMode === 'time_distance' ? 'selected' : ''}" data-active-mode="time_distance">Time &amp; Distance</button>
        </div>
        ${trackingMode === 'time_distance' ? `
          <div class="exercise-unit-toggle" role="group" aria-label="Distance unit">
            <button type="button" class="exercise-unit-btn ${distanceUnit === 'm' ? 'selected' : ''}" data-active-unit="m">m</button>
            <button type="button" class="exercise-unit-btn ${distanceUnit === 'km' ? 'selected' : ''}" data-active-unit="km">km</button>
          </div>
        ` : ''}
      </div>

      <div class="exercise-rest-bar" style="display: flex; align-items: center; justify-content: space-between; margin-top: 2px; padding-top: 4px; border-top: 1px dashed var(--card-border);">
        <div style="display: flex; align-items: center; gap: 6px; font-size: 0.75rem; color: var(--text-muted);">
          <span>Rest Timer:</span>
          <select class="active-rest-select" data-ex="${exIdx}">
            <option value="off" ${currentRest === null ? 'selected' : ''}>Off</option>
            <option value="60" ${currentRest === 60 ? 'selected' : ''}>60s</option>
            <option value="90" ${currentRest === 90 ? 'selected' : ''}>90s</option>
            <option value="120" ${currentRest === 120 ? 'selected' : ''}>120s</option>
            <option value="180" ${currentRest === 180 ? 'selected' : ''}>180s</option>
            ${isCustom ? `<option value="${currentRest}" selected>${currentRest}s</option>` : ''}
            <option value="custom">Custom...</option>
          </select>
        </div>
        <span style="font-size: 0.72rem; color: var(--text-muted);">
          ${currentRest === null ? 'Auto: Off' : `Auto: ${currentRest}s`}
        </span>
      </div>

      ${setTableHtml}

      <button class="btn btn-xs btn-outline add-set-btn" data-ex="${exIdx}" style="margin-top: 4px;">
        + Add Set
      </button>
    `;

    // Listeners inside exercise card
    card.querySelector('.exercise-title-clickable').addEventListener('click', () => {
      openExerciseDetailModal(exItem.exerciseId, trackingMode, distanceUnit);
    });

    const noteToggle = card.querySelector('.exercise-note-toggle');
    const noteEditor = card.querySelector('.exercise-note-editor');
    const noteInput = card.querySelector('.exercise-note-input');
    noteToggle.addEventListener('click', () => {
      const expanded = noteToggle.getAttribute('aria-expanded') !== 'true';
      noteToggle.setAttribute('aria-expanded', String(expanded));
      noteEditor.classList.toggle('hidden', !expanded);
      if (expanded) noteInput.focus();
    });
    noteInput.addEventListener('input', () => {
      const value = noteInput.value;
      if (!appData.exerciseNotes) appData.exerciseNotes = {};
      if (noteKey) {
        if (value) appData.exerciseNotes[noteKey] = value;
        else delete appData.exerciseNotes[noteKey];
      }
      const preview = value.trim().replace(/\s+/g, ' ').slice(0, 80);
      card.querySelector('.exercise-note-preview').textContent = preview
        ? `📌 Note: ${preview}`
        : '+ Add note';
      saveData();
    });

    card.querySelectorAll('.previous-set-copy').forEach(button => {
      button.addEventListener('click', () => {
        const setIdx = Number(button.dataset.set);
        const previousSet = getPreviousWorkoutSet(previousWorkoutExercise, trackingMode, setIdx);
        const set = exItem.sets[setIdx];
        if (!previousSet || !set) return;

        const row = button.closest('tr');
        if (trackingMode === 'time_distance') {
          const previousDistanceUnit = previousWorkoutExercise.exercise.distanceUnit === 'm' ? 'm' : 'km';
          const hasDistance = previousSet.distance !== '' &&
            previousSet.distance !== undefined && previousSet.distance !== null;
          const hasTime = previousSet.timeSeconds !== '' &&
            previousSet.timeSeconds !== undefined && previousSet.timeSeconds !== null;
          set.distance = hasDistance
            ? convertWorkoutDistance(previousSet.distance, previousDistanceUnit, distanceUnit)
            : '';
          set.timeSeconds = hasTime ? previousSet.timeSeconds : '';
          row.querySelector('.set-distance-input').value = set.distance;
          const totalSeconds = Number(set.timeSeconds) || 0;
          row.querySelector('.set-time-min-input').value = hasTime ? Math.floor(totalSeconds / 60) : '';
          row.querySelector('.set-time-sec-input').value = hasTime ? totalSeconds % 60 : '';
          const pace = formatTimeDistancePace(set.distance, set.timeSeconds, distanceUnit);
          row.querySelector('.set-pace-display').textContent = pace || '—';
        } else {
          const hasWeight = previousSet.weight !== '' &&
            previousSet.weight !== undefined && previousSet.weight !== null;
          const hasReps = previousSet.reps !== '' &&
            previousSet.reps !== undefined && previousSet.reps !== null;
          set.weight = hasWeight ? previousSet.weight : '';
          set.reps = hasReps ? previousSet.reps : '';
          row.querySelector('.set-weight-input').value = formatWorkoutWeightValue(set.weight, weightUnit);
          row.querySelector('.set-reps-input').value = set.reps;
        }
        saveActiveWorkoutDraft();
      });
    });

    card.querySelectorAll('[data-active-mode]').forEach(button => {
      button.addEventListener('click', () => {
        exItem.trackingMode = button.dataset.activeMode;
        if (!exItem.distanceUnit) exItem.distanceUnit = 'km';
        renderActiveWorkout();
      });
    });

    card.querySelectorAll('[data-active-unit]').forEach(button => {
      button.addEventListener('click', () => {
        const nextUnit = button.dataset.activeUnit;
        if (nextUnit !== exItem.distanceUnit) {
          exItem.sets.forEach(set => {
            if (set.distance === '' || set.distance === undefined || set.distance === null) return;
            const distanceMeters = Number(set.distance) * (exItem.distanceUnit === 'km' ? 1000 : 1);
            set.distance = Number((distanceMeters / (nextUnit === 'km' ? 1000 : 1)).toFixed(3));
          });
          exItem.distanceUnit = nextUnit;
          renderActiveWorkout();
        }
      });
    });

    card.querySelector('.manual-rest-btn').addEventListener('click', () => {
      const restSec = parseRestSeconds(exItem.restSeconds) || 90;
      startRestTimer(restSec);
    });

    const activeRestSelect = card.querySelector('.active-rest-select');
    activeRestSelect.addEventListener('change', (e) => {
      const val = e.target.value;
      if (val === 'custom') {
        const customInput = prompt('Enter rest time in seconds:', exItem.restSeconds || 90);
        const parsed = parseInt(customInput, 10);
        if (!isNaN(parsed) && parsed > 0) {
          exItem.restSeconds = parsed;
        } else if (customInput !== null) {
          exItem.restSeconds = null;
        }
      } else if (val === 'off') {
        exItem.restSeconds = null;
      } else {
        exItem.restSeconds = parseInt(val, 10);
      }
      renderActiveWorkout();
    });

    card.querySelector('.remove-workout-ex-btn').addEventListener('click', () => {
      activeWorkout.exercises.splice(exIdx, 1);
      renderActiveWorkout();
    });

    card.querySelector('.add-set-btn').addEventListener('click', () => {
      const newSetNum = exItem.sets.length + 1;
      const lastSet = exItem.sets[exItem.sets.length - 1] || {};
      if (trackingMode === 'time_distance') {
        exItem.sets.push({
          setNum: newSetNum,
          distance: lastSet.distance ?? '',
          timeSeconds: lastSet.timeSeconds ?? '',
          completed: false
        });
      } else {
        exItem.sets.push({
          setNum: newSetNum,
          weight: lastSet.weight ?? '',
          reps: lastSet.reps ?? '',
          completed: false
        });
      }
      renderActiveWorkout();
    });

    card.querySelectorAll('.set-weight-input').forEach(input => {
      input.addEventListener('input', (e) => {
        const setI = e.target.dataset.set;
        exItem.sets[setI].weight = e.target.value === ''
          ? ''
          : weightToLbs(Number(e.target.value), weightUnit);
        saveActiveWorkoutDraft();
      });
      input.addEventListener('blur', saveActiveWorkoutDraft);
    });

    card.querySelectorAll('.set-reps-input').forEach(input => {
      input.addEventListener('input', (e) => {
        const setI = e.target.dataset.set;
        exItem.sets[setI].reps = e.target.value;
        saveActiveWorkoutDraft();
      });
      input.addEventListener('blur', saveActiveWorkoutDraft);
    });

    card.querySelectorAll('.set-distance-input').forEach(input => {
      input.addEventListener('input', e => {
        const setI = e.target.dataset.set;
        const set = exItem.sets[setI];
        set.distance = e.target.value;
        const pace = formatTimeDistancePace(set.distance, set.timeSeconds, distanceUnit);
        card.querySelector(`.set-pace-display[data-set="${setI}"]`).textContent = pace || '—';
        saveActiveWorkoutDraft();
      });
      input.addEventListener('blur', saveActiveWorkoutDraft);
    });

    card.querySelectorAll('.set-time-min-input, .set-time-sec-input').forEach(input => {
      input.addEventListener('input', e => {
        const setI = e.target.dataset.set;
        const row = e.target.closest('tr');
        const minutesInput = row.querySelector('.set-time-min-input');
        const secondsInput = row.querySelector('.set-time-sec-input');
        const set = exItem.sets[setI];
        if (minutesInput.value === '' && secondsInput.value === '') {
          set.timeSeconds = '';
        } else {
          set.timeSeconds = (Number(minutesInput.value) || 0) * 60 + (Number(secondsInput.value) || 0);
        }
        const pace = formatTimeDistancePace(set.distance, set.timeSeconds, distanceUnit);
        card.querySelector(`.set-pace-display[data-set="${setI}"]`).textContent = pace || '—';
        saveActiveWorkoutDraft();
      });
      input.addEventListener('blur', saveActiveWorkoutDraft);
    });

    card.querySelectorAll('.set-check-btn').forEach(btn => {
      btn.addEventListener('click', () => {
        const setI = btn.dataset.set;
        const setObj = exItem.sets[setI];
        setObj.completed = !setObj.completed;

        if (setObj.completed) {
          const restSec = parseRestSeconds(exItem.restSeconds);
          if (restSec !== null) {
            startRestTimer(restSec);
          }
        }

        renderActiveWorkout();
      });
    });

    container.appendChild(card);
  });
}

function finishActiveWorkout() {
  if (!activeWorkout) return;

  const totalCompletedSets = activeWorkout.exercises.reduce((sum, ex) => {
    return sum + ex.sets.filter(s => s.completed).length;
  }, 0);

  if (totalCompletedSets === 0) {
    if (!confirm('No completed sets logged. Finish workout anyway?')) return;
  }

  const elapsedSec = Math.floor((Date.now() - activeWorkout.startTime) / 1000);
  const durationStr = formatDurationString(elapsedSec);

  let totalVolume = 0;
  const processedExercises = [];

  activeWorkout.exercises.forEach(exItem => {
    const completedSets = exItem.sets.filter(s => s.completed);
    if (completedSets.length > 0) {
      const trackingMode = exItem.trackingMode === 'time_distance' ? 'time_distance' : 'weight_reps';
      const distanceUnit = exItem.distanceUnit === 'm' ? 'm' : 'km';
      if (trackingMode === 'time_distance') {
        updateTimeDistanceExerciseStats(exItem.exerciseId, completedSets, distanceUnit);
      } else {
        completedSets.forEach(s => {
          totalVolume += (Number(s.weight) || 0) * (Number(s.reps) || 0);
        });
        updateExerciseStats(exItem.exerciseId, completedSets);
      }

      processedExercises.push({
        exerciseId: exItem.exerciseId,
        name: exItem.name,
        trackingMode,
        ...(trackingMode === 'time_distance' ? { distanceUnit } : {}),
        sets: completedSets
      });
    }
  });

  const sessionEntry = {
    id: activeWorkout.id,
    routineName: activeWorkout.routineName,
    routineId: activeWorkout.routineId || null,
    routineType: activeWorkout.routineType || 'strength',
    ...(activeWorkout.notes && activeWorkout.notes.trim() ? { notes: activeWorkout.notes.trim() } : {}),
    date: getTodayDateStr(),
    timestamp: Date.now(),
    durationStr,
    totalVolume,
    exercises: processedExercises
  };

  if (!appData.workoutHistory) appData.workoutHistory = [];
  appData.workoutHistory.push(sessionEntry);
  saveData();

  if (activeWorkoutTimerInterval) {
    clearInterval(activeWorkoutTimerInterval);
    activeWorkoutTimerInterval = null;
  }
  stopRestTimer(false);

  activeWorkout = null;
  clearActiveWorkoutDraft();
  document.getElementById('active-workout-view').classList.add('hidden');

  renderAll();

  // Switch to Calendar tab
  switchTab('calendar-tab');
  selectedCalendarDateStr = sessionEntry.date;
  renderWorkoutCalendar();
  showDayLog(sessionEntry.date);

  showToast('Workout saved! Excellent work! 💪');
}

function cancelActiveWorkout() {
  if (!confirm('Discard active workout? Progress will not be saved.')) return;

  if (activeWorkoutTimerInterval) {
    clearInterval(activeWorkoutTimerInterval);
    activeWorkoutTimerInterval = null;
  }
  stopRestTimer(false);

  activeWorkout = null;
  savedActiveWorkoutDraft = null;
  clearActiveWorkoutDraft();
  renderWorkoutResumeBanner();
  document.getElementById('active-workout-view').classList.add('hidden');
  showToast('Workout cancelled');
}

// --- Rest Timer Engine (iPhone Safari Safe) ---
function unlockRestTimerAudio() {
  const AudioContextConstructor = window.AudioContext || window.webkitAudioContext;
  if (!AudioContextConstructor) return;

  try {
    if (!restTimerAudioContext) restTimerAudioContext = new AudioContextConstructor();
    if (restTimerAudioContext.state === 'suspended') {
      restTimerAudioContext.resume().catch(error => {
        console.warn('Rest timer audio could not be unlocked:', error);
      });
    }
  } catch (error) {
    console.warn('Rest timer audio is unavailable:', error);
  }
}

function playRestTimerChime() {
  if (!restTimerAudioContext) return;

  const play = () => {
    if (restTimerAudioContext.state !== 'running') return;
    try {
      const oscillator = restTimerAudioContext.createOscillator();
      const gain = restTimerAudioContext.createGain();
      const now = restTimerAudioContext.currentTime;
      oscillator.type = 'sine';
      oscillator.frequency.setValueAtTime(880, now);
      oscillator.frequency.setValueAtTime(660, now + 0.16);
      gain.gain.setValueAtTime(0.0001, now);
      gain.gain.exponentialRampToValueAtTime(0.16, now + 0.02);
      gain.gain.exponentialRampToValueAtTime(0.0001, now + 0.38);
      oscillator.connect(gain);
      gain.connect(restTimerAudioContext.destination);
      oscillator.start(now);
      oscillator.stop(now + 0.4);
    } catch (error) {
      console.warn('Rest timer chime could not be played:', error);
    }
  };

  if (restTimerAudioContext.state === 'suspended') {
    restTimerAudioContext.resume().then(play).catch(error => {
      console.warn('Rest timer audio could not be resumed:', error);
    });
  } else {
    play();
  }
}

function refreshTimersOnReturn() {
  if (activeWorkout) updateActiveWorkoutTimer();
  if (restTimerEndTime) {
    unlockRestTimerAudio();
    updateRestTimerDisplay();
  }
}

function startRestTimer(seconds = 90) {
  unlockRestTimerAudio();
  restTimerStartedAt = Date.now();
  restTimerCycleId = `rest_${restTimerStartedAt}_${Math.random().toString(36).slice(2, 8)}`;
  restTimerEndTime = Date.now() + seconds * 1000;
  updateRestTimerDisplay();
  if (!restTimerInterval) {
    restTimerInterval = setInterval(updateRestTimerDisplay, 500);
  }
  saveActiveWorkoutDraft();
}

function adjustRestTimer(deltaSeconds) {
  if (!restTimerEndTime) {
    startRestTimer(Math.max(15, deltaSeconds));
    return;
  }
  restTimerEndTime += deltaSeconds * 1000;
  updateRestTimerDisplay();
  saveActiveWorkoutDraft();
}

function stopRestTimer(persistDraft = true) {
  if (restTimerInterval) {
    clearInterval(restTimerInterval);
    restTimerInterval = null;
  }
  restTimerEndTime = null;
  restTimerStartedAt = null;
  restTimerCycleId = null;
  document.getElementById('rest-timer-banner').classList.add('hidden');
  if (persistDraft) saveActiveWorkoutDraft();
}

function completeRestTimer() {
  const completedCycleId = restTimerCycleId;
  stopRestTimer(false);

  if (completedCycleId && completedCycleId !== lastNotifiedRestTimerCycleId) {
    lastNotifiedRestTimerCycleId = completedCycleId;
    playRestTimerChime();
    if (typeof navigator.vibrate === 'function') {
      try {
        navigator.vibrate([200, 100, 200]);
      } catch (error) {
        console.warn('Rest timer vibration is unavailable:', error);
      }
    }
    showToast('⏰ Rest Timer Complete!');
  }
  saveActiveWorkoutDraft();
}

function updateRestTimerDisplay() {
  if (!restTimerEndTime) return;
  const remainingMs = restTimerEndTime - Date.now();
  if (remainingMs <= 0) {
    if (document.hidden) {
      if (restTimerInterval) {
        clearInterval(restTimerInterval);
        restTimerInterval = null;
      }
      return;
    }
    completeRestTimer();
    return;
  }

  const totalSec = Math.ceil(remainingMs / 1000);
  const mins = String(Math.floor(totalSec / 60)).padStart(2, '0');
  const secs = String(totalSec % 60).padStart(2, '0');

  const clockEl = document.getElementById('rest-timer-countdown');
  const bannerEl = document.getElementById('rest-timer-banner');
  if (clockEl) clockEl.textContent = `${mins}:${secs}`;
  if (bannerEl) bannerEl.classList.remove('hidden');
}

function getReportPeriodDates(startDate, endDate) {
  const startDay = getUtcDayNumber(startDate);
  const endDay = getUtcDayNumber(endDate);
  if (!Number.isFinite(startDay) || !Number.isFinite(endDay) || endDay < startDay) return [];
  const dates = [];
  for (let day = startDay; day <= endDay; day++) {
    dates.push(getDateStringFromUtcDay(day));
  }
  return dates;
}

function formatReportShortDate(dateStr, includeYear = false) {
  const day = getUtcDayNumber(dateStr);
  if (!Number.isFinite(day)) return dateStr;
  return new Intl.DateTimeFormat(undefined, {
    month: 'short',
    day: 'numeric',
    ...(includeYear ? { year: 'numeric' } : {}),
    timeZone: 'UTC'
  }).format(new Date(day * 86400000));
}

function getProgressReportPeriod(type, triggerDate) {
  const triggerDay = getUtcDayNumber(triggerDate);
  if (!Number.isFinite(triggerDay)) return null;
  let startDay;
  let endDay;

  if (type === 'weekly') {
    endDay = triggerDay - 1;
    startDay = endDay - 6;
  } else {
    const trigger = new Date(triggerDay * 86400000);
    if (trigger.getUTCDate() !== 1) return null;
    endDay = triggerDay - 1;
    startDay = Math.floor(Date.UTC(trigger.getUTCFullYear(), trigger.getUTCMonth() - 1, 1) / 86400000);
  }

  const startDate = getDateStringFromUtcDay(startDay);
  const endDate = getDateStringFromUtcDay(endDay);
  let label;
  if (type === 'weekly') {
    const startYear = new Date(startDay * 86400000).getUTCFullYear();
    const endYear = new Date(endDay * 86400000).getUTCFullYear();
    label = `${formatReportShortDate(startDate, startYear !== endYear)}–${formatReportShortDate(endDate, startYear !== endYear)}`;
  } else {
    label = new Intl.DateTimeFormat(undefined, {
      month: 'long',
      year: 'numeric',
      timeZone: 'UTC'
    }).format(new Date(startDay * 86400000));
  }

  return {
    type,
    triggerDate,
    startDate,
    endDate,
    dates: getReportPeriodDates(startDate, endDate),
    label,
    title: type === 'weekly' ? `Weekly Report (${label})` : `Monthly Report (${label})`
  };
}

function periodHasAnyProgressLogs(period) {
  return period.dates.some(date => {
    const nutrition = appData.logs[date];
    if (Array.isArray(nutrition) && nutrition.length > 0) return true;
    if ((appData.workoutHistory || []).some(session => session.date === date)) return true;
    const pushPull = getPushPullDay(date);
    if (pushPull.pushUps > 0 || pushPull.pullUps > 0) return true;
    return getWeightForDate(date) !== null;
  });
}

function getAvailableProgressReportsForDate(dateStr) {
  const dateDay = getUtcDayNumber(dateStr);
  if (!Number.isFinite(dateDay)) return [];
  const date = new Date(dateDay * 86400000);
  const periods = [];
  if (date.getUTCDay() === 0) {
    periods.push(getProgressReportPeriod('weekly', dateStr));
  }
  if (date.getUTCDate() === 1) {
    periods.push(getProgressReportPeriod('monthly', dateStr));
  }
  return periods.filter(period =>
    period && (dateStr <= getTodayDateStr() || periodHasAnyProgressLogs(period))
  );
}

function parseWorkoutDurationSeconds(duration) {
  const parts = String(duration || '').split(':').map(value => Number(value));
  if (parts.some(value => !Number.isFinite(value) || value < 0)) return 0;
  if (parts.length === 3) return parts[0] * 3600 + parts[1] * 60 + parts[2];
  if (parts.length === 2) return parts[0] * 60 + parts[1];
  return 0;
}

function formatReportDuration(totalSeconds) {
  const seconds = Math.max(0, Math.round(Number(totalSeconds) || 0));
  const hours = Math.floor(seconds / 3600);
  const minutes = Math.floor((seconds % 3600) / 60);
  const remainingSeconds = seconds % 60;
  if (hours) return `${hours}h ${minutes}m`;
  if (minutes) return `${minutes}m`;
  return `${remainingSeconds}s`;
}

function formatReportNumber(value, maximumFractionDigits = 1) {
  return new Intl.NumberFormat(undefined, { maximumFractionDigits }).format(Number(value) || 0);
}

function formatReportWeight(weightLbs, fractionDigits = 1) {
  const unit = appData.caloriePlan.weightUnit === 'kg' ? 'kg' : 'lb';
  return `${weightFromLbs(Number(weightLbs) || 0, unit === 'kg' ? 'kg' : 'lbs').toFixed(fractionDigits)} ${unit}`;
}

function formatReportSignedWeight(weightLbs) {
  const unit = appData.caloriePlan.weightUnit === 'kg' ? 'kg' : 'lb';
  const value = weightFromLbs(Number(weightLbs) || 0, unit === 'kg' ? 'kg' : 'lbs');
  return `${value > 0 ? '+' : ''}${value.toFixed(1)} ${unit}`;
}

function formatReportWeeklyRate(rateLbs) {
  const unit = appData.caloriePlan.weightUnit === 'kg' ? 'kg' : 'lb';
  const value = weightFromLbs(Number(rateLbs) || 0, unit === 'kg' ? 'kg' : 'lbs');
  return `${value > 0 ? '+' : ''}${value.toFixed(2)} ${unit}/week`;
}

function getReportExerciseKey(exercise) {
  if (exercise && exercise.exerciseId) return `id:${exercise.exerciseId}`;
  return `name:${String(exercise && exercise.name || 'Exercise').trim().toLowerCase()}`;
}

function isReportSetCompleted(set) {
  return Boolean(set) && set.completed !== false;
}

function collectStrengthReportExercises(sessions) {
  const exerciseMap = new Map();
  let totalSets = 0;
  let totalReps = 0;
  let totalVolumeLbs = 0;

  (sessions || []).forEach(session => {
    (session.exercises || []).forEach(exercise => {
      if (exercise.trackingMode === 'time_distance') return;
      const key = getReportExerciseKey(exercise);
      if (!exerciseMap.has(key)) {
        exerciseMap.set(key, {
          key,
          exerciseId: typeof exercise.exerciseId === 'string' ? exercise.exerciseId : '',
          name: exercise.name || 'Exercise',
          sets: 0,
          reps: 0,
          totalVolumeLbs: 0,
          maxWeightLbs: 0,
          maxReps: 0,
          bestSetVolumeLbs: 0,
          bestEstimated1RmLbs: 0
        });
      }
      const exerciseStats = exerciseMap.get(key);
      (exercise.sets || []).forEach(set => {
        if (!isReportSetCompleted(set)) return;
        const weight = Math.max(0, Number(set.weight) || 0);
        const reps = Math.max(0, Number(set.reps) || 0);
        const volume = weight * reps;
        const estimated1Rm = weight > 0 && reps > 0 ? weight * (1 + reps / 30) : 0;
        totalSets++;
        totalReps += reps;
        totalVolumeLbs += volume;
        exerciseStats.sets++;
        exerciseStats.reps += reps;
        exerciseStats.totalVolumeLbs += volume;
        exerciseStats.maxWeightLbs = Math.max(exerciseStats.maxWeightLbs, weight);
        exerciseStats.maxReps = Math.max(exerciseStats.maxReps, reps);
        exerciseStats.bestSetVolumeLbs = Math.max(exerciseStats.bestSetVolumeLbs, volume);
        exerciseStats.bestEstimated1RmLbs = Math.max(exerciseStats.bestEstimated1RmLbs, estimated1Rm);
      });
    });
  });

  return { exercises: Array.from(exerciseMap.values()), totalSets, totalReps, totalVolumeLbs };
}

function collectCardioReportExercises(sessions) {
  const exerciseMap = new Map();
  let totalTimeSeconds = 0;
  let totalDistanceMeters = 0;
  const totalDistanceByUnit = { km: 0, m: 0 };

  (sessions || []).forEach(session => {
    (session.exercises || []).forEach(exercise => {
      if (exercise.trackingMode !== 'time_distance') return;
      const key = getReportExerciseKey(exercise);
      const unit = exercise.distanceUnit === 'm' ? 'm' : 'km';
      if (!exerciseMap.has(key)) {
        exerciseMap.set(key, {
          key,
          exerciseId: typeof exercise.exerciseId === 'string' ? exercise.exerciseId : '',
          name: exercise.name || 'Cardio',
          totalDistanceMeters: 0,
          totalDistanceByUnit: { km: 0, m: 0 },
          totalTimeSeconds: 0,
          longestDistanceMeters: 0,
          longestDurationSeconds: 0,
          fastestPaceSecondsPerKm: 0,
          preferredUnit: unit
        });
      }
      const metrics = exerciseMap.get(key);
      metrics.preferredUnit = unit;
      (exercise.sets || []).forEach(set => {
        if (!isReportSetCompleted(set)) return;
        const distance = Math.max(0, Number(set.distance) || 0);
        const timeSeconds = Math.max(0, Number(set.timeSeconds) || 0);
        const distanceMeters = unit === 'km' ? distance * 1000 : distance;
        if (distance > 0) {
          metrics.totalDistanceMeters += distanceMeters;
          metrics.totalDistanceByUnit[unit] += distance;
          totalDistanceMeters += distanceMeters;
          totalDistanceByUnit[unit] += distance;
          metrics.longestDistanceMeters = Math.max(metrics.longestDistanceMeters, distanceMeters);
        }
        if (timeSeconds > 0) {
          metrics.totalTimeSeconds += timeSeconds;
          totalTimeSeconds += timeSeconds;
          metrics.longestDurationSeconds = Math.max(metrics.longestDurationSeconds, timeSeconds);
        }
        if (distanceMeters > 0 && timeSeconds > 0) {
          const pace = timeSeconds / (distanceMeters / 1000);
          metrics.fastestPaceSecondsPerKm = metrics.fastestPaceSecondsPerKm
            ? Math.min(metrics.fastestPaceSecondsPerKm, pace)
            : pace;
        }
      });
    });
  });

  return {
    exercises: Array.from(exerciseMap.values()),
    totalTimeSeconds,
    totalDistanceMeters,
    totalDistanceByUnit
  };
}

function formatReportCardioDistance(distanceByUnit) {
  const parts = [];
  if (distanceByUnit.km > 0) parts.push(`${formatReportNumber(distanceByUnit.km, 2)} km`);
  if (distanceByUnit.m > 0) parts.push(`${formatReportNumber(distanceByUnit.m, 0)} m`);
  return parts.length ? parts.join(' • ') : '0';
}

function formatReportCardioPace(secondsPerKm, unit) {
  if (!secondsPerKm || !Number.isFinite(secondsPerKm)) return '—';
  if (unit === 'm') return `${formatSetTime(Math.round(secondsPerKm / 10))} /100 m`;
  return `${formatSetTime(Math.round(secondsPerKm))} /km`;
}

function getReportExercisePBs(current, previous, type) {
  const pbs = [];
  if (type === 'strength') {
    if (current.maxWeightLbs > (previous.maxWeightLbs || 0)) pbs.push('Heaviest weight');
    if (current.maxReps > (previous.maxReps || 0)) pbs.push('Most reps');
    if (current.bestSetVolumeLbs > (previous.bestSetVolumeLbs || 0)) pbs.push('Best set volume');
    if (current.bestEstimated1RmLbs > (previous.bestEstimated1RmLbs || 0)) pbs.push('Estimated 1RM');
  } else {
    if (current.longestDistanceMeters > (previous.longestDistanceMeters || 0)) pbs.push('Longest distance');
    if (current.longestDurationSeconds > (previous.longestDurationSeconds || 0)) pbs.push('Longest duration');
    if (current.fastestPaceSecondsPerKm > 0 &&
        (!previous.fastestPaceSecondsPerKm || current.fastestPaceSecondsPerKm < previous.fastestPaceSecondsPerKm)) {
      pbs.push('Fastest pace');
    }
  }
  return pbs;
}

function getPeriodWeightEntries(dates) {
  return dates.map(date => ({ date, weightLbs: getWeightForDate(date) }))
    .filter(entry => Number.isFinite(entry.weightLbs) && entry.weightLbs > 0);
}

function calculateReportWeightPace(weightEntries) {
  if (weightEntries.length < 2) {
    return { start: weightEntries[0] || null, end: weightEntries[weightEntries.length - 1] || null, actualWeeklyRateLbs: null };
  }
  const start = weightEntries[0];
  const end = weightEntries[weightEntries.length - 1];
  const elapsedDays = getUtcDayNumber(end.date) - getUtcDayNumber(start.date);
  const actualWeeklyRateLbs = elapsedDays > 0
    ? ((end.weightLbs - start.weightLbs) / elapsedDays) * 7
    : null;
  return { start, end, actualWeeklyRateLbs };
}

function getReportPaceStatus(actualRate, targetRate) {
  if (!Number.isFinite(actualRate) || !Number.isFinite(targetRate)) return 'Insufficient data';
  const directionalDifference = Math.sign(targetRate || 1) * (actualRate - targetRate);
  const tolerance = Math.max(0.1, Math.abs(targetRate) * 0.2);
  if (Math.abs(directionalDifference) <= tolerance) return 'On Pace';
  return directionalDifference > 0 ? 'Slightly Ahead' : 'Slightly Behind';
}

function calculateWaterReportStats(dates, periodStartDate) {
  const waterLogs = appData.waterLogs || {};
  const { recommendedMl } = getRecommendedDailyWaterGoal();
  const dailyWaterValues = dates.map(date => getWaterLogMl(date));
  const totalWaterMl = dailyWaterValues.reduce((total, waterMl) => total + waterMl, 0);
  const highestDayMl = dailyWaterValues.length ? Math.max(...dailyWaterValues) : 0;
  const priorHighestDayMl = Object.keys(waterLogs)
    .filter(date => date < periodStartDate && Number.isFinite(getUtcDayNumber(date)))
    .reduce((highest, date) => Math.max(highest, getWaterLogMl(date)), 0);
  return {
    totalWaterMl,
    dailyAverageWaterMl: dates.length ? totalWaterMl / dates.length : 0,
    recommendedMl,
    daysGoalHit: dailyWaterValues.filter(waterMl => waterMl >= recommendedMl).length,
    highestDayMl,
    isNewAllTimePb: highestDayMl > 0 && highestDayMl > priorHighestDayMl
  };
}

function calculateProgressReport(report) {
  const dates = report.dates;
  const dateSet = new Set(dates);
  const sessions = (appData.workoutHistory || [])
    .filter(session => dateSet.has(session.date))
    .sort((a, b) => a.date.localeCompare(b.date) || (Number(a.timestamp) || 0) - (Number(b.timestamp) || 0));
  const previousSessions = (appData.workoutHistory || [])
    .filter(session => session.date < report.startDate);
  let scheduledSessions = 0;
  let completedScheduledSessions = 0;
  dates.forEach(date => {
    const status = getScheduleStatusForDate(date);
    const daySessions = sessions.filter(session => session.date === date);
    if (status.routines.length) {
      scheduledSessions += status.routines.length;
      const completedRoutineIds = new Set(daySessions.map(session => {
        const matchedRoutine = status.routines.find(routine =>
          (session.routineId && session.routineId === routine.id) ||
          (!session.routineId && session.routineName === routine.name)
        );
        return matchedRoutine ? matchedRoutine.id : null;
      }).filter(Boolean));
      completedScheduledSessions += completedRoutineIds.size;
    } else if (status.isWorkoutDay) {
      scheduledSessions++;
      if (daySessions.length) completedScheduledSessions++;
    }
  });
  const completionPercent = scheduledSessions
    ? Math.round((completedScheduledSessions / scheduledSessions) * 100)
    : 0;
  const workoutDates = new Set(sessions.map(session => session.date));
  const workoutBurn = sessions.reduce((total, session) => total + estimateWorkoutBurn(session), 0) +
    dates.reduce((total, date) => total + estimatePushPullBurn(date), 0);

  const routineTypeCounts = { strength: 0, cardio: 0, mixed: 0 };
  const routineTypeTimes = { strength: 0, cardio: 0, mixed: 0 };
  sessions.forEach(session => {
    const type = getRoutineTypeForWorkout(session);
    routineTypeCounts[type]++;
    routineTypeTimes[type] += parseWorkoutDurationSeconds(session.durationStr);
  });
  const activeWorkoutSeconds = sessions.reduce((total, session) =>
    total + parseWorkoutDurationSeconds(session.durationStr), 0);

  const loggingDates = dates.filter(date => {
    const nutrition = appData.logs[date];
    const pushPull = getPushPullDay(date);
    return (Array.isArray(nutrition) && nutrition.length > 0) ||
      workoutDates.has(date) ||
      pushPull.pushUps > 0 ||
      pushPull.pullUps > 0 ||
      getWeightForDate(date) !== null;
  });
  const loggedDayNumbers = loggingDates.map(getUtcDayNumber).sort((a, b) => a - b);
  let longestLoggingStreak = 0;
  let currentLoggingStreak = 0;
  let previousDay = null;
  loggedDayNumbers.forEach(day => {
    currentLoggingStreak = previousDay !== null && day === previousDay + 1
      ? currentLoggingStreak + 1
      : 1;
    longestLoggingStreak = Math.max(longestLoggingStreak, currentLoggingStreak);
    previousDay = day;
  });

  const strength = collectStrengthReportExercises(sessions);
  const previousStrength = collectStrengthReportExercises(previousSessions).exercises;
  const previousStrengthByKey = new Map(previousStrength.map(exercise => [exercise.key, exercise]));
  strength.exercises.forEach(exercise => {
    exercise.newPBs = getReportExercisePBs(exercise, previousStrengthByKey.get(exercise.key) || {}, 'strength');
  });
  const topStrengthExercises = [...strength.exercises]
    .sort((a, b) => b.totalVolumeLbs - a.totalVolumeLbs || b.sets - a.sets)
    .slice(0, 5);
  const strengthPBs = strength.exercises.flatMap(exercise =>
    exercise.newPBs.map(pb => ({ name: exercise.name, label: pb, exercise }))
  );

  const cardio = collectCardioReportExercises(sessions);
  const previousCardio = collectCardioReportExercises(previousSessions).exercises;
  const previousCardioByKey = new Map(previousCardio.map(exercise => [exercise.key, exercise]));
  cardio.exercises.forEach(exercise => {
    exercise.newPBs = getReportExercisePBs(exercise, previousCardioByKey.get(exercise.key) || {}, 'cardio');
  });

  let pushUps = 0;
  let pullUps = 0;
  let pushGoalDays = 0;
  let pullGoalDays = 0;
  let bothPushPullGoalDays = 0;
  dates.forEach(date => {
    const day = appData.pushPull.logs[date] || {};
    const totals = getPushPullDay(date);
    pushUps += totals.pushUps;
    pullUps += totals.pullUps;
    const goals = day.goals || {};
    const pushGoal = Number(goals.pushUps || appData.pushPull.goals.pushUps) || 0;
    const pullGoal = Number(goals.pullUps || appData.pushPull.goals.pullUps) || 0;
    const pushHit = pushGoal > 0 && totals.pushUps >= pushGoal;
    const pullHit = pullGoal > 0 && totals.pullUps >= pullGoal;
    if (pushHit) pushGoalDays++;
    if (pullHit) pullGoalDays++;
    if (pushHit && pullHit) bothPushPullGoalDays++;
  });

  let totalCalories = 0;
  let totalTargetCalories = 0;
  let totalTargetCaloriesOnLoggedDays = 0;
  let totalProtein = 0;
  let totalCarbs = 0;
  let totalFat = 0;
  const allMacroTargets = { protein: 0, carbs: 0, fat: 0 };
  const loggedMacroTargets = { protein: 0, carbs: 0, fat: 0 };
  const totalMicrosGoals = { fiber: 0, saturatedFat: 0 };
  let loggedNutritionDays = 0;
  let daysWithinCalorieTarget = 0;
  dates.forEach(date => {
    const nutrition = appData.logs[date] || [];
    const dayTotals = nutrition.reduce((totals, item) => ({
      calories: totals.calories + (Number(item.calories) || 0),
      protein: totals.protein + (Number(item.protein) || 0),
      carbs: totals.carbs + (Number(item.carbs) || 0),
      fat: totals.fat + (Number(item.fat) || 0)
    }), { calories: 0, protein: 0, carbs: 0, fat: 0 });
    totalCalories += dayTotals.calories;
    const dailyTargets = getDailyTargets(date);
    totalTargetCalories += dailyTargets.calories;
    Object.keys(allMacroTargets).forEach(key => { allMacroTargets[key] += dailyTargets[key]; });
    Object.keys(totalMicrosGoals).forEach(key => { totalMicrosGoals[key] += dailyTargets.microsGoals[key]; });
    if (nutrition.length > 0) {
      loggedNutritionDays++;
      totalTargetCaloriesOnLoggedDays += dailyTargets.calories;
      Object.keys(loggedMacroTargets).forEach(key => { loggedMacroTargets[key] += dailyTargets[key]; });
      totalProtein += dayTotals.protein;
      totalCarbs += dayTotals.carbs;
      totalFat += dayTotals.fat;
      if (Math.abs(dayTotals.calories - dailyTargets.calories) <= 150) daysWithinCalorieTarget++;
    }
  });

  const weightEntries = getPeriodWeightEntries(dates);
  const weightPace = calculateReportWeightPace(weightEntries);
  const goalMetrics = calculateGoalPlanMetrics();
  const paceStatus = goalMetrics.valid
    ? getReportPaceStatus(weightPace.actualWeeklyRateLbs, goalMetrics.weeklyRateLbs)
    : 'Goal plan not set';
  let goalEta = null;
  if (goalMetrics.valid && weightPace.end && goalMetrics.weeklyRateLbs !== 0) {
    const weeksRemaining = (appData.caloriePlan.goalWeightLbs - weightPace.end.weightLbs) / goalMetrics.weeklyRateLbs;
    if (Number.isFinite(weeksRemaining) && weeksRemaining >= 0) {
      const etaDay = getUtcDayNumber(weightPace.end.date) + Math.ceil(weeksRemaining * 7);
      goalEta = getDateStringFromUtcDay(etaDay);
    }
  }

  return {
    days: dates.length,
    sessions,
    sessionCount: sessions.length,
    scheduledSessions,
    completedScheduledSessions,
    completionPercent,
    water: calculateWaterReportStats(dates, report.startDate),
    routineTypeCounts,
    routineTypeTimes,
    activeWorkoutSeconds,
    workoutBurn,
    loggingDays: loggingDates.length,
    longestLoggingStreak,
    strength,
    topStrengthExercises,
    strengthPBs,
    cardio,
    pushUps,
    pullUps,
    pushGoalDays,
    pullGoalDays,
    bothPushPullGoalDays,
    totalCalories,
    averageCalories: loggedNutritionDays ? totalCalories / loggedNutritionDays : null,
    averageTargetCalories: loggedNutritionDays
      ? totalTargetCaloriesOnLoggedDays / loggedNutritionDays
      : (dates.length ? totalTargetCalories / dates.length : 0),
    loggedNutritionDays,
    daysWithinCalorieTarget,
    averageProtein: loggedNutritionDays ? totalProtein / loggedNutritionDays : null,
    averageCarbs: loggedNutritionDays ? totalCarbs / loggedNutritionDays : null,
    averageFat: loggedNutritionDays ? totalFat / loggedNutritionDays : null,
    averageMacroTargets: Object.fromEntries(Object.keys(allMacroTargets).map(key => [
      key, loggedNutritionDays ? loggedMacroTargets[key] / loggedNutritionDays : (dates.length ? allMacroTargets[key] / dates.length : 0)
    ])),
    averageMicrosGoals: Object.fromEntries(Object.keys(totalMicrosGoals).map(key => [
      key, dates.length ? totalMicrosGoals[key] / dates.length : 0
    ])),
    weightEntries,
    weightPace,
    goalMetrics,
    paceStatus,
    goalEta
  };
}

function renderReportStat(label, value, detail = '') {
  return `
    <div class="progress-report-stat">
      <div class="progress-report-stat-label">${escapeHtml(label)}</div>
      <div class="progress-report-stat-value">${escapeHtml(String(value))}</div>
      ${detail ? `<div class="progress-report-muted">${escapeHtml(detail)}</div>` : ''}
    </div>
  `;
}

function getExerciseIdForTrend(exerciseId, exerciseName) {
  const savedId = typeof exerciseId === 'string' ? exerciseId.trim() : '';
  if (savedId) return savedId;
  const normalizedName = normalizeExerciseNameForMatching(exerciseName);
  const customMatch = (appData.customExercises || []).find(exercise =>
    normalizeExerciseNameForMatching(exercise.name) === normalizedName
  );
  if (customMatch) return customMatch.id;
  const libraryMatch = repdbExerciseLibrary.find(exercise =>
    normalizeExerciseNameForMatching(exercise.name || exercise.name_en) === normalizedName
  );
  return libraryMatch ? libraryMatch.id || libraryMatch.slug : `trend:${normalizedName || 'exercise'}`;
}

function renderProgressReport(report) {
  const stats = calculateProgressReport(report);
  const title = report.type === 'weekly' ? 'Weekly Progress Report' : 'Monthly Progress Report';
  document.getElementById('progress-report-title').textContent = title;

  const routineTypeBreakdown = Object.keys(stats.routineTypeCounts)
    .filter(type => stats.routineTypeCounts[type] > 0)
    .map(type => `
      <div class="progress-report-list-item routine-type-${type}" style="border-left: 3px solid ${ROUTINE_TYPE_META[type].color};">
        ${getRoutineTypeBadgeHtml(type)}
        <span>${stats.routineTypeCounts[type]} workouts • ${formatReportDuration(stats.routineTypeTimes[type])}</span>
      </div>
    `).join('') || '<p class="progress-report-muted">No workouts logged in this period.</p>';

  const strengthPBList = stats.strengthPBs.length
    ? `<ul class="progress-report-list">${stats.strengthPBs.map(item => `
        <li class="progress-report-list-item progress-report-exercise-link" role="button" tabindex="0"
          data-exercise-id="${escapeHtml(item.exercise.exerciseId || '')}" data-exercise-name="${escapeHtml(item.name)}"
          data-tracking-mode="weight_reps">
          <strong>${escapeHtml(item.name)}</strong> — ${escapeHtml(item.label)}
          <span class="progress-report-pb">New PB</span>
        </li>
      `).join('')}</ul>`
    : '<p class="progress-report-muted">No new strength PBs this period.</p>';

  const topStrengthList = stats.topStrengthExercises.length
    ? `<ul class="progress-report-list">${stats.topStrengthExercises.map(exercise => {
        const unit = appData.caloriePlan.weightUnit === 'kg' ? 'kg' : 'lb';
        const volume = weightFromLbs(exercise.totalVolumeLbs, unit === 'kg' ? 'kg' : 'lbs');
        const pb = exercise.newPBs.length
            ? `<span class="progress-report-pb">New PB: ${escapeHtml(exercise.newPBs.join(', '))}</span>`
          : '';
        return `
          <li class="progress-report-list-item progress-report-exercise-link" role="button" tabindex="0"
            data-exercise-id="${escapeHtml(exercise.exerciseId || '')}" data-exercise-name="${escapeHtml(exercise.name)}"
            data-tracking-mode="weight_reps">
            <strong>${escapeHtml(exercise.name)}</strong> ${pb}
              <div class="progress-report-muted">${exercise.sets} sets • ${exercise.reps} reps • ${formatReportNumber(volume, 0)} ${unit}·reps • Max ${formatReportWeight(exercise.maxWeightLbs)} • Max reps ${exercise.maxReps} • Best set volume ${formatReportNumber(weightFromLbs(exercise.bestSetVolumeLbs, unit === 'kg' ? 'kg' : 'lbs'), 0)} ${unit}·reps</div>
          </li>
        `;
      }).join('')}</ul>`
    : '<p class="progress-report-muted">No strength sets logged in this period.</p>';

  const cardioExerciseList = stats.cardio.exercises.length
    ? `<ul class="progress-report-list">${stats.cardio.exercises.map(exercise => {
        const pb = exercise.newPBs.length
          ? `<span class="progress-report-pb">New PB: ${escapeHtml(exercise.newPBs.join(', '))}</span>`
          : '';
        return `
          <li class="progress-report-list-item progress-report-exercise-link" role="button" tabindex="0"
            data-exercise-id="${escapeHtml(exercise.exerciseId || '')}" data-exercise-name="${escapeHtml(exercise.name)}"
            data-tracking-mode="time_distance" data-distance-unit="${exercise.preferredUnit}">
            <strong>${escapeHtml(exercise.name)}</strong> ${pb}
            <div class="progress-report-muted">${formatReportCardioDistance(exercise.totalDistanceByUnit)} • ${formatReportDuration(exercise.totalTimeSeconds)}</div>
            <div class="progress-report-muted">Longest: ${formatReportNumber(exercise.longestDistanceMeters / (exercise.preferredUnit === 'km' ? 1000 : 1), 2)} ${exercise.preferredUnit} • Longest duration: ${formatReportDuration(exercise.longestDurationSeconds)} • Best pace: ${formatReportCardioPace(exercise.fastestPaceSecondsPerKm, exercise.preferredUnit)}</div>
          </li>
        `;
      }).join('')}</ul>`
    : '<p class="progress-report-muted">No time-and-distance sets logged in this period.</p>';

  const weightStart = stats.weightPace.start
    ? formatWeightDisplay(stats.weightPace.start.weightLbs)
    : '—';
  const weightEnd = stats.weightPace.end
    ? formatWeightDisplay(stats.weightPace.end.weightLbs)
    : '—';
  const weightChange = stats.weightPace.start && stats.weightPace.end
    ? formatReportSignedWeight(stats.weightPace.end.weightLbs - stats.weightPace.start.weightLbs)
    : '—';
  const targetRate = stats.goalMetrics.valid
    ? formatReportWeeklyRate(stats.goalMetrics.weeklyRateLbs)
    : 'Goal Plan not set';
  const actualRate = Number.isFinite(stats.weightPace.actualWeeklyRateLbs)
    ? formatReportWeeklyRate(stats.weightPace.actualWeeklyRateLbs)
    : 'Need two dated weights';
  const paceClass = stats.paceStatus === 'On Pace'
    ? 'on-pace'
    : stats.paceStatus === 'Slightly Ahead' ? 'ahead' : stats.paceStatus === 'Slightly Behind' ? 'behind' : '';
  const waterPbText = stats.water.highestDayMl > 0
    ? `${formatWaterLiters(stats.water.highestDayMl)} (${Math.round(stats.water.highestDayMl / 500)} bottles)`
    : 'No water logged in this period';

  const body = document.getElementById('progress-report-body');
  body.innerHTML = `
    <div class="progress-report-period">${escapeHtml(report.label)} • ${escapeHtml(report.startDate)} – ${escapeHtml(report.endDate)} • ${stats.days} days</div>

    <section class="progress-report-section">
      <h3>Overview &amp; Consistency</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Scheduled sessions completed', `${stats.completedScheduledSessions} / ${stats.scheduledSessions}`, `${stats.completionPercent}% schedule completion • ${stats.sessionCount} total sessions`)}
        ${renderReportStat('Active workout time', formatReportDuration(stats.activeWorkoutSeconds))}
        ${renderReportStat('Est. Workout Burn', formatWorkoutBurn(stats.workoutBurn), `${formatWorkoutBurn(stats.days ? stats.workoutBurn / stats.days : 0)} daily average • Includes standalone Push/Pull. Estimate only; does not affect nutrition targets. Uses current weight, or 70 kg for cardio and 150 lb for Push/Pull if unset.`)}
        ${renderReportStat('Days logged', `${stats.loggingDays} / ${stats.days}`, `Longest logging streak: ${stats.longestLoggingStreak} days`)}
      </div>
      <div class="progress-report-list">${routineTypeBreakdown}</div>
    </section>

    <section class="progress-report-section">
      <h3>Water</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Total Water Drank', `${formatWaterLiters(stats.water.totalWaterMl)} / ${Math.round(stats.water.totalWaterMl / 500)} bottles`)}
        ${renderReportStat('Daily Average vs. Recommended', `${formatWaterLiters(stats.water.dailyAverageWaterMl)} / ${formatWaterLiters(stats.water.recommendedMl)} avg`)}
        ${renderReportStat('Days Goal Hit', `${stats.water.daysGoalHit} / ${stats.days} days`)}
      </div>
      <div class="water-report-pb">
        <strong>Single-Day Water PB: ${escapeHtml(waterPbText)}</strong>
        ${stats.water.isNewAllTimePb ? '<span class="progress-report-pb">New All-Time PB</span>' : ''}
      </div>
    </section>

    <section class="progress-report-section">
      <h3>Strength Totals &amp; PBs</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Total volume', `${formatReportNumber(weightFromLbs(stats.strength.totalVolumeLbs, appData.caloriePlan.weightUnit), 0)} ${appData.caloriePlan.weightUnit}·reps`)}
        ${renderReportStat('Sets completed', stats.strength.totalSets)}
        ${renderReportStat('Total reps', stats.strength.totalReps)}
      </div>
      <h4>New Personal Bests</h4>
      ${strengthPBList}
      <h4>Top Exercises</h4>
      ${topStrengthList}
    </section>

    <section class="progress-report-section">
      <h3>Cardio Totals &amp; PBs</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Total distance', `${formatReportNumber(stats.cardio.totalDistanceMeters / 1000, 2)} km`, formatReportCardioDistance(stats.cardio.totalDistanceByUnit))}
        ${renderReportStat('Total cardio time', formatReportDuration(stats.cardio.totalTimeSeconds))}
      </div>
      ${cardioExerciseList}
    </section>

    <section class="progress-report-section">
      <h3>Daily Push/Pull Totals</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Push-ups', `${formatReportNumber(stats.pushUps, 0)} reps`, `Goal hit ${stats.pushGoalDays} / ${stats.days} days`)}
        ${renderReportStat('Pull-ups', `${formatReportNumber(stats.pullUps, 0)} reps`, `Goal hit ${stats.pullGoalDays} / ${stats.days} days`)}
        ${renderReportStat('Both goals hit', `${stats.bothPushPullGoalDays} / ${stats.days} days`)}
      </div>
    </section>

    <section class="progress-report-section">
      <h3>Nutrition &amp; Calories</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Avg calories / target', stats.loggedNutritionDays ? `${formatReportNumber(stats.averageCalories, 0)} / ${formatReportNumber(stats.averageTargetCalories, 2)} kcal` : 'No nutrition logs', stats.loggedNutritionDays ? `${stats.averageCalories - stats.averageTargetCalories >= 0 ? '+' : ''}${formatReportNumber(stats.averageCalories - stats.averageTargetCalories, 0)} kcal on logged days` : '')}
        ${renderReportStat('Nutrition days logged', `${stats.loggedNutritionDays} / ${stats.days}`, `${stats.daysWithinCalorieTarget} logged days within ±150 kcal`)}
        ${renderReportStat('Average macros', stats.loggedNutritionDays ? `P ${formatReportNumber(stats.averageProtein, 0)}g • C ${formatReportNumber(stats.averageCarbs, 0)}g • F ${formatReportNumber(stats.averageFat, 0)}g` : '—', `Target avg: P ${formatReportNumber(stats.averageMacroTargets.protein, 2)}g • C ${formatReportNumber(stats.averageMacroTargets.carbs, 2)}g • F ${formatReportNumber(stats.averageMacroTargets.fat, 2)}g ${stats.loggedNutritionDays ? 'per nutrition-logged day' : 'per day'}`)}
      </div>
      <details class="micros-details"><summary>Avg Daily Micronutrients</summary>
        <p class="section-desc">Average across all ${stats.days} days in this period.</p>
        ${renderMicrosBreakdown(scaleMicros(getDatesMicros(report.dates), stats.days ? 1 / stats.days : 0), stats.averageMicrosGoals)}
      </details>
    </section>

    <section class="progress-report-section">
      <h3>Weight &amp; Goal Pace</h3>
      <div class="progress-report-stat-grid">
        ${renderReportStat('Start → End weight', `${weightStart} → ${weightEnd}`, `Net change: ${weightChange}`)}
        ${renderReportStat('Actual weekly change', actualRate)}
        ${renderReportStat('Goal weekly rate', targetRate)}
      </div>
      <div class="progress-report-pace ${paceClass}">${escapeHtml(stats.paceStatus)}</div>
      ${stats.goalEta ? `<div class="progress-report-muted">Estimated goal date: ${escapeHtml(formatReportShortDate(stats.goalEta, true))}</div>` : ''}
    </section>
  `;
  body.querySelectorAll('.progress-report-exercise-link').forEach(item => {
    const openTrend = () => {
      const exerciseName = item.dataset.exerciseName || 'Exercise';
      const exerciseId = getExerciseIdForTrend(item.dataset.exerciseId, exerciseName);
      openExerciseDetailModal(
        exerciseId,
        item.dataset.trackingMode,
        item.dataset.distanceUnit || 'km',
        {
          exerciseName,
          trendOnly: true,
          backLabel: '← Back to Report',
          backAction: () => document.getElementById('exercise-detail-modal').classList.add('hidden')
        }
      );
    };
    item.addEventListener('click', openTrend);
    item.addEventListener('keydown', event => {
      if (event.key === 'Enter' || event.key === ' ') {
        event.preventDefault();
        openTrend();
      }
    });
  });
  document.getElementById('progress-report-modal').classList.remove('hidden');
}

function closeProgressReport() {
  document.getElementById('progress-report-modal').classList.add('hidden');
}

function setupProgressReportControls() {
  document.getElementById('progress-report-back-btn').addEventListener('click', closeProgressReport);
  document.getElementById('close-progress-report-btn').addEventListener('click', closeProgressReport);
}

// --- Monthly Interactive Workout Calendar & History Inspector ---
function renderWorkoutCalendar() {
  const monthYearHeader = document.getElementById('calendar-month-year');
  const grid = document.getElementById('calendar-grid');
  if (!grid || !monthYearHeader) return;

  const dateObj = new Date(calendarYear, calendarMonth, 1);
  const monthName = dateObj.toLocaleString('default', { month: 'long' });
  const selectedDate = selectedCalendarDateStr ? new Date(`${selectedCalendarDateStr}T00:00:00`) : null;
  const selectedDateIsInDisplayedMonth = selectedDate &&
    selectedDate.getFullYear() === calendarYear &&
    selectedDate.getMonth() === calendarMonth;
  monthYearHeader.textContent = selectedDateIsInDisplayedMonth
    ? selectedDate.toLocaleDateString('default', { month: 'long', day: 'numeric', year: 'numeric' })
    : `${monthName} ${calendarYear}`;

  grid.innerHTML = '';

  const firstDayIndex = dateObj.getDay();
  const daysInMonth = new Date(calendarYear, calendarMonth + 1, 0).getDate();

  // Workout dates map: YYYY-MM-DD -> array of workout sessions
  const workoutMap = {};
  (appData.workoutHistory || []).forEach(w => {
    if (!workoutMap[w.date]) workoutMap[w.date] = [];
    workoutMap[w.date].push(w);
  });
  const draftRange = cycleEditorActive ? getCycleDraftRange() : null;

  // Empty cells preceding 1st day
  for (let i = 0; i < firstDayIndex; i++) {
    const emptyCell = document.createElement('div');
    emptyCell.className = 'calendar-day empty';
    grid.appendChild(emptyCell);
  }

  // Days of month
  for (let day = 1; day <= daysInMonth; day++) {
    const mStr = String(calendarMonth + 1).padStart(2, '0');
    const dStr = String(day).padStart(2, '0');
    const dateKey = `${calendarYear}-${mStr}-${dStr}`;

    const dayCell = document.createElement('div');
    dayCell.className = 'calendar-day';
    dayCell.dataset.date = dateKey;
    if (selectedCalendarDateStr === dateKey) dayCell.classList.add('selected');

    const hasWorkouts = workoutMap[dateKey] && workoutMap[dateKey].length > 0;
    const hasNutrition = appData.logs[dateKey] && appData.logs[dateKey].length > 0;
    const pushPullTotals = getPushPullDay(dateKey);
    const hasPushPull = pushPullTotals.pushUps > 0 || pushPullTotals.pullUps > 0;
    const reportPeriods = getAvailableProgressReportsForDate(dateKey);
    const hasReports = reportPeriods.length > 0;
    const scheduleStatus = getScheduleStatusForDate(dateKey);
    dayCell.classList.add(scheduleStatus.isWorkoutDay ? 'scheduled-workout-day' : 'scheduled-rest-day');
    const isInDraftRange = draftRange && draftRange.startDate &&
      dateKey >= draftRange.startDate && dateKey <= draftRange.endDate;
    const draftState = cycleDraftStates[dateKey] || (isInDraftRange ? 'rest' : null);
    const draftIndex = isInDraftRange
      ? getUtcDayNumber(dateKey) - getUtcDayNumber(draftRange.startDate)
      : -1;
    const draftRoutineIds = draftIndex >= 0 ? draftRange.routineIdsByIndex[draftIndex] : [];
    const assignedCycleRoutines = cycleEditorActive && isInDraftRange
      ? draftRoutineIds.map(routineId => (appData.routines || []).find(routine => routine.id === routineId)).filter(Boolean)
      : scheduleStatus.cycleRoutines;
    const assignedRoutines = [...new Map([...assignedCycleRoutines, ...scheduleStatus.extraRoutines]
      .map(routine => [routine.id, routine])).values()];
    if (cycleEditorActive && draftState) {
      dayCell.classList.add(draftState === 'workout' ? 'cycle-draft-workout-day' : 'cycle-draft-rest-day');
    }
    const accessibleDayType = cycleEditorActive && draftState
      ? `Draft ${draftState} day`
      : scheduleStatus.isWorkoutDay ? 'Scheduled workout day' : 'Scheduled rest day';
    dayCell.setAttribute('aria-label', `${dateKey}, ${accessibleDayType}${assignedRoutines.length
      ? `, ${assignedRoutines.map(routine => routine.name).join(', ')}`
      : ''}`);

    if (hasWorkouts || hasNutrition || hasPushPull || hasReports || scheduleStatus.isWorkoutDay ||
        scheduleStatus.routines.length || cycleEditorActive) {
      dayCell.classList.add('has-data');
      if (hasWorkouts) dayCell.classList.add('workout-day');

      let dotsHtml = '<div class="calendar-dots">';
      dotsHtml += `<div class="calendar-dot ${scheduleStatus.isWorkoutDay ? 'schedule-workout-dot' : 'schedule-rest-dot'}" title="${scheduleStatus.isWorkoutDay ? 'Scheduled workout day' : 'Scheduled rest day'}"></div>`;
      assignedRoutines.forEach(routine => {
        const routineType = getRoutineType(routine);
        dotsHtml += `<div class="calendar-dot routine-assignment-dot routine-type-${routineType}" title="${escapeHtml(routine.name)}" style="--routine-accent: ${ROUTINE_TYPE_META[routineType].color};"></div>`;
      });
      if (reportPeriods.some(report => report.type === 'weekly')) {
        dotsHtml += '<div class="calendar-dot weekly-report-dot" title="Weekly Progress Report"></div>';
      }
      if (reportPeriods.some(report => report.type === 'monthly')) {
        dotsHtml += '<div class="calendar-dot monthly-report-dot" title="Monthly Progress Report"></div>';
      }
      if (hasWorkouts) dotsHtml += '<div class="calendar-dot workout-dot" title="Workout logged"></div>';
      if (hasNutrition) dotsHtml += '<div class="calendar-dot nutrition-dot" title="Nutrition logged"></div>';
      if (hasPushPull) dotsHtml += '<div class="calendar-dot push-pull-dot" title="Push/Pull logged"></div>';
      dotsHtml += '</div>';

      dayCell.innerHTML = `<span>${day}</span>${dotsHtml}`;
    } else {
      dayCell.innerHTML = `<span>${day}</span><div class="calendar-dots"><div class="calendar-dot schedule-rest-dot" title="Scheduled rest day"></div></div>`;
    }

    dayCell.addEventListener('click', () => {
      if (cycleEditorActive) {
        const currentState = cycleDraftStates[dateKey];
        if (!currentState) {
          cycleDraftStates[dateKey] = 'workout';
          cycleDraftRoutineIdsByDate[dateKey] = getScheduleStatusForDate(dateKey).cycleRoutines.map(routine => routine.id);
        } else if (currentState === 'workout') {
          cycleDraftStates[dateKey] = 'rest';
          delete cycleDraftRoutineIdsByDate[dateKey];
        } else {
          delete cycleDraftStates[dateKey];
          delete cycleDraftRoutineIdsByDate[dateKey];
        }
        selectedCalendarDateStr = dateKey;
        updateCycleEditorPanel();
        renderWorkoutCalendar();
        return;
      }
      selectedCalendarDateStr = dateKey;
      renderWorkoutCalendar();
      showDayLog(dateKey);
    });

    grid.appendChild(dayCell);
  }
}

function getCycleDraftRange() {
  const selectedDates = Object.keys(cycleDraftStates).sort();
  if (!selectedDates.length) {
    return { startDate: null, endDate: null, pattern: [], routineIdsByIndex: [] };
  }
  const startDate = selectedDates[0];
  const endDate = selectedDates[selectedDates.length - 1];
  const startDay = getUtcDayNumber(startDate);
  const endDay = getUtcDayNumber(endDate);
  const pattern = [];
  const routineIdsByIndex = [];
  for (let day = startDay; day <= endDay; day++) {
    const dateKey = getDateStringFromUtcDay(day);
    const status = cycleDraftStates[dateKey] || 'rest';
    pattern.push(status);
    routineIdsByIndex.push(status === 'workout' ? cycleDraftRoutineIdsByDate[dateKey] || [] : []);
  }
  return { startDate, endDate, pattern, routineIdsByIndex };
}

function updateCycleEditorPanel() {
  const panel = document.getElementById('cycle-editor-panel');
  const toggleButton = document.getElementById('cycle-editor-toggle-btn');
  const summary = document.getElementById('cycle-pattern-summary');
  const saveButton = document.getElementById('save-cycle-pattern-btn');
  const assignments = document.getElementById('cycle-routine-assignments');
  if (panel) panel.classList.toggle('hidden', !cycleEditorActive);
  if (toggleButton) {
    toggleButton.textContent = cycleEditorActive ? 'Exit Cycle' : 'Cycle';
    toggleButton.classList.toggle('btn-primary', cycleEditorActive);
    toggleButton.classList.toggle('btn-outline', !cycleEditorActive);
  }
  if (!summary || !saveButton) return;

  const draftRange = getCycleDraftRange();
  const normalizedName = cycleDraftName.trim() || 'Workout Cycle';
  if (!draftRange.startDate) {
    summary.textContent = 'No dates selected.';
    if (assignments) assignments.innerHTML = '';
    saveButton.textContent = 'Save Name';
    saveButton.disabled = normalizedName === (appData.schedule.name || 'Workout Cycle');
    return;
  }
  const workoutDays = draftRange.pattern.filter(day => day === 'workout').length;
  const restDays = draftRange.pattern.length - workoutDays;
  summary.textContent = `Pattern Length: ${draftRange.pattern.length} days • ${draftRange.startDate} to ${draftRange.endDate} • ${workoutDays} workout, ${restDays} rest`;
  saveButton.textContent = 'Save Pattern';
  saveButton.disabled = false;

  if (!assignments) return;
  const startDay = getUtcDayNumber(draftRange.startDate);
  assignments.innerHTML = draftRange.pattern.map((status, index) => {
    if (status !== 'workout') return '';
    const dateKey = getDateStringFromUtcDay(startDay + index);
    const selectedRoutineIds = draftRange.routineIdsByIndex[index] || [];
    const selectedRoutines = selectedRoutineIds
      .map(routineId => (appData.routines || []).find(routine => routine.id === routineId))
      .filter(Boolean);
    const routineBadges = selectedRoutines.map(routine => {
      const routineType = getRoutineType(routine);
      return `<span class="cycle-routine-pill routine-type-${routineType}">
        <span class="routine-type-pill routine-type-${routineType}"><span class="routine-type-dot"></span>${escapeHtml(routine.name)}</span>
        <button type="button" class="cycle-routine-remove" data-date="${dateKey}" data-routine-id="${escapeHtml(routine.id)}" aria-label="Remove ${escapeHtml(routine.name)} from cycle day ${index + 1}">&times;</button>
      </span>`;
    }).join('');
    const options = (appData.routines || []).map(routine => `
      <option value="${escapeHtml(routine.id)}">
        ${escapeHtml(routine.name)} (${ROUTINE_TYPE_META[getRoutineType(routine)].label})
      </option>
    `).join('');
    return `
      <div class="cycle-routine-assignment">
        <div class="cycle-routine-assignment-label">
          <strong>Day ${index + 1}</strong>
          <span>${dateKey}</span>
        </div>
        <div class="cycle-routine-controls">
          <div class="cycle-routine-pills">${routineBadges || '<span class="section-desc">No routines assigned</span>'}</div>
          <select class="full-select cycle-routine-select" data-date="${dateKey}" aria-label="Add routine for cycle day ${index + 1}">
          <option value="" selected>+ Add Routine</option>
          ${options}
          </select>
        </div>
      </div>
    `;
  }).join('');

  assignments.querySelectorAll('.cycle-routine-select').forEach(select => {
    select.addEventListener('change', () => {
      const routineIds = cycleDraftRoutineIdsByDate[select.dataset.date] || [];
      if (select.value && !routineIds.includes(select.value)) routineIds.push(select.value);
      cycleDraftRoutineIdsByDate[select.dataset.date] = routineIds;
      updateCycleEditorPanel();
      renderWorkoutCalendar();
    });
  });
  assignments.querySelectorAll('.cycle-routine-remove').forEach(button => {
    button.addEventListener('click', () => {
      cycleDraftRoutineIdsByDate[button.dataset.date] =
        (cycleDraftRoutineIdsByDate[button.dataset.date] || []).filter(routineId => routineId !== button.dataset.routineId);
      updateCycleEditorPanel();
      renderWorkoutCalendar();
    });
  });
}

function setupCycleEditorControls() {
  const cycleNameInput = document.getElementById('cycle-name-input');
  cycleNameInput.addEventListener('input', () => {
    cycleDraftName = cycleNameInput.value;
    updateCycleEditorPanel();
  });

  document.getElementById('cycle-editor-toggle-btn').addEventListener('click', () => {
    if (cycleEditorActive) {
      cycleEditorActive = false;
      cycleDraftStates = {};
      cycleDraftRoutineIdsByDate = {};
    } else {
      cycleEditorActive = true;
      cycleDraftStates = {};
      cycleDraftRoutineIdsByDate = {};
      cycleDraftName = appData.schedule.name || 'Workout Cycle';
      cycleNameInput.value = cycleDraftName;
    }
    updateCycleEditorPanel();
    renderWorkoutCalendar();
  });

  document.getElementById('clear-cycle-draft-btn').addEventListener('click', () => {
    cycleDraftStates = {};
    cycleDraftRoutineIdsByDate = {};
    updateCycleEditorPanel();
    renderWorkoutCalendar();
  });

  document.getElementById('cancel-cycle-edit-btn').addEventListener('click', () => {
    cycleEditorActive = false;
    cycleDraftStates = {};
    cycleDraftRoutineIdsByDate = {};
    updateCycleEditorPanel();
    renderWorkoutCalendar();
  });

  document.getElementById('save-cycle-pattern-btn').addEventListener('click', () => {
    const draftRange = getCycleDraftRange();
    const cycleName = cycleDraftName.trim() || 'Workout Cycle';
    if (!draftRange.pattern.length) {
      if (cycleName === (appData.schedule.name || 'Workout Cycle')) return;
      appData.schedule = normalizeScheduleData({ ...appData.schedule, name: cycleName });
      saveData();
      cycleEditorActive = false;
      updateCycleEditorPanel();
      renderAll();
      showToast(`Cycle renamed to "${cycleName}"`);
      return;
    }

    const workoutDays = draftRange.pattern.filter(day => day === 'workout').length;
    appData.schedule = normalizeScheduleData({
      ...(appData.schedule || {}),
      name: cycleName,
      preset: 'custom',
      daysOn: workoutDays,
      daysOff: draftRange.pattern.length - workoutDays,
      pattern: draftRange.pattern,
      routineIdsByIndex: draftRange.routineIdsByIndex,
      startDate: draftRange.startDate
    });
    saveData();
    cycleEditorActive = false;
    cycleDraftStates = {};
    cycleDraftRoutineIdsByDate = {};
    updateCycleEditorPanel();
    renderAll();
    showToast(`Workout cycle saved (${draftRange.pattern.length} days)`);
  });
}

function showDayLog(dateKey) {
  const container = document.getElementById('selected-day-log');
  const titleEl = document.getElementById('selected-log-date-title');
  const contentEl = document.getElementById('selected-log-content');
  if (!container || !contentEl) return;

  const friendlyDate = getFriendlyDateLabel(dateKey);
  titleEl.textContent = `Details for ${friendlyDate} (${dateKey})`;
  contentEl.innerHTML = '';

  // 1. NUTRITION SUMMARY
  const dayLogs = appData.logs[dateKey] || [];
  const nutSection = document.createElement('div');
  nutSection.className = 'day-log-section';
  nutSection.style.marginBottom = '16px';

  let nutHtml = `<h4 style="font-size: 0.95rem; font-weight: 700; margin-bottom: 8px; color: var(--primary); display: flex; align-items: center; gap: 6px;">
    🥗 Nutrition Summary
  </h4>`;

  if (dayLogs.length > 0) {
    let totalCal = 0, totalP = 0, totalC = 0, totalF = 0;
    const dayTargets = getDailyTargets(dateKey);
    dayLogs.forEach(item => {
      totalCal += Number(item.calories) || 0;
      totalP += Number(item.protein) || 0;
      totalC += Number(item.carbs) || 0;
      totalF += Number(item.fat) || 0;
    });

    nutHtml += `
      <div class="card" style="background: #09090b; padding: 12px; margin-bottom: 8px;">
        <div style="font-size: 0.9rem; font-weight: 700; margin-bottom: 6px;">
          ${Math.round(totalCal)} / ${dayTargets.calories} kcal
        </div>
        <div style="font-size: 0.78rem; color: var(--text-muted); display: flex; gap: 12px; flex-wrap: wrap;">
          <span>Protein: <strong style="color: var(--macro-protein);">${Math.round(totalP)}g</strong> / ${dayTargets.protein}g</span>
          <span>Carbs: <strong style="color: var(--macro-carbs);">${Math.round(totalC)}g</strong> / ${dayTargets.carbs}g</span>
          <span>Fat: <strong style="color: var(--macro-fat);">${Math.round(totalF)}g</strong> / ${dayTargets.fat}g</span>
        </div>
        <details class="micros-details"><summary>Micronutrients</summary>${renderMicrosBreakdown(getDatesMicros([dateKey]), dayTargets.microsGoals)}</details>
      </div>
      <div class="food-list">
        ${dayLogs.map(item => `
          <div class="food-item" style="padding: 8px 10px; font-size: 0.82rem;">
            <div class="food-details">
              <span class="food-main">${escapeHtml(foodDisplayName(item))} <span class="badge" style="font-size: 0.7rem; padding: 1px 5px;">${item.mealSlot || 'Food'}</span></span>
              <span class="food-sub">P: ${item.protein}g • C: ${item.carbs}g • F: ${item.fat}g</span>
            </div>
            <span class="food-cal">${Math.round(item.calories)} kcal</span>
          </div>
        `).join('')}
      </div>
    `;
  } else {
    nutHtml += `<p class="section-desc" style="font-style: italic; margin: 4px 0;">No nutrition logged for this date.</p>`;
  }
  nutSection.innerHTML = nutHtml;
  const dayWaterTracker = document.createElement('div');
  dayWaterTracker.id = 'calendar-water-tracker';
  dayWaterTracker.className = 'water-tracker calendar-water-tracker';
  nutSection.appendChild(dayWaterTracker);
  const loggedWeight = getWeightForDate(dateKey);
  if (loggedWeight !== null || dateKey === getTodayDateStr()) {
    const weightSummary = document.createElement('div');
    weightSummary.className = 'calendar-weight-summary';
    const weightText = document.createElement('strong');
    weightText.textContent = loggedWeight !== null
      ? `Weight: ${formatWeightDisplay(loggedWeight)}`
      : 'Weight: Not recorded';
    weightSummary.appendChild(weightText);

    if (dateKey === getTodayDateStr()) {
      const unit = appData.caloriePlan.weightUnit;
      const form = document.createElement('form');
      form.className = 'calendar-weight-form';
      form.innerHTML = `
        <label for="calendar-weight-input">Update today's weight (${unit})</label>
        <div class="calendar-weight-input-row">
          <input type="number" id="calendar-weight-input" min="1" step="0.1" inputmode="decimal" value="${loggedWeight !== null ? weightFromLbs(loggedWeight, unit).toFixed(1) : ''}" required>
          <button type="submit" class="btn btn-secondary btn-sm">Save Weight</button>
        </div>
      `;
      form.addEventListener('submit', event => {
        event.preventDefault();
        const weightInput = form.querySelector('#calendar-weight-input');
        if (!saveTodaysWeight(weightInput.value, appData.caloriePlan.weightUnit)) {
          showToast('Enter a valid weight.');
          return;
        }
        renderAll();
        showDayLog(dateKey);
        showToast('Current weight saved');
      });
      weightSummary.appendChild(form);
    }

    nutSection.appendChild(weightSummary);
  }
  contentEl.appendChild(nutSection);
  renderWaterTracker('calendar-water-tracker', dateKey, dateKey <= getTodayDateStr());

  // 2. WORKOUT SUMMARY
  const workoutSessions = (appData.workoutHistory || []).filter(w => w.date === dateKey);
  const workoutSection = document.createElement('div');
  workoutSection.className = 'day-log-section';

  let workoutHtml = `<h4 style="font-size: 0.95rem; font-weight: 700; margin-bottom: 8px; color: var(--primary); display: flex; align-items: center; gap: 6px;">
    🏋️ Workout Summary
  </h4>`;

  const pushPullDay = getPushPullDay(dateKey);
  const hasPushPull = pushPullDay.pushUps > 0 || pushPullDay.pullUps > 0;
  const pushPullLog = appData.pushPull.logs[dateKey];

  if (workoutSessions.length > 0 || hasPushPull) {
    workoutSection.innerHTML = workoutHtml;
    const burnSummary = document.createElement('p');
    burnSummary.className = 'section-desc';
    const workoutBurn = workoutSessions.reduce((total, session) => total + estimateWorkoutBurn(session), 0);
    burnSummary.textContent = `Est. Burn: ${formatWorkoutBurn(workoutBurn + estimatePushPullBurn(dateKey))} • Includes standalone Push/Pull. Estimate only; does not affect nutrition targets. Uses current weight, or 70 kg for cardio and 150 lb for Push/Pull if unset.`;
    workoutSection.appendChild(burnSummary);
    if (hasPushPull) {
      const pushPullCard = document.createElement('div');
      pushPullCard.className = 'card push-pull-calendar-summary';
      pushPullCard.style.background = '#09090b';
      pushPullCard.style.padding = '12px';
      pushPullCard.style.marginBottom = '10px';

      const pushPullTitle = document.createElement('h5');
      pushPullTitle.textContent = 'Push/Pull';
      pushPullTitle.style.cssText = 'font-size: 0.9rem; font-weight: 700; margin-bottom: 6px;';
      pushPullCard.appendChild(pushPullTitle);

      ['pushUps', 'pullUps'].forEach(exercise => {
        if (pushPullDay[exercise] <= 0) return;
        const exerciseRow = document.createElement('div');
        const goal = Number((pushPullLog.goals || {})[exercise] || appData.pushPull.goals[exercise]) || 0;
        const name = exercise === 'pushUps' ? 'Push-ups' : 'Pull-ups';
        exerciseRow.className = 'section-desc';
        exerciseRow.textContent = `${name}: ${pushPullDay[exercise]} / ${goal} reps`;
        pushPullCard.appendChild(exerciseRow);
      });

      workoutSection.appendChild(pushPullCard);
    }

    workoutSessions.forEach(sess => {
      const sessCard = document.createElement('div');
      const routineType = getRoutineTypeForWorkout(sess);
      sessCard.className = `card routine-log-card routine-type-${routineType}`;
      sessCard.style.setProperty('--routine-accent', ROUTINE_TYPE_META[routineType].color);
      sessCard.style.background = '#09090b';
      sessCard.style.padding = '12px';
      sessCard.style.marginBottom = '10px';

      sessCard.innerHTML = `
        <div class="meal-header" style="margin-bottom: 8px;">
          <div>
            <h5 style="font-size: 0.95rem; font-weight: 700;">${escapeHtml(sess.routineName)} ${getRoutineTypeBadgeHtml(routineType)}</h5>
            <span class="section-desc">${formatWorkoutSessionOverview(sess, '|')}</span>
            <div class="section-desc">Est. Burn: ${formatWorkoutBurn(estimateWorkoutBurn(sess))}</div>
          </div>
          <button class="delete-btn delete-sess-btn" data-id="${sess.id}" title="Delete session">
            <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
              <polyline points="3 6 5 6 21 6"></polyline>
              <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
            </svg>
          </button>
        </div>

        <div class="food-list">
          ${(sess.exercises || []).map(ex => `
            <div style="font-size: 0.82rem; padding: 4px 0; border-bottom: 1px dashed var(--card-border);">
              <strong style="color: var(--primary);">${escapeHtml(ex.name)}:</strong>
              <span style="color: var(--text-muted); margin-left: 6px;">
                ${ex.sets.map(s => formatWorkoutSet(ex, s)).join(', ')}
              </span>
            </div>
          `).join('')}
        </div>
      `;

      sessCard.querySelector('.delete-sess-btn').addEventListener('click', () => {
        deleteWorkoutSession(sess.id);
      });

      workoutSection.appendChild(sessCard);
    });
  } else {
    workoutHtml += `<p class="section-desc" style="font-style: italic; margin: 4px 0;">No workouts logged for this date.</p>`;
    workoutSection.innerHTML = workoutHtml;
  }

  const scheduleStatus = getScheduleStatusForDate(dateKey);
  const scheduledDay = document.createElement('div');
  scheduledDay.className = 'section-desc calendar-schedule-status';
  const scheduledHeading = document.createElement('p');
  scheduledHeading.textContent = `${scheduleStatus.cycleName}: ${scheduleStatus.isWorkoutDay ? 'Workout Day' : 'Rest Day'} • Day ${scheduleStatus.cycleDay} of ${scheduleStatus.patternLength}`;
  scheduledDay.appendChild(scheduledHeading);
  const routineList = document.createElement('div');
  routineList.className = 'calendar-scheduled-routines';
  scheduleStatus.routines.forEach(routine => {
    const routineBadge = document.createElement('span');
    const routineType = getRoutineType(routine);
    routineBadge.className = `routine-type-pill routine-type-${routineType} calendar-routine-assignment`;
    const isCycleRoutine = scheduleStatus.cycleRoutines.some(cycleRoutine => cycleRoutine.id === routine.id);
    const isExtraRoutine = scheduleStatus.extraRoutines.some(extraRoutine => extraRoutine.id === routine.id);
    const assignmentSource = isCycleRoutine && isExtraRoutine ? 'Cycle + Extra' : isCycleRoutine ? 'Cycle' : 'Extra';
    routineBadge.innerHTML = `<span class="routine-type-dot"></span>${escapeHtml(routine.name)} <span class="calendar-routine-source">${assignmentSource}</span>`;
    if (isExtraRoutine) {
      const removeButton = document.createElement('button');
      removeButton.type = 'button';
      removeButton.className = 'calendar-extra-routine-remove';
      removeButton.textContent = '×';
      removeButton.setAttribute('aria-label', `Remove ${routine.name} from this date`);
      removeButton.addEventListener('click', () => {
        appData.extraRoutinesByDate[dateKey] = (appData.extraRoutinesByDate[dateKey] || [])
          .filter(routineId => routineId !== routine.id);
        if (!appData.extraRoutinesByDate[dateKey].length) delete appData.extraRoutinesByDate[dateKey];
        saveData();
        renderAll();
        showDayLog(dateKey);
      });
      routineBadge.appendChild(removeButton);
    }
    routineList.appendChild(routineBadge);
  });
  if (routineList.childElementCount) scheduledDay.appendChild(routineList);

  const availableRoutines = (appData.routines || []).filter(routine =>
    !scheduleStatus.routines.some(scheduledRoutine => scheduledRoutine.id === routine.id)
  );
  const addRoutineControls = document.createElement('div');
  addRoutineControls.className = 'calendar-add-routine-controls';
  const routineSelect = document.createElement('select');
  routineSelect.className = 'full-select';
  routineSelect.setAttribute('aria-label', 'Select a routine to add to this date');
  routineSelect.innerHTML = '<option value="">+ Add Routine</option>' +
    availableRoutines.map(routine =>
      `<option value="${escapeHtml(routine.id)}">${escapeHtml(routine.name)} (${ROUTINE_TYPE_META[getRoutineType(routine)].label})</option>`
    ).join('');
  const addRoutineButton = document.createElement('button');
  addRoutineButton.type = 'button';
  addRoutineButton.className = 'btn btn-xs btn-outline';
  addRoutineButton.textContent = 'Add';
  addRoutineButton.disabled = true;
  routineSelect.addEventListener('change', () => {
    addRoutineButton.disabled = !routineSelect.value;
  });
  addRoutineButton.addEventListener('click', () => {
    const routineId = routineSelect.value;
    if (!routineId || !availableRoutines.some(routine => routine.id === routineId)) return;
    if (!appData.extraRoutinesByDate) appData.extraRoutinesByDate = {};
    appData.extraRoutinesByDate[dateKey] = [...new Set([...(appData.extraRoutinesByDate[dateKey] || []), routineId])];
    saveData();
    renderAll();
    showDayLog(dateKey);
  });
  if (!availableRoutines.length) routineSelect.disabled = true;
  addRoutineControls.append(routineSelect, addRoutineButton);
  scheduledDay.appendChild(addRoutineControls);
  workoutSection.appendChild(scheduledDay);

  const progressReports = getAvailableProgressReportsForDate(dateKey);
  if (progressReports.length > 0) {
    const reportEntryList = document.createElement('div');
    reportEntryList.className = 'calendar-report-entry-list';
    progressReports.forEach(report => {
      const reportButton = document.createElement('button');
      reportButton.type = 'button';
      reportButton.className = `calendar-report-entry calendar-report-entry-${report.type}`;
      const reportLabel = document.createElement('span');
      reportLabel.className = 'calendar-report-entry-label';
      const reportTitle = document.createElement('strong');
      reportTitle.textContent = report.title;
      const reportPeriod = document.createElement('span');
      reportPeriod.className = 'progress-report-muted';
      reportPeriod.textContent = `${report.startDate} – ${report.endDate}`;
      reportLabel.append(reportTitle, reportPeriod);
      reportButton.append(reportLabel);
      reportButton.append(document.createTextNode('›'));
      reportButton.addEventListener('click', () => renderProgressReport(report));
      reportEntryList.appendChild(reportButton);
    });
    workoutSection.appendChild(reportEntryList);
  }

  contentEl.appendChild(workoutSection);
  container.classList.remove('hidden');
}

function deleteWorkoutSession(id) {
  const sess = (appData.workoutHistory || []).find(w => w.id === id);
  const dateKey = sess ? sess.date : selectedCalendarDateStr;
  appData.workoutHistory = (appData.workoutHistory || []).filter(w => w.id !== id);
  saveData();
  renderAll();
  if (dateKey) {
    showDayLog(dateKey);
  } else {
    document.getElementById('selected-day-log').classList.add('hidden');
  }
  showToast('Workout session deleted');
}

function renderRecentWorkoutsList() {
  const container = document.getElementById('recent-workouts-list');
  if (!container) return;
  container.innerHTML = '';

  const history = appData.workoutHistory || [];
  if (history.length === 0) {
    container.innerHTML = '<p class="section-desc" style="font-style: italic;">No completed workout sessions logged yet.</p>';
    return;
  }

  const recent = [...history].reverse().slice(0, 10);
  recent.forEach(sess => {
    const li = document.createElement('li');
    const routineType = getRoutineTypeForWorkout(sess);
    li.className = `food-item routine-log-card routine-type-${routineType}`;
    li.style.setProperty('--routine-accent', ROUTINE_TYPE_META[routineType].color);
    const timeDistanceSummaries = (sess.exercises || [])
      .filter(ex => ex.trackingMode === 'time_distance')
      .map(ex => `${escapeHtml(ex.name)}: ${ex.sets.map(set => formatWorkoutSet(ex, set)).join(', ')}`);
    li.innerHTML = `
      <div class="food-details">
        <span class="food-main">${escapeHtml(sess.routineName)} ${getRoutineTypeBadgeHtml(routineType)} <span class="food-grams">(${sess.date})</span></span>
        <span class="food-sub">${formatWorkoutSessionOverview(sess, '•')}</span>
        <span class="food-sub" title="Estimate only; does not affect nutrition targets. Uses current weight or 70 kg if unset.">Est. Burn: ${formatWorkoutBurn(estimateWorkoutBurn(sess))}</span>
        ${timeDistanceSummaries.length ? `<span class="food-sub">${timeDistanceSummaries.join('<br>')}</span>` : ''}
      </div>
      <button class="delete-btn delete-sess-btn" data-id="${sess.id}" aria-label="Delete session">
        <svg viewBox="0 0 24 24" width="16" height="16" stroke="currentColor" stroke-width="2" fill="none">
          <polyline points="3 6 5 6 21 6"></polyline>
          <path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"></path>
        </svg>
      </button>
    `;

    li.querySelector('.delete-sess-btn').addEventListener('click', () => {
      deleteWorkoutSession(sess.id);
    });

    container.appendChild(li);
  });
}

