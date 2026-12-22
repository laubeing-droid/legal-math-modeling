import JurisLean.UnifiedOntology2026.InputDerived

/-!
# Unified Ontology 2026 — Common Operators Op5–Op8

Formalizes Sections 2.5–2.8 (Theorems 2.5–2.8) of
`03_第二层_从法理构造到数学计算与反证准入.md`:
- `Op5`: Ten-axis orthogonal validity (including Admin Lit Law Art. 74
         `(legality=off, subsistence=on)`), `PeriodKind`-tagged expiry
         (civil statute of limitation plea-required vs preclusive/guarantee auto-extinguished),
         interval-overlap non-conflict, and conflict-free incremental state update
         (`exactPost`, `serialWrites_of_noCollision`, `smallestObstruction`).
- `Op6`: Six-clock partial order, dual-time visibility projection, `ActiveDocs` /
         `PendingReviewDocs` with triple guard (`authValid`, `status`, `ver` + `retroWindow`),
         zero retroactive leakage into `tObs < tVis`, and arrival classifier
         (`StaleRedelivery` vs `LateLearnedHistory`).
- `Op7`: Directed offset preserving net creditor/debtor direction, dual-cap bound
         (`min (cap_i - paid_i) (Cap_r - Paid_r)`), five-track homogeneous offset guard,
         multi-account prefix liquidity (`Δ < 0 → unlocked`, strictly stronger than terminal sum),
         and exact waterfall allocation conservation + T25 prefix-fullness.
- `Op8`: Protected bisimulation quotient `ProtectedBisim Q A` — equivalence relation,
         antitone refinement under `(Q, A)` expansion, and general non-recovery theorem.

Pure Lean 4 kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## Op5: Orthogonal Validity Axes, Tagged Period Expiry & Conflict-Free Incremental Update -/

/-- Orthogonal administrative act validity (separates legality from subsistence — Art. 74). -/
structure AdminActValidity where
  legality : Val5
  subsistence : Val5
  deriving DecidableEq, Repr

def adminConfirmIllegalNotRevoked : AdminActValidity := ⟨.off, .on⟩

theorem admin_illegal_not_revoked_orthogonal :
    adminConfirmIllegalNotRevoked.legality = .off ∧
    adminConfirmIllegalNotRevoked.subsistence = .on := by
  exact ⟨rfl, rfl⟩

/-- Five statutory grounds under Administrative Litigation Law Art. 74 (2026-12-21 erratum):
    strictly separates `subsistence = .on` (`preserved`) from `subsistence = .inapplicable`
    (`not_applicable`, e.g., no revocable content remaining). -/
inductive AdminArt74Ground where
  | majorPublicHarm
  | minorProceduralDefectNoActualImpact
  | noRevocableContent
  | defendantChangedPlaintiffInsists
  | performanceMeaningless
  deriving DecidableEq, Repr

def evalAdminArt74 (g : AdminArt74Ground) : AdminActValidity :=
  match g with
  | .majorPublicHarm => ⟨.off, .on⟩
  | .minorProceduralDefectNoActualImpact => ⟨.off, .on⟩
  | .noRevocableContent => ⟨.off, .inapplicable⟩
  | .defendantChangedPlaintiffInsists => ⟨.off, .inapplicable⟩
  | .performanceMeaningless => ⟨.off, .inapplicable⟩

theorem admin_art74_separates_preserved_from_not_applicable :
    (evalAdminArt74 .majorPublicHarm).subsistence = .on ∧
    (evalAdminArt74 .minorProceduralDefectNoActualImpact).subsistence = .on ∧
    (evalAdminArt74 .noRevocableContent).subsistence = .inapplicable ∧
    evalAdminArt74 .majorPublicHarm ≠ evalAdminArt74 .noRevocableContent := by
  decide

/-- Trial stage and waiver context for civil statute of limitation defense (Civil Code Art. 192–193,
    Limitation Judicial Interpretation Art. 2–3). -/
inductive PleaStage where
  | firstInstance
  | secondInstance
  deriving DecidableEq, Repr

structure PleaContext where
  pleaRaised : Bool
  stage : PleaStage
  hasNewEvidence : Bool
  agreedAfterExpiry : Bool
  deriving DecidableEq, Repr

/-- Guarantee mode and timely-exercise context (Civil Code Art. 692–694, Guarantee Interp Art. 34). -/
inductive GuaranteeType where
  | general
  | jointAndSeveral
  deriving DecidableEq, Repr

structure GuaranteeExerciseCtx where
  gType : GuaranteeType
  exercisedInPeriod : Bool
  deriving DecidableEq, Repr

inductive GuaranteeLimitationAnchor where
  | refusalRightExtinguishedDay
  | demandDay
  deriving DecidableEq, Repr

/-- Administrative litigation filing context (Admin Lit Law Art. 75 `E09` +
    SPC Interp `法释〔2026〕3号` `O06`): unlocks rigid ex-officio bar for void acts,
    dual-knowledge start, mediation deductions, asymmetric misinformed-deadline reliance
    (`max(statutory, told)`), emergency inaction bypass, and identity-error refusal reopen. -/
structure AdminFilingCtx where
  isVoidAdminAct : Bool := false
  dualKnowledgeComplete : Bool := true
  statutoryLimitDays : Nat := 180
  toldLimitDays : Option Nat := none
  elapsedDays : Nat := 0
  deductedDays : Nat := 0
  emergencyInactionBypass : Bool := false
  identityErrorRefusalReopened : Bool := false
  deriving DecidableEq, Repr

/-- Asymmetric reliance limit (`法释〔2026〕3号` Art. 5): misinformed deadline extends
    protection when longer than statutory limit and NEVER shortens statutory limit. -/
def effectiveAdminLimitDays (ctx : AdminFilingCtx) : Nat :=
  match ctx.toldLimitDays with
  | none => ctx.statutoryLimitDays
  | some told => if ctx.statutoryLimitDays ≤ told then told else ctx.statutoryLimitDays

theorem effectiveAdminLimitDays_ge_statutory (ctx : AdminFilingCtx) :
    ctx.statutoryLimitDays ≤ effectiveAdminLimitDays ctx := by
  unfold effectiveAdminLimitDays
  cases h : ctx.toldLimitDays with
  | none =>
      simp only [h]
      exact Nat.le_refl _
  | some told =>
      simp only [h]
      by_cases hle : ctx.statutoryLimitDays ≤ told
      · simp [hle]
      · simp [hle]

def adminDeadlineElapsed (ctx : AdminFilingCtx) : Bool :=
  decide (effectiveAdminLimitDays ctx < ctx.elapsedDays - ctx.deductedDays)

/-- Tagged period-expiry outcomes (2026-12-22 upgrade: separates civil limitation plea context,
    preclusive period, guarantee period with timely-exercise transition, and fine-grained
    administrative filing clock under Admin Lit Law Art. 75 & `法释〔2026〕3号`). -/
inductive ExpiryEffect where
  | notExpired
  | rightAliveEnforceableCourtMayNotRaise
  | rightAliveEnforceableDefenseWaived
  | rightAliveEnforceableLatePleaBarred
  | rightAliveDefenseBarred
  | formativeRightExtinguished
  | transitionedToGuaranteeLimitation (anchor : GuaranteeLimitationAnchor)
  | guaranteeLiabilityExtinguished
  | voidAdminActNoTimeBar
  | adminClockNotStartedMissingDualKnowledge
  | adminReopenedByIdentityErrorRefusal
  | adminEmergencyInactionImmediateFiling
  | proceduralBarExOfficio
  deriving DecidableEq, Repr

def evalPeriodExpiry (kind : PeriodKind) (expired : Bool)
    (plea : PleaContext) (guar : GuaranteeExerciseCtx)
    (admin : AdminFilingCtx := {}) : ExpiryEffect :=
  match kind with
  | .guaranteePeriod =>
      if guar.exercisedInPeriod then
        match guar.gType with
        | .general => .transitionedToGuaranteeLimitation .refusalRightExtinguishedDay
        | .jointAndSeveral => .transitionedToGuaranteeLimitation .demandDay
      else if expired then .guaranteeLiabilityExtinguished
      else .notExpired
  | .adminLitigationLimit =>
      if admin.isVoidAdminAct then .voidAdminActNoTimeBar
      else if admin.emergencyInactionBypass then .adminEmergencyInactionImmediateFiling
      else if admin.identityErrorRefusalReopened then .adminReopenedByIdentityErrorRefusal
      else if !admin.dualKnowledgeComplete then .adminClockNotStartedMissingDualKnowledge
      else if adminDeadlineElapsed admin || (admin.elapsedDays == 0 && expired) then
        .proceduralBarExOfficio
      else .notExpired
  | _ =>
      if !expired then .notExpired
      else match kind with
      | .statuteOfLimitation =>
          if !plea.pleaRaised then .rightAliveEnforceableCourtMayNotRaise
          else if plea.agreedAfterExpiry then .rightAliveEnforceableDefenseWaived
          else if plea.stage == .secondInstance && !plea.hasNewEvidence then
            .rightAliveEnforceableLatePleaBarred
          else .rightAliveDefenseBarred
      | .preclusivePeriod => .formativeRightExtinguished
      | .criminalProsecutionLimit => .proceduralBarExOfficio
      | .appealOrReviewLimit => .proceduralBarExOfficio
      | .performanceTerm => .notExpired
      | .guaranteePeriod => .notExpired
      | .adminLitigationLimit => .notExpired

/-- Theorem (V7 #3, 2026-12-21 erratum): Civil statute of limitation checks plea stage and
    post-expiry performance waiver (Civil Code Art. 192–193), and never collapses into
    preclusive period extinguishment. -/
theorem period_kind_separates_limitation_from_preclusive :
    let noPlea : PleaContext := ⟨false, .firstInstance, false, false⟩
    let validPlea : PleaContext := ⟨true, .firstInstance, false, false⟩
    let lateSecondPlea : PleaContext := ⟨true, .secondInstance, false, false⟩
    let waivedPlea : PleaContext := ⟨true, .firstInstance, false, true⟩
    let unusedGuar : GuaranteeExerciseCtx := ⟨.jointAndSeveral, false⟩
    evalPeriodExpiry .statuteOfLimitation true noPlea unusedGuar = .rightAliveEnforceableCourtMayNotRaise ∧
    evalPeriodExpiry .statuteOfLimitation true validPlea unusedGuar = .rightAliveDefenseBarred ∧
    evalPeriodExpiry .statuteOfLimitation true lateSecondPlea unusedGuar = .rightAliveEnforceableLatePleaBarred ∧
    evalPeriodExpiry .statuteOfLimitation true waivedPlea unusedGuar = .rightAliveEnforceableDefenseWaived ∧
    evalPeriodExpiry .preclusivePeriod true noPlea unusedGuar = .formativeRightExtinguished := by
  decide

/-- Theorem (2026-12-21 erratum): Guarantee period (Civil Code Art. 692–694) is strictly
    separated from preclusive period: timely exercise transitions to guarantee-debt limitation
    with guarantee-type-specific start anchor rather than extinguishing liability. -/
theorem guarantee_period_separated_from_preclusive :
    let noPlea : PleaContext := ⟨false, .firstInstance, false, false⟩
    evalPeriodExpiry .guaranteePeriod true noPlea ⟨.jointAndSeveral, true⟩ =
      .transitionedToGuaranteeLimitation .demandDay ∧
    evalPeriodExpiry .guaranteePeriod true noPlea ⟨.general, true⟩ =
      .transitionedToGuaranteeLimitation .refusalRightExtinguishedDay ∧
    evalPeriodExpiry .guaranteePeriod true noPlea ⟨.jointAndSeveral, false⟩ =
      .guaranteeLiabilityExtinguished ∧
    evalPeriodExpiry .guaranteePeriod true noPlea ⟨.jointAndSeveral, true⟩ ≠
      .guaranteeLiabilityExtinguished := by
  decide

/-- `E09` + `O06` (`法释〔2026〕3号`) regression: void administrative acts bypass the 6-month bar,
    misinformed shorter/longer deadlines protect citizen reliance, mediation days are deducted,
    missing dual knowledge pauses start, emergency inaction bypasses waiting, and identity-error
    correction refusal reopens the clock. -/
theorem admin_filing_clock_void_misinformed_deducted_reopened :
    let noPlea : PleaContext := ⟨false, .firstInstance, false, false⟩
    let unusedGuar : GuaranteeExerciseCtx := ⟨.jointAndSeveral, false⟩
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { isVoidAdminAct := true, elapsedDays := 5000 } = .voidAdminActNoTimeBar ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { statutoryLimitDays := 180, toldLimitDays := some 15, elapsedDays := 60 } = .notExpired ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { statutoryLimitDays := 180, toldLimitDays := some 365, elapsedDays := 250 } = .notExpired ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { statutoryLimitDays := 180, elapsedDays := 240, deductedDays := 90 } = .notExpired ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { dualKnowledgeComplete := false, elapsedDays := 300 } = .adminClockNotStartedMissingDualKnowledge ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { emergencyInactionBypass := true } = .adminEmergencyInactionImmediateFiling ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { identityErrorRefusalReopened := true, elapsedDays := 3650 } = .adminReopenedByIdentityErrorRefusal ∧
    evalPeriodExpiry .adminLitigationLimit true noPlea unusedGuar
      { statutoryLimitDays := 180, elapsedDays := 200 } = .proceduralBarExOfficio := by
  decide

/-- Cross-effective-date rule-pack routing (`Q01`, `法释〔2026〕15号` Art. 4–5):
    handles `t_act < t_eff ≤ t_harm` penetration into the new Ecological Code and
    3-to-5-year limitation upgrade ("live claims upgrade, dead claims NEVER revive"). -/
inductive TransitionRulePack where
  | oldLawPack
  | newCodePackPenetrated
  | newCodePackNormal
  deriving DecidableEq, Repr

def resolveCrossEffectivePack (tEff tAct tHarm : Nat) (inPenetrationList : Bool) :
    TransitionRulePack :=
  if tEff ≤ tAct then .newCodePackNormal
  else if inPenetrationList && decide (tEff ≤ tHarm) then .newCodePackPenetrated
  else .oldLawPack

inductive UpgradedLimitationStatus where
  | deadNeverRevived
  | upgradedToExtendedLimit (newLimitDays : Nat)
  deriving DecidableEq, Repr

def evalLimitationUpgrade (elapsedBeforeEff oldLimitDays newLimitDays : Nat) :
    UpgradedLimitationStatus :=
  if oldLimitDays ≤ elapsedBeforeEff then .deadNeverRevived
  else .upgradedToExtendedLimit newLimitDays

theorem eco_code_transition_penetration_and_dead_never_revives :
    resolveCrossEffectivePack 20260815 20240501 20260910 true = .newCodePackPenetrated ∧
    resolveCrossEffectivePack 20260815 20240501 20260910 false = .oldLawPack ∧
    evalLimitationUpgrade 900 1095 1825 = .upgradedToExtendedLimit 1825 ∧
    evalLimitationUpgrade 1100 1095 1825 = .deadNeverRevived := by
  decide

/-- Coupled mortgage-enforcement protection (`D13`, Civil Code Art. 419):
    tracks the principal debt's valid limitation defense status rather than an isolated clock. -/
def mortgageProtectedByPrincipal (principalLimitationEffect : ExpiryEffect) : Bool :=
  match principalLimitationEffect with
  | .rightAliveDefenseBarred => false
  | _ => true

theorem mortgage_coupled_to_principal_limitation_plea :
    let noPlea : PleaContext := ⟨false, .firstInstance, false, false⟩
    let validPlea : PleaContext := ⟨true, .firstInstance, false, false⟩
    let unusedGuar : GuaranteeExerciseCtx := ⟨.jointAndSeveral, false⟩
    mortgageProtectedByPrincipal (evalPeriodExpiry .statuteOfLimitation true noPlea unusedGuar) = true ∧
    mortgageProtectedByPrincipal (evalPeriodExpiry .statuteOfLimitation true validPlea unusedGuar) = false := by
  decide

/-- Diachronic non-conflict: validity intervals `[a1, a2]` and `[b1, b2]` conflict only when
    they overlap (`a1 ≤ b2 ∧ b1 ≤ a2`). Day 3 valid vs day 6 terminated is NOT a conflict. -/
def intervalsOverlap (a1 a2 b1 b2 : Nat) : Bool :=
  decide (a1 ≤ b2 ∧ b1 ≤ a2)

theorem diachronic_day3_vs_day6_no_conflict :
    intervalsOverlap 3 5 6 10 = false := by
  decide

/-- Conflict-free incremental state update (`Cumulative` specification). -/
structure WritePatch (α : Type) where
  adds : List α
  rems : List α
  deriving DecidableEq, Repr

def hasCollision {α : Type} (ks : List (WritePatch α)) : Prop :=
  ∃ z : α, (∃ k ∈ ks, z ∈ k.adds) ∧ (∃ j ∈ ks, z ∈ j.rems)

def patchWellFormed {α : Type} (k : WritePatch α) : Prop :=
  ∀ z, ¬ (z ∈ k.adds ∧ z ∈ k.rems)

/-- Combined post-state predicate `Combined v ks z`. -/
def Combined {α : Type} (v : α → Prop) (ks : List (WritePatch α)) (z : α) : Prop :=
  (∃ k ∈ ks, z ∈ k.adds) ∨ (v z ∧ ¬ ∃ k ∈ ks, z ∈ k.rems)

/-- Post-state specification `Spec v ks w`. -/
def UpdateSpec {α : Type} (v : α → Prop) (ks : List (WritePatch α)) (w : α → Prop) : Prop :=
  (∀ k ∈ ks, ∀ z ∈ k.adds, w z) ∧
  (∀ k ∈ ks, ∀ z ∈ k.rems, ¬ w z) ∧
  (∀ z, (¬ ∃ k ∈ ks, z ∈ k.adds) → (¬ ∃ k ∈ ks, z ∈ k.rems) → (w z ↔ v z))

/-- Theorem 2.5(1): Exact post-state characterization (`exactPost`). -/
theorem updateSpec_iff_noCollision_and_combined {α : Type}
    (v : α → Prop) (ks : List (WritePatch α)) (w : α → Prop) :
    UpdateSpec v ks w ↔ (¬ hasCollision ks ∧ ∀ z, w z ↔ Combined v ks z) := by
  constructor
  · intro ⟨hAdd, hRem, hFrame⟩
    constructor
    · rintro ⟨z, ⟨ka, hka, hza⟩, ⟨kr, hkr, hzr⟩⟩
      exact hRem kr hkr z hzr (hAdd ka hka z hza)
    · intro z
      constructor
      · intro hw
        by_cases ha : ∃ k ∈ ks, z ∈ k.adds
        · exact Or.inl ha
        · right
          have hnr : ¬ ∃ k ∈ ks, z ∈ k.rems := by
            rintro ⟨kr, hkr, hzr⟩
            exact hRem kr hkr z hzr hw
          exact ⟨(hFrame z ha hnr).mp hw, hnr⟩
      · intro hc
        rcases hc with ⟨ka, hka, hza⟩ | ⟨hv, hnr⟩
        · exact hAdd ka hka z hza
        · by_cases ha : ∃ k ∈ ks, z ∈ k.adds
          · rcases ha with ⟨ka, hka, hza⟩
            exact hAdd ka hka z hza
          · exact (hFrame z ha hnr).mpr hv
  · intro ⟨hNoCol, hEq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk z hz
      exact (hEq z).mpr (Or.inl ⟨k, hk, hz⟩)
    · intro k hk z hz hw
      rcases (hEq z).mp hw with ⟨ka, hka, hza⟩ | ⟨_, hnr⟩
      · exact hNoCol ⟨z, ⟨ka, hka, hza⟩, ⟨k, hk, hz⟩⟩
      · exact hnr ⟨k, hk, hz⟩
    · intro z hna hnr
      rw [hEq z]
      constructor
      · intro hc
        rcases hc with ha | ⟨hv, _⟩
        · exact False.elim (hna ha)
        · exact hv
      · intro hv
        exact Or.inr ⟨hv, hnr⟩

def memList {α : Type} [DecidableEq α] (z : α) : List α → Bool
  | [] => false
  | x :: xs => if z = x then true else memList z xs

private theorem memList_eq_true_iff {α : Type} [DecidableEq α] (z : α) (xs : List α) :
    memList z xs = true ↔ z ∈ xs := by
  induction xs with
  | nil => simp [memList]
  | cons x xs ih =>
      simp only [memList, List.mem_cons]
      by_cases h : z = x
      · simp [h]
      · simp [h, ih]

/-- Serial application of one patch to a Boolean state (for decidable equality). -/
def reviseState {α : Type} [DecidableEq α] (v : α → Bool) (k : WritePatch α) (z : α) : Bool :=
  if memList z k.adds then true
  else if memList z k.rems then false
  else v z

def serialApply {α : Type} [DecidableEq α] (v : α → Bool) (ks : List (WritePatch α)) : α → Bool :=
  ks.foldl reviseState v

/-- Theorem 2.5(2): When `¬ hasCollision ks`, serial fold agrees pointwise with `Combined`
    independently of rule order. -/
theorem serialApply_eq_combined_of_noCollision {α : Type} [DecidableEq α]
    (v : α → Bool) (ks : List (WritePatch α)) (hNoCol : ¬ hasCollision ks) (z : α) :
    serialApply v ks z = true ↔ Combined (fun x => v x = true) ks z := by
  induction ks generalizing v with
  | nil =>
      simp [serialApply, Combined]
  | cons k rest ih =>
      have hNoColRest : ¬ hasCollision rest := by
        rintro ⟨w, ⟨ka, hka, hwa⟩, ⟨kr, hkr, hwr⟩⟩
        exact hNoCol ⟨w, ⟨ka, List.mem_cons_of_mem k hka, hwa⟩,
                         ⟨kr, List.mem_cons_of_mem k hkr, hwr⟩⟩
      simp only [serialApply, List.foldl_cons]
      change serialApply (reviseState v k) rest z = true ↔ Combined (fun x => v x = true) (k :: rest) z
      rw [ih (reviseState v k) hNoColRest]
      constructor
      · intro h
        rcases h with ⟨ka, hka, hza⟩ | ⟨hrev, hnr⟩
        · exact Or.inl ⟨ka, List.mem_cons_of_mem k hka, hza⟩
        · simp only [reviseState] at hrev
          cases hka : memList z k.adds with
          | true =>
              exact Or.inl ⟨k, List.mem_cons_self, (memList_eq_true_iff z k.adds).mp hka⟩
          | false =>
              rw [hka] at hrev
              cases hkr : memList z k.rems with
              | true => simp [hkr] at hrev
              | false =>
                  simp [hkr] at hrev
                  right
                  refine ⟨hrev, ?_⟩
                  rintro ⟨j, hj, hzj⟩
                  rcases List.mem_cons.mp hj with hjk | hjr
                  · rw [hjk] at hzj
                    have ht := (memList_eq_true_iff z k.rems).mpr hzj
                    rw [hkr] at ht; cases ht
                  · exact hnr ⟨j, hjr, hzj⟩
      · intro h
        rcases h with ⟨ka, hka, hza⟩ | ⟨hv, hnr⟩
        · rcases List.mem_cons.mp hka with hkak | hkar
          · rw [hkak] at hza
            right
            constructor
            · have hka_b : memList z k.adds = true := (memList_eq_true_iff z k.adds).mpr hza
              simp [reviseState, hka_b]
            · rintro ⟨jr, hjr, hzr⟩
              exact hNoCol ⟨z, ⟨k, List.mem_cons_self, hza⟩,
                               ⟨jr, List.mem_cons_of_mem k hjr, hzr⟩⟩
          · exact Or.inl ⟨ka, hkar, hza⟩
        · right
          have hkr_f : memList z k.rems = false := by
            cases hc : memList z k.rems with
            | false => rfl
            | true =>
                exact False.elim (hnr ⟨k, List.mem_cons_self, (memList_eq_true_iff z k.rems).mp hc⟩)
          have hnrRest : ¬ ∃ j ∈ rest, z ∈ j.rems := fun ⟨j, hj, hzj⟩ =>
            hnr ⟨j, List.mem_cons_of_mem k hj, hzj⟩
          refine ⟨?_, hnrRest⟩
          simp only [reviseState]
          cases hka : memList z k.adds <;> simp [hkr_f, hv]

/-- Theorem 2.5(3): Smallest collision obstruction — if every single patch is self-consistent,
    no post-state exists iff two DISTINCT patches write/remove the same atom. -/
theorem smallestObstruction {α : Type}
    (v : α → Prop) (ks : List (WritePatch α))
    (hWF : ∀ k ∈ ks, patchWellFormed k) :
    (¬ ∃ w, UpdateSpec v ks w) ↔
    (∃ a ∈ ks, ∃ b ∈ ks, a ≠ b ∧ ∃ z, z ∈ a.adds ∧ z ∈ b.rems) := by
  constructor
  · intro hNo
    by_cases hCol : hasCollision ks
    · rcases hCol with ⟨z, ⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
      refine ⟨a, ha, b, hb, ?_, z, hza, hzb⟩
      intro heq
      subst heq
      exact hWF a ha z ⟨hza, hzb⟩
    · exact False.elim (hNo ⟨Combined v ks, (updateSpec_iff_noCollision_and_combined v ks (Combined v ks)).mpr
        ⟨hCol, fun _ => Iff.rfl⟩⟩)
  · rintro ⟨a, ha, b, hb, _, z, hza, hzb⟩ ⟨w, hSpec⟩
    have hCol : hasCollision ks := ⟨z, ⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
    exact ((updateSpec_iff_noCollision_and_combined v ks w).mp hSpec).1 hCol

/-! ## Op6: Dual-Time `ActiveDocs`, Triple Guard & Zero Retroactive Leakage -/

/-- Effective exclusion predicate with triple guard (authority, status=effective, `(docId, ver)`, window). -/
def EffectiveExcl (ex : ExclRecord) (d : DocRecord) (tTarget : Nat) : Bool :=
  ex.authValid &&
  decide (ex.status = .effective) &&
  decide (ex.struckDoc = d.docId) &&
  decide (ex.struckVer = d.ver) &&
  decide (ex.retroStart ≤ tTarget ∧ tTarget ≤ ex.retroEnd)

/-- Pending exclusion application predicate (moves document to pending-review, NOT excluded). -/
def PendingExcl (ex : ExclRecord) (d : DocRecord) (tTarget : Nat) : Bool :=
  ex.authValid &&
  decide (ex.status = .pending) &&
  decide (ex.struckDoc = d.docId) &&
  decide (ex.struckVer = d.ver) &&
  decide (ex.retroStart ≤ tTarget ∧ tTarget ≤ ex.retroEnd)

def activeDocs (x : ExogenousInput) (p : Ent) (tObs tTarget : Nat) : List DocRecord :=
  let slice := visibleSlice x p tObs
  slice.docs.filter (fun d =>
    decide (d.tEff ≤ tTarget) &&
    !(slice.excls.any (fun ex => EffectiveExcl ex d tTarget)))

def pendingReviewDocs (x : ExogenousInput) (p : Ent) (tObs tTarget : Nat) : List DocRecord :=
  let slice := visibleSlice x p tObs
  (activeDocs x p tObs tTarget).filter (fun d =>
    slice.excls.any (fun ex => PendingExcl ex d tTarget))

/-- Theorem 2.6(1): Zero retroactive leakage — appending an exclusion record `ex` whose visibility
    to observer `p` is strictly after `tObs` leaves `activeDocs` and `pendingReviewDocs` at `tObs`
    byte-for-byte identical. -/
theorem activeDocs_no_retroactive_leakage
    (x : ExogenousInput) (ex : ExclRecord) (p : Ent) (tObs tTarget : Nat)
    (hNotVis : isVisibleAt ex.tVis p tObs = false) :
    activeDocs { x with exclLedger := x.exclLedger ++ [ex] } p tObs tTarget =
      activeDocs x p tObs tTarget ∧
    pendingReviewDocs { x with exclLedger := x.exclLedger ++ [ex] } p tObs tTarget =
      pendingReviewDocs x p tObs tTarget := by
  have hFilter : (x.exclLedger ++ [ex]).filter (fun e => isVisibleAt e.tVis p tObs) =
                 x.exclLedger.filter (fun e => isVisibleAt e.tVis p tObs) := by
    rw [List.filter_append]
    simp [hNotVis]
  have hSlice : visibleSlice { x with exclLedger := x.exclLedger ++ [ex] } p tObs =
                visibleSlice x p tObs := by
    simp [visibleSlice, hFilter]
  constructor
  · simp [activeDocs, hSlice]
  · simp [pendingReviewDocs, activeDocs, hSlice]

/-- Theorem 2.6(2): Triple guard soundness — unauthorized, rejected, wrong-version,
    or out-of-window exclusion records NEVER exclude a document. -/
theorem effectiveExcl_triple_guard_sound (ex : ExclRecord) (d : DocRecord) (tTarget : Nat) :
    (ex.authValid = false → EffectiveExcl ex d tTarget = false) ∧
    (ex.status = .rejected → EffectiveExcl ex d tTarget = false) ∧
    (ex.status = .pending → EffectiveExcl ex d tTarget = false) ∧
    (ex.struckVer ≠ d.ver → EffectiveExcl ex d tTarget = false) ∧
    (¬ (ex.retroStart ≤ tTarget ∧ tTarget ≤ ex.retroEnd) → EffectiveExcl ex d tTarget = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [EffectiveExcl, h]
  · intro h; simp [EffectiveExcl, h]
  · intro h; simp [EffectiveExcl, h]
  · intro h; simp [EffectiveExcl, h]
  · intro h; simp [EffectiveExcl, h]

/-- Arrival triage: distinguishes stale old-version redelivery from newly learned historical facts. -/
inductive ArrivalKind where
  | staleRedelivery
  | lateLearnedHistory
  | currentRecord
  deriving DecidableEq, Repr

def classifyArrival (existingMaxVer : Option Nat) (incomingVer tOcc tNow : Nat) : ArrivalKind :=
  match existingMaxVer with
  | some vMax =>
      if incomingVer < vMax then .staleRedelivery
      else if tOcc < tNow then .lateLearnedHistory
      else .currentRecord
  | none =>
      if tOcc < tNow then .lateLearnedHistory
      else .currentRecord

theorem stale_redelivery_separated_from_late_learned :
    classifyArrival (some 3) 2 1 10 = .staleRedelivery ∧
    classifyArrival none 1 1 10 = .lateLearnedHistory := by
  decide

/-! ## Op7: Directed Offset, Dual Cap, Homogeneous Track Guard, Prefix Liquidity & Waterfall -/

/-- Directed mutual-debt offset preserving net creditor and net debtor direction. -/
structure NetDebt where
  creditor : Ent
  debtor : Ent
  amount : Nat
  deriving DecidableEq, Repr

def directedOffset (a b : Ent) (aOwesB bOwesA : Nat) : NetDebt :=
  if aOwesB ≥ bOwesA then ⟨b, a, aOwesB - bOwesA⟩
  else ⟨a, b, bOwesA - aOwesB⟩

/-- Counterexample 7A: A owes B 50, B owes A 60 => net is B owes A 10 (direction preserved!). -/
theorem directedOffset_preserves_direction (a b : Ent) :
    directedOffset a b 50 60 = ⟨a, b, 10⟩ ∧
    directedOffset a b 60 50 = ⟨b, a, 10⟩ := by
  simp [directedOffset]

/-- Dual-cap bound (Theorem 2.7(3)): single-item headroom and global loss-cluster headroom. -/
def effectiveHeadroom (itemCap itemPaid clusterCap clusterPaid : Nat) : Nat :=
  min (itemCap - itemPaid) (clusterCap - clusterPaid)

theorem dual_cap_auditQ13_bound :
    effectiveHeadroom 20 0 5 0 = 5 ∧
    effectiveHeadroom 20 0 5 0 ≤ 20 - 0 ∧
    effectiveHeadroom 20 0 5 0 ≤ 5 - 0 := by
  decide

/-- Five-track homogeneous offset whitelist (Supervision Law Art. 50; rejects cross-track abuse). -/
inductive SanctionMeasure where
  | retentionOrDetentionDays
  | criminalImprisonmentDays
  | supervisionDemerit
  | privateTortSettlement
  | publicEcologicalRemediation
  deriving DecidableEq, Repr

def allowedOffsetPair : SanctionMeasure → SanctionMeasure → Bool
  | .retentionOrDetentionDays, .criminalImprisonmentDays => true
  | _, _ => false

theorem cross_track_offset_rejected :
    allowedOffsetPair .retentionOrDetentionDays .criminalImprisonmentDays = true ∧
    allowedOffsetPair .supervisionDemerit .criminalImprisonmentDays = false ∧
    allowedOffsetPair .privateTortSettlement .publicEcologicalRemediation = false := by
  decide

/-- Prefix liquidity check over a single account with per-step locked flag (`Δ < 0 → unlocked`). -/
def prefixLiquidityOK (bal : Int) : List (Int × Bool) → Bool
  | [] => true
  | (delta, unlocked) :: rest =>
      let debitOK := if delta < 0 then unlocked else true
      let nextBal := bal + delta
      debitOK && decide (0 ≤ nextBal) && prefixLiquidityOK nextBal rest

def terminalBalance (bal : Int) : List (Int × Bool) → Int
  | [] => bal
  | (delta, _) :: rest => terminalBalance (bal + delta) rest

/-- Theorem 2.7(2a): Prefix liquidity strictly implies non-negative terminal balance. -/
theorem prefixLiquidity_implies_terminal_nonneg (bal : Int) (steps : List (Int × Bool))
    (hInit : 0 ≤ bal) (hOk : prefixLiquidityOK bal steps = true) :
    0 ≤ terminalBalance bal steps := by
  induction steps generalizing bal with
  | nil => exact hInit
  | cons hd tl ih =>
      rcases hd with ⟨delta, unlocked⟩
      simp only [prefixLiquidityOK, Bool.and_eq_true] at hOk
      have hNext : 0 ≤ bal + delta := of_decide_eq_true hOk.1.2
      exact ih (bal + delta) hNext hOk.2

/-- Theorem 2.7(2b) (Counterexample 7C): Non-negative terminal balance does NOT imply prefix
    liquidity (start 10, pay 6, pay 6, receive 20 => terminal +18 ≥ 0, prefix fails at step 2).
    Also verifies that a locked account with `Δ = 0` or `Δ > 0` is NOT falsely rejected. -/
theorem prefixLiquidity_strictly_stronger_than_terminal :
    terminalBalance 10 [(-6, true), (-6, true), (20, true)] = 18 ∧
    prefixLiquidityOK 10 [(-6, true), (-6, true), (20, true)] = false ∧
    prefixLiquidityOK 10 [(0, false), (5, false)] = true := by
  decide

/-- Exact waterfall allocation over `Nat` priority debts `(allocations, remainder)`. -/
def allocWaterfall : List Nat → Nat → List Nat × Nat
  | [], pay => ([], pay)
  | d :: ds, pay =>
      let a := min d pay
      let (rest, rem) := allocWaterfall ds (pay - a)
      (a :: rest, rem)

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Theorem 2.7(1a): Waterfall conservation `sum(allocs) + rem = pay`. -/
theorem waterfall_conservation (ds : List Nat) (pay : Nat) :
    sumNat (allocWaterfall ds pay).1 + (allocWaterfall ds pay).2 = pay := by
  induction ds generalizing pay with
  | nil => simp [allocWaterfall, sumNat]
  | cons d ds ih =>
      simp only [allocWaterfall, sumNat]
      have h := ih (pay - min d pay)
      omega

/-- Theorem 2.7(1b): T25 strict prefix-fullness — if any later debt gets positive allocation
    (`0 < a_k`), the head debt `d` must be paid in full (`min d pay = d`). -/
theorem waterfall_prefix_full_head (d : Nat) (ds : List Nat) (pay : Nat)
    (hLater : 0 < sumNat (allocWaterfall ds (pay - min d pay)).1) :
    min d pay = d := by
  by_cases hle : d ≤ pay
  · rw [Nat.min_eq_left hle]
  · have hlt : pay ≤ d := by omega
    rw [Nat.min_eq_right hlt] at hLater ⊢
    have hzero : pay - pay = 0 := Nat.sub_self pay
    rw [hzero] at hLater
    have hCons := waterfall_conservation ds 0
    omega

/-- Zero-budget corollary of `waterfall_conservation`. -/
theorem allocWaterfall_zero_pay (ds : List Nat) :
    sumNat (allocWaterfall ds 0).1 = 0 ∧ (allocWaterfall ds 0).2 = 0 := by
  have h := waterfall_conservation ds 0
  omega

/-- Source-preserving claim priority tier (`L06`, `M05`, `Q02` Art. 10/23, `U06`):
    enforces scarcity protection for victims/original creditors, ecological repair over
    punitive/fines, and unwashable subordination of equity-derived shareholder claims. -/
inductive ClaimTier where
  | victimOrOriginalCreditor
  | civilCompAndEcoRepair
  | externalGeneralCreditor
  | civilPunitiveDamages
  | subrogationOrPublicFund
  | adminOrCriminalFine
  | equityDerivedSubordinated
  deriving DecidableEq, Repr

structure TaggedClaim where
  claimId : Nat
  tier : ClaimTier
  amount : Nat
  deriving DecidableEq, Repr

def tierAmounts (tier : ClaimTier) (claims : List TaggedClaim) : List Nat :=
  (claims.filter (fun c => decide (c.tier = tier))).map (fun c => c.amount)

structure TieredAllocResult where
  victimOrOrig : List Nat
  civilCompRepair : List Nat
  externalGeneral : List Nat
  civilPunitive : List Nat
  subrogationFund : List Nat
  adminCrimFine : List Nat
  equitySubordinated : List Nat
  remainder : Nat
  deriving DecidableEq, Repr

def TieredAllocResult.totalAllocated (r : TieredAllocResult) : Nat :=
  sumNat r.victimOrOrig + sumNat r.civilCompRepair + sumNat r.externalGeneral +
  sumNat r.civilPunitive + sumNat r.subrogationFund + sumNat r.adminCrimFine +
  sumNat r.equitySubordinated

/-- Structured multi-tier waterfall built directly on `allocWaterfall`. -/
def allocStructuredPools (claims : List TaggedClaim) (pay : Nat) : TieredAllocResult :=
  let p0 := allocWaterfall (tierAmounts .victimOrOriginalCreditor claims) pay
  let p1 := allocWaterfall (tierAmounts .civilCompAndEcoRepair claims) p0.2
  let p2 := allocWaterfall (tierAmounts .externalGeneralCreditor claims) p1.2
  let p3 := allocWaterfall (tierAmounts .civilPunitiveDamages claims) p2.2
  let p4 := allocWaterfall (tierAmounts .subrogationOrPublicFund claims) p3.2
  let p5 := allocWaterfall (tierAmounts .adminOrCriminalFine claims) p4.2
  let p6 := allocWaterfall (tierAmounts .equityDerivedSubordinated claims) p5.2
  ⟨p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p6.2⟩

/-- Exact multi-tier conservation: total allocated across all 7 tiers plus remainder equals `pay`. -/
theorem allocStructuredPools_conservation (claims : List TaggedClaim) (pay : Nat) :
    (allocStructuredPools claims pay).totalAllocated +
    (allocStructuredPools claims pay).remainder = pay := by
  unfold allocStructuredPools TieredAllocResult.totalAllocated
  dsimp only
  have step : ∀ {a b c d e f g r0 r1 r2 r3 r4 r5 r6 p : Nat},
      a + r0 = p → b + r1 = r0 → c + r2 = r1 → d + r3 = r2 →
      e + r4 = r3 → f + r5 = r4 → g + r6 = r5 →
      a + b + c + d + e + f + g + r6 = p := by
    intro a b c d e f g r0 r1 r2 r3 r4 r5 r6 p h0 h1 h2 h3 h4 h5 h6
    omega
  let p0 := allocWaterfall (tierAmounts .victimOrOriginalCreditor claims) pay
  let p1 := allocWaterfall (tierAmounts .civilCompAndEcoRepair claims) p0.2
  let p2 := allocWaterfall (tierAmounts .externalGeneralCreditor claims) p1.2
  let p3 := allocWaterfall (tierAmounts .civilPunitiveDamages claims) p2.2
  let p4 := allocWaterfall (tierAmounts .subrogationOrPublicFund claims) p3.2
  let p5 := allocWaterfall (tierAmounts .adminOrCriminalFine claims) p4.2
  exact step
    (waterfall_conservation (tierAmounts .victimOrOriginalCreditor claims) pay)
    (waterfall_conservation (tierAmounts .civilCompAndEcoRepair claims) p0.2)
    (waterfall_conservation (tierAmounts .externalGeneralCreditor claims) p1.2)
    (waterfall_conservation (tierAmounts .civilPunitiveDamages claims) p2.2)
    (waterfall_conservation (tierAmounts .subrogationOrPublicFund claims) p3.2)
    (waterfall_conservation (tierAmounts .adminOrCriminalFine claims) p4.2)
    (waterfall_conservation (tierAmounts .equityDerivedSubordinated claims) p5.2)

/-- Universal scarcity non-inversion theorem (`M05`, `U06`, `L06`): whenever the
    victim/original-creditor tier exhausts the available pool (`remainder = 0`),
    both subrogated public funds/insurers and equity-derived shareholder claims receive `0`. -/
theorem allocStructuredPools_scarcity_blocks_subrogation_and_equity
    (claims : List TaggedClaim) (pay : Nat)
    (hExhaust : (allocWaterfall (tierAmounts .victimOrOriginalCreditor claims) pay).2 = 0) :
    sumNat (allocStructuredPools claims pay).subrogationFund = 0 ∧
    sumNat (allocStructuredPools claims pay).equitySubordinated = 0 := by
  unfold allocStructuredPools
  dsimp only
  rw [hExhaust]
  have h1 := allocWaterfall_zero_pay (tierAmounts .civilCompAndEcoRepair claims)
  rw [h1.2]
  have h2 := allocWaterfall_zero_pay (tierAmounts .externalGeneralCreditor claims)
  rw [h2.2]
  have h3 := allocWaterfall_zero_pay (tierAmounts .civilPunitiveDamages claims)
  rw [h3.2]
  have h4 := allocWaterfall_zero_pay (tierAmounts .subrogationOrPublicFund claims)
  rw [h4.2]
  have h5 := allocWaterfall_zero_pay (tierAmounts .adminOrCriminalFine claims)
  rw [h5.2]
  have h6 := allocWaterfall_zero_pay (tierAmounts .equityDerivedSubordinated claims)
  exact ⟨h4.1, h6.1⟩

/-- Floating-collateral critical-period unsecured-exposure improvement (`P02`):
    `U(t) = max(0, D(t) - V(t))` and avoidable gain `max(0, U(t0) - U(tAcc))`. -/
def unsecuredExposure (debt collateralVal : Nat) : Nat :=
  debt - collateralVal

def floatingCollateralAvoidableGain (debt0 val0 debtAcc valAcc : Nat) : Nat :=
  unsecuredExposure debt0 val0 - unsecuredExposure debtAcc valAcc

/-- Bidirectional civil-criminal payment deduction preventing double recovery (`N01` Art. 9/14). -/
def remainingAfterCrossTrackPay (totalLoss alreadyPaidOtherTrack : Nat) : Nat :=
  totalLoss - alreadyPaidOtherTrack

theorem crossTrack_deduction_no_double_recovery (totalLoss paidOther : Nat)
    (hLe : paidOther ≤ totalLoss) :
    paidOther + remainingAfterCrossTrackPay totalLoss paidOther = totalLoss := by
  simp only [remainingAfterCrossTrackPay]
  omega

/-- Concrete multi-scenario regression across `U06`/`M05` scarcity victim priority,
    `L06` equity-derived subordination, `Q02` ecological two-stage waterfall, and
    `P02` floating-collateral critical-period gain. -/
theorem allocStructuredPools_scarcity_and_subordination_guards :
    let rScarcity := allocStructuredPools
      [⟨1, .victimOrOriginalCreditor, 80⟩, ⟨2, .subrogationOrPublicFund, 60⟩] 100
    let rEquity := allocStructuredPools
      [⟨1, .externalGeneralCreditor, 90⟩, ⟨2, .equityDerivedSubordinated, 100⟩] 100
    let rEco := allocStructuredPools
      [⟨1, .civilCompAndEcoRepair, 70⟩, ⟨2, .civilPunitiveDamages, 50⟩, ⟨3, .adminOrCriminalFine, 40⟩] 100
    rScarcity.victimOrOrig = [80] ∧ rScarcity.subrogationFund = [20] ∧
    rEquity.externalGeneral = [90] ∧ rEquity.equitySubordinated = [10] ∧
    rEco.civilCompRepair = [70] ∧ rEco.civilPunitive = [30] ∧ rEco.adminCrimFine = [0] ∧
    floatingCollateralAvoidableGain 800 300 800 800 = 500 ∧
    floatingCollateralAvoidableGain 800 500 800 500 = 0 := by
  decide

/-! ## Op8: Protected Bisimulation Quotient `ProtectedBisim Q A` -/

/-- Protected observation equivalence (bisimulation) parameterized by explicit protected
    query set `Q` and allowed transition family `A`. -/
def ProtectedBisim {State Query Act Ans : Type}
    (eval : State → Query → Ans)
    (step : State → Act → State → Prop)
    (Q : Query → Prop) (A : Act → Prop)
    (x y : State) : Prop :=
  ∃ R : State → State → Prop,
    R x y ∧
    (∀ s t, R s t → ∀ q, Q q → eval s q = eval t q) ∧
    (∀ s t, R s t → ∀ a, A a → ∀ s', step s a s' → ∃ t', step t a t' ∧ R s' t') ∧
    (∀ s t, R s t → ∀ a, A a → ∀ t', step t a t' → ∃ s', step s a s' ∧ R s' t')

theorem protectedBisim_refl {State Query Act Ans : Type}
    (eval : State → Query → Ans) (step : State → Act → State → Prop)
    (Q : Query → Prop) (A : Act → Prop) (x : State) :
    ProtectedBisim eval step Q A x x := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · intro s t h q _; rw [h]
  · intro s t h a _ s' hs'; subst h; exact ⟨s', hs', rfl⟩
  · intro s t h a _ t' ht'; subst h; exact ⟨t', ht', rfl⟩

theorem protectedBisim_symm {State Query Act Ans : Type}
    (eval : State → Query → Ans) (step : State → Act → State → Prop)
    (Q : Query → Prop) (A : Act → Prop) {x y : State}
    (h : ProtectedBisim eval step Q A x y) :
    ProtectedBisim eval step Q A y x := by
  rcases h with ⟨R, hxy, hQ, hF, hB⟩
  refine ⟨fun s t => R t s, hxy, ?_, ?_, ?_⟩
  · intro s t hts q hq; exact (hQ t s hts q hq).symm
  · intro s t hts a ha s' hs'; exact hB t s hts a ha s' hs'
  · intro s t hts a ha t' ht'; exact hF t s hts a ha t' ht'

theorem protectedBisim_trans {State Query Act Ans : Type}
    (eval : State → Query → Ans) (step : State → Act → State → Prop)
    (Q : Query → Prop) (A : Act → Prop) {x y z : State}
    (hxy : ProtectedBisim eval step Q A x y)
    (hyz : ProtectedBisim eval step Q A y z) :
    ProtectedBisim eval step Q A x z := by
  rcases hxy with ⟨R1, hx1, hQ1, hF1, hB1⟩
  rcases hyz with ⟨R2, hy2, hQ2, hF2, hB2⟩
  refine ⟨fun s u => ∃ t, R1 s t ∧ R2 t u, ⟨y, hx1, hy2⟩, ?_, ?_, ?_⟩
  · intro s u ⟨t, h1, h2⟩ q hq
    exact (hQ1 s t h1 q hq).trans (hQ2 t u h2 q hq)
  · intro s u ⟨t, h1, h2⟩ a ha s' hs'
    rcases hF1 s t h1 a ha s' hs' with ⟨t', ht', h1'⟩
    rcases hF2 t u h2 a ha t' ht' with ⟨u', hu', h2'⟩
    exact ⟨u', hu', ⟨t', h1', h2'⟩⟩
  · intro s u ⟨t, h1, h2⟩ a ha u' hu'
    rcases hB2 t u h2 a ha u' hu' with ⟨t', ht', h2'⟩
    rcases hB1 s t h1 a ha t' ht' with ⟨s', hs', h1'⟩
    exact ⟨s', hs', ⟨t', h1', h2'⟩⟩

/-- Theorem 2.8(1): Antitone refinement — expanding protected queries `Q ⊆ Q'` or
    allowed actions `A ⊆ A'` only refines (splits) equivalence classes, never merges them. -/
theorem bisim_antitone_refinement {State Query Act Ans : Type}
    (eval : State → Query → Ans) (step : State → Act → State → Prop)
    {Q Q' : Query → Prop} {A A' : Act → Prop}
    (hQ : ∀ q, Q q → Q' q) (hA : ∀ a, A a → A' a)
    {x y : State}
    (hFine : ProtectedBisim eval step Q' A' x y) :
    ProtectedBisim eval step Q A x y := by
  rcases hFine with ⟨R, hxy, hEq, hF, hB⟩
  exact ⟨R, hxy,
    fun s t hst q hq => hEq s t hst q (hQ q hq),
    fun s t hst a ha s' hs' => hF s t hst a (hA a ha) s' hs',
    fun s t hst a ha t' ht' => hB s t hst a (hA a ha) t' ht'⟩

/-- Theorem 2.8(2): General non-recovery impossibility — if two states share the same old
    observation summary `obs x1 = obs x2` yet differ on a new legal query `evalNew`,
    NO mathematical function `f` can recover `evalNew` from `obs`. -/
theorem bisim_non_recovery {State Summary Ans : Type}
    (obs : State → Summary) (evalNew : State → Ans)
    (x1 x2 : State) (hSame : obs x1 = obs x2) (hDiff : evalNew x1 ≠ evalNew x2) :
    ¬ ∃ f : Summary → Ans, ∀ s, f (obs s) = evalNew s := by
  rintro ⟨f, hf⟩
  have h1 := hf x1
  have h2 := hf x2
  rw [hSame] at h1
  exact hDiff (h1.symm.trans h2)

end JurisLean.UnifiedOntology2026
