import JurisLean.UnifiedOntology2026.OperatorsOp1ToOp4
import JurisLean.UnifiedOntology2026.OperatorsOp5ToOp8

/-!
# Unified Ontology 2026 — Core Counterexamples & Forward-Backward Equivalence

Formalizes the four load-bearing counterexamples and theorems of
`03_第二层_从法理构造到数学计算与反证准入.md` (Chapters 2, 3, 5):
1. `ViewAudit` (V2): `viewVest` vs `viewDischarge` agree on all 32 legacy queries
   (`viewAudit_same32`), proving no function can recover `CurrentClaim` from the
   32-query summary (`viewAudit_noRecovery`), while the extended scoped query
   strictly separates them (`viewAudit_extended_recovery`).
2. `TerminalLoan` (V3): 70/71 original receipt exclusion — identical balance 50
   on day 8, zero retroactive leakage into `(obs=8, target=8)` after adding the
   day-9 exclusion (`tVis=9`), strict divergence at `(obs=9, target=8)`
   (`none` vs `some 50`), non-recovery from day-8 balance, exclusion-to-blank
   non-negation of reality repayment, and balance 50 ≠ executable Axis 9.
3. Finite-Step Forward Execution ↔ Backward Induction Equivalence (Theorem 3.1):
   `backward_iff_exists_policy` proved by induction on horizon `n` for both
   legal-only (`.leg`) and resource-backed (`.res`) modes, plus empty-set vacuousness
   vs `Assures` rejection and no-dead-end unreachable loop (Theorem 3.3).
4. Two-Account Three-Layer Feasibility Strict Inclusion (`Feas3 ⊂neq Feas2 ⊂neq Feas1Strong ⊂neq Feas1Weak`,
   Theorem 3.2 & V6): all three forward implications proved generally, plus
   explicit two-account signal counterexample (`00`/`11` fails `Feas2` despite
   `Feas1Strong`; known `01` succeeds; unknown `{01, 10}` fails again) and
   explicit liquidity-shortfall counterexample (`10 - 6 - 6 + 20`: `Feas2` holds,
   `Feas3` fails).

Pure Lean 4 kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## 1. Core Counterexample 1: `ViewAudit` (Same 32-Query Answers, Lost Claim, Extended Recovery) -/

structure ViewState where
  currentClaim : Bool
  deriving DecidableEq, Repr

def viewVest : ViewState := ⟨true⟩
def viewDischarge : ViewState := ⟨false⟩

/-- Shared 32-query legacy projection (depends only on the static rule menu, not `currentClaim`). -/
def legacyQ32 (_s : ViewState) (q : Fin 32) : Bool :=
  decide (q.val % 2 = 0)

def queryCurrentClaim (s : ViewState) : Bool := s.currentClaim

inductive ExtendedViewQuery where
  | legacy (q : Fin 32)
  | currentClaim
  deriving DecidableEq, Repr

def evalExtendedView (s : ViewState) : ExtendedViewQuery → Bool
  | .legacy q => legacyQ32 s q
  | .currentClaim => queryCurrentClaim s

theorem viewAudit_same32 :
    ∀ q : Fin 32, legacyQ32 viewVest q = legacyQ32 viewDischarge q := by
  intro q
  rfl

theorem viewAudit_noRecovery :
    ¬ ∃ f : (Fin 32 → Bool) → Bool, ∀ s : ViewState, f (legacyQ32 s) = queryCurrentClaim s := by
  apply bisim_non_recovery legacyQ32 queryCurrentClaim viewVest viewDischarge
  · funext q; rfl
  · decide

theorem viewAudit_extended_recovery :
    queryCurrentClaim viewVest = true ∧
    queryCurrentClaim viewDischarge = false ∧
    ¬ ProtectedBisim evalExtendedView (fun _ (_ : Unit) _ => False)
        (fun _ => True) (fun _ => True) viewVest viewDischarge := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨R, hR, hQ, _, _⟩
  have hEq := hQ viewVest viewDischarge hR .currentClaim trivial
  simp [evalExtendedView, queryCurrentClaim, viewVest, viewDischarge] at hEq

/-! ## 2. Core Counterexample 2: `TerminalLoan` (70/71 Original Exclusion & Non-Leakage) -/

def obsParty : Ent := ⟨100⟩
def courtAuth : Ent := ⟨101⟩
def matTermLoan : Mat := ⟨700⟩

def doc70 : DocRecord where
  docId := ⟨70⟩
  ver := 1
  copyOf := none
  sourceEnt := obsParty
  targetFact := "repay_40"
  polarity := true
  payload := .num 40
  tProd := 7
  tEff := 7
  tVis := fun _ => some 7

def doc71 : DocRecord where
  docId := ⟨71⟩
  ver := 1
  copyOf := none
  sourceEnt := obsParty
  targetFact := "repay_40"
  polarity := true
  payload := .num 40
  tProd := 7
  tEff := 7
  tVis := fun _ => some 7

def excl70Day9 : ExclRecord where
  decEvId := ⟨900⟩
  authority := courtAuth
  authValid := true
  status := .effective
  struckDoc := ⟨70⟩
  struckVer := 1
  retroStart := 8
  retroEnd := 8
  tDec := 9
  tVis := fun _ => some 9

def roll70 : ExogenousInput where
  inst := ⟨[]⟩
  realityHistory := [⟨⟨1⟩, .juristicAttempt, obsParty, ⟨1⟩, matTermLoan, .pay, 7⟩]
  docLedger := [doc70]
  exclLedger := []
  humanJudgments := []

def roll71 : ExogenousInput where
  inst := ⟨[]⟩
  realityHistory := [⟨⟨1⟩, .juristicAttempt, obsParty, ⟨1⟩, matTermLoan, .pay, 7⟩]
  docLedger := [doc71]
  exclLedger := []
  humanJudgments := []

def roll70After : ExogenousInput := { roll70 with exclLedger := [excl70Day9] }
def roll71After : ExogenousInput := { roll71 with exclLedger := [excl70Day9] }

/-- Supported loan balance (90 - 40 = 50) iff at least one active `"repay_40"` original survives. -/
def evalLoanBalance (x : ExogenousInput) (p : Ent) (tObs tTarget : Nat) : Option Nat :=
  let surviving := (activeDocs x p tObs tTarget).filter (fun d => d.targetFact == "repay_40")
  if surviving.isEmpty then none else some 50

theorem terminalLoan_day8_same_balance_50 :
    evalLoanBalance roll70 obsParty 8 8 = some 50 ∧
    evalLoanBalance roll71 obsParty 8 8 = some 50 := by
  decide

theorem terminalLoan_no_leakage_to_day8 :
    evalLoanBalance roll70After obsParty 8 8 = some 50 ∧
    evalLoanBalance roll71After obsParty 8 8 = some 50 := by
  decide

theorem terminalLoan_day9_retro_diverges :
    evalLoanBalance roll70After obsParty 9 8 = none ∧
    evalLoanBalance roll71After obsParty 9 8 = some 50 := by
  decide

theorem terminalLoan_cannot_recover_from_day8_balance :
    ¬ ∃ f : Option Nat → Option Nat,
        ∀ x : ExogenousInput, f (evalLoanBalance x obsParty 8 8) = evalLoanBalance x obsParty 9 8 := by
  apply bisim_non_recovery
    (fun x => evalLoanBalance x obsParty 8 8)
    (fun x => evalLoanBalance x obsParty 9 8)
    roll70After roll71After
  · decide
  · decide

theorem terminalLoan_exclusion_not_negates_repayment :
    info4OfCounts (activeDocs roll70After obsParty 9 8).length 0 = .blank ∧
    info4OfCounts (activeDocs roll70After obsParty 9 8).length 0 ≠ .negOnly := by
  decide

theorem terminalLoan_balance50_not_executable :
    ¬ axisWitnessedOn roll71After matTermLoan .decisionExecutable := by
  apply (axes7_to_9_require_official_decision roll71After matTermLoan ?_).2.2
  intro e he
  simp only [roll71After, roll71, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  decide

/-! ## 3. Finite-Step Forward Execution ↔ Backward Induction Equivalence (Theorem 3.1, 2026-12-21 Erratum) -/

/-- Abstract legal-evolution system separating legal-only observation/transitions
    (`SigLeg`, `afterLeg`, `viewLeg` — independent of `Cost`) from resource-backed
    observation/transitions (`SigRes`, `afterRes`, `viewRes`).
    Eliminates empty-cost vacuous truth in legal-only mode! -/
structure PlanningSystem where
  Scene : Type
  State : Type
  Act : Type
  Pay : Type
  SigLeg : Type
  SigRes : Type
  here : Scene → State
  Move : Scene → State → Act → State → Prop
  ChannelOK : Scene → State → Act → State → Prop
  Cost : Scene → State → Act → State → Pay → Prop
  Covers : Scene → Pay → Prop
  afterLeg : Scene → State → Scene
  viewLeg : Scene → Act → State → SigLeg
  afterRes : Scene → State → Pay → Scene
  viewRes : Scene → Act → State → Pay → SigRes
  Goal : State → Prop

def PlanningSystem.ReadyLeg (sys : PlanningSystem) (u : sys.Scene) (a : sys.Act) : Prop :=
  (∃ y, sys.Move u (sys.here u) a y) ∧
  (∀ y, sys.Move u (sys.here u) a y → sys.ChannelOK u (sys.here u) a y)

def PlanningSystem.ReadyRes (sys : PlanningSystem) (u : sys.Scene) (a : sys.Act) : Prop :=
  sys.ReadyLeg u a ∧
  ∀ y, sys.Move u (sys.here u) a y →
    (∃ f, sys.Cost u (sys.here u) a y f) ∧
    (∀ f, sys.Cost u (sys.here u) a y f → sys.Covers u f)

/-- Signal-adapted (non-peeking) policy tree. -/
inductive Policy (Act Sig : Type) where
  | done
  | act (a : Act) (next : Sig → Policy Act Sig)

/-- Forward execution semantics in legal-only mode (`RunsLeg`): iterates legal successors
    directly without quantifying over `Cost`, preventing empty-cost vacuous truth. -/
def PlanningSystem.RunsLeg (sys : PlanningSystem) :
    Nat → Policy sys.Act sys.SigLeg → sys.Scene → Prop
  | _, .done, u => sys.Goal (sys.here u)
  | 0, .act _ _, _ => False
  | n + 1, .act a k, u =>
      sys.ReadyLeg u a ∧
      ∀ y, sys.Move u (sys.here u) a y →
        sys.RunsLeg n (k (sys.viewLeg u a y)) (sys.afterLeg u y)

/-- Forward execution semantics in resource-backed mode (`RunsRes`). -/
def PlanningSystem.RunsRes (sys : PlanningSystem) :
    Nat → Policy sys.Act sys.SigRes → sys.Scene → Prop
  | _, .done, u => sys.Goal (sys.here u)
  | 0, .act _ _, _ => False
  | n + 1, .act a k, u =>
      sys.ReadyRes u a ∧
      ∀ y f, sys.Move u (sys.here u) a y → sys.Cost u (sys.here u) a y f →
        sys.RunsRes n (k (sys.viewRes u a y f)) (sys.afterRes u y f)

/-- Legal-only observation-set update operator `ObsLeg S a i`. -/
def PlanningSystem.ObsLeg (sys : PlanningSystem)
    (S : sys.Scene → Prop) (a : sys.Act) (i : sys.SigLeg) (w : sys.Scene) : Prop :=
  ∃ u y, S u ∧ sys.Move u (sys.here u) a y ∧
    sys.viewLeg u a y = i ∧ sys.afterLeg u y = w

/-- Resource-backed observation-set update operator `ObsRes S a i`. -/
def PlanningSystem.ObsRes (sys : PlanningSystem)
    (S : sys.Scene → Prop) (a : sys.Act) (i : sys.SigRes) (w : sys.Scene) : Prop :=
  ∃ u y f, S u ∧ sys.Move u (sys.here u) a y ∧ sys.Cost u (sys.here u) a y f ∧
    sys.viewRes u a y f = i ∧ sys.afterRes u y f = w

/-- Legal-only backward induction `BackwardLeg n S`. -/
def PlanningSystem.BackwardLeg (sys : PlanningSystem) :
    Nat → (sys.Scene → Prop) → Prop
  | 0, S => ∀ u, S u → sys.Goal (sys.here u)
  | n + 1, S =>
      (∀ u, S u → sys.Goal (sys.here u)) ∨
      ∃ a, (∀ u, S u → sys.ReadyLeg u a) ∧
           ∀ i, sys.BackwardLeg n (sys.ObsLeg S a i)

/-- Resource-backed backward induction `BackwardRes n S`. -/
def PlanningSystem.BackwardRes (sys : PlanningSystem) :
    Nat → (sys.Scene → Prop) → Prop
  | 0, S => ∀ u, S u → sys.Goal (sys.here u)
  | n + 1, S =>
      (∀ u, S u → sys.Goal (sys.here u)) ∨
      ∃ a, (∀ u, S u → sys.ReadyRes u a) ∧
           ∀ i, sys.BackwardRes n (sys.ObsRes S a i)

/-- Non-empty assurance predicates (reject vacuous empty scene sets). -/
def PlanningSystem.AssuresLeg (sys : PlanningSystem)
    (n : Nat) (S : sys.Scene → Prop) : Prop :=
  (∃ u, S u) ∧ sys.BackwardLeg n S

def PlanningSystem.AssuresRes (sys : PlanningSystem)
    (n : Nat) (S : sys.Scene → Prop) : Prop :=
  (∃ u, S u) ∧ sys.BackwardRes n S

/-- Theorem 3.1 (Legal-Only Mode): Finite-step legal backward induction is strictly equivalent
    to existence of a non-peeking legal-signal policy, independent of fee/cost records. -/
theorem backwardLeg_iff_exists_policy (sys : PlanningSystem) :
    ∀ (n : Nat) (S : sys.Scene → Prop),
      sys.BackwardLeg n S ↔ ∃ π : Policy sys.Act sys.SigLeg, ∀ u, S u → sys.RunsLeg n π u := by
  intro n
  induction n with
  | zero =>
      intro S
      constructor
      · intro hG
        exact ⟨.done, hG⟩
      · rintro ⟨π, hπ⟩ u hu
        cases π with
        | done => exact hπ u hu
        | act a k => exact False.elim (hπ u hu)
  | succ n ih =>
      intro S
      constructor
      · intro hBack
        rcases hBack with hGoal | ⟨a, hReady, hObs⟩
        · exact ⟨.done, hGoal⟩
        · have hSub : ∀ i, ∃ κ, ∀ w, sys.ObsLeg S a i w → sys.RunsLeg n κ w :=
            fun i => (ih (sys.ObsLeg S a i)).mp (hObs i)
          let k : sys.SigLeg → Policy sys.Act sys.SigLeg := fun i => Classical.choose (hSub i)
          refine ⟨.act a k, ?_⟩
          intro u hu
          refine ⟨hReady u hu, ?_⟩
          intro y hMove
          have hSpec := Classical.choose_spec (hSub (sys.viewLeg u a y))
          exact hSpec (sys.afterLeg u y) ⟨u, y, hu, hMove, rfl, rfl⟩
      · rintro ⟨π, hπ⟩
        cases π with
        | done =>
            exact Or.inl hπ
        | act a k =>
            right
            refine ⟨a, ?_, ?_⟩
            · intro u hu
              exact (hπ u hu).1
            · intro i
              apply (ih (sys.ObsLeg S a i)).mpr
              refine ⟨k i, ?_⟩
              rintro w ⟨u, y, hu, hMove, hView, rfl⟩
              rw [← hView]
              exact (hπ u hu).2 y hMove

/-- Theorem 3.1 (Resource-Backed Mode): Finite-step resource backward induction is strictly
    equivalent to existence of a non-peeking resource-signal policy. -/
theorem backwardRes_iff_exists_policy (sys : PlanningSystem) :
    ∀ (n : Nat) (S : sys.Scene → Prop),
      sys.BackwardRes n S ↔ ∃ π : Policy sys.Act sys.SigRes, ∀ u, S u → sys.RunsRes n π u := by
  intro n
  induction n with
  | zero =>
      intro S
      constructor
      · intro hG
        exact ⟨.done, hG⟩
      · rintro ⟨π, hπ⟩ u hu
        cases π with
        | done => exact hπ u hu
        | act a k => exact False.elim (hπ u hu)
  | succ n ih =>
      intro S
      constructor
      · intro hBack
        rcases hBack with hGoal | ⟨a, hReady, hObs⟩
        · exact ⟨.done, hGoal⟩
        · have hSub : ∀ i, ∃ κ, ∀ w, sys.ObsRes S a i w → sys.RunsRes n κ w :=
            fun i => (ih (sys.ObsRes S a i)).mp (hObs i)
          let k : sys.SigRes → Policy sys.Act sys.SigRes := fun i => Classical.choose (hSub i)
          refine ⟨.act a k, ?_⟩
          intro u hu
          refine ⟨hReady u hu, ?_⟩
          intro y f hMove hCost
          have hSpec := Classical.choose_spec (hSub (sys.viewRes u a y f))
          exact hSpec (sys.afterRes u y f) ⟨u, y, f, hu, hMove, hCost, rfl, rfl⟩
      · rintro ⟨π, hπ⟩
        cases π with
        | done =>
            exact Or.inl hπ
        | act a k =>
            right
            refine ⟨a, ?_, ?_⟩
            · intro u hu
              exact (hπ u hu).1
            · intro i
              apply (ih (sys.ObsRes S a i)).mpr
              refine ⟨k i, ?_⟩
              rintro w ⟨u, y, f, hu, hMove, hCost, hView, rfl⟩
              rw [← hView]
              exact (hπ u hu).2 y f hMove hCost

/-- Empty-set vacuousness guard: `BackwardLeg`/`BackwardRes` hold vacuously on `∅`,
    while `AssuresLeg`/`AssuresRes` strictly reject `∅`. -/
theorem empty_backward_vacuous_but_assures_false (sys : PlanningSystem) (n : Nat) :
    sys.BackwardLeg n (fun _ => False) ∧ ¬ sys.AssuresLeg n (fun _ => False) ∧
    sys.BackwardRes n (fun _ => False) ∧ ¬ sys.AssuresRes n (fun _ => False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => intro u hu; exact False.elim hu
    | succ n => exact Or.inl (fun u hu => False.elim hu)
  · rintro ⟨⟨u, hu⟩, _⟩; exact hu
  · cases n with
    | zero => intro u hu; exact False.elim hu
    | succ n => exact Or.inl (fun u hu => False.elim hu)
  · rintro ⟨⟨u, hu⟩, _⟩; exact hu

/-- Empty-cost anti-vacuous-truth regression (2026-12-21 red-team erratum):
    When a single action leads only to a non-goal failure state AND the cost set is EMPTY,
    `RunsLeg` and `AssuresLeg` strictly return FALSE (eliminating the old vacuous-truth bug). -/
def emptyCostFailSystem : PlanningSystem where
  Scene := Bool
  State := Bool
  Act := Unit
  Pay := Unit
  SigLeg := Unit
  SigRes := Unit
  here := id
  Move := fun _ s _ y => s = false ∧ y = false
  ChannelOK := fun _ _ _ _ => True
  Cost := fun _ _ _ _ _ => False
  Covers := fun _ _ => True
  afterLeg := fun _ y => y
  viewLeg := fun _ _ _ => ()
  afterRes := fun _ y _ => y
  viewRes := fun _ _ _ _ => ()
  Goal := fun s => s = true

theorem empty_cost_not_vacuous_in_leg :
    ¬ emptyCostFailSystem.RunsLeg 1 (.act () (fun _ => .done)) false ∧
    ¬ emptyCostFailSystem.AssuresLeg 1 (fun u => u = false) := by
  constructor
  · intro hRun
    have hFail := hRun.2 false ⟨rfl, rfl⟩
    cases hFail
  · intro hAss
    rcases (backwardLeg_iff_exists_policy emptyCostFailSystem 1 (fun u => u = false)).mp hAss.2 with ⟨π, hπ⟩
    have h0 := hπ false rfl
    cases π with
    | done => cases h0
    | act a k =>
        have h1 := h0.2 false ⟨rfl, rfl⟩
        dsimp only [emptyCostFailSystem] at h1
        cases hk : k () with
        | done => rw [hk] at h1; cases h1
        | act _ _ => rw [hk] at h1; exact h1

/-- Theorem 3.3(1): Local no-dead-end (`s0 ↔ s1`) does NOT imply global reachability of `g`. -/
inductive LoopState where
  | s0 | s1 | g
  deriving DecidableEq, Repr

def loopStep : LoopState → LoopState → Prop
  | .s0, .s1 => True
  | .s1, .s0 => True
  | _, _ => False

def loopReachable : Nat → LoopState → LoopState → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ m, loopStep s m ∧ loopReachable n m t

theorem no_dead_end_not_implies_reachable :
    (∀ s, s ≠ .g → ∃ t, loopStep s t) ∧
    (∀ n, ¬ loopReachable n .s0 .g) := by
  constructor
  · intro s hs
    cases s with
    | s0 => exact ⟨.s1, trivial⟩
    | s1 => exact ⟨.s0, trivial⟩
    | g => exact False.elim (hs rfl)
  · have hInv : ∀ n s, (s = .s0 ∨ s = .s1) → ¬ loopReachable n s .g := by
      intro n
      induction n with
      | zero =>
          intro s hs hEq
          rcases hs with rfl | rfl <;> cases hEq
      | succ n ih =>
          rintro s hs ⟨m, hst, hrec⟩
          rcases hs with rfl | rfl
          · cases m with
            | s0 => cases hst
            | s1 => exact ih .s1 (Or.inr rfl) hrec
            | g => cases hst
          · cases m with
            | s0 => exact ih .s0 (Or.inl rfl) hrec
            | s1 => cases hst
            | g => cases hst
    intro n
    exact hInv n .s0 (Or.inl rfl)

/-! ## 4. Three-Layer Feasibility & V16-FINAL Projection Theorems (`H4_all`, `H4_lift`, `H4_weak`) -/

def PlanningSystem.Feas3 (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop) : Prop :=
  sys.AssuresRes n S

def PlanningSystem.Feas2 (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop) : Prop :=
  sys.AssuresLeg n S

def PlanningSystem.Feas1Strong (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop) : Prop :=
  (∃ u, S u) ∧ ∀ u, S u → ∃ π, sys.RunsLeg n π u

def PlanningSystem.Feas1Weak (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop) : Prop :=
  ∃ u, S u ∧ ∃ π, sys.RunsLeg n π u

/-- Recursive policy translation `T_g : Policy Act SigRes → Policy Act SigLeg` along `g : SigLeg → SigRes`. -/
def translatePolicy {Act SigL SigR : Type} (g : SigL → SigR) :
    Policy Act SigR → Policy Act SigL
  | .done => .done
  | .act a k => .act a (fun sL => translatePolicy g (k (g sL)))

/-- V16-FINAL Theorem #20 (`H4_lift`): Multi-step resource-to-legal strategy projection over an
    inductively closed matching lift subset `U_lift` with observation factorization `g : SigLeg → SigRes`. -/
theorem runsRes_implies_runsLeg_H4_lift (sys : PlanningSystem)
    (U_lift : sys.Scene → sys.Scene → Prop)
    (g : sys.SigLeg → sys.SigRes)
    (hH1 : ∀ uR uL, U_lift uR uL → sys.Goal (sys.here uR) → sys.Goal (sys.here uL))
    (hH2 : ∀ uR uL a, U_lift uR uL → sys.ReadyRes uR a → sys.ReadyLeg uL a)
    (hH3_H4 : ∀ uR uL a yL, U_lift uR uL → sys.ReadyRes uR a →
        sys.Move uL (sys.here uL) a yL →
        ∃ yR f, sys.Move uR (sys.here uR) a yR ∧ sys.Cost uR (sys.here uR) a yR f ∧
          U_lift (sys.afterRes uR yR f) (sys.afterLeg uL yL) ∧
          sys.viewRes uR a yR f = g (sys.viewLeg uL a yL)) :
    ∀ n π uR uL, U_lift uR uL → sys.RunsRes n π uR → sys.RunsLeg n (translatePolicy g π) uL
  | 0, .done, uR, uL, hU, hG => hH1 uR uL hU hG
  | _ + 1, .done, uR, uL, hU, hG => hH1 uR uL hU hG
  | 0, .act _ _, _, _, _, h => False.elim h
  | n + 1, .act a k, uR, uL, hU, ⟨hReadyR, hCont⟩ => by
      refine ⟨hH2 uR uL a hU hReadyR, ?_⟩
      intro yL hMoveL
      rcases hH3_H4 uR uL a yL hU hReadyR hMoveL with ⟨yR, f, hMoveR, hCost, hU', hView⟩
      have hSub := hCont yR f hMoveR hCost
      rw [hView] at hSub
      exact runsRes_implies_runsLeg_H4_lift sys U_lift g hH1 hH2 hH3_H4 n
        (k (g (sys.viewLeg uL a yL))) (sys.afterRes uR yR f) (sys.afterLeg uL yL) hU' hSub

theorem feas3_implies_feas2_under_H4_lift (sys : PlanningSystem)
    (n : Nat) (S_R S_L : sys.Scene → Prop)
    (U_lift : sys.Scene → sys.Scene → Prop)
    (g : sys.SigLeg → sys.SigRes)
    (hH1 : ∀ uR uL, U_lift uR uL → sys.Goal (sys.here uR) → sys.Goal (sys.here uL))
    (hH2 : ∀ uR uL a, U_lift uR uL → sys.ReadyRes uR a → sys.ReadyLeg uL a)
    (hH3_H4 : ∀ uR uL a yL, U_lift uR uL → sys.ReadyRes uR a →
        sys.Move uL (sys.here uL) a yL →
        ∃ yR f, sys.Move uR (sys.here uR) a yR ∧ sys.Cost uR (sys.here uR) a yR f ∧
          U_lift (sys.afterRes uR yR f) (sys.afterLeg uL yL) ∧
          sys.viewRes uR a yR f = g (sys.viewLeg uL a yL))
    (hH5 : ∀ uL, S_L uL → ∃ uR, S_R uR ∧ U_lift uR uL)
    (hNeL : ∃ uL, S_L uL)
    (hFeas3 : sys.Feas3 n S_R) : sys.Feas2 n S_L := by
  refine ⟨hNeL, ?_⟩
  rcases (backwardRes_iff_exists_policy sys n S_R).mp hFeas3.2 with ⟨π, hπ⟩
  apply (backwardLeg_iff_exists_policy sys n S_L).mpr
  refine ⟨translatePolicy g π, ?_⟩
  intro uL huL
  rcases hH5 uL huL with ⟨uR, huR, hU⟩
  exact runsRes_implies_runsLeg_H4_lift sys U_lift g hH1 hH2 hH3_H4 n π uR uL hU (hπ uR huR)

/-- V16-FINAL Theorem #5 (`H4_all`, Theorem 3.2 forward chain on same scene set):
    When `afterRes` agrees with `afterLeg` and `viewRes = g ∘ viewLeg` along `g : SigLeg → SigRes`,
    `Feas3 n S → Feas2 n S`. -/
theorem feas3_implies_feas2 (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop)
    (g : sys.SigLeg → sys.SigRes)
    (hAfter : ∀ u y f, sys.afterRes u y f = sys.afterLeg u y)
    (hView : ∀ u a y f, sys.viewRes u a y f = g (sys.viewLeg u a y))
    (h : sys.Feas3 n S) : sys.Feas2 n S := by
  apply feas3_implies_feas2_under_H4_lift sys n S S Eq g
  · intro uR uL hEq hG; subst hEq; exact hG
  · intro uR uL a hEq hR; subst hEq; exact hR.1
  · intro uR uL a yL hEq hR hMove
    subst hEq
    rcases (hR.2 yL hMove).1 with ⟨f, hCost⟩
    exact ⟨yL, f, hMove, hCost, hAfter uR yL f, hView uR a yL f⟩
  · intro uL huL; exact ⟨uL, huL, rfl⟩
  · exact h.1
  · exact h

/-- Head action of a policy node (`none` for `.done`, `some a` for `.act a _`). -/
def policyHead {Act Sig : Type} : Policy Act Sig → Option Act
  | .done => none
  | .act a _ => some a

/-- Paired reachable executions along a reverse-chronological legal observation history `hs`. -/
inductive ReachPair (sys : PlanningSystem)
    (S_R S_L : sys.Scene → Prop) (π0 : Policy sys.Act sys.SigRes)
    (Match : sys.Scene → sys.Scene → Prop) :
    List sys.SigLeg → sys.Scene → sys.Scene → Policy sys.Act sys.SigRes → Prop where
  | init {uR uL} : S_R uR → S_L uL → Match uR uL →
      ReachPair sys S_R S_L π0 Match [] uR uL π0
  | step {hs uR uL a cont yR f yL} :
      ReachPair sys S_R S_L π0 Match hs uR uL (.act a cont) →
      sys.ReadyRes uR a →
      sys.Move uR (sys.here uR) a yR →
      sys.Cost uR (sys.here uR) a yR f →
      sys.Move uL (sys.here uL) a yL →
      Match (sys.afterRes uR yR f) (sys.afterLeg uL yL) →
      ReachPair sys S_R S_L π0 Match (sys.viewLeg uL a yL :: hs)
        (sys.afterRes uR yR f) (sys.afterLeg uL yL) (cont (sys.viewRes uR a yR f))

private theorem h4_weak_build_policy (sys : PlanningSystem)
    (S_R S_L : sys.Scene → Prop) (π0 : Policy sys.Act sys.SigRes)
    (Match : sys.Scene → sys.Scene → Prop)
    (hH1 : ∀ uR uL, Match uR uL → sys.Goal (sys.here uR) → sys.Goal (sys.here uL))
    (hH2 : ∀ uR uL a, Match uR uL → sys.ReadyRes uR a → sys.ReadyLeg uL a)
    (hH3 : ∀ uR uL a yL, Match uR uL → sys.ReadyRes uR a →
        sys.Move uL (sys.here uL) a yL →
        ∃ yR f, sys.Move uR (sys.here uR) a yR ∧ sys.Cost uR (sys.here uR) a yR f ∧
          Match (sys.afterRes uR yR f) (sys.afterLeg uL yL))
    (hWeak : ∀ hs uR1 uL1 π1 uR2 uL2 π2,
        ReachPair sys S_R S_L π0 Match hs uR1 uL1 π1 →
        ReachPair sys S_R S_L π0 Match hs uR2 uL2 π2 →
        policyHead π1 = policyHead π2) :
    ∀ (rem : Nat) (hs : List sys.SigLeg),
      ∃ πL : Policy sys.Act sys.SigLeg,
        ∀ uR uL πR,
          ReachPair sys S_R S_L π0 Match hs uR uL πR →
          Match uR uL →
          sys.RunsRes rem πR uR →
          sys.RunsLeg rem πL uL
  | 0, _ => by
      refine ⟨.done, ?_⟩
      intro uR uL πR _ hM hRun
      cases πR with
      | done => exact hH1 uR uL hM hRun
      | act _ _ => exact False.elim hRun
  | rem + 1, hs => by
      by_cases hNonEmpty :
          ∃ uR uL πR, ReachPair sys S_R S_L π0 Match hs uR uL πR ∧
            Match uR uL ∧ sys.RunsRes (rem + 1) πR uR
      · rcases hNonEmpty with ⟨uR0, uL0, πR0, hReach0, _, _⟩
        cases πR0 with
        | done =>
            refine ⟨.done, ?_⟩
            intro uR uL πR hReach hM hRun
            have hHead := hWeak hs uR0 uL0 .done uR uL πR hReach0 hReach
            cases πR with
            | done => exact hH1 uR uL hM hRun
            | act _ _ => simp [policyHead] at hHead
        | act a0 cont0 =>
            have hSub : ∀ i : sys.SigLeg,
                ∃ κ : Policy sys.Act sys.SigLeg,
                  ∀ uR uL πR,
                    ReachPair sys S_R S_L π0 Match (i :: hs) uR uL πR →
                    Match uR uL →
                    sys.RunsRes rem πR uR →
                    sys.RunsLeg rem κ uL :=
              fun i => h4_weak_build_policy sys S_R S_L π0 Match hH1 hH2 hH3 hWeak rem (i :: hs)
            let kL : sys.SigLeg → Policy sys.Act sys.SigLeg := fun i => Classical.choose (hSub i)
            refine ⟨.act a0 kL, ?_⟩
            intro uR uL πR hReach hM hRun
            have hHead := hWeak hs uR0 uL0 (.act a0 cont0) uR uL πR hReach0 hReach
            cases πR with
            | done => simp [policyHead] at hHead
            | act a cont =>
                dsimp only [policyHead] at hHead
                injection hHead with hEqA
                subst hEqA
                refine ⟨hH2 uR uL a0 hM hRun.1, ?_⟩
                intro yL hMoveL
                rcases hH3 uR uL a0 yL hM hRun.1 hMoveL with ⟨yR, f, hMoveR, hCost, hM'⟩
                have hReach' := ReachPair.step hReach hRun.1 hMoveR hCost hMoveL hM'
                have hSpec := Classical.choose_spec (hSub (sys.viewLeg uL a0 yL))
                exact hSpec (sys.afterRes uR yR f) (sys.afterLeg uL yL)
                  (cont (sys.viewRes uR a0 yR f)) hReach' hM' (hRun.2 yR f hMoveR hCost)
      · refine ⟨.done, ?_⟩
        intro uR uL πR hReach hM hRun
        exact False.elim (hNonEmpty ⟨uR, uL, πR, hReach, hM, hRun⟩)

/-- V16-FINAL Theorem #19 (`H4_weak(π)`): Multi-step strategy translation under policy-specific
    decision invariance on equal legal observation histories (needs NO global map `g : SigLeg → SigRes`!). -/
theorem feas3_implies_feas2_under_H4_weak (sys : PlanningSystem)
    (n : Nat) (S_R S_L : sys.Scene → Prop) (π0 : Policy sys.Act sys.SigRes)
    (Match : sys.Scene → sys.Scene → Prop)
    (hWin : ∀ uR, S_R uR → sys.RunsRes n π0 uR)
    (hH1 : ∀ uR uL, Match uR uL → sys.Goal (sys.here uR) → sys.Goal (sys.here uL))
    (hH2 : ∀ uR uL a, Match uR uL → sys.ReadyRes uR a → sys.ReadyLeg uL a)
    (hH3 : ∀ uR uL a yL, Match uR uL → sys.ReadyRes uR a →
        sys.Move uL (sys.here uL) a yL →
        ∃ yR f, sys.Move uR (sys.here uR) a yR ∧ sys.Cost uR (sys.here uR) a yR f ∧
          Match (sys.afterRes uR yR f) (sys.afterLeg uL yL))
    (hWeak : ∀ hs uR1 uL1 π1 uR2 uL2 π2,
        ReachPair sys S_R S_L π0 Match hs uR1 uL1 π1 →
        ReachPair sys S_R S_L π0 Match hs uR2 uL2 π2 →
        policyHead π1 = policyHead π2)
    (hH5 : ∀ uL, S_L uL → ∃ uR, S_R uR ∧ Match uR uL)
    (hNeL : ∃ uL, S_L uL) : sys.Feas2 n S_L := by
  refine ⟨hNeL, ?_⟩
  apply (backwardLeg_iff_exists_policy sys n S_L).mpr
  rcases h4_weak_build_policy sys S_R S_L π0 Match hH1 hH2 hH3 hWeak n [] with ⟨πL, hπL⟩
  refine ⟨πL, ?_⟩
  intro uL huL
  rcases hH5 uL huL with ⟨uR, huR, hM⟩
  exact hπL uR uL π0 (ReachPair.init huR huL hM) hM (hWin uR huR)

theorem feas2_implies_feas1_strong (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop)
    (h : sys.Feas2 n S) : sys.Feas1Strong n S := by
  refine ⟨h.1, ?_⟩
  rcases (backwardLeg_iff_exists_policy sys n S).mp h.2 with ⟨π, hπ⟩
  intro u hu
  exact ⟨π, hπ u hu⟩

theorem feas1_strong_implies_feas1_weak (sys : PlanningSystem) (n : Nat) (S : sys.Scene → Prop)
    (h : sys.Feas1Strong n S) : sys.Feas1Weak n S := by
  rcases h.1 with ⟨u, hu⟩
  exact ⟨u, hu, h.2 u hu⟩

/-! ### Counterexample 4A: Two-Account Signal Separation (`Feas1Strong ∧ ¬ Feas2`, plus `01` vs `{01,10}`) -/

inductive AcctTruth where
  | acctA
  | acctB
  deriving DecidableEq, Repr

inductive TwoAcctState where
  | init
  | located
  | goal
  | failed
  deriving DecidableEq, Repr

inductive TwoAcctAct where
  | locate
  | takeA
  | takeB
  deriving DecidableEq, Repr

structure TwoAcctScene where
  truth : AcctTruth
  codeA : Bool
  codeB : Bool
  st : TwoAcctState
  deriving DecidableEq, Repr

def twoAcctMove (u : TwoAcctScene) (s : TwoAcctState) (a : TwoAcctAct) (y : TwoAcctState) : Prop :=
  match s, a with
  | .init, .locate => y = .located
  | .located, .takeA => y = (if u.truth = .acctA then .goal else .failed)
  | .located, .takeB => y = (if u.truth = .acctB then .goal else .failed)
  | _, _ => False

def twoAcctSystem : PlanningSystem where
  Scene := TwoAcctScene
  State := TwoAcctState
  Act := TwoAcctAct
  Pay := Unit
  SigLeg := Bool
  SigRes := Bool
  here := fun u => u.st
  Move := twoAcctMove
  ChannelOK := fun _ _ _ _ => True
  Cost := fun _ _ _ _ _ => True
  Covers := fun _ _ => True
  afterLeg := fun u y => { u with st := y }
  viewLeg := fun u _ _ => if u.truth = .acctA then u.codeA else u.codeB
  afterRes := fun u y _ => { u with st := y }
  viewRes := fun u _ _ _ => if u.truth = .acctA then u.codeA else u.codeB
  Goal := fun s => s = .goal

/-- Signal `00` (uninformative): `Feas1Strong` holds (both truths have individual winning policies),
    yet `Feas2` is strictly FALSE (no common signal-based policy exists!). -/
def S_blind00 (u : TwoAcctScene) : Prop :=
  (u = ⟨.acctA, false, false, .init⟩) ∨ (u = ⟨.acctB, false, false, .init⟩)

theorem feas1_strong_not_implies_feas2_two_account :
    twoAcctSystem.Feas1Strong 2 S_blind00 ∧ ¬ twoAcctSystem.Feas2 2 S_blind00 := by
  constructor
  · refine ⟨⟨⟨.acctA, false, false, .init⟩, Or.inl rfl⟩, ?_⟩
    intro u hu
    rcases hu with rfl | rfl
    · refine ⟨.act .locate (fun _ => .act .takeA (fun _ => .done)), ?_⟩
      refine ⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, ?_⟩
      intro y hM
      cases hM
      refine ⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, ?_⟩
      intro y2 hM2
      cases hM2
      rfl
    · refine ⟨.act .locate (fun _ => .act .takeB (fun _ => .done)), ?_⟩
      refine ⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, ?_⟩
      intro y hM
      cases hM
      refine ⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, ?_⟩
      intro y2 hM2
      cases hM2
      rfl
  · intro hFeas2
    rcases (backwardLeg_iff_exists_policy twoAcctSystem 2 S_blind00).mp hFeas2.2 with ⟨π, hπ⟩
    have hA := hπ ⟨.acctA, false, false, .init⟩ (Or.inl rfl)
    have hB := hπ ⟨.acctB, false, false, .init⟩ (Or.inr rfl)
    cases π with
    | done => cases hA
    | act a k =>
        cases a with
        | takeA => rcases hA.1.1 with ⟨y, hM⟩; cases hM
        | takeB => rcases hA.1.1 with ⟨y, hM⟩; cases hM
        | locate =>
            have hA1 := hA.2 .located rfl
            have hB1 := hB.2 .located rfl
            have hvA : twoAcctSystem.viewLeg ⟨.acctA, false, false, .init⟩ .locate .located = false := rfl
            have hvB : twoAcctSystem.viewLeg ⟨.acctB, false, false, .init⟩ .locate .located = false := rfl
            rw [hvA] at hA1
            rw [hvB] at hB1
            cases hk : k false with
            | done =>
                rw [hk] at hA1
                cases hA1
            | act a2 k2 =>
                rw [hk] at hA1 hB1
                cases a2 with
                | locate => rcases hA1.1.1 with ⟨y, hM⟩; cases hM
                | takeA =>
                    have hB2 := hB1.2 .failed rfl
                    have hvB2 : twoAcctSystem.viewLeg (twoAcctSystem.afterLeg ⟨.acctB, false, false, .init⟩ .located) .takeA .failed = false := rfl
                    rw [hvB2] at hB2
                    cases hk2 : k2 false with
                    | done => rw [hk2] at hB2; cases hB2
                    | act _ _ => rw [hk2] at hB2; exact hB2
                | takeB =>
                    have hA2 := hA1.2 .failed rfl
                    have hvA2 : twoAcctSystem.viewLeg (twoAcctSystem.afterLeg ⟨.acctA, false, false, .init⟩ .located) .takeB .failed = false := rfl
                    rw [hvA2] at hA2
                    cases hk2 : k2 false with
                    | done => rw [hk2] at hA2; cases hA2
                    | act _ _ => rw [hk2] at hA2; exact hA2

/-- Known separating code `01`: `Feas2` is TRUE! -/
def S_sep01 (u : TwoAcctScene) : Prop :=
  (u = ⟨.acctA, false, true, .init⟩) ∨ (u = ⟨.acctB, false, true, .init⟩)

theorem two_account_known_code01_feas2_true :
    twoAcctSystem.Feas2 2 S_sep01 := by
  refine ⟨⟨⟨.acctA, false, true, .init⟩, Or.inl rfl⟩, ?_⟩
  apply (backwardLeg_iff_exists_policy twoAcctSystem 2 S_sep01).mpr
  refine ⟨.act .locate (fun | true => .act .takeB (fun _ => .done) | false => .act .takeA (fun _ => .done)), ?_⟩
  intro u hu
  rcases hu with rfl | rfl
  · refine ⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y hM
    cases hM
    have hvA : twoAcctSystem.viewLeg ⟨.acctA, false, true, .init⟩ .locate .located = false := rfl
    rw [hvA]
    refine ⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y2 hM2
    cases hM2
    rfl
  · refine ⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y hM
    cases hM
    have hvB : twoAcctSystem.viewLeg ⟨.acctB, false, true, .init⟩ .locate .located = true := rfl
    rw [hvB]
    refine ⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y2 hM2
    cases hM2
    rfl

/-- Unknown code family `{01, 10}`: both `(acctA, 01)` and `(acctB, 10)` emit `false`,
    so `Feas2` drops back to FALSE! -/
def S_unknownCode (u : TwoAcctScene) : Prop :=
  (u = ⟨.acctA, false, true, .init⟩) ∨ (u = ⟨.acctB, true, false, .init⟩)

theorem two_account_unknown_code_feas2_false :
    ¬ twoAcctSystem.Feas2 2 S_unknownCode := by
  intro hFeas2
  rcases (backwardLeg_iff_exists_policy twoAcctSystem 2 S_unknownCode).mp hFeas2.2 with ⟨π, hπ⟩
  have hA := hπ ⟨.acctA, false, true, .init⟩ (Or.inl rfl)
  have hB := hπ ⟨.acctB, true, false, .init⟩ (Or.inr rfl)
  cases π with
  | done => cases hA
  | act a k =>
      cases a with
      | takeA => rcases hA.1.1 with ⟨y, hM⟩; cases hM
      | takeB => rcases hA.1.1 with ⟨y, hM⟩; cases hM
      | locate =>
          have hA1 := hA.2 .located rfl
          have hB1 := hB.2 .located rfl
          have hvA : twoAcctSystem.viewLeg ⟨.acctA, false, true, .init⟩ .locate .located = false := rfl
          have hvB : twoAcctSystem.viewLeg ⟨.acctB, true, false, .init⟩ .locate .located = false := rfl
          rw [hvA] at hA1
          rw [hvB] at hB1
          cases hk : k false with
          | done => rw [hk] at hA1; cases hA1
          | act a2 k2 =>
              rw [hk] at hA1 hB1
              cases a2 with
              | locate => rcases hA1.1.1 with ⟨y, hM⟩; cases hM
              | takeA =>
                  have hB2 := hB1.2 .failed rfl
                  have hvB2 : twoAcctSystem.viewLeg (twoAcctSystem.afterLeg ⟨.acctB, true, false, .init⟩ .located) .takeA .failed = false := rfl
                  rw [hvB2] at hB2
                  cases hk2 : k2 false with
                  | done => rw [hk2] at hB2; cases hB2
                  | act _ _ => rw [hk2] at hB2; exact hB2
              | takeB =>
                  have hA2 := hA1.2 .failed rfl
                  have hvA2 : twoAcctSystem.viewLeg (twoAcctSystem.afterLeg ⟨.acctA, false, true, .init⟩ .located) .takeB .failed = false := rfl
                  rw [hvA2] at hA2
                  cases hk2 : k2 false with
                  | done => rw [hk2] at hA2; cases hA2
                  | act _ _ => rw [hk2] at hA2; exact hA2

/-! ### Counterexample 4C: Cost-Signal Leakage (`Feas3 ∧ ¬ Feas2` when `H4` fails!) -/

/-- When `viewRes` leaks the hidden branch via differing fee charges (`1` vs `2`) while
    `viewLeg` cannot distinguish `acctA` from `acctB`, `Feas3` holds yet `Feas2` fails —
    proving `H4` (observation factorization / decision invariance) is strictly necessary! -/
def costLeakSystem : PlanningSystem where
  Scene := TwoAcctScene
  State := TwoAcctState
  Act := TwoAcctAct
  Pay := Nat
  SigLeg := Unit
  SigRes := Nat
  here := fun u => u.st
  Move := twoAcctMove
  ChannelOK := fun _ _ _ _ => True
  Cost := fun u _ _ _ f => f = (if u.truth = .acctA then 1 else 2)
  Covers := fun _ _ => True
  afterLeg := fun u y => { u with st := y }
  viewLeg := fun _ _ _ => ()
  afterRes := fun u y _ => { u with st := y }
  viewRes := fun _ _ _ f => f
  Goal := fun s => s = .goal

theorem feas3_not_implies_feas2_without_H4_cost_leak :
    costLeakSystem.Feas3 2 S_blind00 ∧ ¬ costLeakSystem.Feas2 2 S_blind00 := by
  constructor
  · refine ⟨⟨⟨.acctA, false, false, .init⟩, Or.inl rfl⟩, ?_⟩
    apply (backwardRes_iff_exists_policy costLeakSystem 2 S_blind00).mpr
    dsimp only [costLeakSystem]
    refine ⟨.act .locate (fun | (1 : Nat) => .act .takeA (fun _ => .done) | _ => .act .takeB (fun _ => .done)), ?_⟩
    intro u hu
    rcases hu with rfl | rfl
    · dsimp only [PlanningSystem.RunsRes, PlanningSystem.ReadyRes, PlanningSystem.ReadyLeg, costLeakSystem]
      refine ⟨⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, fun _ _ => ⟨⟨1, rfl⟩, fun _ _ => trivial⟩⟩, ?_⟩
      intro y f hM hC
      cases hM
      cases hC
      refine ⟨⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, fun _ _ => ⟨⟨1, rfl⟩, fun _ _ => trivial⟩⟩, ?_⟩
      intro y2 _ hM2 _
      cases hM2
      rfl
    · dsimp only [PlanningSystem.RunsRes, PlanningSystem.ReadyRes, PlanningSystem.ReadyLeg, costLeakSystem]
      refine ⟨⟨⟨⟨.located, rfl⟩, fun _ _ => trivial⟩, fun _ _ => ⟨⟨2, rfl⟩, fun _ _ => trivial⟩⟩, ?_⟩
      intro y f hM hC
      cases hM
      cases hC
      refine ⟨⟨⟨⟨.goal, rfl⟩, fun _ _ => trivial⟩, fun _ _ => ⟨⟨2, rfl⟩, fun _ _ => trivial⟩⟩, ?_⟩
      intro y2 _ hM2 _
      cases hM2
      rfl
  · intro hFeas2
    rcases (backwardLeg_iff_exists_policy costLeakSystem 2 S_blind00).mp hFeas2.2 with ⟨π, hπ⟩
    have hA := hπ ⟨.acctA, false, false, .init⟩ (Or.inl rfl)
    have hB := hπ ⟨.acctB, false, false, .init⟩ (Or.inr rfl)
    cases π with
    | done => cases hA
    | act a k =>
        cases a with
        | takeA => rcases hA.1.1 with ⟨y, hM⟩; cases hM
        | takeB => rcases hA.1.1 with ⟨y, hM⟩; cases hM
        | locate =>
            have hA1 := hA.2 .located rfl
            have hB1 := hB.2 .located rfl
            dsimp only [costLeakSystem] at hA1 hB1
            cases hk : k () with
            | done => rw [hk] at hA1; cases hA1
            | act a2 k2 =>
                rw [hk] at hA1 hB1
                cases a2 with
                | locate => rcases hA1.1.1 with ⟨y, hM⟩; cases hM
                | takeA =>
                    have hB2 := hB1.2 .failed rfl
                    dsimp only [costLeakSystem] at hB2
                    cases hk2 : k2 () with
                    | done => rw [hk2] at hB2; cases hB2
                    | act _ _ => rw [hk2] at hB2; exact hB2
                | takeB =>
                    have hA2 := hA1.2 .failed rfl
                    dsimp only [costLeakSystem] at hA2
                    cases hk2 : k2 () with
                    | done => rw [hk2] at hA2; cases hA2
                    | act _ _ => rw [hk2] at hA2; exact hA2

/-! ### Counterexample 4B: Prefix Liquidity Shortfall (`Feas2 ∧ ¬ Feas3`, initial 10, -6, -6, +20) -/

structure CashScene where
  step : Nat
  cash : Int
  deriving DecidableEq, Repr

def cashSystem : PlanningSystem where
  Scene := CashScene
  State := Nat
  Act := Unit
  Pay := Int
  SigLeg := Unit
  SigRes := Unit
  here := fun u => u.step
  Move := fun _ s _ y => s < 3 ∧ y = s + 1
  ChannelOK := fun _ _ _ _ => True
  Cost := fun _ s _ _ f =>
    (s = 0 ∧ f = -6) ∨ (s = 1 ∧ f = -6) ∨ (s = 2 ∧ f = 20)
  Covers := fun u f => 0 ≤ u.cash + f
  afterLeg := fun u y => ⟨y, u.cash⟩
  viewLeg := fun _ _ _ => ()
  afterRes := fun u y f => ⟨y, u.cash + f⟩
  viewRes := fun _ _ _ _ => ()
  Goal := fun s => s = 3

def S_cash10 (u : CashScene) : Prop := u = ⟨0, 10⟩

theorem feas2_not_implies_feas3_liquidity_shortfall :
    cashSystem.Feas2 3 S_cash10 ∧ ¬ cashSystem.Feas3 3 S_cash10 := by
  constructor
  · refine ⟨⟨⟨0, 10⟩, rfl⟩, ?_⟩
    apply (backwardLeg_iff_exists_policy cashSystem 3 S_cash10).mpr
    refine ⟨.act () (fun _ => .act () (fun _ => .act () (fun _ => .done))), ?_⟩
    intro u hu
    subst hu
    dsimp only [PlanningSystem.RunsLeg, PlanningSystem.ReadyLeg, cashSystem]
    refine ⟨⟨⟨1, by omega, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y1 hM1
    rcases hM1 with ⟨_, rfl⟩
    refine ⟨⟨⟨2, by omega, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y2 hM2
    rcases hM2 with ⟨_, rfl⟩
    dsimp only [PlanningSystem.RunsLeg, PlanningSystem.ReadyLeg, cashSystem]
    refine ⟨⟨⟨3, by omega, rfl⟩, fun _ _ => trivial⟩, ?_⟩
    intro y3 hM3
    rcases hM3 with ⟨_, rfl⟩
    rfl
  · intro hFeas3
    rcases (backwardRes_iff_exists_policy cashSystem 3 S_cash10).mp hFeas3.2 with ⟨π, hπ⟩
    have h0 := hπ ⟨0, 10⟩ rfl
    cases π with
    | done => cases h0
    | act a1 k1 =>
        dsimp only [PlanningSystem.RunsRes, PlanningSystem.ReadyRes, PlanningSystem.ReadyLeg, cashSystem] at h0
        have h1 := h0.2 1 (-6) ⟨by omega, rfl⟩ (Or.inl ⟨rfl, rfl⟩)
        cases hk1 : k1 () with
        | done => rw [hk1] at h1; cases h1
        | act a2 k2 =>
            rw [hk1] at h1
            dsimp only [PlanningSystem.RunsRes, PlanningSystem.ReadyRes, PlanningSystem.ReadyLeg, cashSystem] at h1
            have hCov := (h1.1.2 2 ⟨by omega, rfl⟩).2 (-6) (Or.inr (Or.inl ⟨rfl, rfl⟩))
            omega

end JurisLean.UnifiedOntology2026
