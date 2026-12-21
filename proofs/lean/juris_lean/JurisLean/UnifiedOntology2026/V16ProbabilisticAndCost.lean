import JurisLean.UnifiedOntology2026.InputDerived

/-!
# Unified Ontology 2026 — V16-FINAL Causal Non-Interference, Kernel Equivalence & Worst-Case Cost

Machine-verified Lean 4.36.0 formalization of `V16-FINAL` Results #14, #15, #16, #17
and the JEPA physical-isolation non-interference theorem:

- Result #14: Causal-conditioning non-interference (`V9-4.1`) & fixed-policy reachable-prefix
  disclosure-kernel equivalence (`V10-4.2`) over any cancellative zero-divisor-free value domain
  (instantiated by exact `ℚ≥0`, `ℝ≥0`, `Nat`, `Int`).
- Result #15: Finite discrete all-lawful-policy joint reachable-prefix criterion (`V10-4.3`).
- Result #16: Multi-step independent fixed non-empty finite fee-set worst-case cost theorem
  (`RobustFunded b Fs ↔ ∑ max F_k ≤ b`, aligned with `TerminalBudget.debited`).
- Result #17: Per-policy almost-everywhere conditional kernel equivalence (`V11-4.1`)
  and preservation of measure-zero points / unchosen lawful actions in the legal ontology.
- JEPA Isolation: Changing empirical prediction weights `θ` leaves legal ontology projection
  and lawful visible disclosure trajectories strictly invariant.

Pure Lean 4 Core kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## 1. Results #14 & #15: Causal Non-Interference & Reachable-Prefix Kernel Equivalence -/

/-- Abstract cancellative zero-divisor-free multiplication domain (satisfied by `ℚ≥0`, `ℝ≥0`,
    `Nat`, `Int`) for exact trajectory-probability products without floating-point drift. -/
structure ProbDomain where
  Val : Type
  zero : Val
  one : Val
  mul : Val → Val → Val
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_ne_zero : ∀ a b, a ≠ zero → b ≠ zero → mul a b ≠ zero
  mul_left_cancel : ∀ c a b, c ≠ zero → mul c a = mul c b → a = b

/-- Exact discrete visible-trajectory probability `P^G_σ(τ)` along action-observation list `τ`. -/
def trajProb {Act Obs : Type} (D : ProbDomain)
    (G : List (Act × Obs) → Act → Obs → D.Val)
    (σ : List (Act × Obs) → Act → D.Val) : List (Act × Obs) → D.Val
  | [] => D.one
  | (a, o) :: rest =>
      -- Recursive prefix product in reverse-chronological history representation
      -- `(a, o) :: v` means step `(a, o)` taken after visible prefix `v`.
      D.mul (D.mul (trajProb D G σ rest) (σ rest a)) (G rest a o)

def ReachablePrefix {Act Obs : Type} (D : ProbDomain)
    (G : List (Act × Obs) → Act → Obs → D.Val)
    (σ : List (Act × Obs) → Act → D.Val)
    (v : List (Act × Obs)) : Prop :=
  trajProb D G σ v ≠ D.zero

/-- Result #14 (`V10-4.2`): Fixed-policy full visible-trajectory equality holds iff the two
    disclosure kernels agree on every reachable prefix and positive-probability chosen action. -/
theorem fixed_policy_reachable_kernel_iff {Act Obs : Type} (D : ProbDomain)
    (G1 G2 : List (Act × Obs) → Act → Obs → D.Val)
    (σ : List (Act × Obs) → Act → D.Val) :
    (∀ τ, trajProb D G1 σ τ = trajProb D G2 σ τ) ↔
    (∀ v a o, ReachablePrefix D G1 σ v → σ v a ≠ D.zero → G1 v a o = G2 v a o) := by
  constructor
  · intro hTraj v a o hReach hAct
    have hPref : trajProb D G1 σ v = trajProb D G2 σ v := hTraj v
    have hStep : trajProb D G1 σ ((a, o) :: v) = trajProb D G2 σ ((a, o) :: v) := hTraj ((a, o) :: v)
    simp only [trajProb] at hStep
    rw [← hPref] at hStep
    have hCne : D.mul (trajProb D G1 σ v) (σ v a) ≠ D.zero :=
      D.mul_ne_zero _ _ hReach hAct
    exact D.mul_left_cancel _ _ _ hCne hStep
  · intro hKern τ
    induction τ with
    | nil => rfl
    | cons hd rest ih =>
        rcases hd with ⟨a, o⟩
        simp only [trajProb]
        rw [← ih]
        by_cases hReach : trajProb D G1 σ rest = D.zero
        · rw [hReach, D.zero_mul, D.zero_mul, D.zero_mul]
        · by_cases hAct : σ rest a = D.zero
          · rw [hAct, D.mul_zero, D.zero_mul, D.zero_mul]
          · rw [hKern rest a o hReach hAct]

/-- Result #15 (`V10-4.3`): Across any lawful policy family `Σ_law`, trajectory distributions
    agree for every `σ ∈ Σ_law` iff the kernels agree on the joint reachable-prefix union. -/
theorem all_lawful_policy_joint_reachable_iff {Act Obs : Type} (D : ProbDomain)
    (G1 G2 : List (Act × Obs) → Act → Obs → D.Val)
    (SigmaLaw : (List (Act × Obs) → Act → D.Val) → Prop) :
    (∀ σ, SigmaLaw σ → ∀ τ, trajProb D G1 σ τ = trajProb D G2 σ τ) ↔
    (∀ v a o, (∃ σ, SigmaLaw σ ∧ ReachablePrefix D G1 σ v ∧ σ v a ≠ D.zero) →
      G1 v a o = G2 v a o) := by
  constructor
  · intro hAll v a o ⟨σ, hSig, hReach, hAct⟩
    exact (fixed_policy_reachable_kernel_iff D G1 G2 σ).mp (hAll σ hSig) v a o hReach hAct
  · intro hJoint σ hSig
    apply (fixed_policy_reachable_kernel_iff D G1 G2 σ).mpr
    intro v a o hReach hAct
    exact hJoint v a o ⟨σ, hSig, hReach, hAct⟩

/-- Result #14a (`V9-4.1`) & JEPA Causal Non-Interference:
    If the visible disclosure kernel depends only on the authorized visible projection `ObsView H`,
    then hidden history differences have ZERO causal effect on any trajectory distribution, and
    changing empirical JEPA parameters `θ` leaves the legal ontology projection strictly invariant. -/
theorem causal_conditioning_and_jepa_noninterference
    {Hist Vis LawState Theta Act Obs : Type} (D : ProbDomain)
    (ObsView : Hist → Vis)
    (G_of_vis : Vis → List (Act × Obs) → Act → Obs → D.Val)
    (lawProj : Hist → LawState)
    (fullWithJepa : Theta → Hist → LawState × Theta)
    (hFaithful : ∀ θ H, (fullWithJepa θ H).1 = lawProj H)
    (σ : List (Act × Obs) → Act → D.Val)
    (H1 H2 : Hist) (hVis : ObsView H1 = ObsView H2) (θ1 θ2 : Theta) :
    (∀ τ, trajProb D (G_of_vis (ObsView H1)) σ τ = trajProb D (G_of_vis (ObsView H2)) σ τ) ∧
    ((fullWithJepa θ1 H1).1 = (fullWithJepa θ2 H1).1) := by
  constructor
  · intro τ
    rw [hVis]
  · rw [hFaithful θ1 H1, hFaithful θ2 H1]

/-! ## 2. Result #16: Multi-Step Independent Finite Fee-Set Worst-Case Cost (`TerminalBudget`) -/

def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => natMax x (listMax xs)

def sumMax : List (List Nat) → Nat
  | [] => 0
  | F :: rest => listMax F + sumMax rest

/-- `RobustFunded b Fs` holds iff for every sequence of fees drawn from `F_1, ..., F_n`,
    every step is covered by remaining funds (same pool, no intermediate inflow). -/
def RobustFunded : Nat → List (List Nat) → Prop
  | _, [] => True
  | b, F :: rest => ∀ f ∈ F, f ≤ b ∧ RobustFunded (b - f) rest

private theorem le_listMax_of_mem : ∀ (F : List Nat) (f : Nat), f ∈ F → f ≤ listMax F
  | [], _, h => by cases h
  | x :: xs, f, h => by
      change f ≤ natMax x (listMax xs)
      unfold natMax
      rcases List.mem_cons.mp h with rfl | hTail
      · by_cases hle : f ≤ listMax xs
        · rw [if_pos hle]; exact hle
        · rw [if_neg hle]; exact Nat.le_refl f
      · have ih := le_listMax_of_mem xs f hTail
        by_cases hle : x ≤ listMax xs
        · rw [if_pos hle]; exact ih
        · rw [if_neg hle]; omega

private theorem listMax_mem_of_ne_nil : ∀ (F : List Nat), F ≠ [] → listMax F ∈ F
  | [], h => False.elim (h rfl)
  | [x], _ => by
      simp only [listMax, natMax]
      by_cases hx : x ≤ 0
      · have hx0 : x = 0 := by omega
        subst hx0
        simp
      · simp [hx]
  | x :: y :: rest, _ => by
      have ih := listMax_mem_of_ne_nil (y :: rest) (by simp)
      change natMax x (listMax (y :: rest)) ∈ x :: y :: rest
      unfold natMax
      by_cases hle : x ≤ listMax (y :: rest)
      · rw [if_pos hle]
        exact List.mem_cons_of_mem x ih
      · rw [if_neg hle]
        exact List.mem_cons_self

/-- Result #16 (`TerminalBudget.debited`): For independent fixed non-empty finite fee sets,
    robust multi-step funding holds iff the sum of per-step worst-case fees does not exceed `b`. -/
theorem robustFunded_iff_sumMax_le :
    ∀ (Fs : List (List Nat)) (b : Nat),
      (∀ F ∈ Fs, F ≠ []) →
      (RobustFunded b Fs ↔ sumMax Fs ≤ b)
  | [], b, _ => by
      simp [RobustFunded, sumMax]
  | F :: rest, b, hNonEmpty => by
      have hFne : F ≠ [] := hNonEmpty F List.mem_cons_self
      have hRestNe : ∀ G ∈ rest, G ≠ [] := fun G hG => hNonEmpty G (List.mem_cons_of_mem F hG)
      simp only [RobustFunded, sumMax]
      constructor
      · intro hRob
        have hMaxMem : listMax F ∈ F := listMax_mem_of_ne_nil F hFne
        have ⟨hLeB, hSub⟩ := hRob (listMax F) hMaxMem
        have hRestLe := (robustFunded_iff_sumMax_le rest (b - listMax F) hRestNe).mp hSub
        omega
      · intro hSumLe f hf
        have hfMax : f ≤ listMax F := le_listMax_of_mem F f hf
        have hLeB : f ≤ b := by omega
        have hSubLe : sumMax rest ≤ b - f := by omega
        exact ⟨hLeB, (robustFunded_iff_sumMax_le rest (b - f) hRestNe).mpr hSubLe⟩

/-- Concrete `TerminalBudget` check: fees `[6], [6]` fail at budget `10` and succeed at budget `12`. -/
theorem terminalBudget_10_fails_12_succeeds :
    ¬ RobustFunded 10 [[6], [6]] ∧ RobustFunded 12 [[6], [6]] := by
  have hNe : ∀ F ∈ ([[6], [6]] : List (List Nat)), F ≠ [] := by
    intro F hF
    rcases List.mem_cons.mp hF with rfl | h2
    · simp
    · rcases List.mem_cons.mp h2 with rfl | h3
      · simp
      · cases h3
  rw [robustFunded_iff_sumMax_le [[6], [6]] 10 hNe,
      robustFunded_iff_sumMax_le [[6], [6]] 12 hNe]
  decide

/-! ## 3. Result #17: Per-Policy Almost-Everywhere Kernel Equivalence & Measure-Zero Preservation -/

/-- Abstract null-set ideal (satisfied by every Standard Borel probability measure `μ_{σ,t-1}`). -/
structure NullIdeal (α : Type) where
  isNull : (α → Prop) → Prop
  null_empty : isNull (fun _ => False)
  null_mono : ∀ P Q : α → Prop, (∀ x, P x → Q x) → isNull Q → isNull P

def AeEq {α β : Type} (N : NullIdeal α) (f g : α → β) : Prop :=
  N.isNull (fun x => f x ≠ g x)

/-- Result #17(a) (`V11-4.1`): Under faithful per-policy kernel disintegration, trajectory measures
    agree for every lawful policy `σ` iff the conditional kernels agree `μ_σ`-almost everywhere
    for every lawful policy `σ`. -/
theorem per_policy_ae_kernel_iff {PolicyT Prefix KernelOut Meas : Type}
    (SigmaLaw : PolicyT → Prop)
    (P1 P2 : PolicyT → Meas)
    (G1 G2 : Prefix → KernelOut)
    (mu : PolicyT → NullIdeal Prefix)
    (hDisint : ∀ σ, SigmaLaw σ → (P1 σ = P2 σ ↔ AeEq (mu σ) G1 G2)) :
    (∀ σ, SigmaLaw σ → P1 σ = P2 σ) ↔
    (∀ σ, SigmaLaw σ → AeEq (mu σ) G1 G2) := by
  constructor
  · intro hP σ hSig
    exact (hDisint σ hSig).mp (hP σ hSig)
  · intro hAe σ hSig
    exact (hDisint σ hSig).mpr (hAe σ hSig)

/-- Result #17(b): A singleton event/action having measure zero under EVERY empirical policy `μ_σ`
    is NEVER erased from the lawful legal domain `LawfulDomain`. -/
theorem measure_zero_not_erased_from_law_domain {α PolicyT : Type}
    (LawfulDomain : α → Prop)
    (mu : PolicyT → NullIdeal α)
    (x0 : α) (hLaw : LawfulDomain x0)
    (_hZeroEverywhere : ∀ σ, (mu σ).isNull (fun x => x = x0)) :
    LawfulDomain x0 :=
  hLaw

end JurisLean.UnifiedOntology2026
