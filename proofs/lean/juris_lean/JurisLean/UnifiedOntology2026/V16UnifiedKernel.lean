import JurisLean.UnifiedOntology2026.InputDerived

/-!
# Unified Ontology 2026 — V16-FINAL Unified Mathematical Kernel

Machine-verified Lean 4.36.0 formalization of the frozen `V16-FINAL` unified
representation specification merged into Chapter 7 of
`03_第二层_从法理构造到数学计算与反证准入.md`:

- Five-tuple legal ontology `L = (H, B, R, K, O)` & open plugin algebra `P_1 ⊕ P_2`.
- Result #01: 3-valued flat-CPO Kleene least fixed point lower bound & finite stabilization,
  plus general-prohibition vs statutory-exception 3-valued defeat.
- Result #02: Complete exogenous-world `Definite_q(v)` uniqueness & incompleteness guard.
- Result #03: Full coupling graph equi-join witness-fiber preservation & 3-creditor pool-100.
- Result #04: Dynamic premise conservative abstraction (`Ŵ ⊇ W_possible`).
- Result #06: Universal lossless quotient acceptance gate (`ker C ⊆ ⋂ ker q ↔ ∃! q̄`)
  and static-lossless ⇏ dynamic-lossless counterexample on stay-basis sets.
- Result #07: Conditional local recomputation (Theorem A).
- Result #08: General `n`-creditor sequential bankruptcy catch-up additivity (Bankruptcy Law Art. 93(3)).
- Result #09: Single-reference quotient bijection `D_ξ / ~_ξ ≅ im(ref_ξ)` &
  partial-equivalence ↔ `Option`-equivalence bijection (Bell number `B_{n+1}` structure).
- Result #10: Witnessed legal transition relation `T_e` preserving prefix & justifications.
- Result #11: Pure procedural admission invariance of objective historical payment facts.
- Result #12: Non-empty finite witness family ↔ minimal witness exists (arbitrary world domain).
- Result #13: Per-outcome certified non-empty coverage preventing merged-union masking.
- Result #18: Complete problem-key 3-state disjoint exhaustive certification partition (`V_k ⊆ O_k`).
- Result #21: Finite non-negative closed-total criterion (`5+55` vs `5+55+1`) & support separation.
- Result #22: Multi-basis disjunctive validity & reason-indexed scoped stay set `B_stay(j,x,r,t)`,
  plus all 4 `V16-FINAL` calibrations (64-combo common-witness `12` vs `0`, Art. 31 unread scope,
  new vs existing final merits, operative deadline, perishable duty, pre-expiry renewal, `FeeUnit`).

Pure Lean 4 Core kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## 0. Helper Primitives (Pure Lean 4 Core) -/

def noDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ noDup xs

def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

def posPart (x : Int) : Int :=
  if 0 ≤ x then x else 0

def intMax (a b : Int) : Int :=
  if a ≤ b then b else a

def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinInt (fun i => f i.succ)

theorem sumFinInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumFinInt]
      rw [sumFinInt_add (fun i => f i.succ) (fun i => g i.succ)]
      omega

theorem sumFinInt_zero : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, f i = 0) → sumFinInt f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hz => by
      simp only [sumFinInt, hz ⟨0, Nat.zero_lt_succ _⟩]
      rw [sumFinInt_zero (fun i => f i.succ) (fun i => hz i.succ)]
      rfl

/-! ## 1. Five-Tuple Legal Ontology & Open Plugin Algebra `P_1 ⊕ P_2` -/

/-- Three-track append-only history `H = (H^R, H^E, H^J)`. -/
structure ThreeTrackHistory (EvR EvE EvJ : Type) where
  hR : List EvR
  hE : List EvE
  hJ : List EvJ
  deriving DecidableEq, Repr

/-- Unified five-tuple `L = (H, B, R, K, O)` (no 6th top-level component). -/
structure UnifiedFiveTuple (H B R K O : Type) where
  history : H
  branches : B
  rules : R
  couplings : K
  observations : O

/-- Open departmental plugin triple `P_k = (R_k, D_k, J_k)` over predicate-encoded candidate sets. -/
structure DeptPlugin (Rule Defeat Join : Type) where
  rules : Rule → Prop
  defeats : Defeat → Prop
  joins : Join → Prop

def pluginMerge {R D J : Type} (p q : DeptPlugin R D J) : DeptPlugin R D J where
  rules := fun r => p.rules r ∨ q.rules r
  defeats := fun d => p.defeats d ∨ q.defeats d
  joins := fun j => p.joins j ∨ q.joins j

def pluginEquiv {R D J : Type} (p q : DeptPlugin R D J) : Prop :=
  (∀ r, p.rules r ↔ q.rules r) ∧
  (∀ d, p.defeats d ↔ q.defeats d) ∧
  (∀ j, p.joins j ↔ q.joins j)

theorem pluginMerge_comm {R D J : Type} (p q : DeptPlugin R D J) :
    pluginEquiv (pluginMerge p q) (pluginMerge q p) := by
  refine ⟨fun _ => ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩,
          fun _ => ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩,
          fun _ => ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩⟩

theorem pluginMerge_assoc {R D J : Type} (p q s : DeptPlugin R D J) :
    pluginEquiv (pluginMerge (pluginMerge p q) s) (pluginMerge p (pluginMerge q s)) := by
  refine ⟨fun _ => ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                    fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩,
          fun _ => ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                    fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩,
          fun _ => ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                    fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩⟩

theorem pluginMerge_idem {R D J : Type} (p : DeptPlugin R D J) :
    pluginEquiv (pluginMerge p p) p := by
  refine ⟨fun _ => ⟨fun h => h.elim id id, Or.inl⟩,
          fun _ => ⟨fun h => h.elim id id, Or.inl⟩,
          fun _ => ⟨fun h => h.elim id id, Or.inl⟩⟩

/-! ## 2. Result #01: 3-Valued Flat-CPO Kleene Least Fixed Point & Exception Defeat -/

inductive TriVal where
  | unknown
  | vFalse
  | vTrue
  deriving DecidableEq, Repr

def triNot : TriVal → TriVal
  | .unknown => .unknown
  | .vFalse => .vTrue
  | .vTrue => .vFalse

def triAnd : TriVal → TriVal → TriVal
  | .vFalse, _ => .vFalse
  | _, .vFalse => .vFalse
  | .vTrue, .vTrue => .vTrue
  | _, _ => .unknown

/-- Flat information order `? ⊑ 0`, `? ⊑ 1`. -/
def TriLe (a b : TriVal) : Prop :=
  a = .unknown ∨ a = b

theorem triLe_refl (a : TriVal) : TriLe a a := Or.inr rfl

theorem triLe_trans {a b c : TriVal} (h1 : TriLe a b) (h2 : TriLe b c) : TriLe a c := by
  rcases h1 with rfl | rfl
  · exact Or.inl rfl
  · exact h2

def TriLeFn {α : Type} (f g : α → TriVal) : Prop :=
  ∀ x, TriLe (f x) (g x)

def MonotoneTri {α : Type} (F : (α → TriVal) → (α → TriVal)) : Prop :=
  ∀ f g, TriLeFn f g → TriLeFn (F f) (F g)

def botTri {α : Type} : α → TriVal := fun _ => .unknown

def kleeneIter {α : Type} (F : (α → TriVal) → (α → TriVal)) : Nat → (α → TriVal)
  | 0 => botTri
  | n + 1 => F (kleeneIter F n)

/-- Result #01(a): Every Kleene iterate lies conservatively below every pre-fixed point `I`. -/
theorem kleeneIter_le_any_prefixed {α : Type}
    (F : (α → TriVal) → (α → TriVal)) (hMono : MonotoneTri F)
    (I : α → TriVal) (hPre : TriLeFn (F I) I) :
    ∀ n, TriLeFn (kleeneIter F n) I
  | 0 => fun _ => Or.inl rfl
  | n + 1 => fun x =>
      triLe_trans (hMono (kleeneIter F n) I (kleeneIter_le_any_prefixed F hMono I hPre n) x) (hPre x)

theorem kleeneIter_step_le {α : Type}
    (F : (α → TriVal) → (α → TriVal)) (hMono : MonotoneTri F) :
    ∀ n, TriLeFn (kleeneIter F n) (kleeneIter F (n + 1))
  | 0 => fun _ => Or.inl rfl
  | n + 1 => hMono _ _ (kleeneIter_step_le F hMono n)

private def isKnownTri : TriVal → Nat
  | .unknown => 0
  | .vFalse => 1
  | .vTrue => 1

private def knownCount : {m : Nat} → (Fin m → TriVal) → Nat
  | 0, _ => 0
  | _ + 1, f => isKnownTri (f ⟨0, Nat.zero_lt_succ _⟩) + knownCount (fun i => f i.succ)

private theorem knownCount_le : ∀ {m : Nat} (f : Fin m → TriVal), knownCount f ≤ m
  | 0, _ => Nat.le_refl 0
  | _ + 1, f => by
      simp only [knownCount]
      have h0 : isKnownTri (f ⟨0, Nat.zero_lt_succ _⟩) ≤ 1 := by
        cases f ⟨0, Nat.zero_lt_succ _⟩ <;> decide
      have hTail := knownCount_le (fun i => f i.succ)
      omega

private theorem isKnownTri_mono {a b : TriVal} (h : TriLe a b) :
    isKnownTri a ≤ isKnownTri b := by
  rcases h with rfl | rfl
  · cases b <;> decide
  · exact Nat.le_refl _

private theorem isKnownTri_lt_of_ne {a b : TriVal} (h : TriLe a b) (hne : a ≠ b) :
    isKnownTri a < isKnownTri b := by
  rcases h with rfl | rfl
  · cases b with
    | unknown => exact False.elim (hne rfl)
    | vFalse => decide
    | vTrue => decide
  · exact False.elim (hne rfl)

private theorem knownCount_mono : ∀ {m : Nat} (f g : Fin m → TriVal),
    TriLeFn f g → knownCount f ≤ knownCount g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
      simp only [knownCount]
      have h0 := isKnownTri_mono (h ⟨0, Nat.zero_lt_succ _⟩)
      have hT := knownCount_mono (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
      omega

private theorem knownCount_strict_of_ne : ∀ {m : Nat} (f g : Fin m → TriVal),
    TriLeFn f g → (∃ i, f i ≠ g i) → knownCount f < knownCount g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | _ + 1, f, g, h, ⟨i, hne⟩ => by
      simp only [knownCount]
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero =>
            have h0 := isKnownTri_lt_of_ne (h ⟨0, hiv⟩) hne
            have hT := knownCount_mono (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)
            omega
        | succ k =>
            have h0 := isKnownTri_mono (h ⟨0, Nat.zero_lt_succ _⟩)
            have hT := knownCount_strict_of_ne (fun j => f j.succ) (fun j => g j.succ)
              (fun j => h j.succ) ⟨⟨k, by omega⟩, hne⟩
            omega

private theorem kleeneIter_const_after_fix {α : Type}
    (F : (α → TriVal) → (α → TriVal)) (k : Nat)
    (hFix : kleeneIter F (k + 1) = kleeneIter F k) :
    ∀ d, kleeneIter F (k + d) = kleeneIter F k
  | 0 => rfl
  | d + 1 => by
      have ih := kleeneIter_const_after_fix F k hFix d
      change F (kleeneIter F (k + d)) = kleeneIter F k
      rw [ih]
      exact hFix

private theorem kleene_chain_strict_bound {m : Nat}
    (F : (Fin m → TriVal) → (Fin m → TriVal)) (hMono : MonotoneTri F) :
    ∀ k, (∀ j, j < k → ∃ i, kleeneIter F j i ≠ kleeneIter F (j + 1) i) →
      k ≤ knownCount (kleeneIter F k)
  | 0, _ => Nat.zero_le _
  | k + 1, hStrict => by
      have hPrev := kleene_chain_strict_bound F hMono k (fun j hj => hStrict j (by omega))
      have hStep := knownCount_strict_of_ne (kleeneIter F k) (kleeneIter F (k + 1))
        (kleeneIter_step_le F hMono k) (hStrict k (by omega))
      omega

/-- Result #01(b): On any finite `m`-rule system, Kleene iteration stabilizes by step `m`
    into a genuine least fixed point below every pre-fixed point `I`. -/
theorem kleene_finite_lfp_exists {m : Nat}
    (F : (Fin m → TriVal) → (Fin m → TriVal)) (hMono : MonotoneTri F) :
    F (kleeneIter F m) = kleeneIter F m ∧
    ∀ I, TriLeFn (F I) I → TriLeFn (kleeneIter F m) I := by
  have hExistsFix : ∃ j, j ≤ m ∧ kleeneIter F (j + 1) = kleeneIter F j := by
    apply Classical.byContradiction
    intro hNone
    have hAllStrict : ∀ j, j < m + 1 → ∃ i, kleeneIter F j i ≠ kleeneIter F (j + 1) i := by
      intro j hj
      apply Classical.byContradiction
      intro hNoDiff
      have hEq : kleeneIter F (j + 1) = kleeneIter F j := by
        funext i
        apply Classical.byContradiction
        intro hne
        exact hNoDiff ⟨i, fun heq => hne heq.symm⟩
      exact hNone ⟨j, by omega, hEq⟩
    have hGe := kleene_chain_strict_bound F hMono (m + 1) hAllStrict
    have hLe := knownCount_le (kleeneIter F (m + 1))
    omega
  rcases hExistsFix with ⟨j, hjm, hFix⟩
  have hAtM : kleeneIter F m = kleeneIter F j := by
    have hAdd := kleeneIter_const_after_fix F j hFix (m - j)
    have hSum : j + (m - j) = m := by omega
    rw [hSum] at hAdd
    exact hAdd
  constructor
  · change kleeneIter F (m + 1) = kleeneIter F m
    have hAdd1 := kleeneIter_const_after_fix F j hFix (m + 1 - j)
    have hSum1 : j + (m + 1 - j) = m + 1 := by omega
    rw [hSum1] at hAdd1
    rw [hAdd1, hAtM]
  · intro I hPre
    exact kleeneIter_le_any_prefixed F hMono I hPre m

/-- 3-valued general-prohibition vs statutory-exception defeat (`α_G = β_G ∧ ¬(α_S ∧ d_SG)`):
    replaces broken `+∞ + 0 = +∞` scalar energy addition. -/
def evalGeneralWithException (betaG alphaS dSG : TriVal) : TriVal :=
  triAnd betaG (triNot (triAnd alphaS dSG))

theorem exception_defeats_general_trival :
    evalGeneralWithException .vTrue .vTrue .vTrue = .vFalse ∧
    evalGeneralWithException .vTrue .vFalse .vTrue = .vTrue ∧
    evalGeneralWithException .vTrue .unknown .vTrue = .unknown := by
  decide

/-! ## 3. Result #02: Complete Exogenous-World Definite Conclusion -/

def DefiniteConclusion {World Sol Ans : Type}
    (Xi : World → Prop) (Complete : World → Prop)
    (S : World → Sol → Prop) (q : Sol → Ans) (v : Ans) : Prop :=
  (∃ xi, Xi xi) ∧
  ∀ xi, Xi xi → Complete xi ∧ (∃ w, S xi w) ∧ ∀ w, S xi w → q w = v

theorem definiteConclusion_unique {World Sol Ans : Type}
    (Xi Complete : World → Prop) (S : World → Sol → Prop) (q : Sol → Ans)
    {v1 v2 : Ans}
    (h1 : DefiniteConclusion Xi Complete S q v1)
    (h2 : DefiniteConclusion Xi Complete S q v2) : v1 = v2 := by
  rcases h1.1 with ⟨xi, hXi⟩
  rcases (h1.2 xi hXi).2.1 with ⟨w, hw⟩
  have hv1 := (h1.2 xi hXi).2.2 w hw
  have hv2 := (h2.2 xi hXi).2.2 w hw
  exact hv1.symm.trans hv2

theorem incomplete_world_blocks_definite {World Sol Ans : Type}
    (Xi Complete : World → Prop) (S : World → Sol → Prop) (q : Sol → Ans)
    (xi0 : World) (hXi : Xi xi0) (hInc : ¬ Complete xi0) (v : Ans) :
    ¬ DefiniteConclusion Xi Complete S q v := by
  intro hDef
  exact hInc (hDef.2 xi0 hXi).1

/-! ## 4. Result #03: Full Coupling Equi-Join Witness Fibers & Pool-100 Global Constraint -/

def equiJoinRow {Key F1 F2 : Type} [DecidableEq Key] (k : Key) (f1 : F1) :
    List (Key × F2) → List (Key × F1 × F2)
  | [] => []
  | (k2, f2) :: rest =>
      if k = k2 then (k, f1, f2) :: equiJoinRow k f1 rest
      else equiJoinRow k f1 rest

def equiJoin {Key F1 F2 : Type} [DecidableEq Key] :
    List (Key × F1) → List (Key × F2) → List (Key × F1 × F2)
  | [], _ => []
  | (k, f1) :: rest, w2 => equiJoinRow k f1 w2 ++ equiJoin rest w2

private theorem mem_equiJoinRow_iff {Key F1 F2 : Type} [DecidableEq Key]
    (k0 : Key) (f10 : F1) (w2 : List (Key × F2)) (k : Key) (f1 : F1) (f2 : F2) :
    (k, f1, f2) ∈ equiJoinRow k0 f10 w2 ↔ k = k0 ∧ f1 = f10 ∧ (k, f2) ∈ w2 := by
  induction w2 with
  | nil => simp [equiJoinRow]
  | cons hd tl ih =>
      rcases hd with ⟨k2, f2'⟩
      simp only [equiJoinRow]
      by_cases hEq : k0 = k2
      · rw [if_pos hEq]
        subst hEq
        simp only [List.mem_cons, Prod.mk.injEq, ih]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hIn⟩)
          · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨rfl, rfl, Or.inr hIn⟩
        · rintro ⟨rfl, rfl, (⟨_, rfl⟩ | hIn)⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl, hIn⟩
      · rw [if_neg hEq]
        simp only [ih, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, hIn⟩
          exact ⟨rfl, rfl, Or.inr hIn⟩
        · rintro ⟨rfl, rfl, (⟨hk, _⟩ | hIn)⟩
          · exact False.elim (hEq hk)
          · exact ⟨rfl, rfl, hIn⟩

/-- Result #03: Equi-join over shared boundary key preserves exact witness fibers. -/
theorem equiJoin_preserves_fibers {Key F1 F2 : Type} [DecidableEq Key]
    (w1 : List (Key × F1)) (w2 : List (Key × F2)) (k : Key) (f1 : F1) (f2 : F2) :
    (k, f1, f2) ∈ equiJoin w1 w2 ↔ (k, f1) ∈ w1 ∧ (k, f2) ∈ w2 := by
  induction w1 with
  | nil => simp [equiJoin]
  | cons hd tl ih =>
      rcases hd with ⟨k1, f1'⟩
      simp only [equiJoin, List.mem_append, mem_equiJoinRow_iff, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, h2⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨(⟨rfl, rfl⟩ | h1), h2⟩
        · exact Or.inl ⟨rfl, rfl, h2⟩
        · exact Or.inr ⟨h1, h2⟩

/-- 3-creditor shared property pool counterexample: pairwise compatible (`40+40 ≤ 100`)
    does NOT imply global compatibility (`40+40+40 > 100`). -/
theorem pairwise_compat_not_global_compat_pool100 :
    40 + 40 ≤ 100 ∧ ¬ (40 + 40 + 40 ≤ 100) := by
  omega

/-! ## 5. Result #04: Dynamic Premise Conservative Abstraction -/

theorem conservative_abstraction_sound {W : Type}
    (W_pos W_hat P : W → Prop) (hOver : ∀ w, W_pos w → W_hat w) :
    ((∀ w, W_hat w → P w) → (∀ w, W_pos w → P w)) ∧
    ((∃ w, W_pos w ∧ ¬ P w) → (∃ w, W_hat w ∧ ¬ P w)) := by
  constructor
  · intro hAll w hw
    exact hAll w (hOver w hw)
  · rintro ⟨w, hw, hnp⟩
    exact ⟨w, hOver w hw, hnp⟩

/-! ## 6. Result #06 & Universal Lossless Quotient Acceptance Gate -/

/-- Universal Lossless Quotient Acceptance Gate (`round15_codex_reply.md` §2.1):
    `ker C ⊆ ⋂_{q ∈ Q} ker q ↔ ∀ q ∈ Q, ∃! q̄ : im C → Z_q, q = q̄ ∘ C`. -/
theorem lossless_quotient_iff_unique_factor {X Y Query Ans : Type}
    (C : X → Y) (Q : Query → Prop) (eval : Query → X → Ans) :
    (∀ x y, C x = C y → ∀ q, Q q → eval q x = eval q y) ↔
    (∀ q, Q q →
      ∃ qBar : {y : Y // ∃ x : X, C x = y} → Ans,
        (∀ x, qBar ⟨C x, ⟨x, rfl⟩⟩ = eval q x) ∧
        (∀ qBar', (∀ x, qBar' ⟨C x, ⟨x, rfl⟩⟩ = eval q x) → qBar' = qBar)) := by
  constructor
  · intro hKer q hq
    let qBar : {y : Y // ∃ x : X, C x = y} → Ans :=
      fun img => eval q (Classical.choose img.2)
    refine ⟨qBar, ?_, ?_⟩
    · intro x
      have hex : ∃ w : X, C w = C x := ⟨x, rfl⟩
      exact hKer (Classical.choose hex) x (Classical.choose_spec hex) q hq
    · intro qBar' hEq'
      funext img
      rcases img with ⟨y, hx⟩
      rcases hx with ⟨x, rfl⟩
      have h1 := hEq' x
      have hex : ∃ w : X, C w = C x := ⟨x, rfl⟩
      have h2 : qBar ⟨C x, hex⟩ = eval q x :=
        hKer (Classical.choose hex) x (Classical.choose_spec hex) q hq
      exact h1.trans h2.symm
  · intro hFact x y hC q hq
    rcases hFact q hq with ⟨qBar, hComp, _⟩
    have hImg : (⟨C x, ⟨x, rfl⟩⟩ : {z : Y // ∃ w : X, C w = z}) = ⟨C y, ⟨y, rfl⟩⟩ :=
      Subtype.eq hC
    rw [← hComp x, ← hComp y, hImg]

/-! ## 7. Result #07: Conditional Local Recomputation (Theorem A) -/

def AgreeOn {Coord Val : Type} (F : Coord → Prop) (z z' : Coord → Val) : Prop :=
  ∀ c, F c → z' c = z c

def LocalPost {Coord Val Ev : Type}
    (FullPost : (Coord → Val) → Ev → (Coord → Val) → Prop)
    (F : Coord → Prop) (z : Coord → Val) (e : Ev) (z' : Coord → Val) : Prop :=
  FullPost z e z' ∧ AgreeOn F z z'

theorem localPost_eq_fullPost_of_frame_preserved {Coord Val Ev : Type}
    (FullPost : (Coord → Val) → Ev → (Coord → Val) → Prop)
    (F : Coord → Prop) (z : Coord → Val) (e : Ev)
    (hFrame : ∀ z', FullPost z e z' → AgreeOn F z z') :
    ∀ z', LocalPost FullPost F z e z' ↔ FullPost z e z' := by
  intro z'
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hFrame z' h⟩

/-! ## 8. Result #08: General `n`-Creditor Bankruptcy Catch-Up Additivity (Art. 93(3)) -/

private theorem posPart_add_sequential (p y1 y2 : Int) (hLe : y1 ≤ y2) :
    posPart (y1 - p) + posPart (y2 - intMax p y1) = posPart (y2 - p) := by
  by_cases h1 : p ≤ y1
  · by_cases h2 : p ≤ y2
    · simp only [posPart, intMax]
      have ha : 0 ≤ y1 - p := by omega
      have hb : 0 ≤ y2 - y1 := by omega
      have hc : 0 ≤ y2 - p := by omega
      simp [h1, ha, hb, hc]
      omega
    · omega
  · by_cases h2 : p ≤ y2
    · simp only [posPart, intMax]
      have ha : ¬ (0 ≤ y1 - p) := by omega
      have hc : 0 ≤ y2 - p := by omega
      simp [h1, ha, hc]
    · simp only [posPart, intMax]
      have ha : ¬ (0 ≤ y1 - p) := by omega
      have hc : ¬ (0 ≤ y2 - p) := by omega
      simp [h1, ha, hc]

private theorem add_posPart_eq_intMax (p y : Int) :
    p + posPart (y - p) = intMax p y := by
  by_cases h : p ≤ y
  · simp only [posPart, intMax]
    have ha : 0 ≤ y - p := by omega
    simp [h, ha]
    omega
  · simp only [posPart, intMax]
    have ha : ¬ (0 ≤ y - p) := by omega
    simp [h, ha]

/-- Water-filling Art. 93(3) catch-up allocation for `n` creditors with claim bases `c`. -/
def IsWaterFillAlloc {n : Nat} (c : Fin n → Nat) (p : Fin n → Int)
    (pool : Int) (a : Fin n → Int) : Prop :=
  ∃ lam : Int,
    (∀ i, a i = posPart (lam * (c i : Int) - p i)) ∧
    sumFinInt a = pool

private theorem int_mul_nat_mono (a b : Int) (h : a ≤ b) :
    ∀ k : Nat, a * (k : Int) ≤ b * (k : Int)
  | 0 => by simp
  | k + 1 => by
      have ih := int_mul_nat_mono a b h k
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk1, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
      omega

/-- Result #08: Unconditional general `n`-creditor sequential catch-up additivity:
    distributing pool `P` then pool `Q` equals a single catch-up distribution of `P + Q`. -/
theorem bankruptcy_art93_sequential_additivity {n : Nat}
    (c : Fin n → Nat) (p : Fin n → Int) (P Q : Int) (a1 a2 : Fin n → Int)
    (h1 : IsWaterFillAlloc c p P a1)
    (h2 : IsWaterFillAlloc c (fun i => p i + a1 i) Q a2) :
    IsWaterFillAlloc c p (P + Q) (fun i => a1 i + a2 i) := by
  rcases h1 with ⟨lam1, ha1, hSum1⟩
  rcases h2 with ⟨lam2, ha2, hSum2⟩
  by_cases hLe : lam1 ≤ lam2
  · refine ⟨lam2, ?_, ?_⟩
    · intro i
      dsimp only
      have hMul := int_mul_nat_mono lam1 lam2 hLe (c i)
      rw [ha2 i]
      dsimp only
      rw [ha1 i, add_posPart_eq_intMax]
      exact posPart_add_sequential (p i) (lam1 * (c i : Int)) (lam2 * (c i : Int)) hMul
    · rw [sumFinInt_add, hSum1, hSum2]
  · have hZero2 : ∀ i, a2 i = 0 := by
      intro i
      have hMul := int_mul_nat_mono lam2 lam1 (by omega) (c i)
      rw [ha2 i]
      dsimp only
      rw [ha1 i, add_posPart_eq_intMax]
      simp only [posPart, intMax]
      by_cases hp : p i ≤ lam1 * (c i : Int)
      · by_cases hz : 0 ≤ lam2 * (c i : Int) - lam1 * (c i : Int)
        · simp [hp, hz]; omega
        · simp [hp, hz]
      · have hle0 : ¬ (0 ≤ lam2 * (c i : Int) - p i) := by omega
        simp [hp, hle0]
    have hQ0 : Q = 0 := by
      rw [← hSum2]
      exact sumFinInt_zero a2 hZero2
    refine ⟨lam1, ?_, ?_⟩
    · intro i
      dsimp only
      have hz := hZero2 i
      have h1i := ha1 i
      omega
    · rw [sumFinInt_add, hSum1, hSum2, hQ0]

/-! ## 9. Result #09: Single-Reference Quotient Bijection & Partial Equivalence / Bell Bijection -/

def SingleRefDom {Doc EvR : Type} (ref : Doc → Option EvR) : Type :=
  {d : Doc // ∃ e, ref d = some e}

def SingleRefRel {Doc EvR : Type} (ref : Doc → Option EvR)
    (x y : SingleRefDom ref) : Prop :=
  ref x.1 = ref y.1

private noncomputable def singleRefToImgVal {Doc EvR : Type} (ref : Doc → Option EvR)
    (x : SingleRefDom ref) : {e : EvR // ∃ d, ref d = some e} :=
  ⟨Classical.choose x.2, ⟨x.1, Classical.choose_spec x.2⟩⟩

private theorem singleRefToImgVal_eq {Doc EvR : Type} (ref : Doc → Option EvR)
    (x y : SingleRefDom ref) (h : SingleRefRel ref x y) :
    singleRefToImgVal ref x = singleRefToImgVal ref y := by
  apply Subtype.eq
  have hx : ref x.1 = some (Classical.choose x.2) := Classical.choose_spec x.2
  have hy : ref y.1 = some (Classical.choose y.2) := Classical.choose_spec y.2
  have hSome : some (Classical.choose x.2) = some (Classical.choose y.2) :=
    hx.symm.trans (h.trans hy)
  injection hSome

noncomputable def singleRefQuotMap {Doc EvR : Type} (ref : Doc → Option EvR) :
    Quot (SingleRefRel ref) → {e : EvR // ∃ d, ref d = some e} :=
  Quot.lift (singleRefToImgVal ref) (singleRefToImgVal_eq ref)

/-- Result #09(a): Single-reference quotient bijection `D_ξ / ~_ξ ≅ im(ref_ξ) ⊆ E^R_ξ`. -/
theorem singleRef_quotient_bijection {Doc EvR : Type} (ref : Doc → Option EvR) :
    (∀ q1 q2, singleRefQuotMap ref q1 = singleRefQuotMap ref q2 → q1 = q2) ∧
    (∀ y, ∃ q, singleRefQuotMap ref q = y) := by
  constructor
  · intro q1 q2
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        intro hEq
        apply Quot.sound
        show ref x.1 = ref y.1
        have hVal : Classical.choose x.2 = Classical.choose y.2 := congrArg Subtype.val hEq
        rw [Classical.choose_spec x.2, Classical.choose_spec y.2, hVal]
  · rintro ⟨e, ⟨d, hd⟩⟩
    let x : SingleRefDom ref := ⟨d, ⟨e, hd⟩⟩
    refine ⟨Quot.mk (SingleRefRel ref) x, ?_⟩
    apply Subtype.eq
    have hx : ref d = some (Classical.choose x.2) := Classical.choose_spec x.2
    have hSome : some (Classical.choose x.2) = some e := hx.symm.trans hd
    injection hSome

/-- Partial equivalence relation on `α` (models partially referencing documents). -/
structure PartialEquivRel (α : Type) where
  dom : α → Prop
  rel : α → α → Prop
  dom_of_rel : ∀ x y, rel x y → dom x ∧ dom y
  refl_on : ∀ x, dom x → rel x x
  symm : ∀ x y, rel x y → rel y x
  trans : ∀ x y z, rel x y → rel y z → rel x z

/-- Total equivalence relation on `Option α` (`none` collects all unreferenced elements,
    establishing the exact structural bijection underlying `∑ C(n,k) B_k = B_{n+1}`). -/
structure TotalEquivRel (β : Type) where
  rel : β → β → Prop
  refl : ∀ x, rel x x
  symm : ∀ x y, rel x y → rel y x
  trans : ∀ x y z, rel x y → rel y z → rel x z

def perToOptionEquiv {α : Type} (P : PartialEquivRel α) : TotalEquivRel (Option α) where
  rel := fun a b =>
    match a, b with
    | none, none => True
    | none, some y => ¬ P.dom y
    | some x, none => ¬ P.dom x
    | some x, some y => (¬ P.dom x ∧ ¬ P.dom y) ∨ P.rel x y
  refl := fun a => by
    cases a with
    | none => trivial
    | some x =>
        by_cases hx : P.dom x
        · exact Or.inr (P.refl_on x hx)
        · exact Or.inl ⟨hx, hx⟩
  symm := fun a b h => by
    cases a <;> cases b
    · exact trivial
    · exact h
    · exact h
    · rcases h with ⟨hx, hy⟩ | hxy
      · exact Or.inl ⟨hy, hx⟩
      · exact Or.inr (P.symm _ _ hxy)
  trans := fun a b c h1 h2 => by
    cases a <;> cases b <;> cases c
    · exact trivial
    · exact h2
    · exact trivial
    · rcases h2 with ⟨_, hc⟩ | hbc
      · exact hc
      · exact False.elim (h1 (P.dom_of_rel _ _ hbc).1)
    · exact h1
    · exact Or.inl ⟨h1, h2⟩
    · rcases h1 with ⟨ha, _⟩ | hab
      · exact ha
      · exact False.elim (h2 (P.dom_of_rel _ _ hab).2)
    · rcases h1 with ⟨ha, hb⟩ | hab
      · rcases h2 with ⟨_, hc⟩ | hbc
        · exact Or.inl ⟨ha, hc⟩
        · exact False.elim (hb (P.dom_of_rel _ _ hbc).1)
      · rcases h2 with ⟨hb, _⟩ | hbc
        · exact False.elim (hb (P.dom_of_rel _ _ hab).2)
        · exact Or.inr (P.trans _ _ _ hab hbc)

def optionEquivToPer {α : Type} (E : TotalEquivRel (Option α)) : PartialEquivRel α where
  dom := fun x => ¬ E.rel (some x) none
  rel := fun x y => ¬ E.rel (some x) none ∧ E.rel (some x) (some y)
  dom_of_rel := fun x y ⟨hx, hxy⟩ =>
    ⟨hx, fun hy => hx (E.trans (some x) (some y) none hxy hy)⟩
  refl_on := fun x hx => ⟨hx, E.refl (some x)⟩
  symm := fun x y ⟨hx, hxy⟩ =>
    ⟨fun hy => hx (E.trans (some x) (some y) none hxy hy), E.symm _ _ hxy⟩
  trans := fun x y z ⟨hx, hxy⟩ ⟨_, hyz⟩ => ⟨hx, E.trans _ _ _ hxy hyz⟩

/-- Result #09(b): Exact bidirectional correspondence between partial equivalences on `α`
    and total equivalences on `Option α` (underlies Bell identity `∑ C(n,k) B_k = B_{n+1}`). -/
theorem partialEquiv_optionEquiv_roundtrip {α : Type}
    (P : PartialEquivRel α) (E : TotalEquivRel (Option α)) :
    (∀ x y, (optionEquivToPer (perToOptionEquiv P)).rel x y ↔ P.rel x y) ∧
    (∀ a b, (perToOptionEquiv (optionEquivToPer E)).rel a b ↔ E.rel a b) := by
  constructor
  · intro x y
    simp only [optionEquivToPer, perToOptionEquiv]
    constructor
    · rintro ⟨hnn, (⟨hnx, _⟩ | hxy)⟩
      · exact False.elim (hnn hnx)
      · exact hxy
    · intro hxy
      have hx := (P.dom_of_rel x y hxy).1
      exact ⟨fun hnx => hnx hx, Or.inr hxy⟩
  · intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        simp only [perToOptionEquiv, optionEquivToPer]
        exact ⟨fun _ => E.refl none, fun _ => trivial⟩
      | some y =>
        simp only [perToOptionEquiv, optionEquivToPer]
        constructor
        · intro hnn; apply Classical.byContradiction; intro hne
          exact hnn (fun hy => hne (E.symm _ _ hy))
        · intro hny hyn; exact hyn (E.symm _ _ hny)
    | some x =>
      cases b with
      | none =>
        simp only [perToOptionEquiv, optionEquivToPer]
        constructor
        · intro hnn; apply Classical.byContradiction; exact hnn
        · intro hxn hnx; exact hnx hxn
      | some y =>
        simp only [perToOptionEquiv, optionEquivToPer]
        constructor
        · rintro (⟨hx, hy⟩ | ⟨_, hxy⟩)
          · have hx' : E.rel (some x) none := Classical.byContradiction hx
            have hy' : E.rel (some y) none := Classical.byContradiction hy
            exact E.trans (some x) none (some y) hx' (E.symm (some y) none hy')
          · exact hxy
        · intro hxy
          by_cases hx : E.rel (some x) none
          · have hy : E.rel (some y) none :=
              E.trans (some y) (some x) none (E.symm (some x) (some y) hxy) hx
            exact Or.inl ⟨fun h => h hx, fun h => h hy⟩
          · exact Or.inr ⟨hx, hxy⟩

/-! ## 10. Results #10 & #11: Witnessed Transitions & Procedural Admission Invariance -/

structure WitnessedStep (State Ev Proof : Type) where
  pre : State
  ev : Ev
  post : State
  proof : Proof
  deriving DecidableEq, Repr

/-- Result #10: Appending a new witnessed step preserves every earlier step, predecessor, and proof. -/
theorem witnessedTrace_preserves_prefix {State Ev Proof : Type}
    (trace : List (WitnessedStep State Ev Proof)) (step : WitnessedStep State Ev Proof) :
    ∀ s ∈ trace, s ∈ trace ++ [step] := by
  intro s hs
  simp [List.mem_append, hs]

/-- Result #11: Pure procedural admission appends only to `hE`/`hJ` and leaves objective reality `hR`
    strictly invariant (`Real_ξ(p; H || e_proc) = Real_ξ(p; H)`). -/
def appendProceduralAdmission {EvR EvE EvJ : Type}
    (H : ThreeTrackHistory EvR EvE EvJ) (eProc : EvE) (jNote : EvJ) :
    ThreeTrackHistory EvR EvE EvJ :=
  { H with hE := H.hE ++ [eProc], hJ := H.hJ ++ [jNote] }

theorem procedural_admission_preserves_reality {EvR EvE EvJ Ans : Type}
    (RealQuery : List EvR → Ans)
    (H : ThreeTrackHistory EvR EvE EvJ) (eProc : EvE) (jNote : EvJ) :
    RealQuery (appendProceduralAdmission H eProc jNote).hR = RealQuery H.hR :=
  rfl

/-! ## 11. Result #12: Non-Empty Finite Witness Family ↔ Minimal Witness Exists -/

def IsMinLengthWit {α : Type} (w : List α) (ws : List (List α)) : Prop :=
  w ∈ ws ∧ ∀ w' ∈ ws, w.length ≤ w'.length

private theorem exists_minLength_of_cons {α : Type} :
    ∀ (w0 : List α) (ws : List (List α)), ∃ w, IsMinLengthWit w (w0 :: ws)
  | w0, [] => ⟨w0, List.mem_cons_self, fun w' hw' => by
      rcases List.mem_cons.mp hw' with rfl | hNil
      · exact Nat.le_refl _
      · cases hNil⟩
  | w0, w1 :: rest => by
      rcases exists_minLength_of_cons w1 rest with ⟨wm, hwmMem, hwmMin⟩
      by_cases hLe : w0.length ≤ wm.length
      · refine ⟨w0, List.mem_cons_self, fun w' hw' => ?_⟩
        rcases List.mem_cons.mp hw' with rfl | hInTail
        · exact Nat.le_refl _
        · exact Nat.le_trans hLe (hwmMin w' hInTail)
      · refine ⟨wm, List.mem_cons_of_mem w0 hwmMem, fun w' hw' => ?_⟩
        rcases List.mem_cons.mp hw' with rfl | hInTail
        · omega
        · exact hwmMin w' hInTail

/-- Result #12: Over ANY (possibly infinite) world type `α`, a finite witness family `ws` is
    non-empty iff it contains a minimal-cardinality witness (which has no strictly smaller sub-witness). -/
theorem nonempty_finite_wit_iff_exists_minimal_wit {α : Type} (ws : List (List α)) :
    ws ≠ [] ↔ ∃ w, IsMinLengthWit w ws := by
  constructor
  · intro hNe
    cases ws with
    | nil => exact False.elim (hNe rfl)
    | cons w0 rest => exact exists_minLength_of_cons w0 rest
  · rintro ⟨w, hwMem, _⟩ hNil
    rw [hNil] at hwMem
    cases hwMem

/-! ## 12. Result #13: Per-Outcome Certified Non-Empty Coverage (No Union Masking) -/

def PerOutcomeCertified {Ev State : Type}
    (outcomes : List Ev) (cert : Ev → Bool) (post : Ev → List State) : Prop :=
  outcomes ≠ [] ∧ ∀ e ∈ outcomes, cert e = true ∧ post e ≠ []

def unionPosts {Ev State : Type} (post : Ev → List State) : List Ev → List State
  | [] => []
  | e :: es => post e ++ unionPosts post es

/-- Result #13: Merged union `{C} ∪ ∅ = {C}` is non-empty yet hides an empty outcome `e2`,
    which `PerOutcomeCertified` strictly rejects. -/
theorem merged_union_masks_empty_outcome :
    let post : Bool → List Nat := fun b => if b then [1] else []
    let cert : Bool → Bool := fun _ => true
    unionPosts post [true, false] ≠ [] ∧
    ¬ PerOutcomeCertified [true, false] cert post := by
  constructor
  · decide
  · intro ⟨_, hAll⟩
    have hF := (hAll false (by simp)).2
    exact hF rfl

/-! ## 13. Result #18: Complete Problem-Key 3-State Certification Partition -/

def CertNotObtained {α : Type} (O_k : α → Prop) : Prop :=
  ¬ ∃ x, O_k x

def CertObtainedNotVerified {α : Type} (O_k V_k : α → Prop) : Prop :=
  (∃ x, O_k x) ∧ ¬ ∃ x, V_k x

def CertVerified {α : Type} (V_k : α → Prop) : Prop :=
  ∃ x, V_k x

/-- Result #18: Under `V_k ⊆ O_k`, the three states are pairwise disjoint and exhaustive;
    an uncertified candidate does not revoke a certified proof. -/
theorem cert_three_state_disjoint_exhaustive {α : Type} (O_k V_k : α → Prop)
    (hSub : ∀ x, V_k x → O_k x) :
    (CertNotObtained O_k ∨ CertObtainedNotVerified O_k V_k ∨ CertVerified V_k) ∧
    ¬ (CertNotObtained O_k ∧ CertObtainedNotVerified O_k V_k) ∧
    ¬ (CertNotObtained O_k ∧ CertVerified V_k) ∧
    ¬ (CertObtainedNotVerified O_k V_k ∧ CertVerified V_k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hV : ∃ x, V_k x
    · exact Or.inr (Or.inr hV)
    · by_cases hO : ∃ x, O_k x
      · exact Or.inr (Or.inl ⟨hO, hV⟩)
      · exact Or.inl hO
  · rintro ⟨hNo, hO, _⟩; exact hNo hO
  · rintro ⟨hNo, ⟨x, hx⟩⟩; exact hNo ⟨x, hSub x hx⟩
  · rintro ⟨⟨_, hNoV⟩, hV⟩; exact hNoV hV

/-! ## 14. Result #21: Finite Non-Negative Closed-Total Criterion & Support Separation -/

private theorem sumBy_filter_add_compl {α : Type} [DecidableEq α]
    (A : α → Nat) (F : List α) :
    ∀ (D : List α),
      sumBy A (D.filter (fun e => decide (e ∈ F))) +
      sumBy A (D.filter (fun e => !decide (e ∈ F))) = sumBy A D
  | [] => rfl
  | x :: xs => by
      cases hx : decide (x ∈ F) with
      | true =>
          simp only [List.filter_cons, hx, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, sumBy]
          have ih := sumBy_filter_add_compl A F xs
          omega
      | false =>
          simp only [List.filter_cons, hx, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, sumBy]
          have ih := sumBy_filter_add_compl A F xs
          omega

private theorem sumBy_eq_zero_iff {α : Type} (A : α → Nat) :
    ∀ (L : List α), sumBy A L = 0 ↔ ∀ e ∈ L, A e = 0
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | x :: xs => by
      simp only [sumBy, List.mem_cons]
      constructor
      · intro h0 e he
        rcases he with rfl | hTail
        · omega
        · exact (sumBy_eq_zero_iff A xs).mp (by omega) e hTail
      · intro hAll
        have hx := hAll x (Or.inl rfl)
        have hTail := (sumBy_eq_zero_iff A xs).mpr (fun e he => hAll e (Or.inr he))
        omega

/-- Result #21: Closed exact-total criterion for finite non-negative contributions:
    `∑_{e ∈ D ∩ F} A(e) = ∑_{e ∈ D} A(e) ↔ ∀ e ∈ D \ F, A(e) = 0`. -/
theorem closed_total_iff_complement_zero {α : Type} [DecidableEq α]
    (A : α → Nat) (D F : List α) :
    sumBy A (D.filter (fun e => decide (e ∈ F))) = sumBy A D ↔
    ∀ e ∈ D, e ∉ F → A e = 0 := by
  have hSplit := sumBy_filter_add_compl A F D
  constructor
  · intro hEq e heD heNotF
    have hComp0 : sumBy A (D.filter (fun x => !decide (x ∈ F))) = 0 := by omega
    have hInComp : e ∈ D.filter (fun x => !decide (x ∈ F)) := by
      simp [List.mem_filter, heD, heNotF]
    exact (sumBy_eq_zero_iff A _).mp hComp0 e hInComp
  · intro hZero
    have hComp0 : sumBy A (D.filter (fun x => !decide (x ∈ F))) = 0 := by
      apply (sumBy_eq_zero_iff A _).mpr
      intro e he
      have hMem := List.mem_filter.mp he
      have hNotF : e ∉ F := by
        intro hInF
        have h2 := hMem.2
        simp [hInF] at h2
      exact hZero e hMem.1 hNotF
    omega

/-- Explicit `5+55` vs `5+55+1` witness for Result #21. -/
theorem closed_total_5_55_vs_5_55_1 :
    let A1 : Nat → Nat := fun e => if e = 1 then 5 else if e = 2 then 55 else 0
    let A2 : Nat → Nat := fun e => if e = 1 then 5 else if e = 2 then 55 else 1
    sumBy A1 ([1, 2, 3].filter (fun e => decide (e ∈ [1, 2]))) = sumBy A1 [1, 2, 3] ∧
    sumBy A2 ([1, 2, 3].filter (fun e => decide (e ∈ [1, 2]))) ≠ sumBy A2 [1, 2, 3] := by
  decide

/-! ## 15. Result #22, Dynamic Defense & 4 V16-FINAL Calibrations (Primitives P1–P6) -/

inductive StayBasis where
  | retrialStay
  | bankruptcyReviewStay
  | settlementStay
  deriving DecidableEq, Repr

/-- Result #22 & Primitive P1/P2: Removing one independent valid basis (`b1`) from a multi-basis
    set containing another distinct valid basis (`b2`) never extinguishes the supported legal state. -/
theorem single_basis_removal_preserves_disjunctive_validity {α : Type} [DecidableEq α]
    (B : List α) (b1 b2 : α) (hb2 : b2 ∈ B) (hne : b2 ≠ b1) :
    b2 ∈ B.filter (fun b => decide (b ≠ b1)) ∧
    B.filter (fun b => decide (b ≠ b1)) ≠ [] := by
  have hIn : b2 ∈ B.filter (fun b => decide (b ≠ b1)) := by
    simp [List.mem_filter, hb2, hne]
  refine ⟨hIn, ?_⟩
  intro hNil
  rw [hNil] at hIn
  cases hIn

/-- Static lossless ⇏ dynamic lossless (`round15_codex_reply.md` §2.2):
    `W1 = [retrialStay]` and `W2 = [retrialStay, bankruptcyReviewStay]` share identical
    static boolean stay summary `true`, yet diverge strictly after `liftRetrial`. -/
def isStayedBool (B : List StayBasis) : Bool := !B.isEmpty
def liftRetrial (B : List StayBasis) : List StayBasis :=
  B.filter (fun b => decide (b ≠ .retrialStay))

theorem static_lossless_not_dynamic_lossless_stay_set :
    let W1 : List StayBasis := [.retrialStay]
    let W2 : List StayBasis := [.retrialStay, .bankruptcyReviewStay]
    isStayedBool W1 = isStayedBool W2 ∧
    isStayedBool (liftRetrial W1) = false ∧
    isStayedBool (liftRetrial W2) = true := by
  decide

/-- V16-01 (Primitive P3): Common witness `∃ e, A e ∧ V e ∧ S e` strictly implies independent
    existential aggregation, and across all `2^6 = 64` two-attempt combinations independent
    aggregation yields exactly `12` false positives while common witness yields `0`. -/
theorem common_witness_implies_indep_agg {Ev : Type} (A V S : Ev → Prop)
    (h : ∃ e, A e ∧ V e ∧ S e) :
    (∃ e, A e) ∧ (∃ e, V e) ∧ (∃ e, S e) := by
  rcases h with ⟨e, hA, hV, hS⟩
  exact ⟨⟨e, hA⟩, ⟨e, hV⟩, ⟨e, hS⟩⟩

private def countIndepFalsePositives64 : Nat :=
  let bs : List Bool := [false, true]
  bs.foldl (fun acc a1 =>
    bs.foldl (fun acc v1 =>
      bs.foldl (fun acc s1 =>
        bs.foldl (fun acc a2 =>
          bs.foldl (fun acc v2 =>
            bs.foldl (fun acc s2 =>
              let common := (a1 && v1 && s1) || (a2 && v2 && s2)
              let indep := (a1 || a2) && (v1 || v2) && (s1 || s2)
              if indep && !common then acc + 1 else acc) acc) acc) acc) acc) acc) 0

theorem common_witness_64_combos_12_indep_false_positives :
    countIndepFalsePositives64 = 12 := by
  decide

/-- V16-01: Online Litigation Rules Art. 31(1) rebuttal scope — mere unread claim does NOT
    rebut valid electronic delivery to a confirmed system address. -/
def evalArt31SignedFor (confirmedArrived rebuttedSystemArrival _onlyUnread
    verifiedReplied ordinarySendOnly liuzhiOnly : Bool) : TriVal :=
  if confirmedArrived && !rebuttedSystemArrival then .vTrue
  else if verifiedReplied then .vTrue
  else if liuzhiOnly then .vFalse
  else if ordinarySendOnly then .unknown
  else .vFalse

theorem art31_unread_does_not_rebut_and_trival_cases :
    evalArt31SignedFor true false true false false false = .vTrue ∧
    evalArt31SignedFor false false false true false false = .vTrue ∧
    evalArt31SignedFor false false false false true false = .unknown ∧
    evalArt31SignedFor false false false false false true = .vFalse := by
  decide

/-- V16-02 (Primitive P5): Duplicate-suit dismissal affirmance sets `newMerits = false`
    while preserving `existingFinalMerits` independently of the second-suit ruling. -/
structure MeritsStatusPair where
  newMeritsDetermination : Bool
  existingFinalMeritsDetermination : Bool
  deriving DecidableEq, Repr

def evalDuplicateDismissal (priorHasFinalMerits : Bool) : MeritsStatusPair :=
  ⟨false, priorHasFinalMerits⟩

theorem new_merits_separated_from_existing_final_merits :
    (evalDuplicateDismissal false).newMeritsDetermination = false ∧
    (evalDuplicateDismissal false).existingFinalMeritsDetermination = false ∧
    (evalDuplicateDismissal true).newMeritsDetermination = false ∧
    (evalDuplicateDismissal true).existingFinalMeritsDetermination = true := by
  decide

/-- V16-03 (Primitive P6): Operative fee deadline (Measures Art. 22(4), D7/D9/D10/D16/D17). -/
def autoWithdrawEligible (day operativeDeadline : Nat) (aidPending paid otherBar : Bool) : Bool :=
  if aidPending || paid || otherBar then false
  else decide (operativeDeadline < day)

theorem operative_deadline_guards_auto_withdraw :
    autoWithdrawEligible 7 7 true false false = false ∧
    autoWithdrawEligible 9 16 false false false = false ∧
    autoWithdrawEligible 10 16 false false false = false ∧
    autoWithdrawEligible 16 16 false false false = false ∧
    autoWithdrawEligible 17 16 false false false = true := by
  decide

/-- V16-04: Pre-expiry preservation renewal (CPL Interp Art. 485 / Seizure Rules Art. 27)
    strictly separates `notActivelyLifted` from `stillEffective`. -/
structure SeizureQueries where
  notActivelyLifted : Bool
  stillEffective : Bool
  deriving DecidableEq, Repr

def evalSeizureQueries (day expiryDay : Nat) (renewedBeforeExpiry activelyLifted : Bool) :
    SeizureQueries :=
  ⟨!activelyLifted, !activelyLifted && (decide (day ≤ expiryDay) || renewedBeforeExpiry)⟩

theorem seizure_not_lifted_separated_from_still_effective :
    evalSeizureQueries 20 15 false false = ⟨true, false⟩ ∧
    evalSeizureQueries 20 15 true false = ⟨true, true⟩ := by
  decide

/-- Primitive P4 (`FeeUnit`): Statutory exemption & partial-reduction balance checking. -/
def feeUnitSatisfied (required reduction paid : Nat) (statutoryExempt : Bool) : Bool :=
  if statutoryExempt then true
  else decide (required - reduction ≤ paid)

theorem feeUnit_exempt_and_reduction_balance :
    feeUnitSatisfied 1000 0 0 true = true ∧
    feeUnitSatisfied 1000 600 400 false = true ∧
    feeUnitSatisfied 1000 600 399 false = false := by
  decide

end JurisLean.UnifiedOntology2026
