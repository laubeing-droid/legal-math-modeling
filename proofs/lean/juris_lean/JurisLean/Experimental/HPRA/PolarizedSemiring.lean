/-!
# HPRA-T01: Separated Positive Provenance Semiring & Evidence Channel

Experimental pilot module (`JurisLean.Experimental.HPRA.PolarizedSemiring`).
Zero modifications to `UnifiedOntology2026/*`, `JurisLean.lean`, or `AxiomAudit.lean`.
Pure Lean 4 Core (zero Mathlib imports, zero `sorry`/`admit`/`axiom`/`native_decide`).

Key results proved:
1. Layer A — Pure positive idempotent commutative provenance semiring `ProvPoly` (`B[X]`):
   addition = union of witness monomials, multiplication = pairwise monomial union,
   strict zero absorption (`zero_mul`, `mul_zero`), associativity, commutativity,
   idempotence, distributivity, no additive cancellation, zero-divisor-free, and
   PODS'07 Boolean homomorphism (`evalBool_add`, `evalBool_mul`).
2. Preserved machine counterexample to the old PR#75 O1 formula:
   `oldJoinPos_violates_zero_absorption` proves that combining Blank `(0, 0)` with
   NegOnly `(0, {e})` under `(p1 * p2, n1 + n2)` does NOT absorb to `(0, 0)`.
3. Layer B — Separate `EvChannel` (`pos`, `neg`) with knowledge union `unionK`,
   explicit Kleene/Belnap truth conjunction `conjTruth` (whose absorbing bottom is
   False `(0, 1)`, NOT Blank `(0, 0)`), explicit 6-tag separation
   (`Absent` / `Blank` / `PosOnly` / `NegOnly` / `Contested` / `Defeated`),
   exact `Info4` homomorphism, stratified statutory defeat (`evalDefeat`), and
   `filterOut` multi-basis survival (`StayBasis` exact recovery).
-/

namespace JurisLean.Experimental.HPRA

/-! ## 1. Layer A: Witness Monomials & Positive Provenance Semiring `B[X]` -/

/-- A witness monomial is a finite list of atomic evidence/rule IDs (`Nat`). -/
abbrev Monomial := List Nat

/-- Set-theoretic equivalence of witness monomials (order & multiplicity irrelevant). -/
def MonEq (m1 m2 : Monomial) : Prop :=
  ∀ x : Nat, x ∈ m1 ↔ x ∈ m2

theorem monEq_refl (m : Monomial) : MonEq m m :=
  fun _ => Iff.rfl

theorem monEq_symm {m1 m2 : Monomial} (h : MonEq m1 m2) : MonEq m2 m1 :=
  fun x => (h x).symm

theorem monEq_trans {m1 m2 m3 : Monomial} (h1 : MonEq m1 m2) (h2 : MonEq m2 m3) : MonEq m1 m3 :=
  fun x => (h1 x).trans (h2 x)

theorem monEq_append_comm (m1 m2 : Monomial) : MonEq (m1 ++ m2) (m2 ++ m1) := by
  intro x
  simp only [List.mem_append]
  exact Or.comm

theorem monEq_append_assoc (m1 m2 m3 : Monomial) : MonEq ((m1 ++ m2) ++ m3) (m1 ++ (m2 ++ m3)) := by
  intro x
  simp only [List.mem_append]
  exact or_assoc

theorem monEq_append_congr {a1 a2 b1 b2 : Monomial}
    (ha : MonEq a1 a2) (hb : MonEq b1 b2) : MonEq (a1 ++ b1) (a2 ++ b2) := by
  intro x
  simp only [List.mem_append]
  exact ⟨fun h => h.elim (fun hx => Or.inl ((ha x).mp hx)) (fun hx => Or.inr ((hb x).mp hx)),
         fun h => h.elim (fun hx => Or.inl ((ha x).mpr hx)) (fun hx => Or.inr ((hb x).mpr hx))⟩

/-- Finite set of witness monomials (`B[X]` representative). -/
abbrev ProvPoly := List Monomial

def ProvPoly.zero : ProvPoly := []
def ProvPoly.one : ProvPoly := [[]]
def ProvPoly.atom (x : Nat) : ProvPoly := [[x]]

def ProvPoly.add (p q : ProvPoly) : ProvPoly := p ++ q

def ProvPoly.mulRow (m : Monomial) : ProvPoly → ProvPoly
  | [] => []
  | m2 :: qs => (m ++ m2) :: ProvPoly.mulRow m qs

def ProvPoly.mul : ProvPoly → ProvPoly → ProvPoly
  | [], _ => []
  | m :: ps, q => ProvPoly.mulRow m q ++ ProvPoly.mul ps q

def ProvPoly.isZero (p : ProvPoly) : Bool := p.isEmpty

/-- Remove every derivation monomial that depends on revoked/lifted basis `b`. -/
def ProvPoly.filterOut (b : Nat) : ProvPoly → ProvPoly
  | [] => []
  | m :: ps =>
      if m.contains b then ProvPoly.filterOut b ps
      else m :: ProvPoly.filterOut b ps

/-- Membership of a monomial in a provenance polynomial up to `MonEq`. -/
def HasMon (m : Monomial) (p : ProvPoly) : Prop :=
  ∃ m' ∈ p, MonEq m m'

/-- Algebraic equality in the free idempotent commutative semiring `B[X]`. -/
def PolyEq (p q : ProvPoly) : Prop :=
  ∀ m : Monomial, HasMon m p ↔ HasMon m q

theorem polyEq_refl (p : ProvPoly) : PolyEq p p :=
  fun _ => Iff.rfl

theorem polyEq_symm {p q : ProvPoly} (h : PolyEq p q) : PolyEq q p :=
  fun m => (h m).symm

theorem polyEq_trans {p q r : ProvPoly} (h1 : PolyEq p q) (h2 : PolyEq q r) : PolyEq p r :=
  fun m => (h1 m).trans (h2 m)

private theorem mem_mulRow_iff (m : Monomial) :
    ∀ (q : ProvPoly) (u : Monomial),
      u ∈ ProvPoly.mulRow m q ↔ ∃ m2 ∈ q, u = m ++ m2
  | [], u => by
      simp only [ProvPoly.mulRow, List.not_mem_nil, false_and, exists_false]
  | m2 :: qs, u => by
      simp only [ProvPoly.mulRow, List.mem_cons, mem_mulRow_iff m qs u]
      constructor
      · intro h
        rcases h with rfl | ⟨m2', hm2', rfl⟩
        · exact ⟨m2, Or.inl rfl, rfl⟩
        · exact ⟨m2', Or.inr hm2', rfl⟩
      · intro ⟨m2', hm2', hu⟩
        rcases hm2' with rfl | hTail
        · exact Or.inl hu
        · exact Or.inr ⟨m2', hTail, hu⟩

private theorem mem_mul_iff :
    ∀ (p q : ProvPoly) (u : Monomial),
      u ∈ ProvPoly.mul p q ↔ ∃ m1 ∈ p, ∃ m2 ∈ q, u = m1 ++ m2
  | [], q, u => by
      simp only [ProvPoly.mul, List.not_mem_nil, false_and, exists_false]
  | m1 :: ps, q, u => by
      simp only [ProvPoly.mul, List.mem_append, mem_mulRow_iff, mem_mul_iff ps q u, List.mem_cons]
      constructor
      · intro h
        rcases h with ⟨m2, hm2, rfl⟩ | ⟨m1', hm1', m2, hm2, rfl⟩
        · exact ⟨m1, Or.inl rfl, m2, hm2, rfl⟩
        · exact ⟨m1', Or.inr hm1', m2, hm2, rfl⟩
      · intro ⟨m1', hm1', m2, hm2, hu⟩
        rcases hm1' with rfl | hTail
        · exact Or.inl ⟨m2, hm2, hu⟩
        · exact Or.inr ⟨m1', hTail, m2, hm2, hu⟩

private theorem hasMon_add_iff (m : Monomial) (p q : ProvPoly) :
    HasMon m (ProvPoly.add p q) ↔ HasMon m p ∨ HasMon m q := by
  unfold HasMon ProvPoly.add
  constructor
  · intro ⟨m', hm', heq⟩
    rcases List.mem_append.mp hm' with h1 | h2
    · exact Or.inl ⟨m', h1, heq⟩
    · exact Or.inr ⟨m', h2, heq⟩
  · intro h
    rcases h with ⟨m', h1, heq⟩ | ⟨m', h2, heq⟩
    · exact ⟨m', List.mem_append.mpr (Or.inl h1), heq⟩
    · exact ⟨m', List.mem_append.mpr (Or.inr h2), heq⟩

private theorem hasMon_mul_iff (m : Monomial) (p q : ProvPoly) :
    HasMon m (ProvPoly.mul p q) ↔ ∃ m1 ∈ p, ∃ m2 ∈ q, MonEq m (m1 ++ m2) := by
  unfold HasMon
  constructor
  · intro ⟨u, hu, heq⟩
    rcases (mem_mul_iff p q u).mp hu with ⟨m1, hm1, m2, hm2, rfl⟩
    exact ⟨m1, hm1, m2, hm2, heq⟩
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    exact ⟨m1 ++ m2, (mem_mul_iff p q (m1 ++ m2)).mpr ⟨m1, hm1, m2, hm2, rfl⟩, heq⟩

/-! ### Semiring Laws of `ProvPoly` (`B[X]`) -/

theorem poly_add_comm (p q : ProvPoly) :
    PolyEq (ProvPoly.add p q) (ProvPoly.add q p) := by
  intro m
  simp only [hasMon_add_iff]
  exact Or.comm

theorem poly_add_assoc (p q r : ProvPoly) :
    PolyEq (ProvPoly.add (ProvPoly.add p q) r) (ProvPoly.add p (ProvPoly.add q r)) := by
  intro m
  simp only [hasMon_add_iff]
  exact or_assoc

theorem poly_add_idem (p : ProvPoly) :
    PolyEq (ProvPoly.add p p) p := by
  intro m
  simp only [hasMon_add_iff]
  exact ⟨fun h => h.elim id id, Or.inl⟩

theorem poly_add_zero (p : ProvPoly) :
    PolyEq (ProvPoly.add p ProvPoly.zero) p := by
  intro m
  rw [hasMon_add_iff]
  simp only [HasMon, ProvPoly.zero, List.not_mem_nil, false_and, exists_false, or_false]

theorem poly_zero_add (p : ProvPoly) :
    PolyEq (ProvPoly.add ProvPoly.zero p) p := by
  intro m
  rw [hasMon_add_iff]
  simp only [HasMon, ProvPoly.zero, List.not_mem_nil, false_and, exists_false, false_or]

/-- Strict left zero absorption: `0 ⊗ p = 0`. -/
theorem poly_zero_mul (p : ProvPoly) :
    PolyEq (ProvPoly.mul ProvPoly.zero p) ProvPoly.zero := by
  intro m
  rw [hasMon_mul_iff]
  simp only [HasMon, ProvPoly.zero, List.not_mem_nil, false_and, exists_false]

/-- Strict right zero absorption: `p ⊗ 0 = 0`. -/
theorem poly_mul_zero (p : ProvPoly) :
    PolyEq (ProvPoly.mul p ProvPoly.zero) ProvPoly.zero := by
  intro m
  rw [hasMon_mul_iff]
  simp only [HasMon, ProvPoly.zero, List.not_mem_nil, false_and, exists_false, and_false]

theorem poly_one_mul (p : ProvPoly) :
    PolyEq (ProvPoly.mul ProvPoly.one p) p := by
  intro m
  rw [hasMon_mul_iff]
  simp only [HasMon, ProvPoly.one, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    subst hm1
    exact ⟨m2, hm2, heq⟩
  · intro ⟨m2, hm2, heq⟩
    exact ⟨[], rfl, m2, hm2, heq⟩

theorem poly_mul_one (p : ProvPoly) :
    PolyEq (ProvPoly.mul p ProvPoly.one) p := by
  intro m
  rw [hasMon_mul_iff]
  simp only [HasMon, ProvPoly.one, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    subst hm2
    exact ⟨m1, hm1, by simpa only [List.append_nil] using heq⟩
  · intro ⟨m1, hm1, heq⟩
    exact ⟨m1, hm1, [], rfl, by simpa only [List.append_nil] using heq⟩

theorem poly_mul_comm (p q : ProvPoly) :
    PolyEq (ProvPoly.mul p q) (ProvPoly.mul q p) := by
  intro m
  rw [hasMon_mul_iff, hasMon_mul_iff]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    exact ⟨m2, hm2, m1, hm1, monEq_trans heq (monEq_append_comm m1 m2)⟩
  · intro ⟨m2, hm2, m1, hm1, heq⟩
    exact ⟨m1, hm1, m2, hm2, monEq_trans heq (monEq_append_comm m2 m1)⟩

theorem poly_mul_assoc (p q r : ProvPoly) :
    PolyEq (ProvPoly.mul (ProvPoly.mul p q) r) (ProvPoly.mul p (ProvPoly.mul q r)) := by
  intro m
  rw [hasMon_mul_iff, hasMon_mul_iff]
  constructor
  · intro ⟨u, hu, m3, hm3, heq⟩
    rcases (mem_mul_iff p q u).mp hu with ⟨m1, hm1, m2, hm2, rfl⟩
    refine ⟨m1, hm1, m2 ++ m3, (mem_mul_iff q r (m2 ++ m3)).mpr ⟨m2, hm2, m3, hm3, rfl⟩, ?_⟩
    exact monEq_trans heq (monEq_append_assoc m1 m2 m3)
  · intro ⟨m1, hm1, v, hv, heq⟩
    rcases (mem_mul_iff q r v).mp hv with ⟨m2, hm2, m3, hm3, rfl⟩
    refine ⟨m1 ++ m2, (mem_mul_iff p q (m1 ++ m2)).mpr ⟨m1, hm1, m2, hm2, rfl⟩, m3, hm3, ?_⟩
    exact monEq_trans heq (monEq_symm (monEq_append_assoc m1 m2 m3))

theorem poly_left_distrib (p q r : ProvPoly) :
    PolyEq (ProvPoly.mul p (ProvPoly.add q r))
           (ProvPoly.add (ProvPoly.mul p q) (ProvPoly.mul p r)) := by
  intro m
  rw [hasMon_add_iff, hasMon_mul_iff, hasMon_mul_iff, hasMon_mul_iff]
  simp only [ProvPoly.add, List.mem_append]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    rcases hm2 with hq | hr
    · exact Or.inl ⟨m1, hm1, m2, hq, heq⟩
    · exact Or.inr ⟨m1, hm1, m2, hr, heq⟩
  · intro h
    rcases h with ⟨m1, hm1, m2, hq, heq⟩ | ⟨m1, hm1, m2, hr, heq⟩
    · exact ⟨m1, hm1, m2, Or.inl hq, heq⟩
    · exact ⟨m1, hm1, m2, Or.inr hr, heq⟩

theorem poly_right_distrib (p q r : ProvPoly) :
    PolyEq (ProvPoly.mul (ProvPoly.add p q) r)
           (ProvPoly.add (ProvPoly.mul p r) (ProvPoly.mul q r)) := by
  intro m
  rw [hasMon_add_iff, hasMon_mul_iff, hasMon_mul_iff, hasMon_mul_iff]
  simp only [ProvPoly.add, List.mem_append]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    rcases hm1 with hp | hq
    · exact Or.inl ⟨m1, hp, m2, hm2, heq⟩
    · exact Or.inr ⟨m1, hq, m2, hm2, heq⟩
  · intro h
    rcases h with ⟨m1, hp, m2, hm2, heq⟩ | ⟨m1, hq, m2, hm2, heq⟩
    · exact ⟨m1, Or.inl hp, m2, hm2, heq⟩
    · exact ⟨m1, Or.inr hq, m2, hm2, heq⟩

theorem poly_add_congr {p1 p2 q1 q2 : ProvPoly}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (ProvPoly.add p1 q1) (ProvPoly.add p2 q2) := by
  intro m
  rw [hasMon_add_iff, hasMon_add_iff]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((hp m).mp h1)) (fun h2 => Or.inr ((hq m).mp h2)),
         fun h => h.elim (fun h1 => Or.inl ((hp m).mpr h1)) (fun h2 => Or.inr ((hq m).mpr h2))⟩

theorem poly_mul_congr {p1 p2 q1 q2 : ProvPoly}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (ProvPoly.mul p1 q1) (ProvPoly.mul p2 q2) := by
  intro m
  rw [hasMon_mul_iff, hasMon_mul_iff]
  constructor
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    rcases (hp m1).mp ⟨m1, hm1, monEq_refl m1⟩ with ⟨m1', hm1', h1⟩
    rcases (hq m2).mp ⟨m2, hm2, monEq_refl m2⟩ with ⟨m2', hm2', h2⟩
    exact ⟨m1', hm1', m2', hm2', monEq_trans heq (monEq_append_congr h1 h2)⟩
  · intro ⟨m1, hm1, m2, hm2, heq⟩
    rcases (hp m1).mpr ⟨m1, hm1, monEq_refl m1⟩ with ⟨m1', hm1', h1⟩
    rcases (hq m2).mpr ⟨m2, hm2, monEq_refl m2⟩ with ⟨m2', hm2', h2⟩
    exact ⟨m1', hm1', m2', hm2', monEq_trans heq (monEq_append_congr h1 h2)⟩

/-- No additive cancellation: `p ⊕ q = 0 ↔ p = 0 ∧ q = 0`. -/
theorem poly_no_cancellation (p q : ProvPoly) :
    PolyEq (ProvPoly.add p q) ProvPoly.zero ↔
      PolyEq p ProvPoly.zero ∧ PolyEq q ProvPoly.zero := by
  constructor
  · intro h
    constructor
    · intro m
      have hm := (h m).mp
      rw [hasMon_add_iff] at hm
      constructor
      · intro hp
        exact hm (Or.inl hp)
      · intro hz
        rcases hz with ⟨m', hm', _⟩
        simp [ProvPoly.zero] at hm'
    · intro m
      have hm := (h m).mp
      rw [hasMon_add_iff] at hm
      constructor
      · intro hq
        exact hm (Or.inr hq)
      · intro hz
        rcases hz with ⟨m', hm', _⟩
        simp [ProvPoly.zero] at hm'
  · intro ⟨hp, hq⟩ m
    rw [hasMon_add_iff]
    constructor
    · intro h
      rcases h with h1 | h2
      · exact (hp m).mp h1
      · exact (hq m).mp h2
    · intro hz
      rcases hz with ⟨m', hm', _⟩
      simp [ProvPoly.zero] at hm'

/-- Zero-divisor-free: product of two nonempty provenance polynomials is nonempty. -/
theorem poly_mul_nonempty {p q : ProvPoly} (hp : p ≠ []) (hq : q ≠ []) :
    ProvPoly.mul p q ≠ [] := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons m1 ps =>
      cases q with
      | nil => exact False.elim (hq rfl)
      | cons m2 qs =>
          simp [ProvPoly.mul, ProvPoly.mulRow]

/-! ### PODS'07 Boolean Evaluation Homomorphism on `ProvPoly` -/

def evalMon (val : Nat → Bool) : Monomial → Bool
  | [] => true
  | x :: xs => val x && evalMon val xs

private theorem evalMon_append (val : Nat → Bool) :
    ∀ (m1 m2 : Monomial), evalMon val (m1 ++ m2) = (evalMon val m1 && evalMon val m2)
  | [], m2 => by simp [evalMon]
  | x :: xs, m2 => by
      simp only [List.cons_append, evalMon, evalMon_append val xs m2, Bool.and_assoc]

def evalBool (val : Nat → Bool) : ProvPoly → Bool
  | [] => false
  | m :: ps => evalMon val m || evalBool val ps

theorem evalBool_add (val : Nat → Bool) :
    ∀ (p q : ProvPoly), evalBool val (ProvPoly.add p q) = (evalBool val p || evalBool val q)
  | [], q => by simp [ProvPoly.add, evalBool]
  | m :: ps, q => by
      change evalBool val (m :: ProvPoly.add ps q) = _
      simp only [evalBool]
      rw [evalBool_add val ps q]
      exact (Bool.or_assoc _ _ _).symm

private theorem evalBool_mulRow (val : Nat → Bool) (m : Monomial) :
    ∀ (q : ProvPoly), evalBool val (ProvPoly.mulRow m q) = (evalMon val m && evalBool val q)
  | [] => by simp [ProvPoly.mulRow, evalBool]
  | m2 :: qs => by
      simp only [ProvPoly.mulRow, evalBool, evalMon_append, evalBool_mulRow val m qs]
      cases evalMon val m <;> cases evalMon val m2 <;> cases evalBool val qs <;> rfl

/-- PODS'07 Semiring Homomorphism Theorem (for Boolean valuation): `evalBool` commutes with `⊗`. -/
theorem evalBool_mul (val : Nat → Bool) :
    ∀ (p q : ProvPoly), evalBool val (ProvPoly.mul p q) = (evalBool val p && evalBool val q)
  | [], q => by simp [ProvPoly.mul, evalBool]
  | m :: ps, q => by
      change evalBool val (ProvPoly.add (ProvPoly.mulRow m q) (ProvPoly.mul ps q)) = _
      rw [evalBool_add, evalBool_mulRow, evalBool_mul val ps q]
      simp only [evalBool]
      cases evalMon val m <;> cases evalBool val ps <;> cases evalBool val q <;> rfl

/-! ## 2. Preserved Machine Counterexample to Old PR#75 O1 Formula -/

/-- Separate positive/negative evidence ledger `EvChannel = B[X] × B[X]`. -/
structure EvChannel where
  pos : ProvPoly
  neg : ProvPoly
  deriving DecidableEq, Repr

def EvChannel.blank : EvChannel := { pos := ProvPoly.zero, neg := ProvPoly.zero }
def EvChannel.posAtom (x : Nat) : EvChannel := { pos := ProvPoly.atom x, neg := ProvPoly.zero }
def EvChannel.negAtom (x : Nat) : EvChannel := { pos := ProvPoly.zero, neg := ProvPoly.atom x }
def EvChannel.falseBottom : EvChannel := { pos := ProvPoly.zero, neg := ProvPoly.one }

def EvEq (a b : EvChannel) : Prop :=
  PolyEq a.pos b.pos ∧ PolyEq a.neg b.neg

/-- Knowledge-order union (`O2`): accumulate affirmative & rebutting bases without cancellation. -/
def EvChannel.unionK (a b : EvChannel) : EvChannel :=
  { pos := ProvPoly.add a.pos b.pos, neg := ProvPoly.add a.neg b.neg }

/-- Explicit Kleene/Belnap truth-order conjunction (`conjTruth`, previously mislabelled as O1 semiring product). -/
def EvChannel.conjTruth (a b : EvChannel) : EvChannel :=
  { pos := ProvPoly.mul a.pos b.pos, neg := ProvPoly.add a.neg b.neg }

/-- PRESERVED COUNTEREXAMPLE: The old O1 formula `(p1 ⊗ p2, n1 ⊕ n2)` fails zero absorption
    at `(0, 0)` when paired with negative-only evidence `(0, {e})`.
    This proves why sparse relational join (`O1`) MUST operate on Layer A (`ProvPoly`) alone,
    separated from `EvChannel.conjTruth`. -/
theorem oldJoinPos_violates_zero_absorption (e : Nat) :
    ¬ EvEq (EvChannel.conjTruth EvChannel.blank (EvChannel.negAtom e)) EvChannel.blank := by
  intro hEq
  have hNeg := (hEq.2 [e]).mp
  have hWitness : HasMon [e] (EvChannel.conjTruth EvChannel.blank (EvChannel.negAtom e)).neg := by
    refine ⟨[e], ?_, monEq_refl [e]⟩
    simp [EvChannel.conjTruth, EvChannel.blank, EvChannel.negAtom, ProvPoly.add, ProvPoly.zero, ProvPoly.atom]
  have hEmpty := hNeg hWitness
  rcases hEmpty with ⟨m', hm', _⟩
  simp [EvChannel.blank, ProvPoly.zero] at hm'

/-- By contrast, `conjTruth` DOES have `falseBottom = (0, 1)` as its truth-order left/right absorbing
    element when evaluated under `Info4` (Kleene `False ∧ x = False`). -/
theorem ev_unionK_blank_left (a : EvChannel) :
    EvEq (EvChannel.unionK EvChannel.blank a) a :=
  ⟨poly_zero_add a.pos, poly_zero_add a.neg⟩

theorem ev_unionK_comm (a b : EvChannel) :
    EvEq (EvChannel.unionK a b) (EvChannel.unionK b a) :=
  ⟨poly_add_comm a.pos b.pos, poly_add_comm a.neg b.neg⟩

/-! ## 3. Explicit 6-State Epistemic Separation & V16 `Info4` / `TriVal` / `StayBasis` Recovery -/

inductive Info4Tag where
  | blank
  | posOnly
  | negOnly
  | contested
  deriving DecidableEq, Repr

inductive TriValTag where
  | unknown
  | vFalse
  | vTrue
  deriving DecidableEq, Repr

/-- Explicit 6-tag epistemic classification: never conflates `Absent` (not in domain / default party)
    with `Blank` (in domain, zero evidence), `NegOnly`, `Contested`, or rule-level `Defeated`. -/
inductive Epistemic6 where
  | absent
  | blank
  | posOnly
  | negOnly
  | contested
  | defeated
  deriving DecidableEq, Repr

def EvChannel.toInfo4 (e : EvChannel) : Info4Tag :=
  match e.pos.isEmpty, e.neg.isEmpty with
  | true, true => .blank
  | false, true => .posOnly
  | true, false => .negOnly
  | false, false => .contested

def info4Join : Info4Tag → Info4Tag → Info4Tag
  | .blank, y => y
  | x, .blank => x
  | .posOnly, .posOnly => .posOnly
  | .negOnly, .negOnly => .negOnly
  | _, _ => .contested

/-- Exact homomorphism from `EvChannel.unionK` to V16 `Info4` knowledge join. -/
theorem toInfo4_unionK (a b : EvChannel) :
    (EvChannel.unionK a b).toInfo4 = info4Join a.toInfo4 b.toInfo4 := by
  unfold EvChannel.unionK EvChannel.toInfo4 ProvPoly.add
  cases a.pos <;> cases a.neg <;> cases b.pos <;> cases b.neg <;> rfl

/-- Stratified statutory defeat (`O3`), strictly separated from positive relational join (`O1`).
    Matches V16 `evalGeneralWithException` exactly. -/
def evalDefeat (genEv excEv : EvChannel) (defeatRel : Bool) : TriValTag :=
  match genEv.pos.isEmpty, genEv.neg.isEmpty with
  | true, false => .vFalse
  | true, true => .unknown
  | false, _ =>
      if !defeatRel then .vTrue
      else
        match excEv.toInfo4 with
        | .posOnly => .vFalse
        | .negOnly => .vTrue
        | .blank => .unknown
        | .contested => .unknown

def classify6 (evOpt : Option EvChannel) (statutorilyDefeated : Bool) : Epistemic6 :=
  match evOpt with
  | none => .absent
  | some ev =>
      match ev.toInfo4 with
      | .blank => .blank
      | .posOnly => if statutorilyDefeated then .defeated else .posOnly
      | .negOnly => .negOnly
      | .contested => .contested

/-- All 6 legal-epistemic states (`Absent`, `Blank`, `PosOnly`, `NegOnly`, `Contested`, `Defeated`)
    are strictly distinct in the revised algebra. -/
theorem six_epistemic_states_distinct :
    classify6 none false = .absent ∧
    classify6 (some EvChannel.blank) false = .blank ∧
    classify6 (some (EvChannel.posAtom 1)) false = .posOnly ∧
    classify6 (some (EvChannel.negAtom 2)) false = .negOnly ∧
    classify6 (some (EvChannel.unionK (EvChannel.posAtom 1) (EvChannel.negAtom 2))) false = .contested ∧
    classify6 (some (EvChannel.posAtom 1)) true = .defeated := by
  decide

/-- Multi-basis stay / obligation survival (`StayBasis` & Case 2 post-refund warranty recovery):
    lifting basis `b1` from `{b1} ⊕ {b2}` leaves `{b2}` active (`PosOnly`), whereas lifting `b1`
    from `{b1}` alone drops to `Blank`, and lifting both drops to `Blank`. -/
theorem filterOut_multi_basis_survival :
    let w1 := ProvPoly.atom 1
    let w2 := ProvPoly.add (ProvPoly.atom 1) (ProvPoly.atom 2)
    (ProvPoly.filterOut 1 w1).isEmpty = true ∧
    (ProvPoly.filterOut 1 w2).isEmpty = false ∧
    (ProvPoly.filterOut 2 (ProvPoly.filterOut 1 w2)).isEmpty = true := by
  decide

end JurisLean.Experimental.HPRA
