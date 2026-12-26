import JurisLean.Experimental.HPRA.KRelationCoupling
import JurisLean.UnifiedOntology2026.InputDerived

/-!
Isolated positive source bridge for #159. The checked input is a structured
transcription, not a proof of transcription accuracy, legal effect, or truth.
The immutable dictionary is local to one snapshot and is shared by all joins.
Never reuse its natural-number offsets across snapshots. HPRA MonEq forgets
multiplicities (in particular x*x and x have the same set of witnesses).
-/

namespace JurisLean.Ingestion.SourceProvenanceBridge

open JurisLean.Experimental.HPRA
open JurisLean.UnifiedOntology2026

inductive Reading where
  | claim | rebuttal | submitted | verified | finding | exceptionRule | assessment
  deriving DecidableEq

structure Mark where
  line : Nat
  quoteText : String
  reading : Reading
  observer : Ent
  asOf : Nat
  deriving DecidableEq

def Reading.tag : Reading → String
  | .claim => "claim"
  | .rebuttal => "rebuttal"
  | .submitted => "submitted"
  | .verified => "verified"
  | .finding => "finding"
  | .exceptionRule => "exception"
  | .assessment => "assessment"

/-- One exact raw fragment per observation. A copied fragment pins the version
    of its parent as well as the DocID supplied in DocRecord.copyOf. -/
def fragment (m : Mark) (parentVersion : Option Nat) : PayloadVal :=
  .pair m.reading.tag (.list [.num (.ofNat m.line), .atom m.quoteText,
    match parentVersion with
    | none => .atom "original"
    | some v => .pair "parent_version" (.num (.ofNat v))])

inductive SourceAnchor where
  | document (id : DocID) (version : Nat) (speaker : Ent) (proposition : String)
      (positive : Bool) (mark : Mark) (copyOf : Option DocID) (parentVersion : Option Nat)
  | clause (key : NormKey)
  | unresolved
  deriving DecidableEq

def anchor (d : DocRecord) (m : Mark) (v : Option Nat) : SourceAnchor :=
  .document d.docId d.ver d.sourceEnt d.targetFact d.polarity m d.copyOf v

/-- Only verified positive support enters this relation. Other readings remain
    in the source ledger. Visibility is checked for the named observer. -/
structure Supports (x : ValidatedInput) (d : DocRecord) (m : Mark) (v : Option Nat) : Prop where
  inLedger : d ∈ x.raw.docLedger
  bound : d.payload = fragment m v
  located : m.line > 0
  quoted : m.quoteText ≠ ""
  named : d.targetFact ≠ ""
  direction : d.polarity = true
  status : m.reading = .verified
  visible : ∃ t, d.tVis m.observer = some t ∧ t ≤ m.asOf

/-- A clause token denotes registered text only. It cannot establish that a
    rule applies. Copies require the previous path, including its root. -/
inductive Path (x : ValidatedInput) : List SourceAnchor → Prop where
  | original {d : DocRecord} {m : Mark} (h : Supports x d m none)
      (root : d.copyOf = none) : Path x [anchor d m none]
  | copy {d p : DocRecord} {m pm : Mark} {v : Option Nat} {tail : List SourceAnchor}
      (h : Supports x d m (some p.ver)) (parent : d.copyOf = some p.docId)
      (topic : d.targetFact = p.targetFact) (observer : m.observer = pm.observer)
      (clock : m.asOf = pm.asOf)
      (previous : Path x (anchor p pm v :: tail)) :
      Path x (anchor d m (some p.ver) :: anchor p pm v :: tail)
  | clause {n : NormKey} (registered : n ∈ x.raw.inst.norms) : Path x [.clause n]

def Registered (x : ValidatedInput) (a : SourceAnchor) : Prop :=
  (∃ d m v, Supports x d m v ∧ a = anchor d m v) ∨
  (∃ n ∈ x.raw.inst.norms, a = .clause n)

theorem path_registered {x : ValidatedInput} {as : List SourceAnchor}
    (h : Path x as) : ∀ a ∈ as, Registered x a := by
  induction h with
  | original h _ =>
      intro a ha
      simp only [List.mem_singleton] at ha
      exact Or.inl ⟨_, _, _, h, ha⟩
  | copy h _ _ _ _ _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with he | ht
      · exact Or.inl ⟨_, _, _, h, he⟩
      · exact ih a ht
  | clause hn =>
      intro a ha
      simp only [List.mem_singleton] at ha
      exact Or.inr ⟨_, hn, ha⟩

abbrev Book := List SourceAnchor

def decode (book : Book) (i : Nat) : SourceAnchor :=
  book[i]?.getD .unresolved

def traceAnchors (book : Book) (p : ProvPoly) : List (List SourceAnchor) :=
  p.map (fun m => m.map (decode book))

/-- Dictionary lookup uses the full observation. No row accepts an evidence ID.
    Low-level algebra only. Use checkedRows at ingestion. -/
def encode (book : Book) (as : List SourceAnchor) : Monomial :=
  as.map (fun a => book.findIdx (fun b => decide (b = a)))

structure Entry (x : ValidatedInput) (α : Type) where
  key : α
  lineage : List SourceAnchor
  valid : Path x lineage

variable {x : ValidatedInput} {α K A B : Type}

def issue (book : Book) (e : Entry x α) : Option (α × ProvPoly) :=
  let m := encode book e.lineage
  if m.map (decode book) = e.lineage then some (e.key, [m]) else none

private def rows (book : Book) (es : List (Entry x α)) : PosRel α :=
  es.filterMap (issue book)

def Grounded (x : ValidatedInput) (book : Book) (p : ProvPoly) : Prop :=
  ∀ m ∈ p, ∀ i ∈ m, Registered x (decode book i)

def ClosedRows (x : ValidatedInput) (book : Book) (r : PosRel α) : Prop :=
  ∀ row ∈ r, Grounded x book row.2

theorem rows_closed (book : Book) (es : List (Entry x α)) :
    ClosedRows x book (rows book es) := by
  intro row hr
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hr
  simp only [issue] at he
  split at he
  · rename_i ht
    cases he
    intro m hm i hi
    simp only [List.mem_singleton] at hm
    subst m
    apply path_registered e.valid
    rw [← ht]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  · cases he

/- The exported ingestion boundary. trusted is an independent annotation of
the exact document fragment (or clause), not a function of a requested key.
The annotation must cover every link, including the original under a copy.
It may admit several complete keys per fragment. It cannot prove that the
annotator's interpretation was right. -/
structure Scope where
  subject : Ent
  event : String
  eventTime : Nat
  condition : String
  deriving DecidableEq

abbrev FactKey := Scope × String

def permits (trusted : SourceAnchor → List FactKey) (k : FactKey) (a : SourceAnchor) : Bool :=
  decide (k ∈ trusted a) && match a with
    | .document _ _ _ fact _ _ _ _ => decide (k.2 = fact)
    | .clause _ => true
    | .unresolved => false

def authorized (trusted : SourceAnchor → List FactKey) (e : Entry x FactKey) : Bool :=
  e.lineage.all (permits trusted e.key)

def complete (book : Book) (e : Entry x FactKey) : Bool :=
  decide ((encode book e.lineage).map (decode book) = e.lineage)

inductive Checked where
  | missingBinding | unlicensed | ok (value : PosRel FactKey)
  deriving DecidableEq

def checkedRows (book : Book) (trusted : SourceAnchor → List FactKey)
    (es : List (Entry x FactKey)) : Checked :=
  if es.all (complete book) then
    if es.all (authorized trusted) then .ok (rows book es) else .unlicensed
  else .missingBinding

theorem checked_exact (book : Book) (trusted : SourceAnchor → List FactKey)
    (es : List (Entry x FactKey)) (r : PosRel FactKey)
    (h : checkedRows book trusted es = .ok r) :
    ClosedRows x book r ∧ ∀ e ∈ es,
      (e.key, [encode book e.lineage]) ∈ r ∧
      (encode book e.lineage).map (decode book) = e.lineage ∧
      ∀ a ∈ e.lineage, permits trusted e.key a = true := by
  unfold checkedRows at h
  split at h
  · rename_i hd
    split at h
    · rename_i ha
      cases h
      refine ⟨rows_closed _ _, ?_⟩
      intro e he
      have hc : (encode book e.lineage).map (decode book) = e.lineage :=
        of_decide_eq_true (List.all_eq_true.mp hd e he)
      have hp := List.all_eq_true.mp ha e he
      exact ⟨List.mem_filterMap.mpr ⟨e, he, by simp [issue, hc]⟩, hc, List.all_eq_true.mp hp⟩
    · cases h
  · cases h

theorem grounded_add {book : Book} {p q : ProvPoly}
    (hp : Grounded x book p) (hq : Grounded x book q) :
    Grounded x book (ProvPoly.add p q) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (hp m) (hq m)

theorem grounded_mulRow {book : Book} {m : Monomial} {q : ProvPoly}
    (hm : ∀ i ∈ m, Registered x (decode book i)) (hq : Grounded x book q) :
    Grounded x book (ProvPoly.mulRow m q) := by
  induction q with
  | nil => intro u hu; cases hu
  | cons n ns ih =>
      intro u hu
      rcases List.mem_cons.mp hu with he | ht
      · subst u
        intro i hi
        exact (List.mem_append.mp hi).elim (hm i) (hq n (by simp) i)
      · exact ih (fun v hv => hq v (List.mem_cons.mpr (Or.inr hv))) u ht

theorem grounded_mul {book : Book} {p q : ProvPoly}
    (hp : Grounded x book p) (hq : Grounded x book q) :
    Grounded x book (ProvPoly.mul p q) := by
  induction p with
  | nil => intro u hu; cases hu
  | cons m ms ih =>
      exact grounded_add (grounded_mulRow (hp m (by simp)) hq)
        (ih (fun v hv => hp v (List.mem_cons.mpr (Or.inr hv))))

theorem closed_joinRow [BEq K] {book : Book} {p : ProvPoly}
    (k : K) (a : A) (r : PosRel (K × B))
    (hp : Grounded x book p) (hr : ClosedRows x book r) :
    ClosedRows x book (PosRel.joinRow k a p r) := by
  induction r with
  | nil => intro row h; cases h
  | cons row rest ih =>
      rcases row with ⟨⟨l, b⟩, q⟩
      have tail := ih (fun v hv => hr v (List.mem_cons.mpr (Or.inr hv)))
      simp only [PosRel.joinRow]
      split
      · intro v hv
        rcases List.mem_cons.mp hv with he | ht
        · subst v
          exact grounded_mul hp (hr ((l, b), q) (by simp))
        · exact tail v ht
      · exact tail

/-- Every atom of every physical output row is registered, regardless of
    equality implementation. Iterating this lemma covers arbitrarily many joins. -/
theorem sparseJoin_closed [BEq K] {book : Book}
    {l : PosRel (K × A)} {r : PosRel (K × B)}
    (hl : ClosedRows x book l) (hr : ClosedRows x book r) :
    ClosedRows x book (PosRel.sparseJoin l r) := by
  induction l with
  | nil => intro row h; cases h
  | cons row rest ih =>
      rcases row with ⟨⟨k, a⟩, p⟩
      have first := closed_joinRow k a r (hl ((k, a), p) (by simp)) hr
      have tail := ih (fun v hv => hl v (List.mem_cons.mpr (Or.inr hv)))
      intro v hv
      exact (List.mem_append.mp hv).elim (first v) (tail v)

theorem source_atom_closure [BEq K] (book : Book)
    (l : List (Entry x (K × A))) (r : List (Entry x (K × B))) :
    ∀ row ∈ PosRel.sparseJoin (rows book l) (rows book r),
      ∀ m ∈ row.2, ∀ i ∈ m, Registered x (decode book i) :=
  sparseJoin_closed (rows_closed book l) (rows_closed book r)

/-- Membership is computed on complete rows, not projections of keys, sources
    or clauses that could be permuted independently. -/
theorem lookup_witness [BEq α] (r : PosRel α) (k : α) (m : Monomial) :
    m ∈ PosRel.lookup r k ↔ ∃ row ∈ r, (row.1 == k) = true ∧ m ∈ row.2 := by
  induction r with
  | nil => simp [PosRel.lookup, ProvPoly.zero]
  | cons row rest ih =>
      rcases row with ⟨key, p⟩
      simp only [List.mem_cons, exists_eq_or_imp]
      by_cases h : (key == k) = true
      · simp only [PosRel.lookup, h, ↓reduceIte, true_and, ProvPoly.add, List.mem_append, ih]
      · simp [PosRel.lookup, h, ih]

theorem lookup_grounded [BEq α] {book : Book} {r : PosRel α}
    (h : ClosedRows x book r) (k : α) :
    Grounded x book (PosRel.lookup r k) := by
  intro m hm
  obtain ⟨row, hr, _, hw⟩ := (lookup_witness r k m).mp hm
  exact h row hr m hw

theorem trace_registered {book : Book} {p : ProvPoly} (h : Grounded x book p) :
    ∀ path ∈ traceAnchors book p, ∀ a ∈ path, Registered x a := by
  intro path ht a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact h m hm i hi

theorem lookup_reorder [BEq α] {r s : PosRel α}
    (same : ∀ row, row ∈ r ↔ row ∈ s) (k : α) :
    PolyEq (PosRel.lookup r k) (PosRel.lookup s k) := by
  intro m
  unfold HasMon
  simp only [lookup_witness, same]

/-- Extensional equality preserves whole alternative sets of witnesses,
    including reordering or duplicating rows in either input. -/
theorem join_reorder [BEq K] [LawfulBEq K] [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    {l l' : PosRel (K × A)} {r r' : PosRel (K × B)}
    (left : ∀ row, row ∈ l ↔ row ∈ l') (right : ∀ row, row ∈ r ↔ row ∈ r')
    (k : K) (a : A) (b : B) :
    PolyEq (PosRel.lookup (PosRel.sparseJoin l r) (k, a, b))
           (PosRel.lookup (PosRel.sparseJoin l' r') (k, a, b)) :=
  polyEq_trans (sparseJoin_eq_totalJoin l r k a b)
    (polyEq_trans (poly_mul_congr (lookup_reorder left (k, a)) (lookup_reorder right (k, b)))
      (polyEq_symm (sparseJoin_eq_totalJoin l' r' k a b)))

/-- Exact deletion, in both directions, for arbitrary products and sums. -/
theorem filterOut_exact (i : Nat) (p : ProvPoly) (m : Monomial) :
    m ∈ ProvPoly.filterOut i p ↔ m ∈ p ∧ i ∉ m := by
  induction p with
  | nil => simp [ProvPoly.filterOut]
  | cons n ns ih =>
      by_cases hn : i ∈ n
      · have hc := List.contains_iff_mem.mpr hn
        simp only [ProvPoly.filterOut, hc, ↓reduceIte, ih, List.mem_cons]
        constructor
        · exact fun h => ⟨Or.inr h.1, h.2⟩
        · rintro ⟨he | ht, hw⟩
          · subst m
            exact False.elim (hw hn)
          · exact ⟨ht, hw⟩
      · have hc : ¬ (n.contains i = true) := fun h => hn (List.contains_iff_mem.mp h)
        simp only [ProvPoly.filterOut, hc, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro (he | ⟨ht, hw⟩)
          · subst m
            exact ⟨Or.inl rfl, hn⟩
          · exact ⟨Or.inr ht, hw⟩
        · rintro ⟨he | ht, hw⟩
          · exact Or.inl he
          · exact Or.inr ⟨ht, hw⟩

theorem source_filterOut (i : Nat) (p : ProvPoly) (m : Monomial) :
    HasMon m (ProvPoly.filterOut i p) ↔ HasMon m p ∧ i ∉ m := by
  constructor
  · rintro ⟨n, hn, he⟩
    obtain ⟨hm, hi⟩ := (filterOut_exact i p n).mp hn
    exact ⟨⟨n, hm, he⟩, fun h => hi ((he i).mp h)⟩
  · rintro ⟨⟨n, hn, he⟩, hi⟩
    exact ⟨n, (filterOut_exact i p n).mpr ⟨hn, fun h => hi ((he i).mpr h)⟩, he⟩

theorem positive_laws (p q : ProvPoly) :
    PolyEq (ProvPoly.mul ProvPoly.zero p) ProvPoly.zero ∧
    PolyEq (ProvPoly.mul p ProvPoly.zero) ProvPoly.zero ∧
    (PolyEq (ProvPoly.add p q) ProvPoly.zero ↔
     PolyEq p ProvPoly.zero ∧ PolyEq q ProvPoly.zero) :=
  ⟨poly_zero_mul p, poly_mul_zero p, poly_no_cancellation p q⟩

theorem positive_join [BEq K] [LawfulBEq K] [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (book : Book) (l : List (Entry x (K × A))) (r : List (Entry x (K × B)))
    (k : K) (a : A) (b : B) (val : Nat → Bool) :
    let p := PosRel.lookup (rows book l) (k, a)
    let q := PosRel.lookup (rows book r) (k, b)
    let w := PosRel.lookup (PosRel.sparseJoin (rows book l) (rows book r)) (k, a, b)
    PolyEq w (ProvPoly.mul p q) ∧ evalBool val w = (evalBool val p && evalBool val q) ∧
    Grounded x book w :=
  ⟨sparseJoin_eq_totalJoin _ _ k a b, evalBool_sparseJoin val _ _ k a b,
   lookup_grounded (source_atom_closure book l r) (k, a, b)⟩

theorem same_line_different_direction {x : ValidatedInput}
    {d : DocRecord} {m : Mark} {v : Option Nat} (negative : d.polarity = false) :
    ¬ Supports x d m v := by
  intro h
  have hc := h.direction
  rw [negative] at hc
  cases hc

theorem other_reading_excluded {x : ValidatedInput}
    {d : DocRecord} {m : Mark} {v : Option Nat} (other : m.reading ≠ .verified) :
    ¬ Supports x d m v :=
  fun h => other h.status

/-- Revoking a document version affects every observation of that version,
    even when different speakers or propositions give them different tokens. -/
def fromVersion (id : DocID) (v : Nat) : SourceAnchor → Bool
  | .document d u _ _ _ _ _ _ => decide (d = id ∧ u = v)
  | _ => false

def revokeVersion (book : Book) (id : DocID) (v : Nat) (p : ProvPoly) : ProvPoly :=
  p.filter (fun m => !(m.any (fun i => fromVersion id v (decode book i))))

theorem revokeVersion_exact (book : Book) (id : DocID) (v : Nat)
    (p : ProvPoly) (m : Monomial) :
    m ∈ revokeVersion book id v p ↔
    m ∈ p ∧ ¬ ∃ i ∈ m, fromVersion id v (decode book i) = true := by
  simp [revokeVersion, List.any_eq_true]

/-! Synthetic checks. Line numbers here belong solely to these fixtures. -/
namespace Probe

def loc : Mark := ⟨7, "receipt", .verified, ⟨8⟩, 10⟩

def doc (id ver : Nat) (parent : Option DocID) (pv : Option Nat) : DocRecord :=
  ⟨⟨id⟩, ver, parent, ⟨3⟩, "delivery", true, fragment loc pv, 1, 1, fun _ => some 2⟩

def original := doc 4 1 none none
def duplicate := doc 5 1 (some ⟨4⟩) (some 1)
def replacement := doc 4 2 none none
def ruleB : NormKey := ⟨3, 1, 10, .formalStatute⟩
def ruleC : NormKey := ⟨3, 1, 11, .formalStatute⟩

def snapshot : ValidatedInput :=
  ⟨{ inst := ⟨[ruleB, ruleC]⟩, realityHistory := [],
     docLedger := [original, duplicate, replacement], exclLedger := [], humanJudgments := [] },
   by decide⟩

def a := anchor original loc none
def copyA := anchor duplicate loc (some 1)
def a2 := anchor replacement loc none
def book : Book := [a, .clause ruleB, .clause ruleC, copyA, a2]

abbrev Row := Entry snapshot (Nat × Nat)

def rootRow : Row :=
  ⟨(9, 1), [a], .original (d := original) (m := loc)
    ⟨by simp [snapshot], rfl, by decide, by decide, by decide, rfl, rfl,
      ⟨2, rfl, by decide⟩⟩ rfl⟩

def duplicateRow : Row :=
  ⟨(9, 1), [copyA, a], .copy (d := duplicate) (p := original) (m := loc)
    (pm := loc) (v := none) (tail := [])
    ⟨by simp [snapshot], rfl, by decide, by decide, by decide, rfl, rfl,
      ⟨2, rfl, by decide⟩⟩ rfl rfl rfl rfl rootRow.valid⟩

def replacementRow : Row :=
  ⟨(9, 1), [a2], .original (d := replacement) (m := loc)
    ⟨by simp [snapshot], rfl, by decide, by decide, by decide, rfl, rfl,
      ⟨2, rfl, by decide⟩⟩ rfl⟩

def rb : Row := ⟨(9, 2), [.clause ruleB], .clause (n := ruleB) (by simp [snapshot])⟩
def rc : Row := ⟨(9, 2), [.clause ruleC], .clause (n := ruleC) (by simp [snapshot])⟩

def query (l r : List Row) : ProvPoly :=
  PosRel.lookup (PosRel.sparseJoin (rows book l) (rows book r)) (9, 1, 2)

theorem shared_source :
    let w := query [rootRow] [rb, rc]
    traceAnchors book w = [[a, .clause ruleB], [a, .clause ruleC]] ∧
    ProvPoly.filterOut 1 w = [[0, 2]] ∧ ProvPoly.filterOut 0 w = [] ∧
    query [] [rb, rc] = [] ∧ query [rootRow] [] = [] := by
  decide

theorem copy_and_version :
    let w := query [duplicateRow, replacementRow] [rb]
    traceAnchors book w = [[copyA, a, .clause ruleB], [a2, .clause ruleB]] ∧
    revokeVersion book ⟨4⟩ 1 w = [[4, 1]] ∧
    revokeVersion book ⟨4⟩ 2 w = [[3, 0, 1]] ∧
    issue [copyA] duplicateRow = none ∧ issue [a] replacementRow = none := by
  decide

theorem same_line_distinct :
    let claim := anchor original { loc with reading := .claim } none
    let reply := anchor { original with polarity := false, sourceEnt := ⟨6⟩ }
      { loc with reading := .rebuttal } none
    let another := anchor { original with targetFact := "payment" } loc none
    claim ≠ reply ∧ a ≠ another ∧ a ≠ claim ∧ a ≠ a2 := by
  decide

def scope : Scope := ⟨⟨3⟩, "gate-1", 9, "accepted"⟩
def facts : Entry snapshot FactKey := ⟨(scope,"delivery"), [a], rootRow.valid⟩
def attest (s : SourceAnchor) : List FactKey :=
  if s = a then [(scope,"delivery")] else []

theorem binding_tests :
    checkedRows book attest ([] : List (Entry snapshot FactKey)) = .ok [] ∧
    checkedRows book attest [facts] = .ok [((scope, "delivery"), [[0]])] ∧
    checkedRows [] attest [facts] = .missingBinding ∧
    checkedRows [a] attest [facts, ⟨facts.key,[a2],replacementRow.valid⟩] = .missingBinding ∧
    checkedRows book attest [{ facts with key := (scope,"payment") }] = .unlicensed ∧
    checkedRows book attest [{ facts with key := ({scope with subject := ⟨5⟩},"delivery") }] = .unlicensed ∧
    checkedRows book attest [{ facts with key := ({scope with event := "other"},"delivery") }] = .unlicensed ∧
    checkedRows book attest [{ facts with key := ({scope with eventTime := 8},"delivery") }] = .unlicensed ∧
    checkedRows book attest [{ facts with key := ({scope with condition := "other"},"delivery") }] = .unlicensed := by
  decide

end Probe

#print axioms checked_exact
#print axioms Probe.binding_tests

#print axioms poly_add_comm
#print axioms poly_add_assoc
#print axioms poly_add_idem
#print axioms poly_add_zero
#print axioms poly_zero_add
#print axioms poly_one_mul
#print axioms poly_mul_one
#print axioms poly_mul_comm
#print axioms poly_mul_assoc
#print axioms poly_left_distrib
#print axioms poly_right_distrib
#print axioms poly_zero_mul
#print axioms poly_mul_zero
#print axioms poly_no_cancellation
#print axioms sparseJoin_eq_totalJoin
#print axioms evalBool_sparseJoin
#print axioms oldJoinPos_violates_zero_absorption
#print axioms path_registered
#print axioms rows_closed
#print axioms grounded_add
#print axioms grounded_mulRow
#print axioms grounded_mul
#print axioms closed_joinRow
#print axioms sparseJoin_closed
#print axioms source_atom_closure
#print axioms lookup_witness
#print axioms lookup_grounded
#print axioms trace_registered
#print axioms lookup_reorder
#print axioms join_reorder
#print axioms filterOut_exact
#print axioms source_filterOut
#print axioms positive_laws
#print axioms positive_join
#print axioms same_line_different_direction
#print axioms other_reading_excluded
#print axioms revokeVersion_exact
#print axioms Probe.shared_source
#print axioms Probe.copy_and_version
#print axioms Probe.same_line_distinct

end JurisLean.Ingestion.SourceProvenanceBridge

