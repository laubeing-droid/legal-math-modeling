import JurisLean.UnifiedOntology2026.InputDerived
import JurisLean.UnifiedOntology2026.V16UnifiedKernel

/- M160. A view of an identified proposition at a source and observation time.
   Orthogonal predicates may coexist. An evidence-only client must retain the
   envelope when projecting. No court decision or effective law is inferred. -/
namespace JurisLean.Ingestion.EpistemicStateContract
open JurisLean.UnifiedOntology2026

inductive Layer where
  | claim | submitted | verified | found | legalAssessment
  deriving DecidableEq, Repr

inductive TextState where
  | unknown | unmentioned | blankInContract | stated
  deriving DecidableEq, Repr

inductive Participation where
  | unknown | absent | appeared
  deriving DecidableEq, Repr

inductive Reach where
  | unknown | domestic | outsideTerritory
  deriving DecidableEq, Repr

structure Observation where
  attendance : Participation
  filedAnswer : Option Bool
  textState : TextState
  reach : Reach
  support : Option Info4
  deriving DecidableEq, Repr

def embed (i : Info4) : Observation := ⟨.unknown, none, .unknown, .unknown, some i⟩
def forget (o : Observation) : Option Info4 := o.support

theorem recover (i : Info4) : forget (embed i) = some i := rfl
theorem faithful {i j : Info4} (h : embed i = embed j) : i = j := by
  have e := congrArg forget h
  exact Option.some.inj (show some i = some j from e)

def evidenceView : Option Info4 → TriVal
  | some .posOnly => .vTrue
  | some .negOnly => .vFalse
  | _ => .unknown

-- Restriction to an applicable statutory exception. Raw support survives.
structure RuleView where
  general : Option Info4
  exception : Option Info4
  applies : Bool
  outcome : TriVal
  deriving DecidableEq, Repr

def applyRule (g e : Option Info4) (a : Bool) : RuleView :=
  ⟨g, e, a, evalGeneralWithException (evidenceView g) (evidenceView e)
    (if a then .vTrue else .vFalse)⟩

def defeated (v : RuleView) : Bool :=
  decide (evidenceView v.general = .vTrue ∧ v.outcome = .vFalse)

theorem defeat_iff (g e : Option Info4) (a : Bool) :
    defeated (applyRule g e a) = true ↔
      g = some .posOnly ∧ e = some .posOnly ∧ a = true := by
  cases g with
  | none => cases e with
    | none => cases a <;> decide
    | some j => cases j <;> cases a <;> decide
  | some i => cases e with
    | none => cases i <;> cases a <;> decide
    | some j => cases i <;> cases j <;> cases a <;> decide

theorem keeps_channels (g e : Option Info4) (a : Bool) :
    (applyRule g e a).general = g ∧ (applyRule g e a).exception = e := ⟨rfl, rfl⟩

inductive Mark where
  | absentParty | unmentionedInText | contractualBlank | foreignLocation
  | evidence (info : Info4) | defeatedByException
  deriving DecidableEq, Repr

def marks (o : Observation) (ex : Option Info4) (a : Bool) : List Mark :=
  (if o.attendance = .absent then [Mark.absentParty] else []) ++
  (match o.textState with
    | .unmentioned => [Mark.unmentionedInText]
    | .blankInContract => [Mark.contractualBlank]
    | .stated | .unknown => []) ++
  (if o.reach = .outsideTerritory then [Mark.foreignLocation] else []) ++
  (match o.support with | none => [] | some i => [Mark.evidence i]) ++
  (if defeated (applyRule o.support ex a) then [Mark.defeatedByException] else [])

theorem distinct_marks :
    [Mark.absentParty, .unmentionedInText, .contractualBlank, .foreignLocation,
     .evidence .negOnly, .evidence .posOnly, .evidence .contested, .defeatedByException,
     .evidence .blank].Nodup := by decide

theorem no_new_observations (i : Info4) :
    marks (embed i) none false = [.evidence i] := by
  cases i <;> decide

-- A foreign place is a geographic annotation only. Applicability and
-- competence are separate legal findings not returned by marks.
theorem no_new_location (i : Info4) :
    (embed i).reach = .unknown ∧ (embed i).textState = .unknown ∧
    (embed i).filedAnswer = none ∧ (embed i).attendance = .unknown :=
  ⟨rfl, rfl, rfl, rfl⟩

def fillCandidate (o : Observation) (conditionsEstablished : Bool) : Bool :=
  decide (o.textState = .blankInContract) && conditionsEstablished

-- Synthetic projections of the visible issue conditions, not conclusions about any party.
def case2 : Observation := ⟨.absent, some false, .blankInContract, .domestic, none⟩
def wind : Observation := ⟨.unknown, none, .unmentioned, .outsideTerritory, none⟩
theorem two_cases :
    marks case2 none false = [.absentParty, .contractualBlank] ∧
    marks wind none false = [.unmentionedInText, .foreignLocation] ∧
    fillCandidate wind true = false ∧ fillCandidate case2 false = false ∧
    fillCandidate case2 true = true := by decide

theorem participation_variants :
    forget { case2 with attendance := .appeared } = none ∧
    marks { case2 with attendance := .appeared, support := some .negOnly } none false =
      [.contractualBlank, .evidence .negOnly] ∧
    marks { case2 with filedAnswer := some true, support := some .posOnly } (some .posOnly) true =
      [.absentParty, .contractualBlank, .evidence .posOnly, .defeatedByException] ∧
    (applyRule (some .posOnly) (some .contested) true).outcome = .unknown := by decide

-- Minor units belong to the specified currency. Unknown values are not zero.
abbrev CurrencyCode := String
structure Quantity where
  minor : Option Int
  currency : Option CurrencyCode
  layer : Layer
  deriving DecidableEq, Repr

structure Entry where
  document : DocID
  version : Nat
  position : String
  speaker : Ent
  observedAt : Nat
  proposition : String
  layer : Layer
  observation : Observation
  requests : List String
  amounts : List Quantity

-- Unit arithmetic only. This function confers no permission to combine debts.
private def addKnown (p q : Quantity) : Option Quantity := do
  let a ← p.minor
  let b ← q.minor
  let c ← p.currency
  let d ← q.currency
  if c = d ∧ p.layer = q.layer then
    return ⟨some (a+b), some c, p.layer⟩
  else none

structure LedgerKey where
  creditor : Nat
  debtor : Nat
  obligation : Nat
  period : Nat
  basis : String
  deriving DecidableEq

-- Given an already established additive basis and distinct verified line identities.
-- This still does not adjudicate set-off, valuation or proof of payment.
def subtotal (left right : LedgerKey) (i j : Nat) (p q : Quantity) : Option Quantity :=
  if left = right ∧ i ≠ j then addKnown p q else none

theorem subtotal_requires_identity (l r : LedgerKey) (i j : Nat) (p q : Quantity)
    (h : subtotal l r i j p q ≠ none) : l = r ∧ i ≠ j := by
  by_cases ok : l = r ∧ i ≠ j
  · exact ok
  · exact False.elim (h (by simp [subtotal, ok]))

def visibleOnly : Quantity := ⟨none, none, .claim⟩
def usd : Quantity := ⟨some 100, some "USD", .claim⟩
def cny : Quantity := ⟨some 100, some "CNY", .claim⟩
theorem quantity_variants :
    visibleOnly.minor = none ∧ [usd,cny].length = 2 ∧
    addKnown usd cny = none ∧ addKnown visibleOnly cny = none ∧
    addKnown cny { cny with layer := .found } = none ∧
    addKnown usd usd = some ⟨some 200, some "USD", .claim⟩ := by decide

theorem independent_amounts :
    let k : LedgerKey := ⟨1,2,3,4,"principal"⟩
    subtotal k k 7 8 usd usd = some ⟨some 200, some "USD", .claim⟩ ∧
    subtotal k k 7 7 usd usd = none ∧
    subtotal k { k with creditor := 3 } 7 8 usd usd = none ∧
    subtotal k { k with debtor := 4 } 7 8 usd usd = none ∧
    subtotal k { k with obligation := 9 } 7 8 usd usd = none ∧
    subtotal k { k with period := 5 } 7 8 usd usd = none ∧
    subtotal k k 7 8 usd cny = none := by decide

theorem same_proposition_distinct_sources (first second : Entry)
    (h : first.document ≠ second.document ∨ first.version ≠ second.version ∨
      first.position ≠ second.position ∨ first.speaker ≠ second.speaker ∨
      first.observedAt ≠ second.observedAt ∨ first.proposition ≠ second.proposition ∨
      first.layer ≠ second.layer) : first ≠ second := by
  intro e
  subst second
  simp at h

inductive Update where
  | correctRecord (observedAt concerns : Nat)
  | newAct (occurredAt : Nat)
  deriving DecidableEq, Repr
theorem correction_not_act (t u : Nat) : Update.correctRecord t u ≠ Update.newAct u := by
  intro h
  cases h

#print axioms no_new_observations
#print axioms no_new_location
#print axioms independent_amounts
#print axioms subtotal_requires_identity
#print axioms same_proposition_distinct_sources
#print axioms recover
#print axioms faithful
#print axioms defeat_iff
#print axioms keeps_channels
#print axioms distinct_marks
#print axioms two_cases
#print axioms participation_variants
#print axioms quantity_variants
#print axioms correction_not_act
end JurisLean.Ingestion.EpistemicStateContract
