import JurisLean.DDLDefinitions

/- The legacy predicate is a screening predicate. Preserve its old theorems.
For a specific dated, currently applicable, unconditional payment obligation,
ask the narrower question of nonperformance at the evaluation cut.
The finding labels must come from verified facts about this exact obligation.
No inference from silence, no determination of fault, excuse or liability. -/
namespace JurisLean.Experimental.ObligationScreen

def screen := directViolation

theorem predicate_ignored (n : Norm) (f : LegalFact) (s : String) :
    screen n { f with predicate := s } ↔ screen n f := Iff.rfl

structure BoundPayment where
  norm : NormId
  actor : Party
  action : String
  due : Nat
  fact : LegalFact

inductive Answer where
  | outside | unknown | timely | unmet
  deriving DecidableEq

def atCut (n : Norm) (expectedDue cut : Nat) (p : BoundPayment) : Answer :=
  if n.modality ≠ .obligation ∨ n.active = false ∨ cut < expectedDue then .outside
  else if p.norm ≠ n.id ∨ p.actor ≠ n.actor ∨ p.action ≠ n.action ∨
    p.due ≠ expectedDue ∨ p.fact.slice ≠ n.slice ∨ p.fact.verified = false then .unknown
  else if p.fact.predicate = "paid-by-due" then .timely
  else if p.fact.predicate = "unpaid-at-due" then .unmet
  else .unknown

theorem unmet_requires_finding (n : Norm) (due t : Nat) (p : BoundPayment)
    (h : atCut n due t p = .unmet) :
    p.fact.predicate = "unpaid-at-due" ∧ p.fact.verified = true ∧
    p.norm = n.id ∧ p.actor = n.actor ∧ p.action = n.action ∧ p.due = due ∧
    p.fact.slice = n.slice ∧ n.modality = .obligation ∧ n.active = true ∧ due ≤ t := by
  unfold atCut at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · split at h
        · rename_i he
          simp only [not_or, ne_eq, not_not, Bool.not_eq_false, Nat.not_lt] at h1 h2
          exact ⟨he,h2.2.2.2.2.2,h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1,
            h2.2.2.2.2.1,h1.1,h1.2.1,h1.2.2⟩
        · cases h

def bill := { sliceNorm .contractBreach .obligation with action := "pay" }
def sample (s : String) : BoundPayment :=
  ⟨bill.id,bill.actor,bill.action,20,{ sliceFact .contractBreach with predicate := s }⟩

theorem counterexample :
    screen bill (sample "paid-by-due").fact ∧ screen bill (sample "unpaid-at-due").fact := by
  simp [screen, directViolation, sample, bill, sliceNorm, sliceFact]

theorem corrected :
    atCut bill 20 20 (sample "paid-by-due") = .timely ∧
    atCut bill 20 20 (sample "unpaid-at-due") = .unmet ∧
    atCut bill 20 20 (sample "no-proof") = .unknown ∧
    atCut bill 20 19 (sample "unpaid-at-due") = .outside ∧
    atCut {bill with active := false} 20 20 (sample "unpaid-at-due") = .outside ∧
    atCut {bill with modality := .permission} 20 20 (sample "unpaid-at-due") = .outside ∧
    atCut bill 20 20 {sample "unpaid-at-due" with norm := "other"} = .unknown ∧
    atCut bill 20 20 {sample "unpaid-at-due" with actor := "other"} = .unknown ∧
    atCut bill 20 20 {sample "unpaid-at-due" with due := 10} = .unknown ∧
    atCut bill 20 20 {sample "unpaid-at-due" with action := "deliver"} = .unknown ∧
    atCut bill 20 20 {sample "unpaid-at-due" with fact :=
      {(sample "unpaid-at-due").fact with verified := false}} = .unknown := by decide

#print axioms predicate_ignored
#print axioms unmet_requires_finding
#print axioms counterexample
#print axioms corrected
end JurisLean.Experimental.ObligationScreen
