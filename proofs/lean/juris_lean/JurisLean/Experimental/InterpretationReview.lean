import JurisLean.Seams.UnifiedW4Interp

/- W4 ConflictOn is structural; adoptableB, ruleBase and representation logs
only certify registration. Neither authorizes an application. This independent
review applies to same-input, same-scope ground readings. It does not choose
between competing laws. Exclusions and grants must be authenticated externally. -/
namespace JurisLean.Experimental.InterpretationReview
open JurisLean.Seams.UnifiedW4Interp

inductive Relation where
  | equivalentHere | incompatible | unresolved
  deriving DecidableEq

def compareAt (x y : InterpCandidate) (facts : List Nat)
    (forbidden : List (Nat × Nat × Nat × Nat)) : Relation :=
  if x.target = y.target ∧ x.scope = y.scope ∧ x.input = y.input ∧
      x.effect = y.effect ∧ x.rule.premises = y.rule.premises then
    if x.rule.conclusion = y.rule.conclusion then .equivalentHere
    else if x.rule.premises.all (fun p => facts.contains p) &&
        (forbidden.contains (x.target,x.scope,x.rule.conclusion,y.rule.conclusion) ||
         forbidden.contains (x.target,x.scope,y.rule.conclusion,x.rule.conclusion)) then
      .incompatible
    else .unresolved
  else .unresolved

structure Grant where
  issuedTo : Nat
  purpose : Nat
  start : Nat
  stop : Nat
  exactReading : InterpCandidate
  verified : Bool

def allowed (actor purpose atTime : Nat) (grants : List Grant) (c : InterpCandidate) : Bool :=
  adoptableB c &&
  (match grants.filter (fun g => g.exactReading.authorityId == c.authorityId &&
      g.exactReading.candId == c.candId) with
  | [g] => decide (g.exactReading = c ∧ g.issuedTo = actor ∧ g.purpose = purpose ∧
      g.start ≤ atTime ∧ atTime < g.stop ∧ g.verified = true)
  | _ => false)

-- Never pass an unverified registration to ruleBase at this boundary.
def pool (actor purpose t : Nat) (ledger : List Grant) (cs : List InterpCandidate) :=
  ruleBase (cs.filter (allowed actor purpose t ledger))

theorem pool_requires_authorization (actor purpose t : Nat)
    (ledger : List Grant) (cs : List InterpCandidate) (r : RuleAst)
    (h : r ∈ pool actor purpose t ledger cs) :
    ∃ c ∈ cs, c.rule = r ∧ adoptableB c = true ∧ allowed actor purpose t ledger c = true := by
  obtain ⟨c,hc,hr,ha⟩ := rule_base_only_adoptable _ r h
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hc
  exact ⟨c,hm,hr,ha,hg⟩

def base : InterpCandidate :=
  ⟨1,.literal,⟨1,[]⟩,2,3,.addRule,⟨1,[4],5⟩,some 6,some 7⟩
def aliasRule := { base with rule := ⟨10,[4],5⟩ }
def contrary := { base with rule := ⟨10,[4],8⟩ }
def grant : Grant := ⟨1,2,10,20,base,true⟩
def second := { aliasRule with candId := 2 }
def secondGrant := { grant with exactReading := second }

theorem same_result_despite_id :
    ConflictOn base aliasRule ∧ compareAt base aliasRule [4] [] = .equivalentHere := by
  unfold ConflictOn
  decide

theorem conflict_tests :
    compareAt base contrary [4] [(2,3,5,8)] = .incompatible ∧
    compareAt contrary base [4] [(2,3,5,8)] = .incompatible ∧
    compareAt base contrary [] [(2,3,5,8)] = .unresolved ∧
    compareAt base contrary [4] [] = .unresolved ∧
    compareAt base contrary [4] [(2,9,5,8)] = .unresolved := by decide

theorem gate_tests :
    ruleBase [base] = [base.rule] ∧
    pool 1 2 10 [] [base] = [] ∧
    pool 1 2 10 [grant] [{base with authorityId := none}] = [] ∧
    pool 1 2 10 [{grant with verified := false}] [base] = [] ∧
    pool 1 2 10 [grant] [{base with scope := 8}] = [] ∧
    pool 1 2 10 [grant] [{base with reasonId := some 9}] = [] ∧
    pool 1 2 10 [grant] [contrary] = [] ∧
    pool 1 2 10 [grant,grant] [base] = [] ∧
    pool 1 2 20 [grant] [base] = [] ∧
    pool 1 2 10 [grant,secondGrant] [base,second] = [base.rule,second.rule] ∧
    pool 1 2 10 [grant] [base] = [base.rule] := by decide

#print axioms pool_requires_authorization
#print axioms same_result_despite_id
#print axioms conflict_tests
#print axioms gate_tests
end JurisLean.Experimental.InterpretationReview
