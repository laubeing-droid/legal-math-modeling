import JurisLean.Ingestion.SourceProvenanceBridge
import JurisLean.Ingestion.EpistemicStateContract

/- Synthetic projections of public problem fields at theory 13122648796be3bdfd8a61f1c8dc534f5538aa2a
(theory/research/cases and run_real_case_v16_vs_hpra.py). The quoted text is the
structured source label, not a fabricated quotation from a case. Numbered entities,
visibility, observation and event indices are test coordinates. No answer fields.
The four-way join tests the specified conditional gate, not a right to payment. -/
namespace JurisLean.Ingestion.AnchorTests
open JurisLean.Experimental.HPRA JurisLean.UnifiedOntology2026
open JurisLean.Ingestion.SourceProvenanceBridge

structure Fragment where
  id : Nat
  ver : Nat
  speaker : Nat
  line : Nat
  label : String
  fact : String
  group : Scope
  deriving DecidableEq

def brt : Scope := ⟨⟨1⟩, "C-A-D/BRT", 1, "tranche80"⟩
def dep : Scope := ⟨⟨2⟩, "A-B/representative", 2, "deposit"⟩
def wnd : Scope := ⟨⟨3⟩, "wind", 3, "stoppage"⟩
def epc : Fragment := ⟨1,1,11,17,"EV_EPC_CONTRACT@SHGNZC1678094235:L17-L19,L55","epc_payment_schedule_60_20_20",brt⟩
def sub : Fragment := ⟨2,1,12,21,"EV_SUB_CONTRACT@SHGNZC1678094235:L21,L55","sub_payment_schedule_60_80_95_100_pay_when_paid",brt⟩
-- Lines in the mutation script, never lines of the original case.
def accept : Fragment := ⟨3,2,13,493,"EV_MUT_BRT_ACCEPTED@MUTATION_TEST_M1:BRT_ACCEPT","brt_whole_project_final_acceptance",brt⟩
def pay : Fragment := ⟨4,2,14,502,"EV_MUT_OWNER_C_20PCT_PAID@MUTATION_TEST_M1:OWNER_C_PAY","owner_c_paid_20pct_brt_settlement",brt⟩
def contract : Fragment := ⟨5,1,15,17,"EV_CONTRACT_20200416@SHGNZC1678093947:L17-L19","contract_clauses_7_2_2_and_7_2_3_and_9_4_blank_XX_months",dep⟩
def bank : Fragment := ⟨6,1,16,21,"EV_BANK_TRANSFER_A_TO_B@SHGNZC1678093947:L21,L45","third_party_A_transferred_100000_to_account_designated_by_rep_B_on_20200403",dep⟩
def owner : Fragment := ⟨7,1,17,17,"EV_EMPLOYER_REASON_STOPPAGE@SPC_WIND_2026:L17","stoppage_caused_by_employer_reason",wnd⟩
def policy : Fragment := ⟨8,1,17,17,"EV_FORCE_MAJEURE_POLICY_STOPPAGE@SPC_WIND_2026:L17","stoppage_caused_by_force_majeure_policy",wnd⟩

def mark (f : Fragment) : Mark := ⟨f.line, f.label, .verified, ⟨9⟩, 10⟩
def doc (f : Fragment) : DocRecord :=
  ⟨⟨f.id⟩,f.ver,none,⟨f.speaker⟩,f.fact,true,fragment (mark f) none,1,1,fun _ => some 2⟩
def token (f : Fragment) := anchor (doc f) (mark f) none
def catalog := [epc, sub, accept, pay, contract, bank, owner, policy]
def book := catalog.map token
def input : ValidatedInput :=
  ⟨{ inst := ⟨[]⟩, realityHistory := [], docLedger := catalog.map doc,
      exclLedger := [], humanJudgments := [] }, by decide⟩

def stamp (a : SourceAnchor) : List FactKey :=
  (catalog.filter (fun f => decide (token f = a))).map (fun f => (f.group, f.fact))

abbrev Item := Entry input FactKey
def item (f : Fragment) (h : f ∈ catalog) (hl : f.line > 0)
    (ht : f.label ≠ "") (hp : f.fact ≠ "") : Item :=
  ⟨(f.group,f.fact), [token f], .original (d := doc f) (m := mark f)
    ⟨List.mem_map.mpr ⟨f, h, rfl⟩, rfl, hl, ht, hp, rfl, rfl, ⟨2,rfl,(by decide : 2 ≤ 10)⟩⟩ rfl⟩
def i1 := item epc (by decide) (by decide) (by decide) (by decide)
def i2 := item sub (by decide) (by decide) (by decide) (by decide)
def i3 := item accept (by decide) (by decide) (by decide) (by decide)
def i4 := item pay (by decide) (by decide) (by decide) (by decide)
def i5 := item contract (by decide) (by decide) (by decide) (by decide)
def i6 := item bank (by decide) (by decide) (by decide) (by decide)
def i7 := item owner (by decide) (by decide) (by decide) (by decide)
def i8 := item policy (by decide) (by decide) (by decide) (by decide)

def liftRows (es : List Item) : Option (PosRel FactKey) :=
  match checkedRows book stamp es with
  | .ok r => some r
  | _ => none

def pair (l r : List Item) (k : Scope) (a b : String) : Option ProvPoly := do
  let s ← liftRows l
  let t ← liftRows r
  return PosRel.lookup (PosRel.sparseJoin s t) (k,a,b)

def gate (l r : List Item) : Option ProvPoly := do
  let c ← liftRows [i1]
  let s ← liftRows [i2]
  let a ← liftRows l
  let b ← liftRows r
  let out := PosRel.sparseJoin (PosRel.sparseJoin c s) (PosRel.sparseJoin a b)
  return PosRel.lookup out (brt, (epc.fact,sub.fact), accept.fact, pay.fact)

def readBack (p : Option ProvPoly) := p.map (traceAnchors book)
def holds (p : Option ProvPoly) := p.map (evalBool (fun _ => true))

theorem injection :
    gate [] [] = some [] ∧ gate [i3] [] = some [] ∧ gate [] [i4] = some [] ∧
    holds (gate [i3] [i4]) = some true ∧
    readBack (gate [i3] [i4]) = some [[token epc,token sub,token accept,token pay]] := by
  decide

theorem withdrawal :
    readBack (pair [i5] [i6] dep contract.fact bank.fact) = some [[token contract,token bank]] ∧
    pair [i5] [] dep contract.fact bank.fact = some [] ∧
    pair [i5] [i4] dep contract.fact pay.fact = some [] ∧
    liftRows [{ i6 with key := i5.key }] = none := by
  decide

theorem two_reasons :
    readBack (pair [i7] [i8] wnd owner.fact policy.fact) = some [[token owner,token policy]] ∧
    pair [i7] [] wnd owner.fact policy.fact = some [] ∧
    pair [] [i8] wnd owner.fact policy.fact = some [] := by
  decide

namespace State
open JurisLean.Ingestion.EpistemicStateContract
def baseline : EpistemicStateContract.Entry :=
  ⟨⟨11⟩,1,"DEF_RESPONDENT_NONE@SHGNZC1678093947:L51",⟨18⟩,10,
    "respondent_rebuttal",.submitted,⟨.absent,none,.unknown,.unknown,none⟩,[],[]⟩
def period : EpistemicStateContract.Entry :=
  ⟨⟨5⟩,1,"EV_ART9_4_DEFECT_MONTHS_BLANK@SHGNZC1678093947:L19,L45",⟨15⟩,10,
    "agreed_defect_liability_period_months",.verified,⟨.unknown,none,.blankInContract,.unknown,none⟩,[],[]⟩
def appearance : EpistemicStateContract.Entry :=
  ⟨⟨12⟩,2,"MUTATION_TEST_M4:APPEAR:L566",⟨18⟩,11,
    "respondent_rebuttal",.submitted,⟨.appeared,none,.unknown,.unknown,none⟩,[],[]⟩
def response : EpistemicStateContract.Entry :=
  ⟨⟨9⟩,2,"EV_MUT_RESP_REBUTTAL@MUTATION_TEST_M4:RESP_DEFENSE:L569-575",⟨18⟩,11,
    "respondent_rebuttal",.verified,⟨.unknown,none,.stated,.unknown,some .negOnly⟩,[],[]⟩
def clauseOnly : EpistemicStateContract.Entry :=
  ⟨⟨10⟩,1,"EV_CONTRACT_RISK_CLAUSE_TEXT@SPC_WIND_2026:L17",⟨17⟩,10,
    "express_contract_risk_allocation_and_termination_clause",
    .submitted,⟨.unknown,none,.unmentioned,.unknown,none⟩,[],[]⟩
def location : EpistemicStateContract.Entry :=
  ⟨⟨10⟩,1,"SPC_WIND_2026:jurisdiction_plugin.performance_location",⟨17⟩,10,
    "VIETNAM_DAKNONG_AND_GIALAI",.submitted,⟨.unknown,none,.unknown,.outsideTerritory,none⟩,[],[]⟩
def quantum : EpistemicStateContract.Entry :=
  ⟨⟨10⟩,1,"EV_UNIT_PRICE_AND_LOSS_QUANTUM@SPC_WIND_2026:L17",⟨17⟩,10,
    "amount_in_visible_excerpt",.submitted,⟨.unknown,none,.unmentioned,.unknown,none⟩,[],[visibleOnly]⟩

-- Read only annotations independently supplied for one source and topic.
def readAt (expected actual : EpistemicStateContract.Entry) : Option Observation :=
  if actual.document = expected.document ∧ actual.version = expected.version ∧
    actual.speaker = expected.speaker ∧ actual.observedAt = expected.observedAt ∧
    actual.position = expected.position ∧ actual.proposition = expected.proposition ∧
    actual.layer = expected.layer ∧ actual.observation = expected.observation ∧
    actual.amounts = expected.amounts ∧ actual.requests = expected.requests
  then some actual.observation else none

theorem projections :
    marks baseline.observation none false = [.absentParty] ∧
    marks period.observation none false = [.contractualBlank] ∧
    baseline.observation.filedAnswer = none ∧
    baseline.proposition = response.proposition ∧ baseline.speaker = response.speaker ∧
    marks appearance.observation none false = [] ∧
    marks response.observation none false = [.evidence .negOnly] ∧
    fillCandidate { period.observation with textState := .stated } true = false ∧
    marks clauseOnly.observation none false = [.unmentionedInText] ∧
    marks location.observation none false = [.foreignLocation] ∧
    quantum.amounts.map Quantity.minor = [none] ∧
    quantum.amounts.map Quantity.currency = [none] ∧
    [usd,cny].map Quantity.currency = [some "USD",some "CNY"] ∧
    marks (embed .posOnly) (some .posOnly) true = [.evidence .posOnly,.defeatedByException] := by
  decide

def proceduralRequest : EpistemicStateContract.Entry :=
  ⟨⟨13⟩,2,"synthetic-motion:L1",⟨18⟩,11,"motion",.claim,
    ⟨.unknown,none,.stated,.unknown,none⟩,["inspect-original"],[usd,cny]⟩

theorem misattribution :
    readAt proceduralRequest { proceduralRequest with requests := [] } = none ∧
    readAt proceduralRequest { proceduralRequest with amounts := [cny] } = none ∧
    readAt baseline baseline = some baseline.observation ∧
    readAt baseline { baseline with position := period.position } = none ∧
    readAt period { period with position := baseline.position } = none ∧
    readAt appearance { appearance with observation := response.observation } = none ∧
    readAt response { response with speaker := ⟨1⟩ } = none ∧
    readAt location { location with position := clauseOnly.position } = none ∧
    readAt quantum { quantum with amounts := [usd,cny] } = none := by decide
end State

-- Machine-readable document observations for the exact successful witnesses.
def tokenLine : SourceAnchor → String
  | .document id v _ fact _ m _ _ =>
    "TRACE|" ++ toString id.id ++ "|" ++ toString v ++ "|" ++ toString m.line ++
    "|" ++ m.quoteText ++ "|" ++ fact
  | _ => "NON_DOCUMENT"

def exportTrace (w : Option ProvPoly) : IO Unit := do
  match readBack w with
  | some [path] => for t in path do IO.println (tokenLine t)
  | _ => IO.println "TRACE|no_unique_path"

#eval exportTrace (gate [i3] [i4])
#eval exportTrace (pair [i5] [i6] dep contract.fact bank.fact)
#eval exportTrace (pair [i7] [i8] wnd owner.fact policy.fact)

#print axioms injection
#print axioms withdrawal
#print axioms two_reasons
#print axioms State.projections
#print axioms State.misattribution
end JurisLean.Ingestion.AnchorTests
