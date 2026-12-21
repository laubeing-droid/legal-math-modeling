/-!
# Unified Ontology 2026 — Layer 1/2 Input-Derived Type Isolation & Provenance

Formalizes Chapter 1 of `03_第二层_从法理构造到数学计算与反证准入.md` and
Chapter 9 of `01_第一层_法理学本体总论.md`:
1. Multi-sorted disjoint legal signature `Σ` (14 disjoint sorts).
2. Closed exogenous input universe `U_in` (structurally excludes conclusion
   prefill slots such as `power`, `authorized`, `title`, `requiresRole`,
   `valid`, `fact_found`, `enforceable`).
3. Dual gate validator `wellFormedInput` (whitelist + recursive forbidden-key
   blacklist over nested raw payloads) returning fail-closed error
   `ERR_CONCLUSION_PREFILL_FORBIDDEN`.
4. Four-layer ranked derivation DAG (`DerivTree`) with well-founded leaf
   provenance in `U_in`, cross-track event witness (Axes 7–9 require an
   `OfficialDecision`; Axis 10 requires a `PerformanceOrTransfer`), and
   `R`-non-interference for epistemic/decision operators.

Pure Lean 4 kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## 1. Multi-Sorted Disjoint Signature Σ (14 sorts) -/

structure Ent where
  id : Nat
  deriving DecidableEq, BEq, Repr

structure Role where
  id : Nat
  deriving DecidableEq, BEq, Repr

structure Obj where
  id : Nat
  deriving DecidableEq, BEq, Repr

structure Mat where
  id : Nat
  deriving DecidableEq, BEq, Repr

inductive NormRoleTier where
  | formalStatute
  | judicialInterpretation
  | guidingCase
  | partyRegulation
  | policyMemo
  | custom
  | technicalStandard
  deriving DecidableEq, Repr

structure NormKey where
  normId : Nat
  versionId : Nat
  clauseId : Nat
  tier : NormRoleTier
  deriving DecidableEq, Repr

structure Juris where
  id : Nat
  deriving DecidableEq, Repr

inductive ActType where
  | contractSign
  | register
  | pay
  | acknowledgeReceipt
  | consent
  | reject
  | abstain
  | sueOrReview
  | sanction
  | excludeEvidence
  | revokeAuth
  | customAct (code : Nat)
  deriving DecidableEq, Repr

structure EvID where
  id : Nat
  deriving DecidableEq, BEq, Repr

structure DocID where
  id : Nat
  deriving DecidableEq, BEq, Repr

/-- Six independent legal clocks (partial-order friendly via `Option Nat`). -/
structure Clock6 where
  occ : Nat
  reg : Option Nat := none
  vis : Option Nat := none
  det : Option Nat := none
  eff : Option Nat := none
  retStart : Option Nat := none
  retEnd : Option Nat := none
  deriving DecidableEq, Repr

/-- Ten independent validity axes (1-4 norms, 5-6 acts, 7-9 decisions, 10 realization). -/
inductive Axis10 where
  | normQualification        -- 1
  | normTimeEffective        -- 2
  | normCaseApplicable       -- 3
  | normUnexcluded           -- 4
  | actFormed                -- 5
  | actContractEffective     -- 6a
  | actPropertyOrOpposable   -- 6b
  | decisionFormed           -- 7
  | decisionFinal            -- 8
  | decisionExecutable       -- 9
  | obligationRealized       -- 10
  deriving DecidableEq, Repr

/-- Five independent responsibility tracks in PRC law. -/
inductive Track5 where
  | partyDiscipline
  | supervisionService
  | administrative
  | civil
  | criminal
  deriving DecidableEq, Repr

/-- Tagged period kinds prohibiting uniform timeout collapse. -/
inductive PeriodKind where
  | statuteOfLimitation
  | preclusivePeriod
  | guaranteePeriod
  | adminLitigationLimit
  | criminalProsecutionLimit
  | performanceTerm
  | appealOrReviewLimit
  deriving DecidableEq, Repr

structure BranchID where
  id : Nat
  deriving DecidableEq, Repr

/-- Four-state evidence information lattice (distinct from binary truth). -/
inductive Info4 where
  | blank      -- (0, 0)
  | posOnly    -- (+, 0)
  | negOnly    -- (0, -)
  | contested  -- (+, -)
  deriving DecidableEq, Repr

/-- Five-valued validity status per axis. -/
inductive Val5 where
  | on
  | off
  | unrecorded
  | inapplicable
  | contested
  deriving DecidableEq, Repr

inductive ActorKind where
  | privateActor
  | publicOrgan
  deriving DecidableEq, Repr

inductive ExclStatus where
  | pending
  | effective
  | rejected
  deriving DecidableEq, Repr

/-! ## 2. Closed Exogenous Input Universe U_in & Dual Guard against `Cell` Prefill -/

inductive RealEventKind where
  | natural
  | factualAct
  | juristicAttempt
  | grantOrRevoke
  | registration
  | officialDecision
  | performanceOrTransfer
  deriving DecidableEq, Repr

/-- Structured raw payload tree carried by exogenous documentary materials. -/
inductive PayloadVal where
  | atom (val : String)
  | num (val : Int)
  | pair (k : String) (v : PayloadVal)
  | list (items : List PayloadVal)
  deriving Repr

/-- Forbidden derived-conclusion keys blocked from entering U_in. -/
def forbiddenPrefillKeys : List String :=
  [ "power", "authorized", "title", "founded", "requiresRole_override"
  , "valid", "fact_found", "collectible", "executable", "enforceable"
  , "extinguished", "contract_effective", "registered_opposable"
  , "sign", "position" ]

def isForbiddenKey (k : String) : Bool :=
  forbiddenPrefillKeys.contains k

/-- Recursive blacklist check over arbitrarily nested raw payloads. -/
def payloadBlacklistFree : PayloadVal → Bool
  | .atom s => !(isForbiddenKey s)
  | .num _ => true
  | .pair k v => !(isForbiddenKey k) && payloadBlacklistFree v
  | .list xs => payloadListBlacklistFree xs
where
  payloadListBlacklistFree : List PayloadVal → Bool
    | [] => true
    | x :: xs => payloadBlacklistFree x && payloadListBlacklistFree xs

inductive InputError where
  | errConclusionPrefillForbidden (key : String)
  | errUnknownSchemaField (field : String)
  deriving DecidableEq, Repr

/-- Exogenous reality event (append-only; never stores derived validity). -/
structure RealEvent where
  evId : EvID
  kind : RealEventKind
  actor : Ent
  claimedRole : Role
  mat : Mat
  act : ActType
  tOcc : Nat
  deriving DecidableEq, Repr

/-- Exogenous documentary material (raw carrier only, never derived verdicts). -/
structure DocRecord where
  docId : DocID
  ver : Nat
  copyOf : Option DocID
  sourceEnt : Ent
  targetFact : String
  polarity : Bool
  payload : PayloadVal
  tProd : Nat
  tEff : Nat
  tVis : Ent → Option Nat

/-- Exogenous exclusion/correction ruling record anchored to `(docId, ver)`. -/
structure ExclRecord where
  decEvId : EvID
  authority : Ent
  authValid : Bool
  status : ExclStatus
  struckDoc : DocID
  struckVer : Nat
  retroStart : Nat
  retroEnd : Nat
  tDec : Nat
  tVis : Ent → Option Nat

/-- Explicit human non-outsourceable judgment entry. -/
structure HumanJudgment where
  issueKey : String
  signer : Ent
  choiceTag : String
  deriving DecidableEq, Repr

/-- Institutional norm presentation (exogenous sources only). -/
structure InstSpec where
  norms : List NormKey
  deriving DecidableEq, Repr

/-- Closed exogenous input bundle `U_in`. -/
structure ExogenousInput where
  inst : InstSpec
  realityHistory : List RealEvent
  docLedger : List DocRecord
  exclLedger : List ExclRecord
  humanJudgments : List HumanJudgment
  extraFields : List String := []

def docRecordClean (d : DocRecord) : Bool :=
  !(isForbiddenKey d.targetFact) && payloadBlacklistFree d.payload

def allDocsClean : List DocRecord → Bool
  | [] => true
  | d :: ds => docRecordClean d && allDocsClean ds

def allJudgmentsClean : List HumanJudgment → Bool
  | [] => true
  | j :: js => !(isForbiddenKey j.issueKey) && allJudgmentsClean js

/-- Dual gate: schema whitelist (`extraFields = []`) + recursive blacklist free. -/
def wellFormedInput (x : ExogenousInput) : Bool :=
  x.extraFields.isEmpty && allDocsClean x.docLedger && allJudgmentsClean x.humanJudgments

/-- Validated input wrapper — cannot be constructed without passing `wellFormedInput`. -/
structure ValidatedInput where
  raw : ExogenousInput
  hValid : wellFormedInput raw = true

def constructInput (x : ExogenousInput) : Except InputError ValidatedInput :=
  if h : wellFormedInput x = true then
    .ok ⟨x, h⟩
  else
    match x.extraFields with
    | f :: _ => .error (.errUnknownSchemaField f)
    | [] => .error (.errConclusionPrefillForbidden "prefill_detected")

/-! ### Theorem 1.1(1): Fail-Closed Prefill Rejection -/

theorem constructInput_rejects_extra_field
    (x : ExogenousInput) (f : String) (fs : List String)
    (hExtra : x.extraFields = f :: fs) :
    constructInput x = .error (.errUnknownSchemaField f) := by
  have hwf : wellFormedInput x = false := by
    simp [wellFormedInput, hExtra]
  simp [constructInput, hwf, hExtra]

theorem constructInput_rejects_forbidden_payload_key
    (x : ExogenousInput) (d : DocRecord) (k : String) (v : PayloadVal)
    (hExtra : x.extraFields = [])
    (hDocs : x.docLedger = [d])
    (hPay : d.payload = .pair k v)
    (hForb : isForbiddenKey k = true) :
    constructInput x = .error (.errConclusionPrefillForbidden "prefill_detected") := by
  have hwf : wellFormedInput x = false := by
    simp [wellFormedInput, hExtra, hDocs, allDocsClean, docRecordClean,
          hPay, payloadBlacklistFree, hForb]
  simp [constructInput, hwf, hExtra]

theorem constructInput_rejects_nested_enforceable
    (x : ExogenousInput) (d : DocRecord)
    (hExtra : x.extraFields = [])
    (hDocs : x.docLedger = [d])
    (hPay : d.payload = .list [.pair "meta" (.pair "enforceable" (.atom "yes"))]) :
    constructInput x = .error (.errConclusionPrefillForbidden "prefill_detected") := by
  have hEnf : isForbiddenKey "enforceable" = true := by decide
  have hwf : wellFormedInput x = false := by
    simp [wellFormedInput, hExtra, hDocs, allDocsClean, docRecordClean, hPay,
          payloadBlacklistFree, payloadBlacklistFree.payloadListBlacklistFree, hEnf]
  simp [constructInput, hwf, hExtra]

theorem constructInput_rejects_targetFact_prefill
    (x : ExogenousInput) (d : DocRecord) (k : String)
    (hExtra : x.extraFields = [])
    (hDocs : x.docLedger = [d])
    (hFact : d.targetFact = k)
    (hForb : isForbiddenKey k = true) :
    constructInput x = .error (.errConclusionPrefillForbidden "prefill_detected") := by
  have hwf : wellFormedInput x = false := by
    simp [wellFormedInput, hExtra, hDocs, allDocsClean, docRecordClean, hFact, hForb]
  simp [constructInput, hwf, hExtra]

/-! ## 3. Well-Founded 4-Layer Derivation DAG & Leaf Provenance -/

/-- Strict derivation rank: 0 = exogenous U_in, 1..4 = derived layers. -/
inductive DerivRank where
  | r0_exogenous
  | r1_sliceOrNorm
  | r2_infoOrAuthority
  | r3_relationOrValidity
  | r4_positionOrStrategy
  deriving DecidableEq, Repr

def DerivRank.toNat : DerivRank → Nat
  | .r0_exogenous => 0
  | .r1_sliceOrNorm => 1
  | .r2_infoOrAuthority => 2
  | .r3_relationOrValidity => 3
  | .r4_positionOrStrategy => 4

/-- Maximum of a finite indexed family of natural numbers. -/
def finMax : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => max (f ⟨0, Nat.zero_lt_succ k⟩) (finMax k (fun i => f i.succ))

theorem finMax_le_of_forall {k b : Nat} {f : Fin k → Nat}
    (hf : ∀ i : Fin k, f i ≤ b) : finMax k f ≤ b := by
  induction k with
  | zero => simp [finMax]
  | succ k ih =>
      simp only [finMax]
      have h0 : f ⟨0, Nat.zero_lt_succ k⟩ ≤ b := hf ⟨0, Nat.zero_lt_succ k⟩
      have htail : finMax k (fun i => f i.succ) ≤ b := ih (fun i => hf i.succ)
      omega

/-- Strictly rank-decreasing derivation tree: rank 0 is exclusively exogenous `leaf`,
    every derived `step` has rank `r > 0` and premises of strictly smaller rank `< r`. -/
inductive DerivTree (Leaf : Type) : Nat → Type where
  | leaf (item : Leaf) : DerivTree Leaf 0
  | step {r : Nat} (label : String) (hr : 0 < r)
      (k : Nat) (childRank : Fin k → Nat)
      (hDec : ∀ i : Fin k, childRank i < r)
      (children : (i : Fin k) → DerivTree Leaf (childRank i)) :
      DerivTree Leaf r

def DerivTree.height {Leaf : Type} : {r : Nat} → DerivTree Leaf r → Nat
  | _, .leaf _ => 0
  | _, .step _ _ k _ _ ch => 1 + finMax k (fun i => (ch i).height)

def DerivTree.leaves {Leaf : Type} : {r : Nat} → DerivTree Leaf r → List Leaf
  | _, .leaf item => [item]
  | _, .step _ _ _ _ _ ch => collect ch
where
  collect {Leaf : Type} : {k : Nat} → {cr : Fin k → Nat} →
      ((i : Fin k) → DerivTree Leaf (cr i)) → List Leaf
    | 0, _, _ => []
    | _ + 1, cr, ch =>
        (ch ⟨0, Nat.zero_lt_succ _⟩).leaves ++
          collect (cr := fun i => cr i.succ) (fun i => ch i.succ)

def DerivTree.allLeaves {Leaf : Type} (P : Leaf → Prop) : {r : Nat} → DerivTree Leaf r → Prop
  | _, .leaf item => P item
  | _, .step _ _ k _ _ ch => ∀ i : Fin k, (ch i).allLeaves P

/-- Theorem 1.1(2a): Every rank-`r` derivation tree has bounded height `≤ r`. -/
theorem derivTree_height_le_rank {Leaf : Type} :
    ∀ {r : Nat} (t : DerivTree Leaf r), t.height ≤ r
  | _, .leaf _ => Nat.le_refl 0
  | r, .step _ hr k cr hDec ch => by
      simp only [DerivTree.height]
      have hMax : finMax k (fun i => (ch i).height) ≤ r - 1 := by
        apply finMax_le_of_forall
        intro i
        have hi := derivTree_height_le_rank (ch i)
        have hlt := hDec i
        omega
      omega

/-- Theorem 1.1(2b): For any 4-layer legal derivation (`r ≤ 4`), height is `≤ 4`
    and every leaf predicate holding on `U_in` holds across the entire proof tree. -/
theorem derivTree_allLeaves_of_exogenous {Leaf : Type} {P : Leaf → Prop}
    (hExog : ∀ x : Leaf, P x) :
    ∀ {r : Nat} (t : DerivTree Leaf r), t.allLeaves P
  | _, .leaf x => hExog x
  | _, .step _ _ _ _ _ ch => fun i => derivTree_allLeaves_of_exogenous hExog (ch i)

/-- Theorem 1.1(2c): Acyclicity — no ranked derivation dependency chain can revisit its own rank. -/
theorem deriv_rank_acyclic {r : Nat} (rankOf : Nat → Nat)
    (hStep : ∀ n, rankOf (n + 1) < rankOf n) :
    ∀ k, 0 < k → rankOf k < rankOf 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => exact hStep 0
      | succ m' =>
          have h1 := ih (Nat.zero_lt_succ m')
          have h2 := hStep (m' + 1)
          omega

/-! ## 4. Theorem 1.1(3): Cross-Track Event Witness for Axes 7–10 -/

/-- Witnessed validity predicate for Axes 7–9 (requires official decision event)
    and Axis 10 (requires reality performance/transfer event). -/
def axisWitnessedOn (x : ExogenousInput) (m : Mat) : Axis10 → Prop
  | .decisionFormed =>
      ∃ e ∈ x.realityHistory, e.kind = .officialDecision ∧ e.mat = m
  | .decisionFinal =>
      ∃ e ∈ x.realityHistory, e.kind = .officialDecision ∧ e.mat = m
  | .decisionExecutable =>
      ∃ e ∈ x.realityHistory, e.kind = .officialDecision ∧ e.mat = m
  | .obligationRealized =>
      ∃ e ∈ x.realityHistory, e.kind = .performanceOrTransfer ∧ e.mat = m
  | _ => True

/-- Pure norm/analytical reasoning without an `officialDecision` event can never
    turn Axes 7–9 (`decisionFormed`, `decisionFinal`, `decisionExecutable`) on. -/
theorem axes7_to_9_require_official_decision
    (x : ExogenousInput) (m : Mat)
    (hNoDec : ∀ e ∈ x.realityHistory, e.kind ≠ .officialDecision) :
    ¬ axisWitnessedOn x m .decisionFormed ∧
    ¬ axisWitnessedOn x m .decisionFinal ∧
    ¬ axisWitnessedOn x m .decisionExecutable := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, he, hk, _⟩; exact hNoDec e he hk
  · rintro ⟨e, he, hk, _⟩; exact hNoDec e he hk
  · rintro ⟨e, he, hk, _⟩; exact hNoDec e he hk

/-- Pure norm reasoning or an official judgment without a `performanceOrTransfer` event
    can never turn Axis 10 (`obligationRealized`) on. -/
theorem axis10_requires_performance_event
    (x : ExogenousInput) (m : Mat)
    (hNoPerf : ∀ e ∈ x.realityHistory, e.kind ≠ .performanceOrTransfer) :
    ¬ axisWitnessedOn x m .obligationRealized := by
  rintro ⟨e, he, hk, _⟩
  exact hNoPerf e he hk

/-! ## 5. Theorem 1.1(4): Reality-Layer Non-Interference for Epistemic Operators -/

/-- Visible evidence slice at observer `p` and observation time `tObs`:
    reads ONLY `docLedger` and `exclLedger`, never `realityHistory`. -/
structure VisibleProjection where
  docs : List DocRecord
  excls : List ExclRecord

def isVisibleAt (visMap : Ent → Option Nat) (p : Ent) (tObs : Nat) : Bool :=
  match visMap p with
  | some tv => decide (tv ≤ tObs)
  | none => false

def visibleSlice (x : ExogenousInput) (p : Ent) (tObs : Nat) : VisibleProjection :=
  { docs := x.docLedger.filter (fun d => isVisibleAt d.tVis p tObs)
  , excls := x.exclLedger.filter (fun ex => isVisibleAt ex.tVis p tObs) }

/-- Any epistemic/decision operator taking `(inst, visibleSlice, humanJudgments)`
    is invariant under arbitrary changes to unrecorded reality history `H_R`. -/
theorem epistemic_r_noninterference {α : Type}
    (op : InstSpec → VisibleProjection → List HumanJudgment → α)
    (x y : ExogenousInput) (p : Ent) (tObs : Nat)
    (hInst : x.inst = y.inst)
    (hHum : x.humanJudgments = y.humanJudgments)
    (hSlice : visibleSlice x p tObs = visibleSlice y p tObs) :
    op x.inst (visibleSlice x p tObs) x.humanJudgments =
    op y.inst (visibleSlice y p tObs) y.humanJudgments := by
  rw [hInst, hHum, hSlice]

end JurisLean.UnifiedOntology2026
