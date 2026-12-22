import JurisLean.UnifiedOntology2026.InputDerived

/-!
# Unified Ontology 2026 — Common Operators Op1–Op4

Formalizes Sections 2.1–2.4 (Theorems 2.1–2.4) of
`03_第二层_从法理构造到数学计算与反证准入.md`:
- `Op1`: Jurisdiction/matter norm slicing, public/private permission gate,
         and non-total-order conflict routing (`StableSelection` + `EscalationQueue`).
- `Op2`: Multi-party hyperedge irreducibility for all `n ≥ 3`, one-way necessity
         of whole-relation consent (with explicit counterexample blocking converse),
         dual-time authority chain, and all five O05 joint-agency branches.
- `Op3`: Anti-splicing interpretation family (`UniformOK` vs `StepwiseOK`,
         strict `noSplicing` separation) and basis-preserving common projection
         (`hearing-1` same entry outcome with distinct `agreement` vs `statutory` bases).
- `Op4`: Four-state information lattice (`Info4`), exclusion-to-blank non-negation,
         and five-track parameterized proof standards (`Track5` non-contagion).

Pure Lean 4 kernel formalization (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace JurisLean.UnifiedOntology2026

/-! ## Op1: Norm Slicing, Public/Private Permit Gate & Non-Total-Order Conflict Routing -/

structure NormEntry where
  key : NormKey
  juris : Juris
  mat : Mat
  deriving DecidableEq, Repr

def sliceByJuris (j : Juris) (ns : List NormEntry) : List NormEntry :=
  ns.filter (fun n => decide (n.juris = j))

def sliceByMat (m : Mat) (ns : List NormEntry) : List NormEntry :=
  ns.filter (fun n => decide (n.mat = m))

/-- Op1 Composition Law: jurisdiction slicing and matter slicing commute. -/
theorem slice_juris_mat_comm (j : Juris) (m : Mat) (ns : List NormEntry) :
    sliceByJuris j (sliceByMat m ns) = sliceByMat m (sliceByJuris j ns) := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
      simp only [sliceByJuris, sliceByMat, List.filter_cons]
      by_cases hj : n.juris = j <;> by_cases hm : n.mat = m <;>
        simp [hj, hm, sliceByJuris, sliceByMat] at ih ⊢ <;> exact ih

inductive PermitVerdict where
  | licensed
  | weakAllowed
  | barred
  | noPublicPower
  | normUnchecked
  deriving DecidableEq, Repr

/-- Op1 Public/Private Permission Gate (`ActorKind` dispatch + completeness guard). -/
def permitGate (kind : ActorKind) (explicitGrant hasBar normComplete : Bool) : PermitVerdict :=
  match kind with
  | .publicOrgan =>
      if hasBar then .barred
      else if explicitGrant then .licensed
      else .noPublicPower
  | .privateActor =>
      if hasBar then .barred
      else if explicitGrant then .licensed
      else if normComplete then .weakAllowed
      else .normUnchecked

/-- Theorem 2.1(2a): For public organs, `.licensed` strictly requires an explicit statutory grant. -/
theorem public_licensed_requires_explicit_grant
    (explicitGrant hasBar normComplete : Bool)
    (h : permitGate .publicOrgan explicitGrant hasBar normComplete = .licensed) :
    explicitGrant = true ∧ hasBar = false := by
  cases hasBar <;> cases explicitGrant <;> simp [permitGate] at h ⊢

/-- Theorem 2.1(2b): Absence of a prohibition never grants public power (Counterexample 1C). -/
theorem public_no_ban_not_licensed (normComplete : Bool) :
    permitGate .publicOrgan false false normComplete = .noPublicPower := by
  rfl

/-- Theorem 2.1(2c): Private weak permission requires completeness of the scanned prohibition set. -/
theorem private_weak_allowed_requires_complete
    (explicitGrant hasBar normComplete : Bool)
    (h : permitGate .privateActor explicitGrant hasBar normComplete = .weakAllowed) :
    normComplete = true ∧ hasBar = false ∧ explicitGrant = false := by
  cases hasBar <;> cases explicitGrant <;> cases normComplete <;> simp [permitGate] at h ⊢

/-- Non-total-order conflict routing: StableSelection with escalation exclusion pairs. -/
def StableSelection (C : List NormKey) (D E_esc : NormKey → NormKey → Prop) (S : List NormKey) : Prop :=
  (∀ x ∈ S, x ∈ C) ∧
  (∀ a ∈ S, ∀ b ∈ S, ¬ D a b) ∧
  (∀ n ∈ C, n ∉ S → ∃ s ∈ S, D s n) ∧
  (∀ u ∈ S, ∀ v ∈ S, ¬ E_esc u v)

/-- Theorem 2.1(1a): Any isolated candidate (no incoming defeat edge) must belong to every stable selection. -/
theorem isolated_in_every_stable_selection
    (C : List NormKey) (D E_esc : NormKey → NormKey → Prop) (S : List NormKey)
    (a : NormKey) (hIn : a ∈ C) (hIso : ∀ x ∈ C, ¬ D x a)
    (hStab : StableSelection C D E_esc S) : a ∈ S := by
  by_cases ha : a ∈ S
  · exact ha
  · rcases hStab.2.2.1 a hIn ha with ⟨s, hsS, hDsa⟩
    exact False.elim (hIso s (hStab.1 s hsS) hDsa)

/-- Theorem 2.1(1b): When two norms are linked only by a statutory escalation pair
    (e.g., Legislation Law Art. 106 local regulation vs ministry rule) with no defeat edges,
    no stable selection exists — the system must escalate rather than fabricate a winner. -/
theorem escalation_only_has_no_stable_selection
    (u v : NormKey) (E_esc : NormKey → NormKey → Prop)
    (hEsc : E_esc u v) :
    ¬ ∃ S, StableSelection [u, v] (fun _ _ => False) E_esc S := by
  rintro ⟨S, hStab⟩
  have hu : u ∈ S :=
    isolated_in_every_stable_selection [u, v] (fun _ _ => False) E_esc S u
      (by simp) (fun _ _ h => h) hStab
  have hv : v ∈ S :=
    isolated_in_every_stable_selection [u, v] (fun _ _ => False) E_esc S v
      (by simp) (fun _ _ h => h) hStab
  exact hStab.2.2.2 u hu v hv hEsc

/-- Theorem 2.1(1c) (2026-12-21 erratum): A pure 3-cycle `a → b → c → a` with EMPTY statutory
    escalation relation also admits NO stable selection. Therefore empty stable selection does
    NOT automatically imply a statutory escalation procedure was triggered. -/
theorem three_cycle_no_stable_selection_without_escalation
    (a b c : NormKey) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ ∃ S, StableSelection [a, b, c]
      (fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a))
      (fun _ _ => False) S := by
  rintro ⟨S, hSub, hFree, hExt, _⟩
  by_cases ha : a ∈ S
  · have hb : b ∉ S := fun h => hFree a ha b h (Or.inl ⟨rfl, rfl⟩)
    have hc : c ∉ S := fun h => hFree c h a ha (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases hExt c (by simp) hc with ⟨s, hsS, hDsc⟩
    rcases hDsc with ⟨_, hcb⟩ | ⟨rfl, _⟩ | ⟨_, hca'⟩
    · exact hbc hcb.symm
    · exact hb hsS
    · exact hca hca'
  · by_cases hb : b ∈ S
    · have hc : c ∉ S := fun h => hFree b hb c h (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases hExt a (by simp) ha with ⟨s, hsS, hDsa⟩
      rcases hDsa with ⟨_, hab'⟩ | ⟨_, hca'⟩ | ⟨rfl, _⟩
      · exact hab hab'
      · exact hca hca'.symm
      · exact hc hsS
    · by_cases hc : c ∈ S
      · rcases hExt b (by simp) hb with ⟨s, hsS, hDsb⟩
        rcases hDsb with ⟨rfl, _⟩ | ⟨_, hbc'⟩ | ⟨_, hab'⟩
        · exact ha hsS
        · exact hbc hbc'
        · exact hab hab'.symm
      · rcases hExt a (by simp) ha with ⟨s, hsS, hDsa⟩
        rcases hDsa with ⟨_, hab'⟩ | ⟨_, hca'⟩ | ⟨rfl, _⟩
        · exact hab hab'
        · exact hca hca'.symm
        · exact hc hsS

/-! ## Op2: Multi-Party Hyperedge Irreducibility, Dual-Time AuthChain & O05 Whole-Relation Audit -/

/-- Parity (XOR fold) of a Boolean vector `Fin n → Bool`. -/
def vecParity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, x => xor (x ⟨0, Nat.zero_lt_succ _⟩) (vecParity (fun i => x i.succ))

def flipAt {n : Nat} (c : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = c then !(x i) else x i

private theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem vecParity_flipAt :
    ∀ {n : Nat} (c : Fin n) (x : Fin n → Bool), vecParity (flipAt c x) = !(vecParity x)
  | 0, c, _ => Fin.elim0 c
  | n + 1, c, x => by
      cases c with
      | mk cv hcv =>
        cases cv with
        | zero =>
            simp only [vecParity, flipAt]
            have hSub : (fun i : Fin n => if i.succ = ⟨0, hcv⟩ then !(x i.succ) else x i.succ) =
                        (fun i : Fin n => x i.succ) := by
              funext i
              have hne : i.succ ≠ ⟨0, hcv⟩ := by
                intro heq
                have hval := congrArg Fin.val heq
                simp at hval
              rw [if_neg hne]
            simp only [ite_true, hSub, xor_not_left]
        | succ k =>
            simp only [vecParity, flipAt]
            have h0ne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hcv⟩ := by
              intro heq
              have hval := congrArg Fin.val heq
              simp at hval
            rw [if_neg h0ne]
            have hSub : (fun i : Fin n => if i.succ = ⟨k + 1, hcv⟩ then !(x i.succ) else x i.succ) =
                        flipAt ⟨k, Nat.lt_of_succ_lt_succ hcv⟩ (fun i : Fin n => x i.succ) := by
              funext i
              simp only [flipAt]
              by_cases hik : i = ⟨k, Nat.lt_of_succ_lt_succ hcv⟩
              · have hsucc : i.succ = ⟨k + 1, hcv⟩ := by
                  cases hik; rfl
                simp [hik, hsucc]
              · have hsucc : i.succ ≠ ⟨k + 1, hcv⟩ := by
                  intro heq
                  apply hik
                  apply Fin.ext
                  have hval := congrArg Fin.val heq
                  simpa using hval
                simp [hik, hsucc]
            rw [hSub, vecParity_flipAt, xor_not_right]

private theorem exists_third_index {n : Nat} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · intro h; exact h0.1 (congrArg Fin.val h).symm
    · intro h; exact h0.2 (congrArg Fin.val h).symm
  · by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro h; exact h1.1 (congrArg Fin.val h).symm
      · intro h; exact h1.2 (congrArg Fin.val h).symm
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h
        have ha : a.val = 2 := (congrArg Fin.val h).symm
        omega
      · intro h
        have hb : b.val = 2 := (congrArg Fin.val h).symm
        omega

/-- Even-parity and odd-parity `n`-ary hyperedge relations. -/
def EvenHyperedge (n : Nat) (x : Fin n → Bool) : Prop := vecParity x = false
def OddHyperedge (n : Nat) (x : Fin n → Bool) : Prop := vecParity x = true

/-- Theorem 2.2(1): Hyperedge Irreducibility for ALL `n ≥ 3`.
    `EvenHyperedge n` and `OddHyperedge n` are completely disjoint, yet for every
    distinct pair of parties `(a, b)` and every pairwise assignment `(va, vb)`,
    their binary projections are identical (full `{false, true}²`). -/
theorem hyperedge_irreducible_n_ge_3 {n : Nat} (hn : 3 ≤ n) :
    (∀ x, ¬ (EvenHyperedge n x ∧ OddHyperedge n x)) ∧
    (∀ (a b : Fin n), a ≠ b → ∀ (va vb : Bool),
      (∃ x, EvenHyperedge n x ∧ x a = va ∧ x b = vb) ∧
      (∃ y, OddHyperedge n y ∧ y a = va ∧ y b = vb)) := by
  constructor
  · intro x ⟨he, ho⟩
    rw [EvenHyperedge] at he
    rw [OddHyperedge] at ho
    rw [he] at ho
    cases ho
  · intro a b hab va vb
    obtain ⟨c, hca, hcb⟩ := exists_third_index hn a b
    let x0 : Fin n → Bool := fun i => if i = a then va else if i = b then vb else false
    have hx0a : x0 a = va := by simp [x0]
    have hx0b : x0 b = vb := by simp [x0, hab.symm]
    have hfa : flipAt c x0 a = va := by simp [flipAt, hca.symm, hx0a]
    have hfb : flipAt c x0 b = vb := by simp [flipAt, hcb.symm, hx0b]
    cases hp : vecParity x0 with
    | false =>
        refine ⟨⟨x0, hp, hx0a, hx0b⟩, ⟨flipAt c x0, ?_, hfa, hfb⟩⟩
        simp [OddHyperedge, vecParity_flipAt, hp]
    | true =>
        refine ⟨⟨flipAt c x0, ?_, hfa, hfb⟩, ⟨x0, hp, hx0a, hx0b⟩⟩
        simp [EvenHyperedge, vecParity_flipAt, hp]

/-- Dual-time authority grant hop. -/
structure AuthGrant where
  grantor : Ent
  grantorRole : Role
  grantee : Ent
  granteeRole : Role
  mat : Mat
  tIssue : Nat
  tStart : Nat
  tEnd : Nat
  revokedAt : Option Nat
  allowsSubdelegate : Bool
  deriving DecidableEq, Repr

/-- A grant hop is valid at BOTH issue time and exercise time `tAct` with no prior revocation. -/
def grantValidDualTime (g : AuthGrant) (tAct : Nat) : Prop :=
  g.tStart ≤ g.tIssue ∧ g.tIssue ≤ g.tEnd ∧
  g.tStart ≤ tAct ∧ tAct ≤ g.tEnd ∧
  (match g.revokedAt with | none => True | some tr => tAct < tr)

/-- Multi-hop dual-time authorization chain. -/
def validAuthChain (tAct : Nat) : List AuthGrant → Prop
  | [] => False
  | [g] => grantValidDualTime g tAct
  | g1 :: g2 :: rest =>
      grantValidDualTime g1 tAct ∧
      g1.grantee = g2.grantor ∧
      g1.granteeRole = g2.grantorRole ∧
      g1.mat = g2.mat ∧
      g1.allowsSubdelegate = true ∧
      validAuthChain tAct (g2 :: rest)

/-- Decidable dual-time grant check matching `grantValidDualTime`. -/
def grantValidDualTimeBool (g : AuthGrant) (tAct : Nat) : Bool :=
  decide (g.tStart ≤ g.tIssue) &&
  (decide (g.tIssue ≤ g.tEnd) &&
   (decide (g.tStart ≤ tAct) &&
    (decide (tAct ≤ g.tEnd) &&
     (match g.revokedAt with | none => true | some tr => decide (tAct < tr)))))

theorem grantValidDualTimeBool_eq_true_iff (g : AuthGrant) (tAct : Nat) :
    grantValidDualTimeBool g tAct = true ↔ grantValidDualTime g tAct := by
  unfold grantValidDualTimeBool grantValidDualTime
  cases hrev : g.revokedAt with
  | none =>
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, _⟩
        exact ⟨h1, h2, h3, h4, trivial⟩
      · rintro ⟨h1, h2, h3, h4, _⟩
        exact ⟨h1, h2, h3, h4, rfl⟩
  | some tr =>
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]

/-- Decidable multi-hop dual-time authorization chain matching `validAuthChain`. -/
def validAuthChainBool (tAct : Nat) : List AuthGrant → Bool
  | [] => false
  | [g] => grantValidDualTimeBool g tAct
  | g1 :: g2 :: rest =>
      grantValidDualTimeBool g1 tAct &&
      (decide (g1.grantee = g2.grantor) &&
       (decide (g1.granteeRole = g2.grantorRole) &&
        (decide (g1.mat = g2.mat) &&
         (g1.allowsSubdelegate &&
          validAuthChainBool tAct (g2 :: rest)))))

theorem validAuthChainBool_eq_true_iff (tAct : Nat) :
    ∀ (chain : List AuthGrant), validAuthChainBool tAct chain = true ↔ validAuthChain tAct chain
  | [] => by simp [validAuthChainBool, validAuthChain]
  | [g] => grantValidDualTimeBool_eq_true_iff g tAct
  | g1 :: g2 :: rest => by
      unfold validAuthChainBool validAuthChain
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          grantValidDualTimeBool_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
          validAuthChainBool_eq_true_iff tAct (g2 :: rest)]

/-- Seal / revocation-notice metadata (`N04` three-stage seal tree). -/
inductive SealStatus where
  | genuineSeal (revocationNoticeAt : Option Nat)
  | forgedSeal
  | noSeal
  deriving DecidableEq, Repr

/-- Actor role guarding against messenger-to-apparent-agency collapse (`N04`) and
    unauthenticated AI agent shells (`K07`, Civil Code Art. 165). -/
inductive AgencyActorRole where
  | legalRepresentative
  | authorizedAgent
  | messengerOnly
  | digitalAgentShell (machineReadableGrant : Bool)
  deriving DecidableEq, Repr

/-- Tri-state authority attribution verdict (`D09`, `D10`, `N01` Art. 18, `N04`, `K07`):
    separates actual authority, apparent authority pending human good-faith evaluation
    (with explicit proof-burden direction `burdenOnOrg`), ratifiable ineffectiveness under
    malicious collusion harming the org (Art. 164, NOT Art. 154 absolute voidness), and
    blocked attribution. -/
inductive AuthAttributionVerdict where
  | actualAuth
  | apparentAuthPendingHumanEval (burdenOnOrg : Bool)
  | unauthorizedRatifiableByOrg
  | unauthorizedBlocked
  deriving DecidableEq, Repr

structure AuthAttributionCtx where
  tAct : Nat
  chain : List AuthGrant
  actorRole : AgencyActorRole
  sealStatus : SealStatus
  hasPriorCourseAppearance : Bool
  maliciousCollusionHarmingOrg : Bool
  deriving DecidableEq, Repr

def evalAuthorityAttribution (ctx : AuthAttributionCtx) : AuthAttributionVerdict :=
  if ctx.maliciousCollusionHarmingOrg then
    .unauthorizedRatifiableByOrg
  else if validAuthChainBool ctx.tAct ctx.chain then
    match ctx.actorRole with
    | .digitalAgentShell false => .unauthorizedBlocked
    | _ => .actualAuth
  else
    match ctx.actorRole with
    | .messengerOnly => .unauthorizedBlocked
    | .digitalAgentShell false => .unauthorizedBlocked
    | _ =>
        match ctx.sealStatus with
        | .genuineSeal none => .apparentAuthPendingHumanEval true
        | .genuineSeal (some tRev) =>
            if ctx.tAct < tRev then .apparentAuthPendingHumanEval true
            else if ctx.hasPriorCourseAppearance then .apparentAuthPendingHumanEval false
            else .unauthorizedBlocked
        | .forgedSeal =>
            if ctx.hasPriorCourseAppearance then .apparentAuthPendingHumanEval false
            else .unauthorizedBlocked
        | .noSeal =>
            if ctx.hasPriorCourseAppearance then .apparentAuthPendingHumanEval false
            else .unauthorizedBlocked

/-- `法释〔2026〕19号` Art. 18 (`N01`): Malicious collusion harming an organization routes to
    ratifiable ineffectiveness (preserving the org's ratification option), never flat voidness. -/
theorem evalAuthorityAttribution_malicious_collusion_ratifiable
    (ctx : AuthAttributionCtx) (hCol : ctx.maliciousCollusionHarmingOrg = true) :
    evalAuthorityAttribution ctx = .unauthorizedRatifiableByOrg := by
  simp [evalAuthorityAttribution, hCol]

/-- `D09`/`N04`/`K07` regression: genuine unrevoked seal places rebuttal burden on org;
    revoked/forged seal flips burden to counterparty with stacked appearance;
    messengers and unauthenticated AI agent shells are hard-blocked from apparent agency. -/
theorem evalAuthorityAttribution_seal_and_messenger_guards :
    evalAuthorityAttribution
      { tAct := 10, chain := [], actorRole := .authorizedAgent,
        sealStatus := .genuineSeal none, hasPriorCourseAppearance := false,
        maliciousCollusionHarmingOrg := false } =
      .apparentAuthPendingHumanEval true ∧
    evalAuthorityAttribution
      { tAct := 10, chain := [], actorRole := .authorizedAgent,
        sealStatus := .genuineSeal (some 8), hasPriorCourseAppearance := false,
        maliciousCollusionHarmingOrg := false } =
      .unauthorizedBlocked ∧
    evalAuthorityAttribution
      { tAct := 10, chain := [], actorRole := .authorizedAgent,
        sealStatus := .forgedSeal, hasPriorCourseAppearance := true,
        maliciousCollusionHarmingOrg := false } =
      .apparentAuthPendingHumanEval false ∧
    evalAuthorityAttribution
      { tAct := 10, chain := [], actorRole := .messengerOnly,
        sealStatus := .forgedSeal, hasPriorCourseAppearance := true,
        maliciousCollusionHarmingOrg := false } =
      .unauthorizedBlocked ∧
    evalAuthorityAttribution
      { tAct := 10, chain := [], actorRole := .digitalAgentShell false,
        sealStatus := .genuineSeal none, hasPriorCourseAppearance := true,
        maliciousCollusionHarmingOrg := false } =
      .unauthorizedBlocked := by
  decide

/-- Multi-party whole-relation checking (O05: dedup by entity, intent filter, extra audit,
    statutory/contractual alternative agreement mode). -/
inductive ClauseMode where
  | jointAll (required : List Ent)
  | soloAllowed (solo : Ent)
  | unclearClause
  deriving DecidableEq, Repr

structure ExpressionEvent where
  actor : Ent
  intent : ActType
  deriving DecidableEq, Repr

inductive WholeRelationVerdict where
  | necessaryConsentSatisfied
  | missingRequired (missing : List Ent)
  | requiresExtraParticipantAudit (extras : List Ent)
  | pendingUnclearClause
  deriving DecidableEq, Repr

def dedupEnts : List Ent → List Ent
  | [] => []
  | e :: es => if es.contains e then dedupEnts es else e :: dedupEnts es

def consentingEnts (evs : List ExpressionEvent) : List Ent :=
  dedupEnts ((evs.filter (fun ev => decide (ev.intent = .consent))).map (fun ev => ev.actor))

def checkWholeRelation (mode : ClauseMode) (evs : List ExpressionEvent) : WholeRelationVerdict :=
  match mode with
  | .unclearClause => .pendingUnclearClause
  | .soloAllowed solo =>
      let consented := consentingEnts evs
      if consented.contains solo then
        let extras := consented.filter (fun e => !(e == solo))
        if extras.isEmpty then .necessaryConsentSatisfied
        else .requiresExtraParticipantAudit extras
      else .missingRequired [solo]
  | .jointAll req =>
      let consented := consentingEnts evs
      let missing := req.filter (fun r => !(consented.contains r))
      if !missing.isEmpty then .missingRequired missing
      else
        let extras := consented.filter (fun e => !(req.contains e))
        if extras.isEmpty then .necessaryConsentSatisfied
        else .requiresExtraParticipantAudit extras

/-- Five O05 joint-agency branch theorems (V5 Part A). -/
def entAlice : Ent := ⟨10⟩
def entBob : Ent := ⟨11⟩
def entCarol : Ent := ⟨12⟩

theorem o05_duplicate_signature_rejected :
    checkWholeRelation (.jointAll [entAlice, entBob])
      [⟨entAlice, .consent⟩, ⟨entAlice, .consent⟩] = .missingRequired [entBob] := by
  decide

theorem o05_extra_participant_requires_audit :
    checkWholeRelation (.jointAll [entAlice, entBob])
      [⟨entAlice, .consent⟩, ⟨entBob, .consent⟩, ⟨entCarol, .consent⟩] =
      .requiresExtraParticipantAudit [entCarol] := by
  decide

theorem o05_receipt_acknowledgement_not_consent :
    checkWholeRelation (.jointAll [entAlice, entBob])
      [⟨entAlice, .consent⟩, ⟨entBob, .acknowledgeReceipt⟩] = .missingRequired [entBob] := by
  decide

theorem o05_explicit_alternative_agreement_allows_solo :
    checkWholeRelation (.soloAllowed entAlice)
      [⟨entAlice, .consent⟩] = .necessaryConsentSatisfied := by
  decide

theorem o05_unclear_clause_stays_pending :
    checkWholeRelation .unclearClause [⟨entAlice, .consent⟩] = .pendingUnclearClause := by
  decide

/-- Theorem 2.2(2): One-way necessity of whole-relation consent — full transaction validity
    implies necessary consent is satisfied, but the converse fails when mandatory law
    (e.g., Civil Code Art. 153) is violated. -/
structure TransactionValidity where
  consentOk : Bool
  noMandatoryLawViolation : Bool
  objectLawful : Bool
  deriving DecidableEq, Repr

def transactionFullyValid (tx : TransactionValidity) : Prop :=
  tx.consentOk = true ∧ tx.noMandatoryLawViolation = true ∧ tx.objectLawful = true

theorem whole_relation_necessary_not_sufficient :
    (∀ tx, transactionFullyValid tx → tx.consentOk = true) ∧
    (∃ tx, tx.consentOk = true ∧ ¬ transactionFullyValid tx) := by
  refine ⟨fun _ h => h.1, ⟨⟨true, false, true⟩, rfl, ?_⟩⟩
  intro h
  cases h.2.1

/-! ## Op3: Anti-Splicing Interpretation Family (`noSplicing`) & Basis-Preserving Projection (`hearing-1`) -/

/-- Stepwise legality (forbids nothing against switching interpretations mid-trace). -/
def StepwiseOK {B Step : Type} (branches : List B) (steps : List Step)
    (valid : B → Step → Bool) : Prop :=
  ∀ s ∈ steps, ∃ b ∈ branches, valid b s = true

/-- Uniform legality (legally mandated: one single interpretation branch validates every step). -/
def UniformOK {B Step : Type} (branches : List B) (steps : List Step)
    (valid : B → Step → Bool) : Prop :=
  branches ≠ [] ∧ ∃ b ∈ branches, ∀ s ∈ steps, valid b s = true

/-- Theorem 2.3(2a): Uniform legality always implies stepwise legality. -/
theorem uniformOK_implies_stepwiseOK {B Step : Type}
    (branches : List B) (steps : List Step) (valid : B → Step → Bool)
    (h : UniformOK branches steps valid) : StepwiseOK branches steps valid := by
  rcases h with ⟨_, b, hb, hall⟩
  intro s hs
  exact ⟨b, hb, hall s hs⟩

/-- Theorem 2.3(2b) (`noSplicing` counterexample, V4): Converse is strictly false.
    Branch 1 allows step 1 and blocks step 2; Branch 2 blocks step 1 and allows step 2. -/
theorem noSplicing_strict_separation :
    let branches : List BranchID := [⟨1⟩, ⟨2⟩]
    let steps : List Nat := [1, 2]
    let valid : BranchID → Nat → Bool := fun b s =>
      if b = ⟨1⟩ then decide (s = 1) else decide (s = 2)
    StepwiseOK branches steps valid ∧ ¬ UniformOK branches steps valid := by
  constructor
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨⟨1⟩, by simp, rfl⟩
    · exact ⟨⟨2⟩, by simp, rfl⟩
  · rintro ⟨_, b, hb, hall⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have h2 := hall 2 (by simp)
      simp at h2
    · have h1 := hall 1 (by simp)
      simp at h1

/-- Basis-preserving common projection (`CommonProj`, `hearing-1` V5 Part B). -/
inductive EntryBasis where
  | agreement
  | statutory
  | ineligible
  deriving DecidableEq, Repr

structure HearingOutcome where
  canEnter : Bool
  basis : EntryBasis
  deriving DecidableEq, Repr

/-- Small-claims threshold is 50% of annual average wage (base 100 -> 50; base 102 -> 51). -/
def evalSmallClaims (amount wageBase : Nat) (hasAgreement : Bool) : HearingOutcome :=
  if amount * 2 ≤ wageBase then ⟨true, .statutory⟩
  else if hasAgreement then ⟨true, .agreement⟩
  else ⟨false, .ineligible⟩

inductive CommonProjResult (V Basis : Type) where
  | agreed (val : V) (bases : List (BranchID × Basis))
  | branching (entries : List (BranchID × V × Basis))
  deriving DecidableEq, Repr

def commonProj {V Basis : Type} [DecidableEq V]
    (results : List (BranchID × V × Basis)) : CommonProjResult V Basis :=
  match results with
  | [] => .branching []
  | (_, v0, _) :: _ =>
      if results.all (fun e => decide (e.2.1 = v0)) then
        .agreed v0 (results.map (fun e => (e.1, e.2.2)))
      else
        .branching results

/-- Theorem 2.3(3) (`hearing-1` counterexample): At claim amount 51 with party agreement
    and competing wage-base readings 100 vs 102, both branches agree `canEnter = true`,
    yet their legal bases strictly diverge (`agreement` vs `statutory`) and must be retained. -/
theorem hearing1_common_result_divergent_basis :
    let o1 := evalSmallClaims 51 100 true
    let o2 := evalSmallClaims 51 102 true
    let proj := commonProj [(⟨1⟩, o1.canEnter, o1.basis), (⟨2⟩, o2.canEnter, o2.basis)]
    proj = .agreed true [(⟨1⟩, .agreement), (⟨2⟩, .statutory)] ∧
    o1.basis ≠ o2.basis := by
  decide

/-! ## Op4: Four-State Information Lattice (`Info4`) & Five-Track Proof Standards (`Track5`) -/

def info4Join : Info4 → Info4 → Info4
  | .blank, y => y
  | x, .blank => x
  | .posOnly, .posOnly => .posOnly
  | .negOnly, .negOnly => .negOnly
  | _, _ => .contested

theorem info4Join_comm (x y : Info4) : info4Join x y = info4Join y x := by
  cases x <;> cases y <;> rfl

theorem info4Join_assoc (x y z : Info4) : info4Join (info4Join x y) z = info4Join x (info4Join y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem info4Join_idem (x : Info4) : info4Join x x = x := by
  cases x <;> rfl

theorem info4Join_blank_left (x : Info4) : info4Join .blank x = x := by
  cases x <;> rfl

theorem info4Join_pos_neg_contested : info4Join .posOnly .negOnly = .contested := rfl

/-- Compute `Info4` from positive and negative surviving documentary evidence counts. -/
def info4OfCounts (posCount negCount : Nat) : Info4 :=
  match posCount, negCount with
  | 0, 0 => .blank
  | _ + 1, 0 => .posOnly
  | 0, _ + 1 => .negOnly
  | _ + 1, _ + 1 => .contested

/-- Theorem 2.4(3): Excluding the sole positive document (dropping `posCount` from `1` to `0`
    while `negCount = 0`) transitions `Info4` from `.posOnly` to `.blank`, NEVER to `.negOnly`,
    and remains logically compatible with reality `R` holding `true`. -/
theorem exclusion_yields_blank_not_negOnly :
    info4OfCounts 1 0 = .posOnly ∧
    info4OfCounts 0 0 = .blank ∧
    info4OfCounts 0 0 ≠ .negOnly ∧
    (∃ realityRepaid : Bool, realityRepaid = true ∧ info4OfCounts 0 0 = .blank) := by
  refine ⟨rfl, rfl, by decide, ⟨true, rfl, rfl⟩⟩

/-- Statutory default direction when evidence is `.blank` (`E02`: Civil Code Art. 311
    good-faith presumption yields `.fictPresent` rather than `.negBurden`). -/
inductive StatutoryDefault where
  | burdenAgainstProponent
  | positiveFiction
  deriving DecidableEq, Repr

/-- Functional use mode of surviving positive evidence (`N03`: unfinalized unexamined
    criminal witness transcripts serve only for impeachment, never substantive civil proof). -/
inductive EvidenceUseMode where
  | substantive
  | impeachmentOnly
  deriving DecidableEq, Repr

/-- Discrete human-conviction assessment against the track's statutory proof standard (`HJH-05`):
    replaces forbidden numeric score thresholds (`95/75/70/65`) with explicit human evaluation. -/
inductive StandardAssessment where
  | standardMet
  | standardUnmet
  | awaitingHumanConviction
  deriving DecidableEq, Repr

/-- Track-parameterized proof-standard verdict (prevents criminal acquittal from
    automatically overwriting civil or party-discipline outcomes, and carries
    positive statutory fiction and impeachment-only guards). -/
inductive IssueVerdict where
  | pos
  | fictPresent
  | impeachmentOnlyNoSubstantiveProof
  | negBlocked
  | negBurden
  | crimAcquitInsufficient
  | awaitingHumanConviction
  | legallyUndetermined
  | notReady
  deriving DecidableEq, Repr

/-- Track-parameterized issue finalization without numeric conviction scores (`HJH-05` compliant):
    respects cross-track independence, supports positive statutory fiction (`.fictPresent`, `E02`),
    and blocks impeachment-only evidence from establishing substantive proof (`N03`). -/
def finalizeIssue (track : Track5) (info : Info4)
    (assess : Track5 → StandardAssessment)
    (useMode : EvidenceUseMode) (defaultDir : StatutoryDefault)
    (missingCited : Bool) : IssueVerdict :=
  if missingCited then .notReady
  else match info with
  | .blank =>
      match track, defaultDir with
      | .criminal, _ => .crimAcquitInsufficient
      | _, .positiveFiction => .fictPresent
      | _, .burdenAgainstProponent => .negBurden
  | .negOnly => .negBlocked
  | .contested =>
      match track with
      | .criminal => .crimAcquitInsufficient
      | _ => .legallyUndetermined
  | .posOnly =>
      match useMode with
      | .impeachmentOnly =>
          match track with
          | .criminal => .crimAcquitInsufficient
          | _ => .impeachmentOnlyNoSubstantiveProof
      | .substantive =>
          match assess track with
          | .standardMet => .pos
          | .awaitingHumanConviction => .awaitingHumanConviction
          | .standardUnmet =>
              match track with
              | .criminal => .crimAcquitInsufficient
              | _ => .negBurden

/-- Theorem 2.4(2) & Cross-Track Independence (V7 #2, upgraded 2026-12-22):
    without numeric score thresholds, criminal track acquits for insufficient proof while civil
    and party-discipline tracks independently satisfy their own statutory standards. -/
theorem criminal_acquit_independent_of_civil_and_discipline :
    let assess : Track5 → StandardAssessment := fun
      | .criminal => .standardUnmet
      | .civil => .standardMet
      | .partyDiscipline => .standardMet
      | .supervisionService => .awaitingHumanConviction
      | .administrative => .awaitingHumanConviction
    finalizeIssue .criminal .posOnly assess .substantive .burdenAgainstProponent false =
      .crimAcquitInsufficient ∧
    finalizeIssue .civil .posOnly assess .substantive .burdenAgainstProponent false = .pos ∧
    finalizeIssue .partyDiscipline .posOnly assess .substantive .burdenAgainstProponent false = .pos := by
  decide

/-- `E02` guard: positive statutory fiction yields `.fictPresent` on `.blank` in civil track,
    while criminal track preserves *in dubio pro reo* (`.crimAcquitInsufficient`). -/
theorem finalizeIssue_positive_fiction_civil_vs_criminal_guard
    (assess : Track5 → StandardAssessment) :
    finalizeIssue .civil .blank assess .substantive .positiveFiction false = .fictPresent ∧
    finalizeIssue .criminal .blank assess .substantive .positiveFiction false = .crimAcquitInsufficient ∧
    finalizeIssue .civil .blank assess .substantive .burdenAgainstProponent false = .negBurden := by
  exact ⟨rfl, rfl, rfl⟩

/-- `N03` guard: impeachment-only evidence can NEVER yield `.pos` on any responsibility track. -/
theorem finalizeIssue_impeachment_only_never_pos
    (track : Track5) (assess : Track5 → StandardAssessment)
    (defaultDir : StatutoryDefault) (missingCited : Bool) :
    finalizeIssue track .posOnly assess .impeachmentOnly defaultDir missingCited ≠ .pos := by
  cases missingCited <;> cases track <;> simp [finalizeIssue]

end JurisLean.UnifiedOntology2026
