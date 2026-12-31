module

public import SigmaModel.Statements.Gap.SeamParts
public import SigmaModel.Proofs.Gap.SeamSpin.Match
public import SigmaModel.Proofs.Hist.MatchedIncrement.Closed.HistoryMatchedIncrement
public import SigmaModel.Proofs.Hist.RetainedMatch.Main

/-!
# `GapSeamSpin`: matched increments of the terminal spin energy (P2:L5822–5824)

The terminal energy of a chain is `b (U + V) - log Z`. Under a cross-grid match the increments
of the regular energy `U` are compared by e.clk.inc (`Chain.LevelBounds`), those of the penalty
`V` agree exactly, and those of the logarithm of the history sum `Z` are compared by l.hist.local
(`HistoryMatchedIncrement`, with the retained correspondence of `HistoryRetainedMatch` and the
matched rules of `Chain.TerminalMatched`). The strength `b` is between `H` and `H + CL`.

`Rules.Valid` does not compare the rates `α` and `η`, so the history estimates are read at
the rate `min α η`.
-/

public section

open MeasureTheory

namespace SigmaModel

open Gap Stiff Compact Hist

namespace GapSeamSpin

variable {s : Schedule} {hs : s.Valid}

/-- The logarithmic radius is monotone in the strength. -/
private theorem logarithmic_mono {C : ℝ} (hC : 0 ≤ C) (P : ℕ) {b b' : ℝ} (hb : 1 ≤ b)
    (h : b ≤ b') : logarithmic C P b ≤ logarithmic C P b' := by
  have h0 := Real.log_nonneg hb
  have h1 := Real.log_le_log (by linarith) h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) P) hC

/-- The incoming bounds hold at every smaller rate. -/
private theorem incoming_mono {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {α α' : ℝ} {sStar : ℕ}
    (h : Incoming d C P α sStar) (hC : 0 ≤ C) (hb : 0 ≤ d.b) (hα : α' ≤ α) :
    Incoming d C P α' sStar := by
  have key : ∀ k : ℕ, C * d.b ^ P * Real.exp (-α * k) ≤ C * d.b ^ P * Real.exp (-α' * k) := by
    intro k
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC (pow_nonneg hb _))
    have := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) k)
    linarith
  refine ⟨fun r hr m I v hI hv => (h.bounds r hr m I v hI hv).trans (key _),
    fun r hr r' hr' m I v hI hv i l h1 h2 =>
      (h.jetAgreement r hr r' hr' m I v hI hv i l h1 h2).trans (key _),
    fun A k hk r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' a b c d' =>
      (h.increment A k hk r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' a b c d').trans ?_⟩
  have := mul_le_mul_of_nonneg_right (key k) (Nat.cast_nonneg (α := ℝ) A.card)
  linarith

/-- Agreement of terminal states off `B` is agreement of the spins off `B`. -/
private theorem agree_spins {J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData (Site R R) Empty (Site R R) J n} (hb : d.block = id)
    {B : Finset (Site R R)} {r r' : State (Site R R) Empty n}
    (h : d.Agree (Finset.univ \ B) r r') : ∀ x ∉ B, r.1 x = r'.1 x := by
  intro x hx
  have hblock : d.blockOf (.inl x) = x := congrFun hb x
  exact h (.inl x) (by rw [hblock]; simpa using hx)

private theorem spins_agree {J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData (Site R R) Empty (Site R R) J n} (hb : d.block = id)
    {B : Finset (Site R R)} {q q' : Config (Site R R) n} (h : ∀ x ∉ B, q x = q' x) :
    d.Agree (Finset.univ \ B) (spinState q) (spinState q') := by
  rintro (x | y) hz
  · have hblock : d.blockOf (.inl x) = x := congrFun hb x
    rw [hblock] at hz
    exact h x (Finset.mem_sdiff.mp hz).2
  · exact y.elim

/-- The fine correspondence of terminal steps is the match of the sites. -/
private theorem patch_fine {Y Y' : Type*} {R R' : ℕ} [NeZero R] [NeZero R']
    {block : Site R R → Site R R} {obs : Y → Site R R}
    {block' : Site R' R' → Site R' R'} {obs' : Y' → Site R' R'} (hb : block = id)
    (hb' : block' = id) {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    {m : Match A A' l} (p : RulePatchMap block obs block' obs' m)
    (x : Site R R) (hx : x ∈ Compact.neighbourhood A l) :
    ∃ h : block x ∈ Compact.neighbourhood A l,
      (p.fine ⟨x, h⟩).val = (m.equiv ⟨x, hx⟩).val := by
  subst hb hb'
  exact ⟨hx, p.fine_block ⟨x, hx⟩⟩

/-- The terminal energies satisfy the matched increment bound of l.hist.local at the rate
`α'`. -/
private theorem matchedEnergy {R R' n : ℕ} [NeZero R] [NeZero R']
    {J J' : Type} [Fintype J] [LinearOrder J] [Fintype J'] [LinearOrder J']
    {d : StepData (Site R R) Empty (Site R R) J n}
    {d' : StepData (Site R' R') Empty (Site R' R') J' n} {t : Tests}
    {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    (hb : d.block = id) (hb' : d'.block = id)
    (hch : d.chart = {r | r.1 ∈ chart t.τ}) (hch' : d'.chart = {r | r.1 ∈ chart t.τ})
    (hen : ∀ r ∈ d.chart, d.energy r = spinEnergy t U r.1)
    (hen' : ∀ r ∈ d'.chart, d'.energy r = spinEnergy t U' r.1)
    {η α' C : ℝ} {P s₀ : ℕ} (hinc : IncrementMatch false t.τ 1 η s₀ U U')
    (hs₀ : 2 ≤ s₀) (hα : α' ≤ η) (hC : 1 ≤ C) (hbb : 1 ≤ d.b)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} (m : Match A A' l)
    (hm : m.sameGrid = false)
    (p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m) :
    MatchedEnergy d d' p C P α' s₀ := by
  intro B B' k hk hN hN' hB r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' a a' p₀ p₁
  obtain ⟨m', hm', hval⟩ := restrict m hm hN hN' hB
  have off := agree_spins hb a
  have off' := agree_spins hb' a'
  have agr : ∀ (r : State (Site R R) Empty n) (r' : State (Site R' R') Empty n),
      p.agree r r' → m'.agree r.1 r'.1 := by
    intro r r' h x
    have hx := hN x.property
    obtain ⟨hbx, he⟩ := patch_fine hb hb' p x.val hx
    rw [hval x hx, ← he]
    exact h.1 ⟨x.val, hbx⟩
  have mem : ∀ r ∈ d.chart, r.1 ∈ chart t.τ := fun r hr => by rw [hch] at hr; exact hr
  have mem' : ∀ r ∈ d'.chart, r.1 ∈ chart t.τ := fun r hr => by rw [hch'] at hr; exact hr
  have hU := hinc B B' k hk m' hm' r₀.1 r₁.1 r₀'.1 r₁'.1 (mem _ h₀) (mem _ h₁) (mem' _ h₀')
    (mem' _ h₁') off off' (agr _ _ p₀) (agr _ _ p₁)
  have hV := penalty_increment m' hm' (hs₀.trans hk) t r₀.1 r₁.1 r₀'.1 r₁'.1 off off'
    (agr _ _ p₀) (agr _ _ p₁)
  have he : (d.energy r₁ - d.energy r₀) - (d'.energy r₁' - d'.energy r₀') =
      (U r₁.1 - U r₀.1) - (U' r₁'.1 - U' r₀'.1) := by
    rw [hen _ h₀, hen _ h₁, hen' _ h₀', hen' _ h₁']
    unfold spinEnergy
    linear_combination hV
  rw [he]
  refine hU.trans ?_
  have hexp : Real.exp (-η * k) ≤ Real.exp (-α' * k) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hfac : 1 ≤ C * d.b ^ P := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hbb)
  gcongr

/-- The history normaliser of the terminal rules appended at the last level is that of the
terminal rules of the chain. -/
private theorem appendZ_last {D : Chain s hs} {ref : Bool} (E : Cal.Reference D ref)
    (h : E.appended (Fin.last s.J) = D.terminal ref)
    (q : Config (s.LevelSite ref (Fin.last s.J)) s.n) :
    letI := s.levelNeZero hs ref (Fin.last s.J)
    letI := (D.terminal ref).order
    E.appendZ (Fin.last s.J) q = (D.terminal ref).data.Z ∅ (spinState q) := by
  exact congrArg (fun m : MarkedStage (s.LevelSite ref (Fin.last s.J)) Empty
    (s.LevelSite ref (Fin.last s.J)) (Bond (s.sideAt ref (Fin.last s.J))) s.n =>
    (letI := s.levelNeZero hs ref (Fin.last s.J)
     letI := m.order
     m.data.Z ∅ (spinState q))) h

/-- The three parts of the difference of the increments. -/
private theorem combine {b bmax B u u' v v' z z' N e e₁ e₂ : ℝ} (hb : 0 ≤ b) (hbm : b ≤ bmax)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hv : v = v') (hu : |u - u'| ≤ 1 * N * e₁)
    (hz : |z - z'| ≤ B * N * e₂) (he₁ : e₁ ≤ e) (he₂ : e₂ ≤ e) :
    |(b * (u + v) - z) - (b * (u' + v') - z')| ≤ (bmax + B) * N * e := by
  have key : (b * (u + v) - z) - (b * (u' + v') - z') = b * (u - u') - (z - z') := by
    rw [hv]; ring
  have h1 : |b * (u - u')| ≤ bmax * N * e := by
    rw [abs_mul, abs_of_nonneg hb, mul_assoc]
    refine mul_le_mul hbm ?_ (abs_nonneg _) (hb.trans hbm)
    rw [one_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left he₁ hN)
  have h2 : |z - z'| ≤ B * N * e :=
    hz.trans (mul_le_mul_of_nonneg_left he₂ (mul_nonneg hB hN))
  rw [key]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

end GapSeamSpin

open GapSeamSpin in
/-- Matched increments of the terminal spin energy, P2:L5822–5824. -/
theorem GapSeamSpin.proof : GapSeamSpin.Stmt := by
  intro r hr
  obtain ⟨hn, -, -, -, -, -, hs₀L, -, -, -, -, ha₂, -, -, hCL, -, hη, hα, -, -, -, -,
    -, -, -, -, -, -, -, -, -, hC, hc₀, hcP, -⟩ := id hr
  have hL : 10 ≤ r.L := hr.2.1
  have hs₀ : 100 ≤ r.s₀ := le_trans (by nlinarith) hs₀L
  set α' := min r.α r.η with hα'def
  have hα' : 0 < α' := lt_min hα hη
  obtain ⟨v, hv, hInc⟩ := HistoryMatchedIncrement.proof α' hα'
  obtain ⟨-, -, hRet⟩ := HistoryRetainedMatch.proof α' hα'
  obtain ⟨B, cH, Q, b₀, hB, hcH, -, hInc⟩ :=
    hInc r.n hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc₀ hcP
  obtain ⟨B₂, Q₂, b₂, hB₂, -, hRet⟩ := hRet r.n hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc₀ hcP
  refine ⟨max 1 (max b₀ b₂), le_max_left _ _, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hHb₀ : b₀ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHb₂ : b₂ ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  set bmax := H + r.CL with hbmax
  set l₀ := max (10 * (Nat.ceil (logarithmic r.Cmove r.Pmove bmax) + r.s₀ + 1))
    (r.s₀ + Nat.ceil (logarithmic B₂ Q₂ bmax)) with hl₀
  refine ⟨bmax + B, min r.η v, H, l₀, by positivity, lt_min hη hv, le_rfl, ?_⟩
  intro s hs D hsH _ E E' hE hE' hmat A A' l hA hl m hm hal q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hqq hvv
    hag₀ hag₁
  obtain ⟨hsn, -, hmesh, -, -, -, hHist, hLev, -, hClock, -, hGuard, radius, hInp⟩ := hE.1
  have happ : E.appended (Fin.last s.J) = D.terminal false := hE.2.1.1
  have happ' : E'.appended (Fin.last s.J) = D.terminal true := hE'.2.1.1
  have hbH : H ≤ D.b s.J := hsH.symm.le.trans (hClock.2.2.1 s.J le_rfl)
  have hbmax' : D.b s.J ≤ bmax := hClock.2.2.2.2.2.trans (by rw [hbmax, hsH])
  have hb1 : 1 ≤ D.b s.J := hH1.trans hbH
  -- fields which pass the terminal tests lie in the chart
  have inChart : ∀ (ref : Bool) (q : Config (s.LevelSite ref (Fin.last s.J)) s.n),
      Cal.outputAdmissible (K := s.mesh) r.a₂ q → q ∈ chart r.t.τ := by
    intro ref q hq e
    have h2 := ((hGuard ref (Fin.last s.J)).2.2 q fun e => (hq e).trans (by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      split_ifs <;> linarith)).2 e
    have hτ : 0 < r.t.τ := hr.2.2.2.2.1.2.2.2.2.1
    exact h2.trans_le (by linarith)
  have hq₀c := inChart false q₀ hq₀
  have hq₁c := inChart false q₁ hq₁
  have hv₀c := inChart true v₀ hv₀
  have hv₁c := inChart true v₁ hv₁
  -- sizes of the margin
  have hl1 : 10 * (Nat.ceil (logarithmic r.Cmove r.Pmove (D.b s.J)) + r.s₀ + 1) ≤ l := by
    refine le_trans ?_ ((le_max_left _ _).trans (hl₀ ▸ hl))
    have := Nat.ceil_mono (logarithmic_mono (C := r.Cmove) (by linarith) r.Pmove hb1 hbmax')
    omega
  have hl2 : (r.s₀ : ℝ) + logarithmic B₂ Q₂ (D.b s.J) ≤ l := by
    have h1 := (logarithmic_mono hB₂.le Q₂ hb1 hbmax').trans
      (Nat.le_ceil (logarithmic B₂ Q₂ bmax))
    have h2 : ((r.s₀ + Nat.ceil (logarithmic B₂ Q₂ bmax) : ℕ) : ℝ) ≤ l := by
      exact_mod_cast (le_max_right _ _).trans (hl₀ ▸ hl)
    push_cast at h2
    linarith
  have hl3 : r.s₀ ≤ l := by omega
  -- the two terminal steps
  let := s.levelNeZero hs false (Fin.last s.J)
  let := s.levelNeZero hs true (Fin.last s.J)
  let := (D.terminal false).order
  let := (D.terminal true).order
  set d := (D.terminal false).data with hd
  set d' := (D.terminal true).data with hd'
  obtain ⟨hP, hSm, hStep, hdb, -⟩ := (hHist false).2.2.2
  obtain ⟨hP', hSm', hStep', hdb', -⟩ := (hHist true).2.2.2
  have hI := (hInp false).2.2.incoming
  have hI' := (hInp true).2.2.incoming
  change RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath at hP
  change RuleProperties d' r.Cmove r.Pmove r.cDrop r.cPath at hP'
  change RuleSmooth d r.Cmove r.Pmove at hSm
  change RuleSmooth d' r.Cmove r.Pmove at hSm'
  change TerminalStep d r.t ((D.laws false).U (Fin.last s.J)) r.a₂ r.cut at hStep
  change TerminalStep d' r.t ((D.laws true).U (Fin.last s.J)) r.a₂ r.cut at hStep'
  change d.b = D.b s.J at hdb
  change d'.b = D.b s.J at hdb'
  change Incoming d r.Cmove r.Pmove r.α r.s₀ at hI
  change Incoming d' r.Cmove r.Pmove r.α r.s₀ at hI'
  have hIα := incoming_mono (α' := α') hI (by linarith) (by rw [hdb]; linarith)
    (min_le_left _ _)
  have hIα' := incoming_mono (α' := α') hI' (by linarith) (by rw [hdb']; linarith)
    (min_le_left _ _)
  have hR : 3 ≤ s.sideAt false (Fin.last s.J) :=
    hs.2.2.2.2.2.2.2.2.1 false _ (Nat.le_of_lt_succ (Fin.last s.J).isLt)
  have hR' : 3 ≤ s.sideAt true (Fin.last s.J) :=
    hs.2.2.2.2.2.2.2.2.1 true _ (Nat.le_of_lt_succ (Fin.last s.J).isLt)
  have hbb : d'.b = d.b := hdb'.trans hdb.symm
  -- the matched rules
  have hal' : Chain.terminalAligned r.t.mesh m := by rw [← hmesh]; exact hal
  obtain ⟨p, hrules⟩ := hmat.2 A A' l hA hl1 m hm hal'
  change RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m at p
  change Nonempty (MatchedRules d d' p) at hrules
  -- the two increments of e.clk.inc
  have hU : IncrementMatch false r.t.τ 1 r.η r.s₀ ((D.laws false).U (Fin.last s.J))
      ((D.laws true).U (Fin.last s.J)) := (hLev (Fin.last s.J)).2.1.2
  have hen := matchedEnergy (d := d) (d' := d') (C := r.Cmove) (P := r.Pmove) (α' := α')
    hStep.1 hStep'.1 hStep.2.2.1 hStep'.2.2.1 hStep.2.2.2.2.2.1 hStep'.2.2.2.2.2.1 hU
    (by omega) (min_le_right _ _) hC (by rw [hdb]; exact hb1) m hm p
  have hUm := hU A A' l hl3 m hm q₀ q₁ v₀ v₁ hq₀c hq₁c hv₀c hv₁c hqq hvv hag₀ hag₁
  have hVm := penalty_increment m hm (by omega) r.t q₀ q₁ v₀ v₁ hqq hvv hag₀ hag₁
  -- the retained correspondence
  have hret : Nonempty (RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
      (Compact.neighbourhood A' (l / 4))) := by
    rw [← hsn] at hRet
    exact hRet _ hR (s.LevelSite false (Fin.last s.J)) Empty
      (Bond (s.sideAt false (Fin.last s.J))) d (by rw [hdb]; linarith) hP hSm hIα
      _ hR' (s.LevelSite true (Fin.last s.J)) Empty
      (Bond (s.sideAt true (Fin.last s.J))) d' hbb hP' hSm' hIα' A A' l hA m p
      (by rw [hdb]; exact hl2) hrules _ _ (fun _ h => h) (fun _ h => h)
      (fun x => match_nbhd_iff m (Nat.div_le_self l 4) x)
  have hex : ∀ e : RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
      (Compact.neighbourhood A' (l / 4)), e.exclusions d d' p ∅ ∅ := fun e g => Iff.rfl
  -- the increments of the logarithm of the history sum
  have off := spins_agree (d := d) hStep.1 hqq
  have off' := spins_agree (d := d') hStep'.1 hvv
  have agr : ∀ (q : Config (s.LevelSite false (Fin.last s.J)) s.n)
      (w : Config (s.LevelSite true (Fin.last s.J)) s.n), m.agree q w →
      p.agree (spinState q) (spinState w) := by
    intro q w h
    refine ⟨fun x => ?_, fun y => y.val.elim⟩
    have hx : x.val ∈ Compact.neighbourhood A l := by
      have h := x.property
      rwa [show d.block x.val = x.val from congrFun hStep.1 x.val] at h
    obtain ⟨hbx, he⟩ := patch_fine hStep.1 hStep'.1 p x.val hx
    change q x.val = w (p.fine x).val
    rw [show (p.fine x).val = (m.equiv ⟨x.val, hx⟩).val from he]
    exact h ⟨x.val, hx⟩
  have inD : ∀ q : Config (s.LevelSite false (Fin.last s.J)) s.n, q ∈ chart r.t.τ →
      spinState q ∈ d.chart := fun q h => by rw [hStep.2.2.1]; exact h
  have inD' : ∀ q : Config (s.LevelSite true (Fin.last s.J)) s.n, q ∈ chart r.t.τ →
      spinState q ∈ d'.chart := fun q h => by rw [hStep'.2.2.1]; exact h
  have hZm : |(Real.log (d.Z ∅ (spinState q₁)) - Real.log (d.Z ∅ (spinState q₀))) -
      (Real.log (d'.Z ∅ (spinState v₁)) - Real.log (d'.Z ∅ (spinState v₀)))| ≤
      B * A.card * Real.exp (-cH * d.b - v * l) := by
    rw [← hsn] at hInc
    exact hInc _ hR (s.LevelSite false (Fin.last s.J)) Empty
      (Bond (s.sideAt false (Fin.last s.J))) d (by rw [hdb]; linarith) hP hSm hIα
      _ hR' (s.LevelSite true (Fin.last s.J)) Empty
      (Bond (s.sideAt true (Fin.last s.J))) d' hbb hP' hSm' hIα' A A' l hA m
      (fun h => by rw [hm] at h; cases h) p hen ∅ ∅ MeasurableSet.empty MeasurableSet.empty
      (fun _ => hret.elim fun e => ⟨e, hex e⟩) _ (inD _ hq₀c) _ (inD _ hq₁c) _ (inD' _ hv₀c)
      _ (inD' _ hv₁c) off off' (agr _ _ hag₀) (agr _ _ hag₁)
  -- the terminal energies
  have hW : ∀ q, E.W r.t (Fin.last s.J) q =
      D.b s.J * ((D.laws false).U (Fin.last s.J) q + r.t.V q) -
        Real.log (d.Z ∅ (spinState q)) := fun q => by
    rw [← appendZ_last E happ q]
    rfl
  have hW' : ∀ q, E'.W r.t (Fin.last s.J) q =
      D.b s.J * ((D.laws true).U (Fin.last s.J) q + r.t.V q) -
        Real.log (d'.Z ∅ (spinState q)) := fun q => by
    rw [← appendZ_last E' happ' q]
    rfl
  rw [hW, hW, hW', hW']
  have he₁ : Real.exp (-r.η * l) ≤ Real.exp (-min r.η v * l) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_left r.η v) (Nat.cast_nonneg (α := ℝ) l)
    linarith
  have he₂ : Real.exp (-cH * d.b - v * l) ≤ Real.exp (-min r.η v * l) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right (min_le_right r.η v) (Nat.cast_nonneg (α := ℝ) l)
    have h2 : 0 ≤ cH * d.b := mul_nonneg hcH.le (by rw [hdb]; linarith)
    linarith
  have key := combine (b := D.b s.J) (bmax := bmax) (B := B) (N := A.card)
    (e := Real.exp (-min r.η v * l)) (by linarith) hbmax' hB.le (Nat.cast_nonneg _) hVm hUm hZm
    he₁ he₂
  convert key using 2
  ring

end SigmaModel
