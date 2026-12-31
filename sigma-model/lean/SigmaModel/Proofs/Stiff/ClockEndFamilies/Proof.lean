module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Compact.Truncation.Truncation
public import SigmaModel.Proofs.Compact.Profiles.Truncation
public import SigmaModel.Proofs.Moves.Assembled.CompactTerminalMatchedMoves
public import SigmaModel.Proofs.Moves.Assembled.Closed.CompactTerminalReplacementMoves
public import SigmaModel.Proofs.Moves.TerminalSelectors.Main
public import SigmaModel.Proofs.Stiff.ChainEnd.LegalGrid
public import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# `ClockEndFamilies`: the terminal rules on two tori (P2:L1463–1469, L1508–1526, L1651–1684)

For `n ≥ 4` the rules are those of `CompactTerminalMatchedMoves`, for `n = 3` those of
`CompactTerminalReplacementMoves`. Both ask for a regular energy, its scalar Hessian with its
quadratic bounds, the increments, and the truncation of the weighted energy.

* The regular energy is `StepRegularEnergy` at the rate `csp`; the symmetry and zero sums of the
  scalar Hessian are `ScalarHessianMatrix`. Both are hypotheses.
* The quadratic bounds and the sparse defect are `ClockRules.Predictions` on a legal grid whose
  fine side is the side of the torus (`ChainEnd.exists_legalGrid`).
* The truncation fixes the radius `rcut` and the small chord `ε` of the tests.

For `n = 3` the patch radius `D` of the replacement moves does not depend on the strength, and the
strength is taken at least `exp D`, so that `D ≤ K.B (1 + log b) + 1` with the constant `K.B` of
the moves.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel

namespace ClockEndFamilies

/-- The constant of an increment match may be increased. -/
private theorem match_mono {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool} {τ C η : ℝ}
    {s₀ : ℕ} {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ} (hC : 1 ≤ C)
    (hm : IncrementMatch same τ 1 η s₀ U U') : IncrementMatch same τ C η s₀ U U' := by
  intro A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (hm A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

/-- A folded convolution kernel is invariant under the translations of the torus. -/
private theorem fold_translate (R : ℕ) [NeZero R] (κ : Lattice → ℝ) (v x y : Site R R) :
    planeFold R (convKer κ) (x + v) (y + v) = planeFold R (convKer κ) x y := by
  unfold planeFold
  rw [LiftChartBounds.fold_conv_displacement, LiftChartBounds.fold_conv_displacement,
    add_sub_add_right_eq_sub]

/-- The truncation of the weighted energy holds for all large radii and small chords. -/
private theorem truncation (T ω : ℝ) (hT : 0 < T) (hω : 0 < ω) (hω₁ : ω < 1) :
    ∃ (r₁ : ℕ) (u₁ : ℝ), 0 < u₁ ∧ ∀ t : Tests, t.Valid → t.T = T → t.rate = ω →
      r₁ ≤ t.rcut → t.ε ≤ u₁ → ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
      MoveTruncation (R := R) (n := n) t := by
  obtain ⟨C, hC, h⟩ := CompactTruncation.proof
  obtain ⟨r₁, u₁, hu, hb⟩ := CompactTruncationChoice.proof C T ω hC hT hω hω₁
  refine ⟨r₁, u₁, hu, fun t ht htT htω hr hε n R hn hR _ q x => ?_⟩
  have hε₀ : 0 < t.ε := ht.2.2.2.2.2.2.2.2.2.2.2.1
  refine (h t ht n R hn hR q x).2.trans ?_
  rw [htT, htω]
  refine le_of_lt (lt_of_le_of_lt (add_le_add ?_ ?_) hb)
  · have hs : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * Real.exp (-ω * j) := by
      refine ((Real.summable_pow_mul_exp_neg_nat_mul 1 hω).add
        (Real.summable_pow_mul_exp_neg_nat_mul 0 hω)).congr fun j => ?_
      simp only [Nat.cast_add, Nat.cast_one, pow_one, pow_zero]
      ring
    have hsum : ∀ m : ℕ, Summable fun j : ℕ =>
        if m < j then ((j + 1 : ℕ) : ℝ) * Real.exp (-ω * j) else 0 := by
      intro m
      refine hs.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      · split_ifs <;> positivity
      · split_ifs
        exacts [le_rfl, by positivity]
    refine mul_le_mul_of_nonneg_left ((hsum t.rcut).tsum_le_tsum (fun j => ?_) (hsum r₁)) hC.le
    by_cases hj : t.rcut < j
    · rw [ite_eq_left hj, ite_eq_left (lt_of_le_of_lt hr hj)]
    · rw [ite_eq_right hj]
      split_ifs <;> positivity
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (sq_nonneg _))
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [p])

/-- What the terminal moves ask of one energy on one torus. -/
private structure Side {R n : ℕ} [NeZero R] (τ C csp c B η : ℝ) (s₀ : ℕ)
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ) : Prop where
  regular : IsRegularEnergy τ C csp U
  hessian : IsScalarHessian U K
  quadratic : IsQuadratic c B csp K
  increment : IncrementMatch true τ C η s₀ U U

/-- The estimates of one level give what the terminal moves ask of both tori. -/
private theorem level_facts (hSH : ScalarHessianMatrix.Stmt) {d : ℕ} (hd : 2 ≤ d)
    (r : ClockRules d) (hs : r.Sizes) (hτ : 0 < r.t.τ) (hτ₁ : r.t.τ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (hE : ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (U : Config (Site R R) (d+1) → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ → τ ≤ 1 →
      StepRegular τ r.csp b r.M r.M' p U K → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      (∀ x y, |K x y| ≤ r.B * Real.exp (-2 * r.csp * siteDist x y)) →
      IsRegularEnergy τ C r.csp U)
    {b bP : ℝ} (hb : bP ≤ b)
    (hpred : ∀ b ≥ bP, ∀ g : Grid, g.Legal → g.L = r.L →
      ∀ (k : ℕ) (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
      ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound r.L r.α r.A r.E r.cK K (planeFold g.fine (convKer κ)) →
      IsQuadratic r.c r.B r.csp K ∧
      IsQuadratic r.c r.B r.csp (planeFold g.fine (convKer κ)) ∧
      SparseDefect r.ε r.csp K (planeFold g.fine (convKer κ)))
    {R R' : ℕ} [NeZero R] [NeZero R'] (hR : r.L * r.L + 3 * r.L ≤ R)
    (hR' : r.L * r.L + 3 * r.L ≤ R') {k : ℕ} {U : Config (Site R R) (d+1) → ℝ}
    {Q : Matrix (Site R R) (Site R R) ℝ} {U' : Config (Site R' R') (d+1) → ℝ}
    {Q' : Matrix (Site R' R') (Site R' R') ℝ} {κ : Lattice → ℝ}
    (h : r.Level k b U Q U' Q' κ) :
    Side r.t.τ C r.csp r.c r.B r.η r.s₀ U Q ∧
    Side r.t.τ C r.csp r.c r.B r.η r.s₀ U' Q' ∧
    IsQuadratic r.c r.B r.csp (planeFold R (convKer κ)) ∧
    SparseDefect r.ε r.csp Q (planeFold R (convKer κ)) ∧
    IncrementMatch false r.t.τ C r.η r.s₀ U U' := by
  have hn : 3 ≤ d+1 := by omega
  have hL : 2 ≤ r.L := by
    have := hs.side.1
    omega
  have key : ∀ (S : ℕ) [NeZero S], r.L * r.L + 3 * r.L ≤ S →
      ∀ (V : Config (Site S S) (d+1) → ℝ) (K : Matrix (Site S S) (Site S S) ℝ),
      StepRegular r.t.τ r.csp b r.M r.M' r.p V K →
      IncrementMatch true r.t.τ 1 r.η r.s₀ V V →
      StripBound r.L r.α r.A r.E r.cK K (planeFold S (convKer κ)) →
      Side r.t.τ C r.csp r.c r.B r.η r.s₀ V K ∧
      IsQuadratic r.c r.B r.csp (planeFold S (convKer κ)) ∧
      SparseDefect r.ε r.csp K (planeFold S (convKer κ)) := by
    intro S _ hS V K hreg hm hstrip
    obtain ⟨hsym, hsum⟩ := hSH (d+1) hn S r.t.τ r.csp b r.M r.M' r.p V K hτ hreg
    obtain ⟨coarse, hc, hg⟩ := ChainEnd.exists_legalGrid r.L S hL hS
    obtain ⟨hQ, hQ', hsp⟩ := hpred b hb _ hg rfl k κ K h.bound hsym hsum hstrip
    exact ⟨⟨hE S r.t.τ b r.p V K hτ hτ₁ hreg hsym hsum hQ.2.2.2, hreg.2.2.1, hQ,
      match_mono hC hm⟩, hQ', hsp⟩
  obtain ⟨hA, hQ, hsp⟩ := key R hR U Q h.actual.1 h.actual.2 h.strip
  have hstrip' : StripBound r.L r.α r.A r.E r.cK Q' (planeFold R' (convKer κ)) := by
    intro x y
    rw [h.kernel, sub_self, abs_zero]
    have hA' := hs.strip.1
    have hE' := hs.strip.2.1
    unfold stripWeight
    positivity
  obtain ⟨hA', -, -⟩ := key R' hR' U' Q' h.reference.1 h.reference.2 hstrip'
  exact ⟨hA, hA', hQ, hsp, match_mono hC h.pair⟩

/-- Without paths the constant of the path descent is not read. -/
private theorem good_cpath {R n : ℕ} [NeZero R] {t : Tests} {U : Config (Site R R) n → ℝ}
    {cut : PassProfile 1 2} {a₂ b B c₀ x y : ℝ} {k D N : ℕ}
    {rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n}
    (h : TerminalRuleGood t U cut a₂ b B c₀ x k D N false rules) :
    TerminalRuleGood t U cut a₂ b B c₀ y k D N false rules :=
  ⟨h.1, fun j => ⟨(h.2.1 j).1, (h.2.1 j).2.1, fun hh => (Bool.false_ne_true hh).elim,
    (h.2.1 j).2.2.2⟩, h.2.2⟩

end ClockEndFamilies

/-- The terminal rules on two tori, P2:L1463–1469, L1508–1526, L1651–1684. -/
theorem ClockEndFamilies.proof_of (hSH : ScalarHessianMatrix.Stmt)
    (hSE : StepRegularEnergy.Stmt) : ClockEndFamilies.Stmt := by
  intro d hd φ _ pen cut a₂ ha₂ c B aPred cK csp η hc hB _ _ hcsp hη
  have hn : 3 ≤ d+1 := by omega
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd₃
  · -- `n = 3`: replacements
    obtain ⟨ε₁, hε₁, H⟩ := CompactTerminalReplacementMoves.proof c B csp hc hB hcsp
    refine ⟨ε₁, hε₁, fun ε _ hε =>
      ⟨1000001, by norm_num, fun L _ _ _ M M' p Cc ac hM hM' _ _ _ => ?_⟩⟩
    obtain ⟨C, hC, hE⟩ := hSE (2+1) hn M M' B csp hM hM' hB hcsp
    refine ⟨1, 1, one_pos, one_pos, fun hh kpen _ _ _ => ?_⟩
    obtain ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, H⟩ :=
      H C csp η (zero_lt_one.trans_le hC) hcsp hη pen cut a₂ ha₂
    refine ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, fun ζ τ hζ hζ' hτ hτ' => ?_⟩
    obtain ⟨T₀, hT₀, H⟩ := H ζ τ hζ hζ' hτ hτ'
    refine ⟨1, one_pos, fun ν _ _ => ⟨T₀, hT₀, fun T hT hTT => ?_⟩⟩
    obtain ⟨ω₀, hω₀, hω₁, H⟩ := H T hT hTT
    refine ⟨ω₀, hω₀, hω₁, fun ω hω hω' => ⟨1, one_pos, fun σ _ _ => ?_⟩⟩
    obtain ⟨r₁, u₁, hu, htrunc⟩ := truncation T ω hT hω (lt_of_le_of_lt hω' hω₁)
    refine ⟨r₁, u₁, hu, fun rcut u hrc _ huu a₃ _ => ⟨1, fun mesh hmesh S hS => ?_⟩⟩
    obtain ⟨δ₀, hδ₀, H⟩ := H ω hω hω' S 1 hS
    have hmesh₀ : (0 : ℝ) < mesh := by exact_mod_cast hmesh
    refine ⟨min δ₀ (1/mesh), lt_min hδ₀ (by positivity), fun δ _ hδ r => ?_⟩
    intro _ hv hpen hcut ha2 _ hrc' hrB _ _ hrcsp hrη hrε hrL hrM hrM' _ _ _ _ _ hrζ hrτ _
      hrT hrω _ hrrc hru hrmesh hrδ hs₀ hsize _ hpred
    subst hcut ha2 hrc' hrB hrcsp hrη hrε hrL hrM hrM'
    obtain ⟨bP, _, hpred⟩ := hpred
    have hsmall : 2 * r.t.δ < 8 / (r.t.mesh : ℝ) := by
      rw [hrδ, hrmesh]
      have h1 := hδ.trans (min_le_right _ _)
      have h2 : (0 : ℝ) < 1/mesh := by positivity
      rw [show (8 : ℝ) / mesh = 8 * (1/mesh) by ring]
      linarith
    obtain ⟨B₁, c₀, b₀, k, D, N, hB₁, hc₀, hb₀, hk, _, H⟩ :=
      H r.t hv hpen hrζ hrτ hrT hrω (hrδ.trans_le (hδ.trans (min_le_left _ _))) hsmall r.s₀
        (by rwa [pow_one, hrδ])
    refine ⟨⟨B₁, c₀, 1, 1, k, N⟩, ⟨hB₁, hc₀, one_pos, one_pos, hk⟩, ?_⟩
    refine ⟨max (max b₀ bP) (Real.exp D), 100 * (D+1) + mesh + (r.L * r.L + 3 * r.L : ℕ), 0,
      le_max_of_le_left (le_max_of_le_left hb₀), by positivity, ?_⟩
    intro R R' _ _ hR3 h4 hdvd b hb hBR k' U Q U' Q' κ hlev
    rw [pow_zero, mul_one] at hBR
    have hsizes : 100 * (D+1) + mesh + (r.L * r.L + 3 * r.L) ≤ R := by exact_mod_cast hBR
    have hbb : max b₀ bP ≤ b := (le_max_left _ _).trans hb
    obtain ⟨hA, hA', hQbar, hsp, hpair⟩ := level_facts hSH hd r hsize (by rw [hrτ]; exact hτ)
      (by rw [hrτ]; linarith) hC hE ((le_max_right _ _).trans hbb)
      (fun b hb g hg hgL k κ K h₁ h₂ h₃ h₄ => by
        have := hpred b hb g hg hgL k κ K h₁ h₂ h₃ h₄
        exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (R := R) (R' := R') (by omega) (by omega) hlev
    rw [hrτ] at hA hA' hpair
    have htr : ∀ S : ℕ, ∀ [NeZero S], 3 ≤ S → MoveTruncation (R := S) (n := 2+1) r.t :=
      fun S _ hS => htrunc r.t hv hrT hrω (hrrc ▸ hrc) (hru ▸ huu) (2+1) S hn hS
    obtain ⟨rules', hG', _, hS', H⟩ :=
      H b ((le_max_left _ _).trans hbb) R' (by omega) (hrmesh ▸ hdvd) U' Q'
        hA'.regular hA'.hessian hA'.quadratic hA'.increment (hrτ ▸ hlev.symmetry)
        (htr R' (by omega))
    have hsp' : SparseDefect ε₁ r.csp Q (planeFold R (convKer κ)) := fun x l hl hl' =>
      (hsp x l hl hl').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hsize.strip.2.2.2.le hε 2) (Nat.cast_nonneg _))
    obtain ⟨rules, hG, _, hM⟩ :=
      H R (by omega) (by omega) (by omega) U Q _ hA.regular hA.hessian hA.quadratic hQbar hsp'
        (fun v x y => fold_translate R κ v x y) hA.increment hpair (htr R hR3)
    refine ⟨D, rules, rules', ?_, good_cpath hG, good_cpath hG', hM, hS'⟩
    have hlog : (D : ℝ) ≤ Real.log b := by
      have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hb)
      rwa [Real.log_exp] at h
    have hD₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have := le_mul_of_one_le_left (show 0 ≤ 1 + Real.log b by linarith) hB₁
    change (D : ℝ) ≤ B₁ * (1 + Real.log b) + 1
    linarith
  · -- `n ≥ 4`: flows
    have h4n : 4 ≤ d+1 := by omega
    have hpaths : decide (4 ≤ d+1) = true := decide_eq_true h4n
    refine ⟨1, one_pos, fun ε _ _ =>
      ⟨1000001, by norm_num, fun L _ _ _ M M' p Cc ac hM hM' _ _ _ => ?_⟩⟩
    obtain ⟨C, hC, hE⟩ := hSE (d+1) hn M M' B csp hM hM' hB hcsp
    refine ⟨1, 1, one_pos, one_pos, fun hh kpen _ _ _ => ?_⟩
    obtain ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, H⟩ :=
      CompactTerminalMatchedMoves.proof_of CompactSelectorNormalization.proof
        CompactEndpointPasses.proof CompactTerminalCounts.proof CompactTerminalSelectors.proof
        (d+1) h4n C csp c B csp η (zero_lt_one.trans_le hC) hcsp hc hB hcsp hη pen cut a₂ ha₂
    refine ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, fun ζ τ hζ hζ' hτ hτ' => ?_⟩
    obtain ⟨T₀, hT₀, H⟩ := H ζ τ hζ hζ' hτ hτ'
    refine ⟨1, one_pos, fun ν _ _ => ⟨T₀, hT₀, fun T hT hTT => ?_⟩⟩
    obtain ⟨ω₀, hω₀, hω₁, H⟩ := H T hT hTT
    refine ⟨ω₀, hω₀, hω₁, fun ω hω hω' => ⟨1, one_pos, fun σ _ _ => ?_⟩⟩
    obtain ⟨r₁, u₁, hu, htrunc⟩ := truncation T ω hT hω (lt_of_le_of_lt hω' hω₁)
    refine ⟨r₁, u₁, hu, fun rcut u hrc _ huu a₃ _ => ⟨1, fun mesh hmesh S _ => ?_⟩⟩
    obtain ⟨δ₀, hδ₀, H⟩ := H ω hω hω'
    have hmesh₀ : (0 : ℝ) < mesh := by exact_mod_cast hmesh
    refine ⟨min δ₀ (1/mesh), lt_min hδ₀ (by positivity), fun δ _ hδ r => ?_⟩
    intro _ hv hpen hcut ha2 _ hrc' hrB _ _ hrcsp hrη _ hrL hrM hrM' _ _ _ _ _ hrζ hrτ _
      hrT hrω _ hrrc hru hrmesh hrδ _ hsize _ hpred
    subst hcut ha2 hrc' hrB hrcsp hrη hrL hrM hrM'
    obtain ⟨bP, _, hpred⟩ := hpred
    have hsmall : 2 * r.t.δ < 8 / (r.t.mesh : ℝ) := by
      rw [hrδ, hrmesh]
      have h1 := hδ.trans (min_le_right _ _)
      have h2 : (0 : ℝ) < 1/mesh := by positivity
      rw [show (8 : ℝ) / mesh = 8 * (1/mesh) by ring]
      linarith
    obtain ⟨B₁, c₀, cpath, b₀, k, N, hB₁, hc₀, hcp, hb₀, hk, H⟩ :=
      H r.t hv hpen hrζ hrτ hrT hrω (hrδ.trans_le (hδ.trans (min_le_left _ _))) hsmall r.s₀
    refine ⟨⟨B₁, c₀, cpath, 1, k, N⟩, ⟨hB₁, hc₀, hcp, one_pos, hk⟩, ?_⟩
    have hB₀ : (0 : ℝ) ≤ 100 * (B₁+2) := by linarith
    refine ⟨max b₀ bP, 100 * (B₁+2) + mesh + (r.L * r.L + 3 * r.L : ℕ), 1,
      le_max_of_le_left hb₀, by positivity, ?_⟩
    intro R R' _ _ hR3 h4 hdvd b hb hBR k' U Q U' Q' κ hlev
    rw [pow_one] at hBR
    have hlog : 0 ≤ Real.log b := Real.log_nonneg (hb₀.trans ((le_max_left _ _).trans hb))
    have hbig : 100 * (B₁+2) + mesh + (r.L * r.L + 3 * r.L : ℕ) ≤ (R : ℝ) :=
      (le_mul_of_one_le_right (by positivity) (by linarith)).trans hBR
    have hBlog : 100 * (B₁+2) * (1 + Real.log b) ≤ (R : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hBR
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have hmR : mesh ≤ R := by
      have : (mesh : ℝ) ≤ R := by
        have h0 : (0 : ℝ) ≤ (r.L * r.L + 3 * r.L : ℕ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    have hLR : r.L * r.L + 3 * r.L ≤ R := by
      have : ((r.L * r.L + 3 * r.L : ℕ) : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have hD : (⌈B₁ * (1 + Real.log b)⌉₊ : ℝ) ≤ B₁ * (1 + Real.log b) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hB₁) (by linarith))).le
    have hDR : 100 * (⌈B₁ * (1 + Real.log b)⌉₊ + 1) ≤ R := by
      have : 100 * ((⌈B₁ * (1 + Real.log b)⌉₊ : ℝ) + 1) ≤ R := by linarith
      exact_mod_cast this
    obtain ⟨hA, hA', -, -, hpair⟩ := level_facts hSH hd r hsize (by rw [hrτ]; exact hτ)
      (by rw [hrτ]; linarith) hC hE ((le_max_right _ _).trans hb)
      (fun b hb g hg hgL k κ K h₁ h₂ h₃ h₄ => by
        have := hpred b hb g hg hgL k κ K h₁ h₂ h₃ h₄
        exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (R := R) (R' := R') hLR (by omega) hlev
    rw [hrτ] at hA hA' hpair
    have htr : ∀ S : ℕ, ∀ [NeZero S], 3 ≤ S → MoveTruncation (R := S) (n := d+1) r.t :=
      fun S _ hS => htrunc r.t hv hrT hrω (hrrc ▸ hrc) (hru ▸ huu) (d+1) S hn hS
    obtain ⟨rules', hG', _, hS', H⟩ :=
      H b ((le_max_left _ _).trans hb) R' (by omega) (hrmesh ▸ hdvd) U' Q'
        hA'.regular hA'.hessian hA'.quadratic hA'.increment (hrτ ▸ hlev.symmetry)
        (htr R' (by omega))
    obtain ⟨rules, hG, _, hM⟩ :=
      H R hDR (hrmesh.trans_le hmR) (by omega) U Q hA.regular hA.hessian hA.quadratic
        hA.increment hpair (htr R hR3)
    refine ⟨_, rules, rules', hD, ?_, ?_, ?_, ?_⟩
    all_goals rw [hpaths]
    exacts [hG, hG', hM, hS']

end SigmaModel
