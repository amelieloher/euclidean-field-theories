module

public import SigmaModel.Statements.Bg.Forms.Hodge
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Statements.FormCalc.Operators
public import SigmaModel.Statements.FormCalc.Score

/-!
# Assembly of the part on forms

Lean-checked derivations of the main statements of this part from the named statements.

* `formsHodge_of`: b.hodge from the closed complex (`Bg.ExtGraphClosed`, `Bg.ExtGraphComplex`), the
  three statements on Hilbert complexes and the calculus of a closed graph.
* `scoreBound_of`: the score lemma, form (S), from the two trials, the divergence of a rotation and
  (e.mob.diff) (L5424–L5474, L5745–L5762).
* `costForms_of`, `costLimit_of`: p.cost.forms/ii and the limit `h → ∞` from the Hilbert residual.
* `costTorus_of`: the last assertion of p.cost.forms.
* `waveGroup_of`: x.s1719.wave.
-/

public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel

open FormCalc Bg

/-- The laws of this part are finite. -/
theorem isFiniteMeasure_expLaw {ι : Type*} [Fintype ι] {n : ℕ} {U : (ι → Amb n) → ℝ}
    (hU : Continuous U) : IsFiniteMeasure (expLaw U) := by
  have hc : Continuous fun q : Config ι n => Real.exp (-U (ambient q)) := by
    have : Continuous (ambient : Config ι n → ι → Amb n) :=
      continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨?_⟩
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun q => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC q (Set.mem_univ q)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The complex property as it enters the Hilbert complexes. -/
private theorem ext_ext_mem (h2 : ExtGraphComplex.Stmt) {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (w : ι → ℝ) (p : ℕ) (V : FormSp ℂ ν p)
    (T : FormSp ℂ ν (p + 1)) (h : WithLp.toLp 2 (V, T) ∈ extGraph ℂ ν w p) :
    WithLp.toLp 2 (T, (0 : FormSp ℂ ν (p + 1 + 1))) ∈ extGraph ℂ ν w (p + 1) :=
  (h2 ℂ ι n p ν w).1 V T h

private theorem hodge_closed (h3 : HilbertComplexClosed.Stmt.{0}) (h2 : ExtGraphComplex.Stmt)
    {ι : Type} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (w : ι → ℝ)
    (hc : ∀ p, Spectrum.IsClosedGraph (extGraph ℂ ν w p)) (p : ℕ) :
    Spectrum.IsClosedGraph (F := PairSp ℂ ν p) (hodgeGraph ℂ ν w p) :=
  h3 (FormSp ℂ ν p) (FormSp ℂ ν (p + 1)) (FormSp ℂ ν (p + 1 + 1)) (extGraph ℂ ν w p)
    (extGraph ℂ ν w (p + 1)) (hc p) (hc (p + 1)) (ext_ext_mem h2 ν w p)

/-- b.hodge from its parts. -/
theorem formsHodge_of (h1 : ExtGraphClosed.Stmt) (h2 : ExtGraphComplex.Stmt)
    (h3 : HilbertComplexClosed.Stmt.{0}) (h4 : HilbertComplexBottom.Stmt.{0})
    (h5 : HilbertComplexMiddle.Stmt.{0}) (h6 : SpectrumCalculus.Stmt.{0, 0}) :
    FormsHodge.Stmt := by
  intro ι _ n U hU w ν
  have : IsFiniteMeasure ν := isFiniteMeasure_expLaw hU.continuous
  have hc : ∀ p, Spectrum.IsClosedGraph (extGraph ℂ ν w p) := fun p =>
    ⟨Submodule.isClosed_topologicalClosure _, (h1 ℂ ι n p U hU w).1, (h1 ℂ ι n p U hU w).2.1⟩
  have hj := hodge_closed h3 h2 ν w hc
  obtain ⟨P₀, hP₀⟩ := h6 (FormSp ℂ ν 0) (FormSp ℂ ν 1) (extGraph ℂ ν w 0) (hc 0)
  choose P hP using fun p =>
    h6 (FormSp ℂ ν (p + 1)) (PairSp ℂ ν p) (hodgeGraph ℂ ν w p) (hj p)
  refine ⟨hc, hj, P₀, P, hP₀, hP, fun m hm => ?_⟩
  have hb := h4 (FormSp ℂ ν 0) (FormSp ℂ ν 1) (FormSp ℂ ν 2) (extGraph ℂ ν w 0)
    (extGraph ℂ ν w 1) (ext_ext_mem h2 ν w 0) P₀ (P 0) hP₀ (hP 0) m hm
  refine ⟨hb.1, hb.2, fun p => ?_⟩
  exact h5 (FormSp ℂ ν p) (FormSp ℂ ν (p + 1)) (FormSp ℂ ν (p + 1 + 1))
    (FormSp ℂ ν (p + 1 + 1 + 1)) (extGraph ℂ ν w p) (extGraph ℂ ν w (p + 1))
    (extGraph ℂ ν w (p + 1 + 1)) (hc (p + 1)) (ext_ext_mem h2 ν w p) (ext_ext_mem h2 ν w (p + 1)) (P p)
    (P (p + 1)) (hP p) (hP (p + 1)) m hm

/-- x.s1719.wave: existence is `Bg.SpectrumWaveGroup`. -/
theorem waveGroup_of.{u, v} (h1 : SpectrumWaveGroup.Stmt.{u, v}) (h2 : WaveUnique.Stmt.{u, v}) :
    WaveGroup.Stmt.{u, v} := by
  intro E _ _ _ F _ _ _ G hG
  obtain ⟨W, a, b, c, d, e⟩ := h1 E F G hG
  exact ⟨W, ⟨a, b, c, d, e⟩, fun W' hW' => h2 E F G hG W' W hW' ⟨a, b, c, d, e⟩⟩

/-- The score lemma, form (S). -/
theorem scoreBound_of (h1 : RotationDivergence.Stmt) (h2 : HodgeDifference.Stmt.{0, 0})
    (h3 : ScoreLower.Stmt) (h4 : ScoreUpper.Stmt) (h5 : SitePairBounds.Stmt)
    (h6 : ExtGraphComplex.Stmt) : ScoreBound.Stmt := by
  intro ι _ n hn β c g K P f s h A hA ν w U m S
  have hcont : Continuous fun u => pairPotential β c g u + K u := by
    have := h.weight_smooth.continuous
    unfold pairPotential
    fun_prop
  have : IsFiniteMeasure ν := isFiniteMeasure_expLaw hcont
  have hw : ∀ x, w x ≠ 0 := fun x =>
    (div_pos (h.speed_pos x) (Real.sqrt_pos.2 h.beta_pos)).ne'
  have hdiv := (h1 ℝ ι n β c g K P f w A h.bond_symm h.weight_smooth h.weight_local h.weight_rot
    h.profile_const hw hA).2.2
  have : (jointGraph ℝ (extGraph ℝ ν w 0) (extGraph ℝ ν w 1)).HasOrthogonalProjection :=
    inferInstanceAs (hodgeGraph ℝ ν w 0).HasOrthogonalProjection
  let V : FormSp ℝ ν 1 := cls ν (rotArr (fun x => f x / w x) fun _ => A)
  let b : ℝ := ⟪cls ν (rotArr (fun x => f x ^ 2 / w x) fun _ => A), m.fst⟫_ℝ
  let e₁ : ℝ := ∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair m.fst x y
  let e₂ : ℝ := ∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair m.snd x y
  have hdiff : ‖minPair (extGraph ℝ ν w 1) V‖ ^ 2 =
      ‖minPair (F := PairSp ℝ ν 0) (hodgeGraph ℝ ν w 0) V‖ ^ 2 +
        ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 :=
    (h2 ℝ (FormSp ℝ ν 0) (FormSp ℝ ν 1) (FormSp ℝ ν 2) (extGraph ℝ ν w 0)
      (extGraph ℝ ν w 1) (h6 ℝ ι n 0 ν w).1 V S hdiv).1
  have hlow : b - e₁ / 2 ≤ ‖minPair (F := PairSp ℝ ν 0) (hodgeGraph ℝ ν w 0) V‖ ^ 2 :=
    h3 ι n hn β c g K P f s h A hA
  have hup : ‖minPair (extGraph ℝ ν w 1) V‖ ^ 2 ≤ b + e₂ / 2 := h4 ι n hn β c g K P f s h A hA
  have key : ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 ≤
      (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) *
        (sitePair m.fst x y + sitePair m.snd x y)) / 2 := by
    have hsum : (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) *
        (sitePair m.fst x y + sitePair m.snd x y)) = e₁ + e₂ := by
      simp only [mul_add, Finset.sum_add_distrib, e₁, e₂]
    rw [hsum]
    linarith [hdiff, hlow, hup]
  refine ⟨key, key.trans ?_⟩
  have hb1 := (h5 ℝ ι n 0 ν m.fst m.fst).2.2.1
  have hb2 := (h5 ℝ ι n 1 ν m.snd m.snd).2.2.1
  have : (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) *
        (sitePair m.fst x y + sitePair m.snd x y)) ≤
      ∑ x, ∑ y, c x y * (f x - f y) ^ 2 *
        (s x ^ 2 * labelCost w U x + s y ^ 2 * labelCost w U y) / 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hc : 0 ≤ c x y * (f x - f y) ^ 2 := mul_nonneg (h.bond_nonneg x y) (sq_nonneg _)
    have e1 : 2 * (s x * s y * sitePair m.fst x y) ≤
        s x ^ 2 * siteEnergy m.fst x + s y ^ 2 * siteEnergy m.fst y := hb1 x y (s x) (s y)
    have e2 : 2 * (s x * s y * sitePair m.snd x y) ≤
        s x ^ 2 * siteEnergy m.snd x + s y ^ 2 * siteEnergy m.snd y := hb2 x y (s x) (s y)
    have e3 : labelCost w U x = siteEnergy m.fst x + siteEnergy m.snd x := rfl
    have e4 : labelCost w U y = siteEnergy m.fst y + siteEnergy m.snd y := rfl
    rw [e3, e4]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) hc]
  refine (div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
  simp only [← Finset.sum_div]
  ring

private theorem dual_square {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {G : Submodule 𝕜 (WithLp 2 (E × F))} {μ c : ℝ} {U Y V : E} {T D : F}
    (h : ∀ w ∈ G, c - HilbertResidual.dual (𝕜 := 𝕜) μ U w =
      ‖Y - w.fst‖ ^ 2 + μ⁻¹ * ‖T - w.snd‖ ^ 2) (hm : WithLp.toLp 2 (V, D) ∈ G) :
    c - (2 * RCLike.re ⟪U, V⟫_𝕜 - ‖V‖ ^ 2 - μ⁻¹ * ‖D‖ ^ 2) =
      ‖Y - V‖ ^ 2 + μ⁻¹ * ‖T - D‖ ^ 2 :=
  h _ hm

/-- p.cost.forms/ii from the Hilbert residual at the graph of `d`. -/
theorem costForms_of (h1 : ResidualUnique.Stmt.{0, 0, 0}) (h2 : ResidualValue.Stmt.{0, 0, 0})
    (h3 : ResidualSquares.Stmt.{0, 0, 0}) (h4 : PenaltySpeed.Stmt) : CostForms.Stmt := by
  intro 𝕜 _ ι _ n p ν _ μ hμ U G M
  have hG : IsClosed (G : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) :=
    Submodule.isClosed_topologicalClosure _
  have hM : M = HilbertResidual.cost G μ U := ((h4 𝕜 ι n p ν μ hμ U).1).symm
  obtain ⟨P, hP, huniq⟩ := h1 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1)) G hG μ U hμ
  have hP' : HilbertResidual.IsResidual G μ U P.1 P.2 := hP
  have hv := h2 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1)) G μ U P.1 P.2 hμ hP'
  have hs := h3 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1)) G μ U P.1 P.2 hμ hP'
  refine ⟨P, ⟨hP'.adj, hP'.mem, hM.trans hv.1, hM.trans hv.2.1, fun T' Z h => ?_,
    fun V D h => ?_⟩, fun Q hQ => huniq Q ⟨hQ.2.1, hQ.1⟩⟩
  · have := hs.2 T' Z h
    have h0 : 0 ≤ ‖(U - Z) - P.1‖ ^ 2 + μ * ‖T' - P.2‖ ^ 2 := by positivity
    rw [hM]
    linarith
  · rw [hM, ← dual_square hs.1 h]
    ring

/-- The limit `h → ∞` in p.cost.forms from the limit of the penalty. -/
theorem costLimit_of (h1 : ResidualPenaltyLimit.Stmt.{0, 0, 0})
    (h2 : ResidualZeroProjection.Stmt.{0, 0, 0}) (h4 : PenaltySpeed.Stmt) : CostLimit.Stmt := by
  intro 𝕜 _ ι _ n p ν _ U G
  have hG : IsClosed (G : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) :=
    Submodule.isClosed_topologicalClosure _
  have hv : ∀ v : ℝ, 0 < v →
      minCost (fun _ => v) U = HilbertResidual.cost G ((v ^ 2)⁻¹) U := by
    intro v hv
    have h : HilbertResidual.cost G ((v ^ 2)⁻¹) U = minCost (fun _ => (√((v ^ 2)⁻¹))⁻¹) U :=
      (h4 𝕜 ι n p ν ((v ^ 2)⁻¹) (by positivity) U).1
    have e : (√((v ^ 2)⁻¹))⁻¹ = v := by rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq hv.le]
    rw [e] at h
    exact h.symm
  obtain ⟨hmono, hlim⟩ := h1 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1)) G
  refine ⟨fun v hv0 v' hv0' hle => ?_, ?_, h2 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1)) G hG U⟩
  · have a : 0 < v := hv0
    have b : 0 < v' := hv0'
    change minCost (fun _ => v') U ≤ minCost (fun _ => v) U
    rw [hv v a, hv v' b]
    exact hmono U _ _ (by positivity) (by gcongr)
  · have h0 : Filter.Tendsto (fun v : ℝ => (v ^ 2)⁻¹) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (Filter.tendsto_pow_atTop two_ne_zero)
    refine ((hlim U).comp h0).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with v hv0
    exact (hv v hv0).symm

/-- The last assertion of p.cost.forms from the divergence of a rotation with constant profile. -/
theorem costTorus_of (h1 : RotationDivergence.Stmt) (h2 : HodgeDifference.Stmt.{0, 0})
    (h3 : LawInstances.Stmt) (h4 : ExtGraphComplex.Stmt) : CostTorus.Stmt := by
  intro 𝕜 _ n hn β t w _ _ A hA ν U
  obtain ⟨c, hc⟩ := (h3 n t w (by omega) β).2
  have hν : ν = scoreLaw β (bondCount (id : Site t w → Site t w)) (fun _ => 0) fun _ => c := hc
  have hsymm : ∀ x y, bondCount (id : Site t w → Site t w) x y = bondCount id y x := fun x y => by
    simp only [bondCount, add_comm]
  have hfin : IsFiniteMeasure ν := by
    have := isProbabilityMeasure_torusLaw (n := n) (by omega) β t w
    exact inferInstanceAs (IsFiniteMeasure (torusLaw β t w n))
  have key : ∀ s : ℝ, s ≠ 0 → GraphAdjoint (extGraph 𝕜 ν (fun _ => s) 0) U 0 := by
    intro s hs
    obtain ⟨-, hS, hadj⟩ := h1 𝕜 (Site t w) n β (bondCount id) (fun _ => 0) (fun _ => c) ∅
      (fun _ => (s : 𝕜)) (fun _ => s) A hsymm contDiff_const (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => hs) hA
    have hs' : (s : 𝕜) ≠ 0 := by exact_mod_cast hs
    have hzero : (fun q : Config (Site t w) n =>
        rotScore β (bondCount id) (fun _ => 0) (fun _ => (s : 𝕜)) A (ambient q)) = fun _ => 0 := by
      funext q
      simp [rotScore]
    rw [hzero] at hS hadj
    rw [← hν] at hS hadj
    have h0 : funCls ν (fun _ : Config (Site t w) n => (0 : 𝕜)) = 0 := by
      refine Subtype.ext (Lp.ext ?_)
      refine (show _ =ᵐ[ν] _ from hS).trans ?_
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
      refine Filter.Eventually.of_forall fun q => ?_
      ext I
      simp [arr, funArr]
    rw [h0] at hadj
    simpa only [div_self hs'] using hadj
  refine ⟨key 1 one_ne_zero, fun s hs => ?_⟩
  have : (jointGraph 𝕜 (extGraph 𝕜 ν (fun _ => s) 0)
      (extGraph 𝕜 ν (fun _ => s) 1)).HasOrthogonalProjection :=
    inferInstanceAs (hodgeGraph 𝕜 ν (fun _ => s) 0).HasOrthogonalProjection
  have h := (h2 𝕜 (FormSp 𝕜 ν 0) (FormSp 𝕜 ν 1) (FormSp 𝕜 ν 2) (extGraph 𝕜 ν (fun _ => s) 0)
    (extGraph 𝕜 ν (fun _ => s) 1) (h4 𝕜 (Site t w) n 0 ν fun _ => s).1 U 0 (key s hs)).2
  have h0 : minPair (extGraph 𝕜 ν (fun _ => s) 0) 0 = 0 := by
    have : (WithLp.toLp 2 ((0 : FormSp 𝕜 ν 0), (0 : FormSp 𝕜 ν 1))) = 0 := rfl
    rw [minPair, this, map_zero]
  rw [h0] at h
  simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero] at h
  exact h

end SigmaModel
