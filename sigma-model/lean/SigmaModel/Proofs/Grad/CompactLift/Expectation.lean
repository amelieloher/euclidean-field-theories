module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import SigmaModel.Proofs.Grad.CompactLift.Jets
public import SigmaModel.Proofs.Grad.CompactLift.Coercive
public import SigmaModel.Proofs.Grad.CompactLift.Response

/-!
The finite-wall expectation of a test function of the output, as a function of the coarse field
and the frame, and its derivative (target `GradCompactLift.Stmt`, Paper 2, P2:L2465–2497).
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

noncomputable local instance : NormedAddCommGroup (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ## Gaussian integrability -/

theorem integrable_pow_mul_gauss {κ : Type*} [Fintype κ] (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable fun z : κ → ℝ => (1 + ‖z‖) ^ k * Real.exp (-a * ‖z‖ ^ 2) := by
  set n : ℝ := (Fintype.card κ : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  set c : ℝ := a / (2 * n) with hc
  have hc0 : 0 < c := by positivity
  have hi : Integrable fun z : κ → ℝ => ∏ i, Real.exp (-c * z i ^ 2) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-c * x ^ 2))
      fun _ => integrable_exp_neg_mul_sq hc0
  refine Integrable.mono' (hi.const_mul (Real.exp (k ^ 2 / (2 * a)))) ?_
    (Eventually.of_forall fun z => ?_)
  · exact (((continuous_const.add continuous_norm).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
      ).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
  have h1 : (1 + ‖z‖) ^ k ≤ Real.exp (k * ‖z‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖z‖]) _
  have h2 : c * ∑ i, z i ^ 2 ≤ a / 2 * ‖z‖ ^ 2 := by
    have h3 : ∑ i, z i ^ 2 ≤ n * ‖z‖ ^ 2 := by
      have h4 (i : κ) : z i ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 hc0.le).trans_eq ?_
    rw [hc]
    field_simp
  have h5 : (k : ℝ) * ‖z‖ ≤ k ^ 2 / (2 * a) + a / 2 * ‖z‖ ^ 2 := by
    have h6 : (k : ℝ) ^ 2 / (2 * a) + a / 2 * ‖z‖ ^ 2 - k * ‖z‖ =
        (a * ‖z‖ - k) ^ 2 / (2 * a) := by
      field_simp
      ring
    have h7 : 0 ≤ (a * ‖z‖ - k) ^ 2 / (2 * a) := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum] at h2
  rw [Finset.mul_sum]
  have h8 : ∑ i, -c * z i ^ 2 = -(∑ i, c * z i ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h8]
  linarith

/-! ## The test function -/

/-- A test function of the output configuration, read off the parameters and the cut
coordinates. -/
@[expose] noncomputable def testF (D : ConditionalData g d) (F : Config g.X (d + 1) → ℝ)
    (p : Param g d) (c : g.X → Amb d) : ℝ :=
  normalizedExtension F (qc D p c)

theorem isOpen_ambient_univ {X : Type*} [Finite X] {n : ℕ} :
    IsOpen (ambientChart (univ : Set (Config X n))) := by
  have h : ambientChart (univ : Set (Config X n)) = ⋂ x, {v : X → Amb n | v x ≠ 0} := by
    ext v
    simp only [mem_iInter]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_ne.preimage (continuous_apply x)

theorem exists_bound_test {X : Type*} [Fintype X] {n : ℕ} {F : Config X n → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) :
    ∃ C, 0 ≤ C ∧ ∀ v : X → Amb n, |normalizedExtension F v| ≤ C := by
  have hmem (q : Config X n) : (fun x => (q x : Amb n)) ∈ ambientChart (univ : Set (Config X n)) :=
    ⟨fun x => ne_zero_of_norm_one (norm_config q x), mem_univ _⟩
  have hc : Continuous F := by
    have h1 : F = fun q => normalizedExtension F (fun x => (q x : Amb n)) :=
      funext fun q => (normalizedExtension_config F q).symm
    rw [h1]
    exact hF.continuousOn.comp_continuous
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)) hmem
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg _, fun v => ?_⟩
  by_cases h : ∀ x, v x ≠ 0
  · rw [normalizedExtension_of _ h]
    exact (hC _ (mem_univ _)).trans (le_abs_self _)
  · unfold normalizedExtension
    rw [dite_eq_right h, abs_zero]
    exact abs_nonneg _

namespace Setup

variable (S : Setup g d) {F : Config g.X (d + 1) → ℝ}

theorem at_testF (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ))
    {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => testF S.D F y.1 y.2) y := by
  have hq : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2) y :=
    contDiffAt_pi.mpr fun x => S.at_qc h.1 x (h.2.1 x) (h.2.2.1 x)
  have h1 := hF.contDiffAt (isOpen_ambient_univ.mem_nhds
    (s := ambientChart (univ : Set (Config g.X (d + 1)))) (x := qc S.D y.1 y.2)
    ⟨fun x => S.qc_ne h x, mem_univ _⟩)
  exact ContDiffAt.comp y (g := normalizedExtension F)
    (f := fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2) h1 hq

theorem hasFDerivAt_testF (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ))
    {p : Param g d} (hp : p ∈ S.nbhd) (z : EuclidCoords g.X d) :
    HasFDerivAt (fun p => testF S.D F p (cuts S.D z))
      (fderiv ℝ (fun p => testF S.D F p (cuts S.D z)) p) p :=
  (partial_fderiv (S.at_testF hF (S.good0_of_mem hp z))).1

/-! ### Continuity in the coordinates -/

theorem mem_good {p : Param g d} (hp : p ∈ S.nbhd) (z : EuclidCoords g.X d) :
    (p, cuts S.D z) ∈ S.good := hp z

theorem continuous_pair (p : Param g d) :
    Continuous fun z : EuclidCoords g.X d => (p, cuts S.D z) :=
  continuous_const.prodMk S.continuous_cuts

theorem continuous_testF (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ))
    {p : Param g d} (hp : p ∈ S.nbhd) :
    Continuous fun z : EuclidCoords g.X d => testF S.D F p (cuts S.D z) := by
  have h : ContinuousOn (fun y : Param g d × (g.X → Amb d) => testF S.D F y.1 y.2) S.good0 :=
    fun y hy => (S.at_testF hF hy).continuousAt.continuousWithinAt
  have h' := h.comp_continuous (S.continuous_pair p) fun z => S.good0_of_mem hp z
  exact h'

theorem continuous_arg (p : Param g d) (x : g.X) :
    Continuous fun z : EuclidCoords g.X d => S.arg p x z := by
  have hr : Continuous fun z : EuclidCoords g.X d => radial S.D.radial (euclidSite z x) :=
    ((temperate_radial S.D.radial).comp (temperate_site x)).1.continuous
  have hs : Continuous fun z : EuclidCoords g.X d => euclidSite z x := (siteL x).continuous
  simp only [S.arg_eq]
  exact (continuous_const.add (continuous_const.mul hr)).sub (continuous_const.inner hs)

theorem continuous_phiM (m : ℕ) {p : Param g d} (hp : p ∈ S.nbhd) :
    Continuous fun z : EuclidCoords g.X d => phiM S.D m p z := by
  have hcore : Continuous fun z : EuclidCoords g.X d => coreS S.D p (cuts S.D z) := by
    have h : ContinuousOn (fun y : Param g d × (g.X → Amb d) => coreS S.D y.1 y.2) S.good :=
      fun y hy => (S.at_coreS hy).continuousAt.continuousWithinAt
    have h' := h.comp_continuous (S.continuous_pair p) fun z => S.mem_good hp z
    exact h'
  have hquad : Continuous fun z : EuclidCoords g.X d =>
      S.D.quad (fun x => p.2 x) (sites z) := by
    unfold ConditionalData.quad sites
    refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ => continuous_const.mul ?_) _
    exact ((p.2 x).continuous.comp (siteL x).continuous).inner
      ((p.2 y).continuous.comp (siteL y).continuous)
  have hpen : Continuous fun z : EuclidCoords g.X d => penSum S.D m p z := by
    obtain ⟨hc, -⟩ := (S.bumpPen m).prim2_facts
    exact continuous_finsetSum _ fun x _ => hc.continuous.comp (S.continuous_arg p x)
  exact (hcore.add hquad).add hpen

theorem continuous_dtest (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ))
    {p : Param g d} (hp : p ∈ S.nbhd) : Continuous fun z : EuclidCoords g.X d =>
      fderiv ℝ (fun p => testF S.D F p (cuts S.D z)) p := by
  have h := partial_fderiv_continuousOn (f := testF S.D F) S.isOpen_good0
    fun y hy => S.at_testF hF hy
  have h' := h.comp_continuous (S.continuous_pair p) fun z => S.good0_of_mem hp z
  exact h'

theorem continuous_dPhi (m : ℕ) {p : Param g d} (hp : p ∈ S.nbhd) :
    Continuous fun z : EuclidCoords g.X d => S.dPhi m p z := by
  refine continuous_clm_apply.mpr fun h => ?_
  have hsite (x : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z x :=
    (siteL x).continuous
  have hcore : Continuous fun z : EuclidCoords g.X d =>
      fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) p h := by
    have h1 := partial_fderiv_continuousOn (f := coreS S.D) S.isOpen_good
      fun y hy => S.at_coreS hy
    have h2 := h1.comp_continuous (S.continuous_pair p) fun z => S.mem_good hp z
    exact h2.clm_apply continuous_const
  have hquad : Continuous fun z : EuclidCoords g.X d => quadD S.D p (sites z) h := by
    simp only [quadD_apply, sites]
    refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ => continuous_const.mul (Continuous.add ?_ ?_)) _
    · exact ((p.2 x).continuous.comp (hsite x)).inner ((h.2 y).continuous.comp (hsite y))
    · exact ((h.2 x).continuous.comp (hsite x)).inner ((p.2 y).continuous.comp (hsite y))
  have hpen : Continuous fun z : EuclidCoords g.X d => ∑ x, (∫ r in (0 : ℝ)..S.arg p x z,
      penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) * S.argD p x z h := by
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
    · obtain ⟨-, -, -, -, hg, -⟩ := (S.bumpPen m).prim2_facts
      exact hg.1.continuous.comp (S.continuous_arg p x)
    · have hr : Continuous fun z : EuclidCoords g.X d => radial S.D.radial (euclidSite z x) :=
        ((temperate_radial S.D.radial).comp (temperate_site x)).1.continuous
      have e : (fun z : EuclidCoords g.X d => S.argD p x z h) = fun z =>
          (radial S.D.radial (euclidSite z x) - 1) * fderiv ℝ (S.height x) p h -
            inner ℝ (euclidSite z x) (fderiv ℝ (fun p => kappaP S.D p x) p h) := rfl
      rw [e]
      exact ((hr.sub continuous_const).mul continuous_const).sub
        ((hsite x).inner continuous_const)
  have e : (fun z : EuclidCoords g.X d => S.dPhi m p z h) = fun z =>
      fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) p h + quadD S.D p (sites z) h +
      ∑ x, (∫ r in (0 : ℝ)..S.arg p x z,
        penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) * S.argD p x z h := by
    funext z
    simp only [dPhi, add_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [e]
  exact (hcore.add hquad).add hpen

/-! ### The lower bound of the potential -/

theorem isCompact_ball (δ : ℝ) : IsCompact (closedBall S.p0 δ) := by
  have : ProperSpace (Param g d) := FiniteDimensional.proper ℝ (Param g d)
  exact isCompact_closedBall _ _

theorem exists_ball : ∃ δ : ℝ, 0 < δ ∧ closedBall S.p0 δ ⊆ S.nbhd :=
  nhds_basis_closedBall.mem_iff.mp (S.isOpen_nbhd.mem_nhds S.p0_mem)

/-- The quadratic part at the base point is positive definite, since the unregularized Gibbs
weight is integrable. -/
theorem exists_coercive (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : EuclidCoords g.X d,
      a * ‖z‖ ^ 2 ≤ S.D.quad (fun x => S.p0.2 x) (sites z) := by
  set Fx : g.X → EuclidCoords g.X d →L[ℝ] Amb (d + 1) := fun x => (S.F0 x).comp (siteL x)
    with hFx
  set B₀ : EuclidCoords g.X d →ₗ[ℝ] EuclidCoords g.X d →ₗ[ℝ] ℝ :=
    (1 / 2 : ℝ) • ∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y •
      (innerₗ (Amb (d + 1))).compl₁₂ (Fx x).toLinearMap (Fx y).toLinearMap with hB₀
  set B : EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclidCoords g.X d) (F' := ℝ)
        ).toLinearMap.comp B₀) with hB
  have hBq (z : EuclidCoords g.X d) : B z z = S.D.quad (fun x => S.p0.2 x) (sites z) := by
    have h1 : B z z = B₀ z z := rfl
    rw [h1, hB₀]
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.compl₁₂_apply, innerₗ_apply_apply, smul_eq_mul]
    unfold ConditionalData.quad
    rw [one_div_mul_eq_div]
    rfl
  set R : EuclidCoords g.X d → ℝ := fun z =>
    coreA S.D S.p0 (cuts S.D z) + noiseP S.D S.p0 (cuts S.D z) with hR
  have hRc : ContinuousOn (fun y : Param g d × (g.X → Amb d) =>
      coreA S.D y.1 y.2 + noiseP S.D y.1 y.2) S.good := fun y hy =>
    ((S.at_coreA hy.1).add (S.at_noise hy)).continuousAt.continuousWithinAt
  obtain ⟨C, -, hC⟩ := S.exists_bound isCompact_singleton
    (singleton_subset_iff.mpr S.p0_mem) hRc
  have hW (z : EuclidCoords g.X d) : S.D.W S.V S.E z = R z + B z z := by
    have h := S.W_eq S.V S.F0 z fun x => S.qc_ne (S.base_good0 z) x
    rw [S.coe_F0] at h
    rw [h, hBq]
    rfl
  have hi : Integrable fun z => Real.exp (-S.D.b * (R z + B z z)) := by
    refine hρ.congr (Eventually.of_forall fun z => ?_)
    simp only [weight, hW]
  obtain ⟨a, ha, h⟩ := coercive_of_pos B fun z hz =>
    quadratic_pos_of_integrable B R S.b_pos
      (fun z => (le_abs_self _).trans (hC S.p0 rfl z)) hi hz
  exact ⟨a, ha, fun z => hBq z ▸ h z⟩

theorem exists_lower (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, closedBall S.p0 δ ⊆ S.nbhd ∧
      ∀ p ∈ closedBall S.p0 δ, ∀ (m : ℕ) (z : EuclidCoords g.X d),
        a * ‖z‖ ^ 2 - C ≤ phiM S.D m p z := by
  obtain ⟨a, ha, hq⟩ := S.exists_coercive hρ
  obtain ⟨δ₀, hδ₀, hball⟩ := S.exists_ball
  obtain ⟨C, -, hC⟩ := S.exists_bound (S.isCompact_ball δ₀) hball
    (f := fun y => coreS S.D y.1 y.2)
    fun y hy => (S.at_coreS hy).continuousAt.continuousWithinAt
  set A : ℝ := ∑ x, ∑ y, |g.A S.D.φ S.D.incoming.K x y| with hA
  set L : ℝ := ∑ x : g.X, ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖ with hL
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set K : ℝ := A * (‖S.p0‖ + 1) * L ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := min δ₀ (min 1 (a / (2 * (K + 1)))) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (lt_min one_pos (by positivity))
  refine ⟨δ, hδ0, a / 2, by positivity, C,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hball, fun p hp m z => ?_⟩
  have hpδ : ‖p - S.p0‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hp
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h1 : |coreS S.D p (cuts S.D z)| ≤ C :=
    hC p (closedBall_subset_closedBall (min_le_left _ _) hp) z
  have h2 : 0 ≤ penSum S.D m p z := by
    obtain ⟨-, -, h0, -⟩ := (S.bumpPen m).prim2_facts
    exact Finset.sum_nonneg fun x _ => h0 _
  have hs : ‖sites z‖ ≤ L * ‖z‖ := norm_sites_le z
  have h3 : ‖S.D.quad (fun x => p.2 x) (sites z) - S.D.quad (fun x => S.p0.2 x) (sites z)‖ ≤
      A * (‖S.p0‖ + 1) * ‖sites z‖ ^ 2 * ‖p - S.p0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (G := ℝ)
      (f := fun p : Param g d => S.D.quad (fun x => p.2 x) (sites z))
      (f' := fun p => quadD S.D p (sites z)) (s := closedBall S.p0 1)
      (fun y _ => (hasFDerivAt_quad S.D y (sites z)).hasFDerivWithinAt) (fun y hy => ?_)
      (convex_closedBall _ _) (mem_closedBall_self zero_le_one)
      (mem_closedBall_iff_norm.mpr (hpδ.trans hδ1))
    refine (norm_quadD_le S.D y (sites z)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA0) (sq_nonneg _)
    have h4 := norm_le_norm_add_norm_sub' y S.p0
    rw [mem_closedBall_iff_norm] at hy
    linarith
  have h5 : A * (‖S.p0‖ + 1) * ‖sites z‖ ^ 2 * ‖p - S.p0‖ ≤ a / 2 * ‖z‖ ^ 2 := by
    have h6 : ‖sites z‖ ^ 2 ≤ L ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hs 2
    have h7 : K * δ ≤ a / 2 := by
      have h8 : δ ≤ a / (2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_left h8 hK0).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    calc A * (‖S.p0‖ + 1) * ‖sites z‖ ^ 2 * ‖p - S.p0‖
        ≤ A * (‖S.p0‖ + 1) * (L ^ 2 * ‖z‖ ^ 2) * δ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h6 (by positivity)) hpδ
            (norm_nonneg _) (by positivity)
      _ = K * δ * ‖z‖ ^ 2 := by rw [hK]; ring
      _ ≤ a / 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
  have h9 := (abs_le.mp (h3.trans h5)).1
  have h10 := (abs_le.mp h1).1
  have h11 := hq z
  unfold phiM
  linarith

/-! ### The derivative of the expectation -/

/-- The finite-wall expectation of the test function. -/
@[expose] noncomputable def expect (m : ℕ) (F : Config g.X (d + 1) → ℝ) (p : Param g d) : ℝ :=
  (∫ z, testF S.D F p (cuts S.D z) * Real.exp (-S.D.b * phiM S.D m p z)) /
    ∫ z, Real.exp (-S.D.b * phiM S.D m p z)

/-- The integrability and derivative of one unnormalized integral. -/
theorem hasFDerivAt_num (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) (m : ℕ)
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) :
    ∃ L : Param g d →L[ℝ] ℝ,
      HasFDerivAt (fun p => ∫ z, testF S.D F p (cuts S.D z) *
        Real.exp (-S.D.b * phiM S.D m p z)) L S.p0 ∧
      ∀ h : Param g d,
        Integrable (fun z => Real.exp (-S.D.b * phiM S.D m S.p0 z) *
          fderiv ℝ (fun p => testF S.D F p (cuts S.D z)) S.p0 h) ∧
        Integrable (fun z => Real.exp (-S.D.b * phiM S.D m S.p0 z) *
          (testF S.D F S.p0 (cuts S.D z) * S.dPhi m S.p0 z h)) ∧
        L h = (∫ z, Real.exp (-S.D.b * phiM S.D m S.p0 z) *
            fderiv ℝ (fun p => testF S.D F p (cuts S.D z)) S.p0 h) -
          S.D.b * ∫ z, Real.exp (-S.D.b * phiM S.D m S.p0 z) *
            (testF S.D F S.p0 (cuts S.D z) * S.dPhi m S.p0 z h) := by
  obtain ⟨δ, hδ, a, ha, C, hball, hlow⟩ := S.exists_lower hρ
  set b : ℝ := S.D.b with hb
  have hb0 : 0 < b := S.b_pos
  have hcpt := S.isCompact_ball δ
  obtain ⟨CF, hCF0, hCF⟩ := exists_bound_test hF
  obtain ⟨C1, hC10, hC1⟩ := S.exists_bound hcpt hball
    ((partial_fderiv_continuousOn (f := testF S.D F) S.isOpen_good0
      fun y hy => S.at_testF hF hy).mono inter_subset_left)
  obtain ⟨k, C2, hC20, hC2⟩ := S.norm_dPhi_le m hcpt hball
  set e : Param g d → EuclidCoords g.X d → ℝ := fun p z => Real.exp (-b * phiM S.D m p z)
    with he
  have he0 (p : Param g d) (z : EuclidCoords g.X d) : 0 < e p z := Real.exp_pos _
  have heb : ∀ p ∈ closedBall S.p0 δ, ∀ z : EuclidCoords g.X d,
      e p z ≤ Real.exp (b * C) * Real.exp (-(b * a) * ‖z‖ ^ 2) := by
    intro p hp z
    rw [he, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_left (hlow p hp m z) hb0.le
    nlinarith
  have hec (p : Param g d) (hp : p ∈ closedBall S.p0 δ) : Continuous (e p) :=
    Real.continuous_exp.comp (continuous_const.mul (S.continuous_phiM m (hball hp)))
  have h0 : S.p0 ∈ closedBall S.p0 δ := mem_closedBall_self hδ.le
  set Dt : Param g d → EuclidCoords g.X d → Param g d →L[ℝ] ℝ := fun p z =>
    fderiv ℝ (fun p => testF S.D F p (cuts S.D z)) p with hDt
  set N : Param g d → EuclidCoords g.X d → Param g d →L[ℝ] ℝ := fun p z =>
    testF S.D F p (cuts S.D z) • (e p z • ((-b) • S.dPhi m p z)) + e p z • Dt p z with hN
  set bound : EuclidCoords g.X d → ℝ := fun z =>
    Real.exp (b * C) * (CF * b * C2 + C1) *
      ((1 + ‖z‖) ^ k * Real.exp (-(b * a) * ‖z‖ ^ 2)) with hbound
  have hbi : Integrable bound :=
    (integrable_pow_mul_gauss k (mul_pos hb0 ha)).const_mul _
  have hone (z : EuclidCoords g.X d) : (1 : ℝ) ≤ (1 + ‖z‖) ^ k :=
    one_le_pow₀ (by linarith [norm_nonneg z])
  have happ (p : Param g d) (z : EuclidCoords g.X d) (h : Param g d) :
      N p z h = e p z * Dt p z h -
        b * (e p z * (testF S.D F p (cuts S.D z) * S.dPhi m p z h)) := by
    simp only [hN, add_apply, smul_apply, smul_eq_mul]
    ring
  have hN1 : ∀ p ∈ closedBall S.p0 δ, ∀ z, ∀ h : Param g d,
      |e p z * Dt p z h| ≤ Real.exp (b * C) * C1 *
        ((1 + ‖z‖) ^ k * Real.exp (-(b * a) * ‖z‖ ^ 2)) * ‖h‖ := by
    intro p hp z h
    have h1 : |Dt p z h| ≤ C1 * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm (Dt p z) h).trans
        (mul_le_mul_of_nonneg_right (hC1 p hp z) (norm_nonneg _))
    rw [abs_mul, abs_of_pos (he0 p z)]
    refine (mul_le_mul (heb p hp z) h1 (abs_nonneg _) (by positivity)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hone z)
      (show 0 ≤ Real.exp (b * C) * C1 * Real.exp (-(b * a) * ‖z‖ ^ 2) * ‖h‖ by positivity)
    nlinarith [h2]
  have hN2 : ∀ p ∈ closedBall S.p0 δ, ∀ z, ∀ h : Param g d,
      |e p z * (testF S.D F p (cuts S.D z) * S.dPhi m p z h)| ≤ Real.exp (b * C) * (CF * C2) *
        ((1 + ‖z‖) ^ k * Real.exp (-(b * a) * ‖z‖ ^ 2)) * ‖h‖ := by
    intro p hp z h
    have h1 : |S.dPhi m p z h| ≤ C2 * (1 + ‖z‖) ^ k * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm (S.dPhi m p z) h).trans
        (mul_le_mul_of_nonneg_right (hC2 p hp z) (norm_nonneg _))
    rw [abs_mul, abs_mul, abs_of_pos (he0 p z)]
    refine (mul_le_mul (heb p hp z) (mul_le_mul (hCF _) h1 (abs_nonneg _) hCF0)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hbd : ∀ p ∈ closedBall S.p0 δ, ∀ z, ‖N p z‖ ≤ bound z := by
    intro p hp z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [happ, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul b, abs_of_pos hb0]
    refine (add_le_add (hN1 p hp z h) (mul_le_mul_of_nonneg_left (hN2 p hp z h) hb0.le)
      ).trans_eq ?_
    simp only [hbound]
    ring
  have hdiff : ∀ p ∈ closedBall S.p0 δ, ∀ z, HasFDerivAt
      (fun p => testF S.D F p (cuts S.D z) * e p z) (N p z) p := by
    intro p hp z
    have h1 := S.hasFDerivAt_testF hF (hball hp) z
    have h2 : HasFDerivAt (fun p => e p z) (e p z • ((-b) • S.dPhi m p z)) p :=
      ((S.hasFDerivAt_phiM m (hball hp) z).const_mul (-b)).exp
    exact h1.mul h2
  have hFc (p : Param g d) (hp : p ∈ closedBall S.p0 δ) :
      Continuous fun z => testF S.D F p (cuts S.D z) * e p z :=
    (S.continuous_testF hF (hball hp)).mul (hec p hp)
  have hNc : Continuous fun z => N S.p0 z :=
    ((S.continuous_testF hF (hball h0)).smul ((hec _ h0).smul
      ((S.continuous_dPhi m (hball h0)).const_smul (-b)))).add
      ((hec _ h0).smul (S.continuous_dtest hF (hball h0)))
  have hFi : Integrable fun z => testF S.D F S.p0 (cuts S.D z) * e S.p0 z := by
    refine Integrable.mono' ((integrable_pow_mul_gauss 0 (mul_pos hb0 ha)).const_mul
      (Real.exp (b * C) * CF)) (hFc _ h0).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (he0 _ z), pow_zero, one_mul]
    exact (mul_le_mul (hCF _) (heb _ h0 z) (he0 _ z).le hCF0).trans_eq (by ring)
  have hNi : Integrable (N S.p0) :=
    Integrable.mono' hbi hNc.aestronglyMeasurable (Eventually.of_forall fun z => hbd _ h0 z)
  refine ⟨∫ z, N S.p0 z, ?_, fun h => ?_⟩
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bound)
      (s := closedBall S.p0 δ) (closedBall_mem_nhds _ hδ) ?_ hFi hNc.aestronglyMeasurable
      (Eventually.of_forall fun z p hp => hbd p hp z) hbi
      (Eventually.of_forall fun z p hp => hdiff p hp z)
    filter_upwards [closedBall_mem_nhds S.p0 hδ] with p hp
    exact (hFc p hp).aestronglyMeasurable
  have hi1 : Integrable fun z => e S.p0 z * Dt S.p0 z h := by
    refine Integrable.mono' (((integrable_pow_mul_gauss k (mul_pos hb0 ha)).const_mul
      (Real.exp (b * C) * C1)).mul_const ‖h‖) ?_ (Eventually.of_forall fun z => hN1 _ h0 z h)
    exact ((hec _ h0).mul ((S.continuous_dtest hF (hball h0)).clm_apply
      continuous_const)).aestronglyMeasurable
  have hi2 : Integrable fun z =>
      e S.p0 z * (testF S.D F S.p0 (cuts S.D z) * S.dPhi m S.p0 z h) := by
    refine Integrable.mono' (((integrable_pow_mul_gauss k (mul_pos hb0 ha)).const_mul
      (Real.exp (b * C) * (CF * C2))).mul_const ‖h‖) ?_
      (Eventually.of_forall fun z => hN2 _ h0 z h)
    exact ((hec _ h0).mul ((S.continuous_testF hF (hball h0)).mul
      ((S.continuous_dPhi m (hball h0)).clm_apply continuous_const))).aestronglyMeasurable
  refine ⟨hi1, hi2, ?_⟩
  rw [ContinuousLinearMap.integral_apply hNi, ← integral_const_mul,
    ← integral_sub hi1 (hi2.const_mul b)]
  exact integral_congr_ae (Eventually.of_forall fun z => happ _ z h)

end Setup

end SigmaModel.GradCompactLift
