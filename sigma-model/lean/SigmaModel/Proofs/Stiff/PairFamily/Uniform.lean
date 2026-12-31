module

public import SigmaModel.Proofs.Stiff.RegularFamily.Bounds
public import SigmaModel.Proofs.Stiff.RegularFamily.Hessian
public import SigmaModel.Defs.Euclid.Parameters
public import Mathlib.Algebra.Order.Chebyshev

/-!
# PairFamily: Hessians uniform in the parameter, and joint growth
General facts for P2:L2538–2546 and L2679–2682: the site Hessian of a parameter family is
bounded and continuous in the parameter uniformly in the site variables, and joint derivatives of
polynomial growth give the tests of `EuclidFamily`.
-/

public section

namespace SigmaModel.PairFamily

open Set Filter
open scoped Topology

/-- Derivatives along an affine map. -/
theorem iteratedFDeriv_comp_affine {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (c : B) {f : B → ℝ} {x : A}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) f (c + L x)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => f (c + L y)) x =
      (iteratedFDeriv ℝ m f (c + L x)).compContinuousLinearMap (fun _ => L) := by
  let e : B → ℝ := fun w => f (c + w)
  have he : ContDiffAt ℝ (⊤ : ℕ∞) e (L x) :=
    h.comp (L x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨s, hs, hx, hf⟩ := he.contDiffOn' (m := m) (by exact_mod_cast le_top) (by simp)
  simp only [insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hf
  have ho : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ho.uniqueDiffOn hx
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m ho hx, iteratedFDerivWithin_of_isOpen m hs hx] at h1
  have h2 : iteratedFDeriv ℝ m e (L x) = iteratedFDeriv ℝ m f (c + L x) :=
    iteratedFDeriv_comp_add_left m c (L x)
  rw [h2] at h1
  exact h1

/-- A linear map of norm at most one does not enlarge a composed derivative. -/
theorem norm_compLinear_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (hL : ‖L‖ ≤ 1) {m : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => B) ℝ) :
    ‖T.compContinuousLinearMap (fun _ => L)‖ ≤ ‖T‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

variable {κ ι : Type} [Fintype κ] [Fintype ι] {d : ℕ}

local notation "P" => (κ → ℝ)
local notation "Z" => EuclidCoords ι d

/-- The derivatives of a spatial slice. -/
theorem slice_iteratedFDeriv {U : Set P} (hU : IsOpen U) {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ)) {t : P} (ht : t ∈ U)
    (m : ℕ) (z : Z) :
    iteratedFDeriv ℝ m (F t) z =
      (iteratedFDeriv ℝ m (Function.uncurry F) (t, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P Z) := by
  have he : (t, (0 : Z)) + ContinuousLinearMap.inr ℝ P Z z = (t, z) := by simp
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F)
      ((t, (0 : Z)) + ContinuousLinearMap.inr ℝ P Z z) := by
    rw [he]
    exact hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  have h := iteratedFDeriv_comp_affine (ContinuousLinearMap.inr ℝ P Z) (t, (0 : Z)) hs m
  rw [he] at h
  have e : (fun y => Function.uncurry F ((t, (0 : Z)) + ContinuousLinearMap.inr ℝ P Z y)) =
      F t := by
    funext y
    simp
  rwa [e] at h

theorem slice_contDiff {U : Set P} {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ)) {t : P} (ht : t ∈ U) :
    ContDiff ℝ (⊤ : ℕ∞) (F t) :=
  contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun (_ : Z) _ => ⟨ht, trivial⟩))

theorem slice_norm_le {U : Set P} (hU : IsOpen U) {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ)) {t : P} (ht : t ∈ U)
    (m : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ m (F t) z‖ ≤ ‖iteratedFDeriv ℝ m (Function.uncurry F) (t, z)‖ := by
  rw [slice_iteratedFDeriv hU hF ht]
  exact norm_compLinear_le _ (ContinuousLinearMap.norm_inr_le_one ℝ P Z) _

/-- The site Hessian is bounded and continuous in the parameter at `θ₀`, uniformly in the site
variables. -/
structure HessNice (F : P → Z → ℝ) (θ₀ : P) : Prop where
  smooth : ∀ᶠ θ in 𝓝 θ₀, ContDiff ℝ 2 (F θ)
  bound : ∃ M : ℝ, ∀ᶠ θ in 𝓝 θ₀, ∀ z, ‖iteratedFDeriv ℝ 2 (F θ) z‖ ≤ M
  unif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ z,
    ‖iteratedFDeriv ℝ 2 (F θ) z - iteratedFDeriv ℝ 2 (F θ₀) z‖ ≤ ε

omit [Fintype κ] in
theorem HessNice.congr {F G : P → Z → ℝ} {θ₀ : P} (h : HessNice F θ₀)
    (he : ∀ᶠ θ in 𝓝 θ₀, F θ = G θ) : HessNice G θ₀ := by
  have he₀ : F θ₀ = G θ₀ := he.self_of_nhds
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · filter_upwards [h.smooth, he] with θ h1 h2
    rwa [← h2]
  · obtain ⟨M, hM⟩ := h.bound
    refine ⟨M, ?_⟩
    filter_upwards [hM, he] with θ h1 h2
    rwa [← h2]
  · filter_upwards [h.unif ε hε, he] with θ h1 h2
    rwa [← h2, ← he₀]

omit [Fintype κ] in
theorem HessNice.add {F G : P → Z → ℝ} {θ₀ : P} (hF : HessNice F θ₀) (hG : HessNice G θ₀) :
    HessNice (fun θ z => F θ z + G θ z) θ₀ := by
  have hsum : ∀ {f g : Z → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g → ∀ z,
      iteratedFDeriv ℝ 2 (fun w => f w + g w) z =
        iteratedFDeriv ℝ 2 f z + iteratedFDeriv ℝ 2 g z := fun hf hg z =>
    fun_iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt
  have h0F : ContDiff ℝ 2 (F θ₀) := hF.smooth.self_of_nhds
  have h0G : ContDiff ℝ 2 (G θ₀) := hG.smooth.self_of_nhds
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · filter_upwards [hF.smooth, hG.smooth] with θ h1 h2
    exact h1.add h2
  · obtain ⟨M, hM⟩ := hF.bound
    obtain ⟨N, hN⟩ := hG.bound
    refine ⟨M + N, ?_⟩
    filter_upwards [hM, hN, hF.smooth, hG.smooth] with θ h1 h2 h3 h4 z
    rw [hsum h3 h4]
    exact (norm_add_le _ _).trans (add_le_add (h1 z) (h2 z))
  · filter_upwards [hF.unif (ε/2) (half_pos hε), hG.unif (ε/2) (half_pos hε), hF.smooth,
      hG.smooth] with θ h1 h2 h3 h4 z
    rw [hsum h3 h4, hsum h0F h0G, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (h1 z) (h2 z)).trans_eq (add_halves ε))

omit [Fintype κ] in
theorem HessNice.scalar_mul {F : P → Z → ℝ} {θ₀ : P} (hF : HessNice F θ₀) {c : P → ℝ}
    (hc : ContinuousAt c θ₀) : HessNice (fun θ z => c θ * F θ z) θ₀ := by
  have hmul : ∀ (a : ℝ) {f : Z → ℝ}, ContDiff ℝ 2 f → ∀ z,
      iteratedFDeriv ℝ 2 (fun w => a * f w) z = a • iteratedFDeriv ℝ 2 f z := fun a f hf z =>
    iteratedFDeriv_const_smul_apply' (a := a) hf.contDiffAt
  have h0 : ContDiff ℝ 2 (F θ₀) := hF.smooth.self_of_nhds
  obtain ⟨M, hM⟩ := hF.bound
  have hM0 : ∀ z, ‖iteratedFDeriv ℝ 2 (F θ₀) z‖ ≤ max M 0 := fun z =>
    (hM.self_of_nhds z).trans (le_max_left _ _)
  have hM' : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  have hcb : ∀ᶠ θ in 𝓝 θ₀, ‖c θ‖ ≤ ‖c θ₀‖ + 1 :=
    (hc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun θ h => h.le
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · filter_upwards [hF.smooth] with θ h
    exact contDiff_const.mul h
  · refine ⟨(‖c θ₀‖ + 1) * M, ?_⟩
    filter_upwards [hcb, hM, hF.smooth] with θ h1 h2 h3 z
    rw [hmul _ h3, norm_smul]
    exact mul_le_mul h1 (h2 z) (norm_nonneg _) (by positivity)
  · set δ₁ : ℝ := ε / (2 * (‖c θ₀‖ + 1)) with hδ₁
    set δ₂ : ℝ := ε / (2 * (max M 0 + 1)) with hδ₂
    have h1' : 0 < δ₁ := div_pos hε (by positivity)
    have h2' : 0 < δ₂ := div_pos hε (by positivity)
    have hclose : ∀ᶠ θ in 𝓝 θ₀, ‖c θ - c θ₀‖ ≤ δ₂ := by
      have h := Metric.tendsto_nhds.mp hc δ₂ h2'
      exact h.mono fun θ h => by rw [← dist_eq_norm]; exact h.le
    filter_upwards [hcb, hclose, hF.unif δ₁ h1', hF.smooth] with θ h1 h2 h3 h4 z
    rw [hmul _ h4, hmul _ h0]
    have e : c θ • iteratedFDeriv ℝ 2 (F θ) z - c θ₀ • iteratedFDeriv ℝ 2 (F θ₀) z =
        c θ • (iteratedFDeriv ℝ 2 (F θ) z - iteratedFDeriv ℝ 2 (F θ₀) z) +
          (c θ - c θ₀) • iteratedFDeriv ℝ 2 (F θ₀) z := by
      rw [smul_sub, sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hA : ‖c θ‖ * ‖iteratedFDeriv ℝ 2 (F θ) z - iteratedFDeriv ℝ 2 (F θ₀) z‖ ≤
        (‖c θ₀‖ + 1) * δ₁ := mul_le_mul h1 (h3 z) (norm_nonneg _) (by positivity)
    have hB : ‖c θ - c θ₀‖ * ‖iteratedFDeriv ℝ 2 (F θ₀) z‖ ≤ δ₂ * (max M 0 + 1) :=
      mul_le_mul h2 ((hM0 z).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) h2'.le
    refine (add_le_add hA hB).trans_eq ?_
    have hc0 : (‖c θ₀‖ + 1) ≠ 0 := by positivity
    have hm0 : (max M 0 + 1) ≠ 0 := by positivity
    rw [hδ₁, hδ₂]
    field_simp
    ring

/-- A smooth family which no longer depends on a site variable once it is large. -/
theorem hessNice_saturated {U : Set P} {F : P → Z → ℝ} {R : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (hSat : ∀ t ∈ U, ∀ z w : Z,
      (∀ x, euclidSite z x = euclidSite w x ∨
        (R < ‖euclidSite z x‖ ∧ R < ‖euclidSite w x‖)) → F t z = F t w)
    {θ₀ : P} (hθ : θ₀ ∈ U) : HessNice F θ₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hθ)
  have hK := isCompact_closedBall θ₀ r
  obtain ⟨C2, _, h2⟩ := RegularFamily.saturated_iterated_bound hR hd hU hK hsub hF hSat 2
  obtain ⟨C3, hC3, h3⟩ := RegularFamily.saturated_iterated_bound hR hd hU hK hsub hF hSat 3
  have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Metric.ball θ₀ r := Metric.ball_mem_nhds θ₀ hr
  have hmem : ∀ θ ∈ Metric.ball θ₀ r, θ ∈ U := fun θ h => hsub (Metric.ball_subset_closedBall h)
  refine ⟨hev.mono fun θ h => (slice_contDiff hF (hmem θ h)).of_le (by
      exact WithTop.coe_le_coe.mpr le_top),
    ⟨C2, hev.mono fun θ h z => (slice_norm_le hU hF (hmem θ h) 2 z).trans
      (h2 θ (Metric.ball_subset_closedBall h) z)⟩, fun ε hε => ?_⟩
  have hclose : ∀ᶠ θ in 𝓝 θ₀, dist θ θ₀ < ε / (C3 + 1) :=
    Metric.ball_mem_nhds θ₀ (div_pos hε (by positivity))
  filter_upwards [hev, hclose] with θ h h' z
  set s : Set (P × Z) := Metric.ball θ₀ r ×ˢ univ with hs
  have hsc : Convex ℝ s := (convex_ball θ₀ r).prod convex_univ
  have hat : ∀ p ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) p := fun p hp =>
    hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hmem _ hp.1, trivial⟩)
  have hmv := hsc.norm_image_sub_le_of_norm_fderiv_le
    (f := iteratedFDeriv ℝ 2 (Function.uncurry F)) (C := C3)
    (fun p hp => ((hat p hp).of_le (by exact WithTop.coe_le_coe.mpr le_top :
        ((3 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (by norm_num : 2 < 3)))
    (fun p hp => by
      rw [norm_fderiv_iteratedFDeriv]
      exact h3 p.1 (Metric.ball_subset_closedBall hp.1) p.2)
    (show (θ₀, z) ∈ s from ⟨Metric.mem_ball_self hr, trivial⟩)
    (show (θ, z) ∈ s from ⟨h, trivial⟩)
  rw [slice_iteratedFDeriv hU hF (hmem θ h), slice_iteratedFDeriv hU hF hθ]
  have e : ∀ A B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => P × Z) ℝ,
      A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P Z) -
        B.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P Z) =
      (A - B).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P Z) := by
    intro A B
    ext m
    rfl
  rw [e]
  refine (norm_compLinear_le _ (ContinuousLinearMap.norm_inr_le_one ℝ P Z) _).trans
    (hmv.trans ?_)
  have hn : ‖((θ, z) : P × Z) - (θ₀, z)‖ = dist θ θ₀ := by
    rw [Prod.mk_sub_mk, sub_self, dist_eq_norm, Prod.norm_def]
    simp
  rw [hn]
  have h4 := (lt_div_iff₀ (show 0 < C3 + 1 by positivity)).mp h'
  nlinarith [dist_nonneg (x := θ) (y := θ₀)]

/-! ### Entries of the Hessian -/

variable [DecidableEq ι]

theorem hess_apply {f : Z → ℝ} (hf : ContDiff ℝ 2 f) (z : Z) (a c : EuclidCoord ι d) :
    euclidHess f z a c = iteratedFDeriv ℝ 2 f z ![Pi.single c 1, Pi.single a 1] := by
  rw [ConditionalConvexity.euclidHess_eq_fderiv2 hf, iteratedFDeriv_two_apply]
  rfl

private theorem entry_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Z) ℝ)
    (a c : EuclidCoord ι d) : |T ![Pi.single c 1, Pi.single a 1]| ≤ ‖T‖ := by
  have h := T.le_opNorm ![Pi.single c (1 : ℝ), Pi.single a 1]
  rw [Fin.prod_univ_two] at h
  simpa [Pi.norm_single, Real.norm_eq_abs] using h

theorem hess_abs_le {f : Z → ℝ} (hf : ContDiff ℝ 2 f) (z : Z) (a c : EuclidCoord ι d) :
    |euclidHess f z a c| ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [hess_apply hf]
  exact entry_le _ _ _

theorem hess_sub_le {f g : Z → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Z)
    (a c : EuclidCoord ι d) :
    |euclidHess f z a c - euclidHess g z a c| ≤
      ‖iteratedFDeriv ℝ 2 f z - iteratedFDeriv ℝ 2 g z‖ := by
  rw [hess_apply hf, hess_apply hg]
  exact entry_le (iteratedFDeriv ℝ 2 f z - iteratedFDeriv ℝ 2 g z) a c

omit [Fintype κ] in
/-- The lower bound of the Hessian with half the constant persists near `θ₀`. -/
theorem HessNice.lower {F : P → Z → ℝ} {θ₀ : P} (h : HessNice F θ₀) {γ : ℝ} (hγ : 0 < γ)
    (h0 : ∀ (z v : Z), 2 * γ * (∑ a, v a ^ 2) ≤
      ∑ a, ∑ c, v a * euclidHess (F θ₀) z a c * v c) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ (z v : Z), γ * (∑ a, v a ^ 2) ≤
      ∑ a, ∑ c, v a * euclidHess (F θ) z a c * v c := by
  set n : ℝ := (Fintype.card (EuclidCoord ι d) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set ε : ℝ := γ / (n + 1) with hε
  have hε0 : 0 < ε := div_pos hγ (by positivity)
  have hεn : ε * n ≤ γ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [h.unif ε hε0, h.smooth] with θ h1 h2 z v
  have h3 : ContDiff ℝ 2 (F θ₀) := h.smooth.self_of_nhds
  have hdiff : ∑ a, ∑ c, v a * euclidHess (F θ₀) z a c * v c -
      (∑ a, ∑ c, v a * euclidHess (F θ) z a c * v c) ≤ ε * (∑ a, |v a|) ^ 2 := by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h4 : |euclidHess (F θ₀) z a c - euclidHess (F θ) z a c| ≤ ε := by
      rw [abs_sub_comm]
      exact (hess_sub_le h2 h3 z a c).trans (h1 z)
    calc v a * euclidHess (F θ₀) z a c * v c - v a * euclidHess (F θ) z a c * v c
        = v a * (euclidHess (F θ₀) z a c - euclidHess (F θ) z a c) * v c := by ring
      _ ≤ |v a * (euclidHess (F θ₀) z a c - euclidHess (F θ) z a c) * v c| := le_abs_self _
      _ = |v a| * |euclidHess (F θ₀) z a c - euclidHess (F θ) z a c| * |v c| := by
          rw [abs_mul, abs_mul]
      _ ≤ |v a| * ε * |v c| := by gcongr
      _ = ε * (|v a| * |v c|) := by ring
  have hcs : (∑ a, |v a|) ^ 2 ≤ n * ∑ a, v a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a|)
    simpa [hn, sq_abs] using this
  have hsq : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : ε * (∑ a, |v a|) ^ 2 ≤ γ * ∑ a, v a ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hcs hε0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεn hsq
  linarith [h0 z v]

/-- A family with joint growth and site Hessians uniform in the parameter is a `EuclidFamily`,
with half of the lower bound, on an open set around the points where the full bound holds. -/
theorem exists_euclidFamily [DecidableEq κ] {U₁ : Set P} (hU₁ : IsOpen U₁) {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U₁ ×ˢ univ))
    (hnice : ∀ θ ∈ U₁, HessNice F θ)
    (hgrowth : ∀ θ ∈ U₁, ∃ r : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U₁ ∧ ∀ n : ℕ, ∃ C : ℝ, ∃ k : ℕ,
      0 ≤ C ∧ ∀ s ∈ Metric.ball θ r, ∀ z : Z,
        ‖iteratedFDeriv ℝ n (Function.uncurry F) (s, z)‖ ≤ C * (1 + ‖z‖) ^ k)
    {γ : ℝ} (hγ : 0 < γ) {S : Set P} (hS : S ⊆ U₁)
    (hlow : ∀ θ ∈ S, ∀ (z v : Z), 2 * γ * (∑ a, v a ^ 2) ≤
      ∑ a, ∑ c, v a * euclidHess (F θ) z a c * v c) :
    ∃ U : Set P, S ⊆ U ∧ U ⊆ U₁ ∧ EuclidFamily U F γ := by
  set good : Set P := {θ | θ ∈ U₁ ∧ ∀ (z v : Z),
    γ * (∑ a, v a ^ 2) ≤ ∑ a, ∑ c, v a * euclidHess (F θ) z a c * v c} with hgood
  set U := interior good with hUdef
  have hU : IsOpen U := isOpen_interior
  have hUsub : U ⊆ U₁ := fun θ hθ => (interior_subset hθ : θ ∈ good).1
  have hSU : S ⊆ U := by
    intro θ hθ
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hU₁.mem_nhds (hS hθ), (hnice θ (hS hθ)).lower hγ (hlow θ hθ)] with s h h'
    exact ⟨h, h'⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ) :=
    hF.mono (prod_mono hUsub Subset.rfl)
  have hgr : ∀ θ ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U ∧
      ∀ n : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ s ∈ Metric.ball θ r, ∀ z : Z,
        ‖iteratedFDeriv ℝ n (Function.uncurry F) (s, z)‖ ≤ C * (1 + ‖z‖) ^ k := by
    intro θ hθ
    obtain ⟨r, hr, _, hb⟩ := hgrowth θ (hUsub hθ)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
    refine ⟨min r ρ, lt_min hr hρ,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball, fun n => ?_⟩
    obtain ⟨C, k, hC, h⟩ := hb n
    exact ⟨C, k, hC, fun s hs z => h s (Metric.ball_subset_ball (min_le_left _ _) hs) z⟩
  have hbound : ∀ θ ∈ U, ∃ r K : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U ∧
      ∀ t ∈ Metric.ball θ r, ∀ z a c, |euclidHess (F t) z a c| ≤ K := by
    intro θ hθ
    obtain ⟨K, hK⟩ := (hnice θ (hUsub hθ)).bound
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hK.and (hU.mem_nhds hθ))
    refine ⟨r, K, hr, fun t ht => (h t ht).2, fun t ht z a c => ?_⟩
    have hsl : ContDiff ℝ 2 (F t) :=
      (slice_contDiff hsm (h t ht).2).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hess_abs_le hsl z a c).trans ((h t ht).1 z)
  refine ⟨U, hSU, hUsub, ⟨hU, hsm, fun θ hθ => ?_⟩, fun θ hθ => ?_, hbound⟩
  · obtain ⟨r, hr, hsub, hb⟩ := hgr θ hθ
    refine ⟨r, hr, hsub, fun J => ?_⟩
    obtain ⟨C, k, hC, h⟩ := hb J.length
    exact ⟨C, k, hC, fun s hs z =>
      (RegularFamily.mixed_le_iterated hU hsm J (hsub hs) z).trans (h s hs z)⟩
  · refine ⟨hγ, ⟨slice_contDiff hsm hθ, fun n => ?_⟩, (interior_subset hθ : θ ∈ good).2, ?_⟩
    · obtain ⟨r, hr, _, hb⟩ := hgr θ hθ
      obtain ⟨C, k, hC, h⟩ := hb n
      exact ⟨C, k, hC, fun z => (slice_norm_le hU hsm hθ n z).trans
        (h θ (Metric.mem_ball_self hr) z)⟩
    · obtain ⟨r, K, hr, _, h⟩ := hbound θ hθ
      exact ⟨K, h θ (Metric.mem_ball_self hr)⟩

end SigmaModel.PairFamily
