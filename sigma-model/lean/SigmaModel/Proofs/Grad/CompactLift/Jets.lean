module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import SigmaModel.Proofs.Grad.CompactLift.Potential

/-!
The derivative of the potential of `GradCompactLift.Stmt` (Paper 2, P2:L2465–2497) in the
coarse field and the frame: local bounds, and polynomial growth of all derivatives in the
coordinates.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact
open scoped Topology Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

/-! ## Calculus lemmas -/

/-- The derivative in the first variable of a smooth function of two variables. -/
theorem partial_fderiv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {p : E} {c : F} (h : ContDiffAt ℝ ∞ (fun y : E × F => f y.1 y.2) (p, c)) :
    HasFDerivAt (fun p => f p c) (fderiv ℝ (fun p => f p c) p) p ∧
      fderiv ℝ (fun p => f p c) p =
        (fderiv ℝ (fun y : E × F => f y.1 y.2) (p, c)).comp (ContinuousLinearMap.inl ℝ E F) := by
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p c)
  have h2 : HasFDerivAt (fun p => f p c)
      ((fderiv ℝ (fun y : E × F => f y.1 y.2) (p, c)).comp (ContinuousLinearMap.inl ℝ E F)) p := h3
  exact ⟨h2.differentiableAt.hasFDerivAt, h2.fderiv⟩

theorem partial_fderiv_continuousOn {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {O : Set (E × F)} (hO : IsOpen O)
    (h : ∀ y ∈ O, ContDiffAt ℝ ∞ (fun y : E × F => f y.1 y.2) y) :
    ContinuousOn (fun y : E × F => fderiv ℝ (fun p => f p y.2) y.1) O := by
  have h1 : ContDiffOn ℝ ∞ (fun y : E × F => f y.1 y.2) O := fun y hy =>
    (h y hy).contDiffWithinAt
  have h2 := h1.continuousOn_fderiv_of_isOpen hO (by simp)
  refine (h2.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ E F))).congr
    fun y hy => ?_
  exact (partial_fderiv (p := y.1) (c := y.2) (h y hy)).2

/-- A smooth function on a neighbourhood of a compact set agrees on it with a function of
temperate growth. -/
theorem exists_temperate_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : E → ℝ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hk : ∀ c ∈ U, ContDiffAt ℝ ∞ k c) :
    ∃ k' : E → ℝ, k'.HasTemperateGrowth ∧ EqOn k' k K := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (s := Vᶜ) (t := K) hV.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hKV)
  have hβ : ContDiff ℝ ∞ β := contMDiff_iff_contDiff.mp β.contMDiff
  have hsupp : tsupport β ⊆ closure V := closure_mono fun c hc => by
    by_contra h
    exact hc (hβ0 h)
  have hsm : ContDiff ℝ ∞ fun c => β c * k c := by
    refine contDiff_iff_contDiffAt.mpr fun c => ?_
    by_cases hc : c ∈ U
    · exact hβ.contDiffAt.mul (hk c hc)
    · have h1 : (fun c => β c * k c) =ᶠ[𝓝 c] fun _ => 0 := by
        have h2 : c ∉ tsupport β := fun h => hc (hVU (hsupp h))
        filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds h2] with x hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hcs : HasCompactSupport fun c => β c * k c :=
    (hVc.of_isClosed_subset (isClosed_tsupport β) hsupp).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_mul_subset_left)
  refine ⟨fun c => β c * k c, hcs.hasTemperateGrowth hsm, fun c hc => ?_⟩
  have h1 : β c = 1 := hβ1 hc
  simp only [h1, one_mul]

theorem hasPolynomialJets_of_temperate {κ : Type*} [Fintype κ] {f : (κ → ℝ) → ℝ}
    (h : f.HasTemperateGrowth) : Bg.HasPolynomialJets f := by
  refine ⟨h.1, fun r => ?_⟩
  obtain ⟨k, C, hC⟩ := h.2 r
  refine ⟨|C|, k, abs_nonneg _, fun z => (hC z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem temperate_growth_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : f.HasTemperateGrowth) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨k, C, hC⟩ := h.2 0
  refine ⟨k, |C|, abs_nonneg _, fun x => ?_⟩
  have h1 := hC x
  rw [norm_iteratedFDeriv_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-! ## The coordinates of one site -/

/-- The coordinates of the site `x` as a continuous linear map. -/
@[expose] noncomputable def siteL (x : g.X) : EuclidCoords g.X d →L[ℝ] Amb d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

theorem siteL_apply (x : g.X) (z : EuclidCoords g.X d) : siteL x z = euclidSite z x := rfl

theorem temperate_site (x : g.X) :
    (fun z : EuclidCoords g.X d => euclidSite z x).HasTemperateGrowth :=
  (siteL x).hasTemperateGrowth

theorem temperate_cuts (D : ConditionalData g d) (hτ : 0 < D.tests.τ) :
    (cuts D : EuclidCoords g.X d → g.X → Amb d).HasTemperateGrowth := by
  have h1 (x : g.X) : (fun z : EuclidCoords g.X d =>
      cutCoord D.trunc D.tests.τ (euclidSite z x)).HasTemperateGrowth :=
    ((hasCompactSupport_cutCoord D.trunc hτ).hasTemperateGrowth
      (contDiff_cutCoord D.trunc hτ)).comp (temperate_site x)
  have h2 : (cuts D : EuclidCoords g.X d → g.X → Amb d) = fun z => ∑ x,
      ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x
        (cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
    funext z
    exact (Finset.univ_sum_single (cuts D z)).symm
  rw [h2]
  exact HasTemperateGrowth.sum fun x _ =>
    (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x).hasTemperateGrowth.comp (h1 x)

/-! ## The quadratic part -/

/-- The value of the frame at one site on a fixed vector, as a map of the parameters. -/
@[expose] noncomputable def evalL (y : g.X) (u : Amb d) : Param g d →L[ℝ] Amb (d + 1) :=
  (ContinuousLinearMap.apply ℝ (Amb (d + 1)) u).comp
    ((ContinuousLinearMap.proj y).comp
      (ContinuousLinearMap.snd ℝ (g.Y → Amb (d + 1)) (g.X → Amb d →L[ℝ] Amb (d + 1))))

theorem evalL_apply (y : g.X) (u : Amb d) (p : Param g d) : evalL y u p = p.2 y u := rfl

/-- The derivative in the frame of the quadratic part at the coordinates `s`. -/
@[expose] noncomputable def quadD (D : ConditionalData g d) (p : Param g d)
    (s : g.X → Amb d) : Param g d →L[ℝ] ℝ :=
  (1/2 : ℝ) • ∑ x, ∑ y, g.A D.φ D.incoming.K x y •
    (fderivInnerCLM ℝ (p.2 x (s x), p.2 y (s y))).comp ((evalL x (s x)).prod (evalL y (s y)))

theorem quadD_apply (D : ConditionalData g d) (p h : Param g d) (s : g.X → Amb d) :
    quadD D p s h = (∑ x, ∑ y, g.A D.φ D.incoming.K x y *
      (inner ℝ (p.2 x (s x)) (h.2 y (s y)) + inner ℝ (h.2 x (s x)) (p.2 y (s y)))) / 2 := by
  simp only [quadD, smul_apply, sum_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    evalL_apply]
  ring

theorem hasFDerivAt_quad (D : ConditionalData g d) (p : Param g d) (s : g.X → Amb d) :
    HasFDerivAt (fun p : Param g d => D.quad (fun x => p.2 x) s) (quadD D p s) p := by
  have h1 : (fun p : Param g d => D.quad (fun x => p.2 x) s) = fun p => (1/2 : ℝ) *
      ∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (evalL x (s x) p) (evalL y (s y) p) := by
    funext p
    unfold ConditionalData.quad
    simp only [evalL_apply]
    ring
  rw [h1]
  refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun x _ => HasFDerivAt.fun_sum fun y _ => ?_)
    (1/2 : ℝ)
  exact ((evalL x (s x)).hasFDerivAt.inner ℝ (evalL y (s y)).hasFDerivAt).const_mul _

theorem norm_quadD_le (D : ConditionalData g d) (p : Param g d) (s : g.X → Amb d) :
    ‖quadD D p s‖ ≤ (∑ x, ∑ y, |g.A D.φ D.incoming.K x y|) * ‖p‖ * ‖s‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [quadD_apply, Real.norm_eq_abs, abs_div, abs_two, div_le_iff₀ two_pos]
  have key (p h : Param g d) (x y : g.X) :
      |inner ℝ (p.2 x (s x)) (h.2 y (s y))| ≤ ‖p‖ * ‖h‖ * ‖s‖ ^ 2 := by
    have h1 (p : Param g d) (x : g.X) : ‖p.2 x (s x)‖ ≤ ‖p‖ * ‖s‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (norm_le_pi_norm s x)
        (norm_nonneg _) (norm_nonneg _))
      exact (norm_le_pi_norm p.2 x).trans (norm_snd_le p)
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (h1 p x) (h1 h y) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h2 (x y : g.X) : |g.A D.φ D.incoming.K x y *
      (inner ℝ (p.2 x (s x)) (h.2 y (s y)) + inner ℝ (h.2 x (s x)) (p.2 y (s y)))| ≤
      |g.A D.φ D.incoming.K x y| * (2 * (‖p‖ * ‖h‖ * ‖s‖ ^ 2)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    have h3 := key p h x y
    have h4 := key p h y x
    rw [real_inner_comm] at h4
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => h2 x y)).trans_eq ?_)
  simp only [← Finset.sum_mul]
  ring

/-! ## The derivative of the potential -/

namespace Setup

variable (S : Setup g d)

/-- The argument of the penalty at the site `x`. -/
@[expose] noncomputable def arg (p : Param g d) (x : g.X) (z : EuclidCoords g.X d) : ℝ :=
  radialChord S.D.radial (euclidSite z x) (kappaP S.D p x)

/-- The height `√(1-|κ|²)` of the centre at the site `x`. -/
@[expose] noncomputable def height (x : g.X) (p : Param g d) : ℝ :=
  Real.sqrt (1 - ‖kappaP S.D p x‖ ^ 2)

/-- The derivative of the argument of the penalty. -/
@[expose] noncomputable def argD (p : Param g d) (x : g.X) (z : EuclidCoords g.X d) :
    Param g d →L[ℝ] ℝ :=
  (radial S.D.radial (euclidSite z x) - 1) • fderiv ℝ (S.height x) p -
    (innerSL ℝ (euclidSite z x)).comp (fderiv ℝ (fun p => kappaP S.D p x) p)

/-- The derivative of the potential in the coarse field and the frame. -/
@[expose] noncomputable def dPhi (m : ℕ) (p : Param g d) (z : EuclidCoords g.X d) :
    Param g d →L[ℝ] ℝ :=
  fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) p + quadD S.D p (sites z) +
    ∑ x, (∫ r in (0 : ℝ)..S.arg p x z,
      penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) • S.argD p x z

theorem bumpPen (m : ℕ) : Bump2 (penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m)
    (4 * S.D.tests.σ ^ 2) :=
  bump2_penDensity S.D.tests S.valid S.D.penCut S.D.wallCut S.b_pos m

theorem arg_eq (p : Param g d) (x : g.X) (z : EuclidCoords g.X d) :
    S.arg p x z = 1 - S.height x p + S.height x p * radial S.D.radial (euclidSite z x) -
      inner ℝ (kappaP S.D p x) (euclidSite z x) := rfl

theorem good0_of_mem {p : Param g d} (hp : p ∈ S.nbhd) (z : EuclidCoords g.X d) :
    (p, cuts S.D z) ∈ S.good0 := (hp z).1

theorem smooth_kappa_at {p : Param g d} (hp : p ∈ S.nbhd) (x : g.X) :
    ContDiffAt ℝ ∞ (fun p => kappaP S.D p x) p := by
  obtain ⟨-, -, -, -, h, -⟩ := S.good0_of_mem hp 0
  have h1 := S.at_kappa (y := (p, cuts S.D 0)) h x
  exact ContDiffAt.comp p (g := fun y : Param g d × (g.X → Amb d) => kappaP S.D y.1 x)
    (f := fun p : Param g d => (p, cuts S.D (0 : EuclidCoords g.X d))) h1
    (contDiffAt_id.prodMk contDiffAt_const)

theorem smooth_height_at {p : Param g d} (hp : p ∈ S.nbhd) (x : g.X) :
    ContDiffAt ℝ ∞ (S.height x) p := by
  obtain ⟨-, -, -, -, -, h6⟩ := S.good0_of_mem hp 0
  have h := h6 x
  have h1 : 1 - ‖kappaP S.D p x‖ ^ 2 ≠ 0 := by
    change ‖kappaP S.D p x‖ < 1 at h
    have : ‖kappaP S.D p x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (kappaP S.D p x)]
    linarith
  exact (contDiffAt_const.sub ((S.smooth_kappa_at hp x).norm_sq ℝ)).sqrt h1

theorem hasFDerivAt_arg {p : Param g d} (hp : p ∈ S.nbhd) (x : g.X)
    (z : EuclidCoords g.X d) : HasFDerivAt (fun p => S.arg p x z) (S.argD p x z) p := by
  have ha := ((S.smooth_height_at hp x).differentiableAt (by simp)).hasFDerivAt
  have hk := ((S.smooth_kappa_at hp x).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((ha.const_sub 1).add (ha.mul_const (radial S.D.radial (euclidSite z x)))).sub
    ((innerSL ℝ (euclidSite z x)).hasFDerivAt.comp p hk)
  have h2 : (fun p => S.arg p x z) = fun p => 1 - S.height x p +
      S.height x p * radial S.D.radial (euclidSite z x) -
      innerSL ℝ (euclidSite z x) (kappaP S.D p x) := by
    funext p
    rw [S.arg_eq, innerSL_apply_apply, real_inner_comm]
  rw [h2]
  refine h1.congr_fderiv ?_
  unfold argD
  module

theorem hasFDerivAt_coreS {p : Param g d} (hp : p ∈ S.nbhd) (z : EuclidCoords g.X d) :
    HasFDerivAt (fun p => coreS S.D p (cuts S.D z))
      (fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) p) p :=
  (partial_fderiv (S.at_coreS (hp z))).1

theorem hasFDerivAt_phiM (m : ℕ) {p : Param g d} (hp : p ∈ S.nbhd)
    (z : EuclidCoords g.X d) : HasFDerivAt (fun p => phiM S.D m p z) (S.dPhi m p z) p := by
  have hpen (x : g.X) : HasFDerivAt (fun p => penH S.D m (S.arg p x z))
      ((∫ r in (0 : ℝ)..S.arg p x z,
        penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) • S.argD p x z) p := by
    obtain ⟨-, -, -, hd, -⟩ := (S.bumpPen m).prim2_facts
    exact (hd (S.arg p x z)).comp_hasFDerivAt p (S.hasFDerivAt_arg hp x z)
  exact ((S.hasFDerivAt_coreS hp z).add (hasFDerivAt_quad S.D p (sites z))).add
    (HasFDerivAt.fun_sum fun x _ => hpen x)

/-! ### Local bounds -/

theorem continuous_sites : Continuous (sites : EuclidCoords g.X d → g.X → Amb d) :=
  continuous_pi fun x => (siteL x).continuous

theorem continuous_cuts : Continuous (cuts S.D : EuclidCoords g.X d → g.X → Amb d) :=
  (temperate_cuts S.D S.tau_pos).1.continuous

theorem norm_sites_le (z : EuclidCoords g.X d) :
    ‖sites z‖ ≤ (∑ x : g.X, ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖) * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  refine (ContinuousLinearMap.le_opNorm (siteL x) z).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun x : g.X => ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

/-- Continuous functions of the parameters and the cut coordinates are bounded near the
parameters of a compact set. -/
theorem exists_bound {E : Type*} [NormedAddCommGroup E] {B : Set (Param g d)}
    (hB : IsCompact B) (hBn : B ⊆ S.nbhd) {f : Param g d × (g.X → Amb d) → E}
    (hf : ContinuousOn f S.good) : ∃ C, 0 ≤ C ∧ ∀ p ∈ B, ∀ z : EuclidCoords g.X d,
      ‖f (p, cuts S.D z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hB.prod S.isCompact_cuts).exists_bound_of_continuousOn
    (hf.mono fun y hy => by
      obtain ⟨z, hz⟩ := hy.2
      have h := hBn hy.1 z
      rw [hz] at h
      exact h)
  exact ⟨|C|, abs_nonneg _, fun p hp z =>
    (hC (p, cuts S.D z) ⟨hp, z, rfl⟩).trans (le_abs_self _)⟩

theorem norm_dPhi_le (m : ℕ) {B : Set (Param g d)} (hB : IsCompact B) (hBn : B ⊆ S.nbhd) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ p ∈ B, ∀ z : EuclidCoords g.X d,
      ‖S.dPhi m p z‖ ≤ C * (1 + ‖z‖) ^ k := by
  -- the core
  obtain ⟨C1, hC10, hC1⟩ := S.exists_bound hB hBn
    (partial_fderiv_continuousOn S.isOpen_good fun y hy => S.at_coreS hy)
  -- the quadratic part
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  set A : ℝ := ∑ x, ∑ y, |g.A S.D.φ S.D.incoming.K x y| with hA
  set L : ℝ := ∑ x : g.X, ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖ with hL
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the penalty
  obtain ⟨-, -, -, -, -, M, hM0, hM⟩ := (S.bumpPen m).prim2_facts
  have hrad (x : g.X) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z : EuclidCoords g.X d,
      ‖radial S.D.radial (euclidSite z x)‖ ≤ C * (1 + ‖z‖) ^ k :=
    temperate_growth_bound ((temperate_radial S.D.radial).comp (temperate_site x))
  choose kr Cr hCr0 hCr using hrad
  have hderiv (x : g.X) : ∃ C, 0 ≤ C ∧ ∀ p ∈ B,
      ‖fderiv ℝ (S.height x) p‖ ≤ C ∧ ‖fderiv ℝ (fun p => kappaP S.D p x) p‖ ≤ C := by
    have hch : ContinuousOn (fderiv ℝ (S.height x)) B := fun p hp =>
      ((S.smooth_height_at (hBn hp) x).fderiv_right (m := ∞) (by simp)
        ).continuousAt.continuousWithinAt
    obtain ⟨C1, hC1⟩ := hB.exists_bound_of_continuousOn (E := Param g d →L[ℝ] ℝ) hch
    have hck : ContinuousOn (fderiv ℝ (fun p => kappaP S.D p x)) B := fun p hp =>
      ((S.smooth_kappa_at (hBn hp) x).fderiv_right (m := ∞) (by simp)
        ).continuousAt.continuousWithinAt
    obtain ⟨C2, hC2⟩ := hB.exists_bound_of_continuousOn (E := Param g d →L[ℝ] Amb d) hck
    exact ⟨|C1| + |C2|, by positivity, fun p hp =>
      ⟨(hC1 p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
        (hC2 p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩⟩
  choose Cd hCd0 hCd using hderiv
  set N : ℕ := 2 + ∑ x, (kr x + 1) with hN
  set P : ℝ := ∑ x : g.X, M * ((Cr x + 1) * Cd x +
    ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖ * Cd x) with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => mul_nonneg hM0 (add_nonneg
    (mul_nonneg (by linarith [hCr0 x]) (hCd0 x)) (mul_nonneg (norm_nonneg _) (hCd0 x)))
  refine ⟨N, C1 + A * |R| * L ^ 2 + P, by positivity, fun p hp z => ?_⟩
  have hz1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hpow (k : ℕ) (hk : k ≤ N) : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ N := pow_le_pow_right₀ hz1 hk
  have h1 : ‖fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) p‖ ≤ C1 * (1 + ‖z‖) ^ N :=
    (hC1 p hp z).trans (le_mul_of_one_le_right hC10 (one_le_pow₀ hz1))
  have h2 : ‖quadD S.D p (sites z)‖ ≤ A * |R| * L ^ 2 * (1 + ‖z‖) ^ N := by
    refine (norm_quadD_le S.D p (sites z)).trans ?_
    have h3 : ‖sites z‖ ^ 2 ≤ L ^ 2 * (1 + ‖z‖) ^ N := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sites_le z) 2
      rw [mul_pow, ← hL] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2).trans (hpow 2 ?_)
      omega
    have h5 : ‖p‖ ≤ |R| := (hR p hp).trans (le_abs_self _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 hA0) h3 (sq_nonneg _)
      (mul_nonneg hA0 (abs_nonneg _))).trans_eq (by ring)
  have h3 : ‖∑ x, (∫ r in (0 : ℝ)..S.arg p x z,
      penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) • S.argD p x z‖ ≤
      P * (1 + ‖z‖) ^ N := by
    rw [hP, Finset.sum_mul]
    refine le_trans (norm_sum_le (E := Param g d →L[ℝ] ℝ) _ _)
      (Finset.sum_le_sum fun x _ => ?_)
    refine le_trans (ContinuousLinearMap.opNorm_smul_le _ _) ?_
    rw [Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul (hM _) ?_ (ContinuousLinearMap.opNorm_nonneg _) hM0
    have hk : kr x + 1 ≤ N := by
      have h6 := Finset.single_le_sum (f := fun x => kr x + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
      omega
    have h4 : ‖radial S.D.radial (euclidSite z x) - 1‖ ≤ (Cr x + 1) * (1 + ‖z‖) ^ N := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, add_mul, one_mul]
      refine add_le_add ((hCr x z).trans (mul_le_mul_of_nonneg_left (hpow _ (by omega))
        (hCr0 x))) (one_le_pow₀ hz1)
    have h5 : ‖euclidSite z x‖ ≤ ‖(siteL x : EuclidCoords g.X d →L[ℝ] Amb d)‖ *
        (1 + ‖z‖) ^ N := by
      refine (ContinuousLinearMap.le_opNorm (siteL x) z).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine le_trans ?_ (hpow 1 (by omega))
      rw [pow_one]
      linarith
    unfold argD
    refine le_trans (norm_sub_le (E := Param g d →L[ℝ] ℝ) _ _) ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine le_trans (ContinuousLinearMap.opNorm_smul_le _ _) ?_
      refine (mul_le_mul h4 (hCd x p hp).1 (ContinuousLinearMap.opNorm_nonneg _)
        (mul_nonneg (by linarith [hCr0 x]) (by positivity))).trans_eq (by ring)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      refine (mul_le_mul h5 (hCd x p hp).2 (ContinuousLinearMap.opNorm_nonneg _)
        (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq (by ring)
  unfold dPhi
  refine le_trans (norm_add_le (E := Param g d →L[ℝ] ℝ) _ _) ?_
  rw [add_mul, add_mul]
  exact add_le_add (le_trans (norm_add_le (E := Param g d →L[ℝ] ℝ) _ _) (add_le_add h1 h2)) h3

end Setup

end SigmaModel.GradCompactLift
