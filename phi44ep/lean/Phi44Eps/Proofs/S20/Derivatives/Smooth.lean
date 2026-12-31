module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Identity.Tame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.Moments.Covariance

/-!
# The mean cubic function is of class `C²`

Paper `paper/phi44eps.tex`, line 9268 (`∂ψ̄`, `∂²ψ̄`). The derivative is not taken under the integral over the levels. For every level `t` the function `k ↦ E[u_t(x)³ | h_0 = k]` is in one space of functions of finite dimension, spanned by the products of a
monomial in `k` and the mean of a monomial in the spins under `E_{r₀,k}` (`cube_mem`). These functions are of class `C²`. An integral of functions of a space of finite dimension, for the pointwise convergence, is in this space (`integral_mem`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity

/-! ### Integrals in a space of finite dimension -/

/-- In a space of functions of finite dimension the value at `k` is a combination of values at finitely many points, with coefficients in the space. -/
private theorem exists_interpolation {K : Type} (V : Submodule ℝ (K → ℝ)) [FiniteDimensional ℝ V] :
    ∃ (n : ℕ) (b : Fin n → K → ℝ) (c : Fin n → K →₀ ℝ), (∀ i, b i ∈ V) ∧ ∀ f ∈ V, ∀ k, f k = ∑ i, ((c i).sum fun a r => r * f a) * b i k := by
  let ev : K → Module.Dual ℝ V := fun k => (LinearMap.proj k).comp V.subtype
  have hev : Submodule.span ℝ (range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (range ev))]
    have h0 : (Submodule.span ℝ (range ev)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
      ext k
      exact (Submodule.mem_dualCoannihilator f).1 hf (ev k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [h0, Submodule.dualAnnihilator_bot]
  let b := Module.finBasis ℝ V
  have hc (i : Fin (Module.finrank ℝ V)) : ∃ c : K →₀ ℝ, (c.sum fun a r => r • ev a) = b.coord i :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (hev ▸ Submodule.mem_top)
  choose c hc using hc
  refine ⟨_, fun i => (b i : K → ℝ), c, fun i => (b i).2, fun f hf k => ?_⟩
  have h1 := congrArg (fun v : V => (v : K → ℝ) k) (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_)
  have h2 := LinearMap.congr_fun (hc i) ⟨f, hf⟩
  rw [Module.Basis.coord_apply] at h2
  rw [← h2, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- A pointwise integral of functions of a space of finite dimension is in the space. -/
private theorem integral_mem {K Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (V : Submodule ℝ (K → ℝ)) [FiniteDimensional ℝ V] {F : Ω → K → ℝ} (hF : ∀ᵐ ω ∂P, F ω ∈ V)
    (hi : ∀ k, Integrable (fun ω => F ω k) P) : (fun k => ∫ ω, F ω k ∂P) ∈ V := by
  obtain ⟨n, b, c, hb, h⟩ := exists_interpolation V
  have h1 (k : K) : ∫ ω, F ω k ∂P = ∑ i, (∫ ω, ((c i).sum fun a r => r * F ω a) ∂P) * b i k := by
    have h2 (i : Fin n) : Integrable (fun ω => (c i).sum fun a r => r * F ω a) P := integrable_finsetSum _ fun a _ => (hi a).const_mul _
    rw [integral_congr_ae (hF.mono fun ω hω => h (F ω) hω k), integral_finsetSum _ fun i _ => (h2 i).mul_const _]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  have h3 : (fun k => ∫ ω, F ω k ∂P) = ∑ i, (∫ ω, ((c i).sum fun a r => r * F ω a) ∂P) • b i := by
    funext k
    rw [h1 k, Finset.sum_apply]
    rfl
  rw [h3]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

/-- The derivative of such an integral is the integral of the derivatives. -/
private theorem fderiv_integral_mem {K Ω : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [MeasurableSpace Ω] {P : Measure Ω} (V : Submodule ℝ (K → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, Differentiable ℝ f) {F : Ω → K → ℝ} (hF : ∀ ω, F ω ∈ V) (hi : ∀ k, Integrable (fun ω => F ω k) P) (k q : K) :
    Integrable (fun ω => fderiv ℝ (F ω) k q) P ∧ fderiv ℝ (fun k => ∫ ω, F ω k ∂P) k q = ∫ ω, fderiv ℝ (F ω) k q ∂P := by
  obtain ⟨n, b, c, hb, h⟩ := exists_interpolation V
  have h2 (i : Fin n) : Integrable (fun ω => (c i).sum fun a r => r * F ω a) P := integrable_finsetSum _ fun a _ => (hi a).const_mul _
  have hd (e : Fin n → ℝ) : fderiv ℝ (fun k => ∑ i, e i * b i k) k q = ∑ i, e i * fderiv ℝ (b i) k q := by
    have h3 : HasFDerivAt (fun k => ∑ i, e i * b i k) (∑ i, e i • fderiv ℝ (b i) k) k := HasFDerivAt.fun_sum fun i _ => ((hV _ (hb i)) k).hasFDerivAt.const_mul (e i)
    rw [h3.fderiv, sum_apply]
    rfl
  have h3 (ω : Ω) : fderiv ℝ (F ω) k q = ∑ i, ((c i).sum fun a r => r * F ω a) * fderiv ℝ (b i) k q := by
    rw [← hd]
    exact congrArg (fun f => fderiv ℝ f k q) (funext fun k => h (F ω) (hF ω) k)
  have h4 : (fun k => ∫ ω, F ω k ∂P) = fun k => ∑ i, (∫ ω, ((c i).sum fun a r => r * F ω a) ∂P) * b i k := by
    funext k
    rw [integral_congr_ae (.of_forall fun ω => h (F ω) (hF ω) k), integral_finsetSum _ fun i _ => (h2 i).mul_const _]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  simp only [h3]
  refine ⟨integrable_finsetSum _ fun i _ => (h2 i).mul_const _, ?_⟩
  rw [h4, hd, integral_finsetSum _ fun i _ => (h2 i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm

/-! ### Means of functions of the spins -/

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem hasPolyGrowth_mul {F G : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hG : HasPolyGrowth G) : HasPolyGrowth fun φ => F φ * G φ := by
  obtain ⟨C, p, h1⟩ := hF
  obtain ⟨D, q, h2⟩ := hG
  refine ⟨C * D, p + q, fun φ => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (h1 φ) (h2 φ) (norm_nonneg _) ((norm_nonneg _).trans (h1 φ))).trans_eq ?_
  ring

omit [DecidableEq X] in
private theorem hasPolyGrowth_apply (x : X) : HasPolyGrowth fun φ : X → ℝ => φ x := ⟨1, 1, fun φ => by linarith [norm_le_pi_norm φ x]⟩

/-- The mean of a function of the spins is of class `C²` in the source. -/
private theorem contDiff_mean {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : J.IsSymm) {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : HasPolyGrowth F) :
    ContDiff ℝ 2 fun h => ∫ φ, F φ ∂ferroLaw g b J h := by
  obtain ⟨h1, h2⟩ := meanSourceDerivative X g b J hg hJ F hF hb
  have hx (x : X) := meanSourceDerivative X g b J hg hJ (fun φ => φ x) (continuous_apply x) (hasPolyGrowth_apply x)
  have hxF (x : X) := meanSourceDerivative X g b J hg hJ (fun φ => φ x * F φ) ((continuous_apply x).mul hF) (hasPolyGrowth_mul (hasPolyGrowth_apply x) hb)
  have hL2 {G : (X → ℝ) → ℝ} (hG : Continuous G) (hb : HasPolyGrowth G) (h : X → ℝ) : MemLp G 2 (ferroLaw g b J h) := by
    refine (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).2 ?_
    have h3 := ((meanSourceDerivative X g b J hg hJ (fun φ => G φ * G φ) (hG.mul hG) (hasPolyGrowth_mul hb hb)).2 h).1
    simpa only [pow_two] using h3
  have hc (x : X) : ContDiff ℝ 1 fun h => fderiv ℝ (fun h => ∫ φ, F φ ∂ferroLaw g b J h) h (Pi.single x 1) := by
    have h3 (h : X → ℝ) : fderiv ℝ (fun h => ∫ φ, F φ ∂ferroLaw g b J h) h (Pi.single x 1) =
        (∫ φ, φ x * F φ ∂ferroLaw g b J h) - (∫ φ, φ x ∂ferroLaw g b J h) * ∫ φ, F φ ∂ferroLaw g b J h := by
      have _ := isProbabilityMeasure_ferroLaw hg.1 b J h
      refine ((h2 h).2 x).trans ?_
      rw [covariance_eq_sub (hL2 (continuous_apply x) (hasPolyGrowth_apply x) h) (hL2 hF hb h)]
      rfl
    rw [funext h3]
    exact (hxF x).1.sub ((hx x).1.mul h1)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨h1.differentiable one_ne_zero, fun h => absurd h (by simp), contDiff_clm_apply_iff.2 fun y => ?_⟩
  have h4 (h : X → ℝ) : fderiv ℝ (fun h => ∫ φ, F φ ∂ferroLaw g b J h) h y = ∑ x, y x * fderiv ℝ (fun h => ∫ φ, F φ ∂ferroLaw g b J h) h (Pi.single x 1) := by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
  rw [funext h4]
  exact ContDiff.sum fun x _ => contDiff_const.mul (hc x)

/-! ### The space of functions -/

/-- `1` and the coordinates. -/
private def ev (o : Option X) (φ : X → ℝ) : ℝ := o.elim 1 φ

omit [Fintype X] [DecidableEq X] in
private theorem continuous_ev (o : Option X) : Continuous (ev o) := by
  cases o with
  | none => exact continuous_const
  | some x => exact continuous_apply x

omit [DecidableEq X] in
private theorem contDiff_ev (o : Option X) : ContDiff ℝ 2 (ev o) := by
  cases o with
  | none => exact contDiff_const
  | some x => exact contDiff_apply ℝ ℝ x

omit [DecidableEq X] in
private theorem hasPolyGrowth_ev (o : Option X) : HasPolyGrowth (ev o) := by
  cases o with
  | none => exact ⟨1, 0, fun φ => by simp [ev]⟩
  | some x => exact hasPolyGrowth_apply x

/-- A monomial of degree at most three. -/
private def mono (s : Fin 3 → Option X) (φ : X → ℝ) : ℝ := ∏ i, ev (s i) φ

omit [DecidableEq X] in
private theorem hasPolyGrowth_mono (s : Fin 3 → Option X) : HasPolyGrowth (mono s) := by
  have h : mono s = fun φ => ev (s 0) φ * ev (s 1) φ * ev (s 2) φ := funext fun φ => Fin.prod_univ_three _
  rw [h]
  exact hasPolyGrowth_mul (hasPolyGrowth_mul (hasPolyGrowth_ev _) (hasPolyGrowth_ev _)) (hasPolyGrowth_ev _)

omit [Fintype X] [DecidableEq X] in
private theorem continuous_mono (s : Fin 3 → Option X) : Continuous (mono s) := continuous_finsetProd _ fun i _ => continuous_ev (s i)

/-- A function of the source. -/
private noncomputable def gen (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (p : Fin 3 → Option X × Option X) (h : X → ℝ) : ℝ :=
  mono (fun i => (p i).1) h * ∫ φ, mono (fun i => (p i).2) φ ∂ferroLaw g b J h

/-- The space. -/
private noncomputable def genSpan (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) : Submodule ℝ ((X → ℝ) → ℝ) := Submodule.span ℝ (range (gen g b J))

private theorem contDiff_genSpan {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : J.IsSymm) {f : (X → ℝ) → ℝ} (hf : f ∈ genSpan g b J) : ContDiff ℝ 2 f := by
  refine Submodule.span_induction (p := fun f _ => ContDiff ℝ 2 f) ?_ contDiff_const (fun _ _ _ _ h1 h2 => h1.add h2) (fun c _ _ h => h.const_smul c) hf
  rintro _ ⟨p, rfl⟩
  exact (contDiff_prod fun i _ => contDiff_ev (p i).1).mul (contDiff_mean hg hJ (continuous_mono _) (hasPolyGrowth_mono _))

/-- The cube of an affine function of the source and the spins. -/
private theorem cube_mem {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : J.IsSymm) (z : ℝ) (a c : X → ℝ) :
    (fun h => ∫ φ, (z + ∑ x, a x * h x + ∑ x, c x * φ x) ^ 3 ∂ferroLaw g b J h) ∈ genSpan g b J := by
  let co : Option X × Option X → ℝ := fun q => match q with
    | (none, none) => z
    | (some x, none) => a x
    | (none, some x) => c x
    | (some _, some _) => 0
  have h1 (h φ : X → ℝ) : z + ∑ x, a x * h x + ∑ x, c x * φ x = ∑ q, co q * (ev q.1 h * ev q.2 φ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
    simp only [Fintype.sum_option, co, ev, Option.elim, zero_mul, Finset.sum_const_zero, mul_one, one_mul, add_zero]
    ring
  have h2 (h φ : X → ℝ) : (z + ∑ x, a x * h x + ∑ x, c x * φ x) ^ 3 = ∑ p : Fin 3 → Option X × Option X, (∏ i, co (p i)) * mono (fun i => (p i).1) h * mono (fun i => (p i).2) φ := by
    rw [h1, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
    rfl
  have h3 (h : X → ℝ) (p : Fin 3 → Option X × Option X) := ((meanSourceDerivative X g b J hg hJ (mono fun i => (p i).2) (continuous_mono _) (hasPolyGrowth_mono _)).2 h).1
  have h4 : (fun h => ∫ φ, (z + ∑ x, a x * h x + ∑ x, c x * φ x) ^ 3 ∂ferroLaw g b J h) = ∑ p : Fin 3 → Option X × Option X, (∏ i, co (p i)) • gen g b J p := by
    funext h
    simp only [h2]
    rw [integral_finsetSum _ fun p _ => (h3 h p).const_mul _, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, Pi.smul_apply, smul_eq_mul, gen, mul_assoc]
  rw [h4]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-! ### The mean cubic function -/

variable {B : LowerBlock}

private theorem isSymm_cut (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) : (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0))).IsSymm := by
  rw [torusCutInteraction, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (B.len_pos hr 0).le]
  exact (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hε.le, hε1⟩ B.lam (B.len_pos hr 0)).1

private theorem level_mem (hJ : (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0))).IsSymm) (hg : IsFerroParam B.g (-B.lam)) (t : ℝ) (x : TorusSite B.N) :
    (fun k => ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k) ∈ genSpan B.g (-B.lam) (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0))) := by
  set J := torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0)) with hJdef
  set W := torusWindowMatrix B.N B.ε (B.len t) (.ofReal (B.len 0)) with hW
  let L : B.Fld →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite B.N => ℝ) x).comp ((B.d t)⁻¹ • (Matrix.toLin' (B.mat (B.symF t))).toContinuousLinearMap)
  have hL (k : B.Fld) : B.u t k x = L k := rfl
  have hsum (l : B.Fld →L[ℝ] ℝ) (v : B.Fld) : l v = ∑ y, l (Pi.single y 1) * v y := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hlaw (k : B.Fld) : torusCutLawTop B.N B.ε B.g B.lam (.ofReal (B.len 0)) k = ferroLaw B.g (-B.lam) J k := rfl
  have hμ (k : B.Fld) : IsProbabilityMeasure (ferroLaw B.g (-B.lam) J k) := isProbabilityMeasure_ferroLaw hg.1 _ J k
  have hν : ProbabilityTheory.IsGaussian (centredGaussian W) := ObsEnergy.isGaussian_centredGaussian W
  have hm (k : B.Fld) : Measurable fun p : B.Fld × B.Fld => k + W *ᵥ p.1 + p.2 := (by fun_prop : Continuous fun p : B.Fld × B.Fld => k + W *ᵥ p.1 + p.2).measurable
  have hstep (k : B.Fld) : B.stepLaw 0 t k = ((ferroLaw B.g (-B.lam) J k).prod (centredGaussian W)).map fun p => k + W *ᵥ p.1 + p.2 := by
    rw [LowerBlock.stepLaw, torusObsLaw, torusObsPairLaw, hlaw, Measure.map_map measurable_snd (measurable_fst.prodMk (hm k))]
    rfl
  have hc : Continuous fun k : B.Fld => L k ^ 3 := L.continuous.pow 3
  have hi (k : B.Fld) : Integrable (fun p : B.Fld × B.Fld => L (k + W *ᵥ p.1 + p.2) ^ 3) ((ferroLaw B.g (-B.lam) J k).prod (centredGaussian W)) := by
    have h1 : Integrable (fun k' : B.Fld => L k' ^ 3) (B.stepLaw 0 t k) := by
      refine integrable_obsLaw hg.1 _ _ k hc.measurable (C := ‖L‖ ^ 3) (m := 3) fun v => ?_
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((L.le_opNorm v).trans (by gcongr; linarith)) 3
    rw [hstep] at h1
    exact (integrable_map_measure hc.aestronglyMeasurable (hm k).aemeasurable).1 h1
  have h2 (k : B.Fld) : ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k = ∫ ζ, ∫ φ, L (k + W *ᵥ φ + ζ) ^ 3 ∂ferroLaw B.g (-B.lam) J k ∂centredGaussian W := by
    simp only [hL]
    rw [hstep, integral_map (hm k).aemeasurable hc.aestronglyMeasurable]
    exact integral_prod_symm _ (hi k)
  simp only [h2]
  have _ : FiniteDimensional ℝ (genSpan B.g (-B.lam) J) := FiniteDimensional.span_of_finite ℝ (finite_range _)
  refine integral_mem _ (.of_forall fun ζ => ?_) fun k => (hi k).integral_prod_right
  let LW : B.Fld →L[ℝ] ℝ := L.comp (Matrix.toLin' W).toContinuousLinearMap
  have h3 (k φ : B.Fld) : L (k + W *ᵥ φ + ζ) = L ζ + ∑ y, L (Pi.single y 1) * k y + ∑ y, LW (Pi.single y 1) * φ y := by
    rw [← hsum L k, ← hsum LW φ, map_add, map_add]
    change L k + LW φ + L ζ = _
    ring
  simp only [h3]
  exact cube_mem hg hJ _ _ _

/-- The mean cubes are integrable in the level. -/
theorem integrableOn_cube (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (x : TorusSite B.N) (k : B.Fld) :
    IntegrableOn (fun t => B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k) (Ioc 0 B.last) := by
  obtain ⟨A, m, hA, h⟩ := exists_cube_bounds hε hε1 hg hr x
  obtain ⟨y, hy, hye⟩ := exists_measurable_cube hε hε1 hg hr x
  have h2 : IntegrableOn B.σ (Ioc 0 B.last) := (continuous_sigma (B := B) hε hr).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine h2.mul_bdd (c := A * (1 + ‖k‖) ^ m) ?_ ?_
  · refine (hy.comp (measurable_id.prodMk measurable_const) : Measurable fun t => y t k).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hye t (Ioc_subset_Icc_self ht) k
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (h t (Ioc_subset_Icc_self ht)).1 k

/-- **`ψ̄(x)` is of class `C²`.** -/
theorem contDiff_psiBar (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (x : TorusSite B.N) : ContDiff ℝ 2 fun k => B.psiBar k x := by
  have _ : FiniteDimensional ℝ (genSpan B.g (-B.lam) (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0)))) := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hJ := isSymm_cut hε hε1 hr
  have h1 : (fun k => ∫ t in Ioc 0 B.last, B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k) ∈ genSpan B.g (-B.lam) (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0))) :=
    integral_mem _ (.of_forall fun t => Submodule.smul_mem _ (B.σ t) (level_mem hJ hg t x)) (integrableOn_cube hε hε1 hg hr x)
  have h3 : (fun k => B.psiBar k x) = fun k => -(1 / 3) * ∫ t in Ioc 0 B.last, B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k := by
    funext k
    rw [LowerBlock.psiBar, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  rw [h3]
  exact contDiff_const.mul (contDiff_genSpan hg hJ h1)

/-- **The derivative of `ψ̄(x)`** is the integral over the levels of the derivatives of the means. -/
theorem fderiv_psiBar (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (x : TorusSite B.N) (k q : B.Fld) :
    IntegrableOn (fun t => fderiv ℝ (fun k => ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) k q) (Ioc 0 B.last) ∧
      fderiv ℝ (fun k => B.psiBar k x) k q = -(1 / 3) * ∫ t in Ioc 0 B.last, fderiv ℝ (fun k => ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) k q := by
  have _ : FiniteDimensional ℝ (genSpan B.g (-B.lam) (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0)))) := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hJ := isSymm_cut hε hε1 hr
  have h1 := fderiv_integral_mem (P := volume.restrict (Ioc 0 B.last)) (genSpan B.g (-B.lam) (torusCutInteraction B.N B.ε B.lam (.ofReal (B.len 0))))
    (fun f hf => (contDiff_genSpan hg hJ hf).differentiable two_ne_zero) (F := fun t k => B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k)
    (fun t => Submodule.smul_mem _ (B.σ t) (level_mem hJ hg t x)) (integrableOn_cube hε hε1 hg hr x) k q
  have h3 : (fun k => B.psiBar k x) = fun k => -(1 / 3) * ∫ t in Ioc 0 B.last, B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k := by
    funext k
    rw [LowerBlock.psiBar, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  have hd : Differentiable ℝ fun k => ∫ t in Ioc 0 B.last, B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k :=
    (contDiff_genSpan hg hJ (integral_mem _ (.of_forall fun t => Submodule.smul_mem _ (B.σ t) (level_mem hJ hg t x)) (integrableOn_cube hε hε1 hg hr x))).differentiable two_ne_zero
  simp only [integral_const_mul]
  refine ⟨h1.1, ?_⟩
  rw [h3, ((hd k).hasFDerivAt.const_mul (-(1 / 3))).fderiv, ← h1.2]
  rfl

end Phi44Eps.Proofs.CoarseDeriv
