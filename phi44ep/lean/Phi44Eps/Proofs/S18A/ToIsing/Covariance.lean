module

public import Phi44Eps.Statements.S18A.HeatBathStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S18A.HeatBath.Conditioning
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The covariance with a function of the Ising spins: Lemma A.3(ii)

Paper `paper/phi44eps.tex`, `l.heatbath.transfer` (line 9413), proof lines 9440–9452. A function `F` of the spins is replaced by a bounded continuous function with the same values at the configurations.
Then `u(η) = E_{s₀,η}[F]` is of class `C¹` with `∂u(η) = cov_{s₀,η}(φ,F)`, and `|∂u|² ≤ χ_{s₀} var_{s₀,η}(F)`. If `var_{s₀,η}(F) ≤ c 𝓗_{s₀,η}(F)`, then `𝒟_{r,h}(u) ≤ χ_{s₀} c 𝓗_{r,h}(F)` by Lemma A.2(i), and the
dual form of the cost for `u` with `E_{r,k}[u(η)] = E_{r,k}[F]` gives the claim.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToIsing

open HeatBath

/-! ### Continuous functions with given values at the configurations -/

private theorem exists_continuous {X : Type*} [Fintype X] {b : ℝ} (hb : 0 < b) (F : (X → ℝ) → ℝ) :
    ∃ (G : (X → ℝ) → ℝ) (C : ℝ), Continuous G ∧ (∀ φ, |G φ| ≤ C) ∧ ∀ σ : X → Bool, G (spinField b σ) = F (spinField b σ) := by
  classical
  let p : (X → Bool) → (X → ℝ) → ℝ := fun σ φ => ∏ x, max 0 (min 1 ((1 + spinValue b (σ x) * φ x / b) / 2))
  have hp (σ : X → Bool) (φ : X → ℝ) : 0 ≤ p σ φ ∧ p σ φ ≤ 1 :=
    ⟨Finset.prod_nonneg fun x _ => le_max_left _ _, Finset.prod_le_one₀ (fun x _ => le_max_left _ _) fun x _ => max_le zero_le_one (min_le_left _ _)⟩
  have hs := Real.mul_self_sqrt hb.le
  have e (s t : Bool) : max 0 (min 1 ((1 + spinValue b s * spinValue b t / b) / 2)) = if s = t then (1 : ℝ) else 0 := by
    have h1 : √b * √b / b = 1 := by rw [hs, div_self hb.ne']
    cases s <;> cases t <;> simp [spinValue, h1, neg_div]
  have e2 (σ τ : X → Bool) : p σ (spinField b τ) = if σ = τ then 1 else 0 := by
    simp only [p, spinField_apply, e]
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  refine ⟨fun φ => ∑ σ, F (spinField b σ) * p σ φ, ∑ σ, |F (spinField b σ)|, ?_, fun φ => ?_, fun τ => ?_⟩
  · exact continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun x _ => by fun_prop)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp σ φ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hp σ φ).2
  · simp [e2]

/-! ### The covariances with the spins -/

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The second moments at zero source are invariant under translations. (From the private lemma of `S15/Poincare/Gradient`, as the next three.) -/
private theorem pairMoment_translate (r : ℝ) (a x y : TorusSite N) :
    pairMoment (torusCutLaw N ε g lam r 0) (x + a) (y + a) = pairMoment (torusCutLaw N ε g lam r 0) x y := by
  have h1 : (torusCutLaw N ε g lam r 0).map (fun φ x => φ (x + a)) = torusCutLaw N ε g lam r 0 := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) 0).trans ?_
    have e : (torusMatrix N ε lam (torusCutKernel N ε r)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernel N ε r) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hT : Measurable fun (φ : TorusField N) x => φ (x + a) := by fun_prop
  conv_rhs => rw [← h1]
  rw [pairMoment, pairMoment, integral_map hT.aemeasurable (by fun_prop : Continuous fun φ : TorusField N => φ x * φ y).aestronglyMeasurable]

private theorem sum_pairMoment (r : ℝ) (x : TorusSite N) : ∑ y, pairMoment (torusCutLaw N ε g lam r 0) x y = ∑ y, twoPoint (torusCutLaw N ε g lam r 0) y := by
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := pairMoment_translate (ε := ε) (g := g) (lam := lam) r x 0 y
  rw [zero_add] at h
  exact h.trans (twoPoint_eq_pairMoment _ y).symm

/-- A matrix with nonnegative entries is bounded by its row and column sums. -/
private theorem form_le {X : Type*} [Fintype X] {A : X → X → ℝ} {c : ℝ} (h0 : ∀ x y, 0 ≤ A x y) (h1 : ∀ x, ∑ y, A x y ≤ c) (h2 : ∀ y, ∑ x, A x y ≤ c) (v : X → ℝ) :
    ∑ x, ∑ y, A x y * (v x * v y) ≤ c * ∑ x, v x ^ 2 := by
  have a1 : ∑ x, ∑ y, A x y * v x ^ 2 ≤ c * ∑ x, v x ^ 2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg _)
  have a2 : ∑ x, ∑ y, A x y * v y ^ 2 ≤ c * ∑ x, v x ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h2 x) (sq_nonneg _)
  have a3 : 2 * ∑ x, ∑ y, A x y * (v x * v y) ≤ ∑ x, ∑ y, A x y * v x ^ 2 + ∑ x, ∑ y, A x y * v y ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by nlinarith [mul_nonneg (h0 x y) (sq_nonneg (v x - v y))]
  linarith

/-- The covariance with a linear function of the spins. -/
private theorem cov_linear (hg : IsFerroParam g (-lam)) (r : ℝ) (k v : TorusField N) {G : TorusField N → ℝ} (hG : MemLp G 2 (torusCutLaw N ε g lam r k)) :
    cov[fun φ : TorusField N => ∑ x, v x * φ x, G; torusCutLaw N ε g lam r k] = ∑ x, v x * cov[fun φ => φ x, G; torusCutLaw N ε g lam r k] := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam r k) := (FieldCovariance.memLp_apply hg.1 _ _ _ x).const_mul _
  rw [covariance_fun_sum_left hL hG]
  exact Finset.sum_congr rfl fun x _ => covariance_const_mul_left _

/-- `|cov_{r,k}(φ,G)|² ≤ χ_r var_{r,k}(G)` (line 5883). -/
private theorem sum_cov_sq_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (k : TorusField N) {G : TorusField N → ℝ}
    (hG : MemLp G 2 (torusCutLaw N ε g lam r k)) :
    ∑ x, cov[fun φ => φ x, G; torusCutLaw N ε g lam r k] ^ 2 ≤ (∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * Var[G; torusCutLaw N ε g lam r k] := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  set v : TorusField N := fun x => cov[fun φ => φ x, G; torusCutLaw N ε g lam r k] with hv
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam r k) := (FieldCovariance.memLp_apply hg.1 _ _ _ x).const_mul _
  have h1 : Var[fun φ : TorusField N => ∑ x, v x * φ x; torusCutLaw N ε g lam r k] ≤ (∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * ∑ x, v x ^ 2 := by
    have e : Var[fun φ : TorusField N => ∑ x, v x * φ x; torusCutLaw N ε g lam r k] = ∑ x, ∑ y, fieldCov (torusCutLaw N ε g lam r k) x y * (v x * v y) := by
      rw [variance_fun_sum hL]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
      ring
    have h2 (x y : TorusSite N) : fieldCov (torusCutLaw N ε g lam r k) x y ≤ pairMoment (torusCutLaw N ε g lam r 0) x y := by
      rw [← SourceTangent.fieldCov_zero_eq_pairMoment hg]
      exact (SourceTangent.fieldCov_bounds hε.1 hε.2 hg hr k x y).2
    rw [e]
    refine form_le (fun x y => (SourceTangent.fieldCov_bounds hε.1 hε.2 hg hr k x y).1) (fun x => ?_) (fun y => ?_) v
    · exact (Finset.sum_le_sum fun y _ => h2 x y).trans_eq (sum_pairMoment r x)
    · refine (Finset.sum_le_sum fun x _ => h2 x y).trans_eq ?_
      simp only [pairMoment_comm _ _ y]
      exact sum_pairMoment r y
  have h3 := ObsVariance.sq_covariance_le (memLp_finsetSum Finset.univ fun x _ => hL x) hG
  have e : cov[fun φ : TorusField N => ∑ x, v x * φ x, G; torusCutLaw N ε g lam r k] = ∑ x, v x ^ 2 := by
    rw [cov_linear hg r k v hG]
    exact Finset.sum_congr rfl fun x _ => (pow_two _).symm
  rw [e] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right h1 (variance_nonneg G _))
  have h0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hchi : 0 ≤ ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε.1 hε.2 hg hr x
  change ∑ x, v x ^ 2 ≤ _
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hchi (variance_nonneg G _)
  · refine le_of_mul_le_mul_right ?_ h
    linarith

end Torus

/-! ### The claim -/

variable {M : ObsModel}

/-- `K_r^{1/2}` is symmetric. (From the private lemma of `S16/CostDual/Main`.) -/
private theorem smooth_symm (M : ObsModel) (r : ℝ) (v w : M.Fld) : (M.smooth r *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M.smooth r *ᵥ w) := by
  have e : (M.smooth r)ᵀ = M.smooth r := by
    ext x y
    rw [Matrix.transpose_apply, ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, Matrix.circulant_apply, ← neg_sub]
    exact (torusFourier M.N).2.2.2.2.2.1 (fun u => Real.exp (-(r ^ 2 / 2) * u)) _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e]

/-- The claim for a bounded continuous function. -/
private theorem covariance_le_of_continuous (hM : M.IsAdmissible) (hε : 0 < M.ε) (hg : M.g = ⊤) (hθ1 : M.θ ≤ 1) {X c : ℝ} (hc : 0 ≤ c)
    (hX : ∑ x, twoPoint (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x ≤ X) {G : M.Fld → ℝ} (hG : Continuous G) {B : ℝ} (hB : ∀ φ, |G φ| ≤ B)
    (hV : ∀ η, Var[G; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) G) {r : ℝ} (hr : 4 * M.s₀ ≤ r) (h p : M.Fld) :
    ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), G; torusCutLaw M.N M.ε M.g M.lam r h] ^ 2) ≤
      .ofReal (X * c) * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G) := by
  have h₀ := hM.s₀_pos
  have hs : M.s₀ < r := by linarith only [h₀, hr]
  have hr0 : 0 < r := h₀.trans hs
  have hp := hM.param
  have hI : M.ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hM.ε_nonneg, hM.ε_le⟩
  have hlam : M.lam < 0 := neg_pos.1 (hp.2 hg)
  have hb := MeanDeriv.isBase_ofReal hM hs h
  have hP (s : ℝ) (k : M.Fld) : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam s k) := isProbabilityMeasure_ferroLaw hp.1 _ _ _
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal r) h
  have hGL (s : ℝ) (k : M.Fld) : MemLp G 2 (torusCutLaw M.N M.ε M.g M.lam s k) := MemLp.of_bound hG.aestronglyMeasurable B (.of_forall hB)
  have hGp : HasPolyGrowth G := ⟨B, 0, fun φ => by simpa using hB φ⟩
  have hD (s : ℝ) (hs : 0 < s) := meanSourceDerivative (TorusSite M.N) M.g (-M.lam) _ hp (ObsEnergy.isFerromagnetic_torusMatrix_cut (N := M.N) hI M.lam hs).1 G hG hGp
  have hchi : 0 ≤ ∑ x, twoPoint (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hI.1 hI.2 hp h₀ x
  have hX0 : 0 ≤ X := hchi.trans hX
  -- the function `u` of the observation
  let u : M.Fld → ℝ := fun η => ∫ φ, G φ ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η
  have hu1 : ContDiff ℝ 1 u := (hD M.s₀ h₀).1
  have hu2 (η : M.Fld) (x : TorusSite M.N) : spinGradient u η x = cov[fun φ => φ x, G; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] := ((hD M.s₀ h₀).2 η).2 x
  have hgr (η : M.Fld) : ∑ x, spinGradient u η x ^ 2 ≤ X * Var[G; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] := by
    simp only [hu2]
    exact (sum_cov_sq_le hI hp h₀ η (hGL _ η)).trans (mul_le_mul_of_nonneg_right hX (variance_nonneg _ _))
  have hVB (η : M.Fld) : Var[G; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ B ^ 2 := by
    refine (variance_le_expectation_sq hG.aestronglyMeasurable).trans ?_
    have h1 : ∫ φ, G φ ^ 2 ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η ≤ ∫ _, B ^ 2 ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η :=
      integral_mono (hGL _ η).integrable_sq (integrable_const _) fun φ => sq_le_sq' (abs_le.1 (hB φ)).1 (abs_le.1 (hB φ)).2
    simpa using h1
  have huL : MemLp u 2 (M.etaLaw (.ofReal r) h) := by
    refine MemLp.of_bound hu1.continuous.aestronglyMeasurable B (.of_forall fun η => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := torusCutLaw M.N M.ε M.g M.lam M.s₀ η) (f := G) (C := B) (.of_forall hB)
    simpa using h1
  have hgc (x : TorusSite M.N) : Continuous fun η => spinGradient u η x := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgL (x : TorusSite M.N) : MemLp (fun η => spinGradient u η x) 2 (M.etaLaw (.ofReal r) h) := by
    refine MemLp.of_bound (hgc x).aestronglyMeasurable (√(X * B ^ 2)) (.of_forall fun η => Real.abs_le_sqrt ?_)
    refine (Finset.single_le_sum (f := fun x => spinGradient u η x ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)).trans ?_
    exact (hgr η).trans (mul_le_mul_of_nonneg_left (hVB η) hX0)
  have hgrad := smoothInFormDomain M hM (.ofReal r) h hb u hu1 huL hgL
  -- the energy of `u`
  obtain ⟨hHi, hHle⟩ : Integrable (fun η => heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) G) (M.etaLaw (.ofReal r) h) ∧
      ∫ η, heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) G ∂M.etaLaw (.ofReal r) h ≤ heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G := by
    have h1 := heatBathResponseConditioning M.ε ⟨hε, hM.ε_le⟩ M.lam M.N hlam M.s₀ (.ofReal r) h h₀ hb.lt hb.chain G hG.measurable
    rw [ObsLaws.cutLawTop_ofReal hr0, ← hg] at h1
    exact h1
  have hE : M.energy (.ofReal r) h (fun η => M.θ • spinGradient u η) (fun η => M.θ • spinGradient u η) ≤ X * c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G := by
    have hθ := ObsForm.θ_pos hM
    have h1 (η : M.Fld) : (M.θ • spinGradient u η) ⬝ᵥ (M.mobility (.ofReal r) *ᵥ (M.θ • spinGradient u η)) ≤ X * c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) G := by
      refine (ObsForm.mobility_form_le hM hb _).trans ?_
      have h2 : (M.θ • spinGradient u η) ⬝ᵥ (M.θ • spinGradient u η) = M.θ ^ 2 * ∑ x, spinGradient u η x ^ 2 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two]
        simp only [dotProduct, pow_two]
      rw [h2]
      refine (mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => sq_nonneg _) (pow_le_one₀ hθ.le hθ1)).trans ((hgr η).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hV η) hX0
    refine (integral_mono (gradientUnique M hM (.ofReal r) h hb _ _ _ _ hgrad hgrad).2.2.1 (hHi.const_mul _) h1).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hHle (mul_nonneg hX0 hc)
  -- the derivative of the mean of `u`
  have hmg : M.meanGrad (.ofReal r) u h = fun x => cov[fun φ => φ x, G; torusCutLaw M.N M.ε M.g M.lam r h] := by
    have e : (fun k => ∫ η, u η ∂M.etaLaw (.ofReal r) k) = fun k => ∫ φ, G φ ∂torusCutLaw M.N M.ε M.g M.lam r k :=
      funext fun k => (Poincare.integral_condMean hI.1 hI.2 hp.1 h₀ hs.le k ((hGL r k).integrable one_le_two)).2
    funext x
    rw [ObsModel.meanGrad, e]
    exact ((hD r hr0).2 h).2 x
  set m := M.meanGrad (.ofReal r) u h with hm
  have hς (x : TorusSite M.N) : 0 < M.size r x h := one_pos.trans_le (one_le_obsSize hr0.le x h)
  have hcov : cov[fieldPairing (M.smooth r *ᵥ p), G; torusCutLaw M.N M.ε M.g M.lam r h] = ∑ x, p x * (M.smooth r *ᵥ m) x := by
    have e : (fieldPairing (M.smooth r *ᵥ p) : M.Fld → ℝ) = fun φ => ∑ x, (M.smooth r *ᵥ p) x * φ x := funext fun φ => by rw [fieldPairing, tsum_fintype]
    rw [e, cov_linear hp r h _ (hGL r h)]
    refine Eq.trans ?_ (smooth_symm M r p m)
    rw [hmg]
    rfl
  have hCS : cov[fieldPairing (M.smooth r *ᵥ p), G; torusCutLaw M.N M.ε M.g M.lam r h] ^ 2 ≤ M.sizeNormSq r h p * ∑ x, (M.smooth r *ᵥ m) x ^ 2 / M.size r x h := by
    rw [hcov, ObsModel.sizeNormSq]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hς x).le (sq_nonneg _)) (fun x _ => div_nonneg (sq_nonneg _) (hς x).le) fun x _ => ?_
    have := (hς x).ne'
    refine le_of_eq ?_
    field_simp
  have hN : 0 ≤ M.sizeNormSq r h p := Finset.sum_nonneg fun x _ => mul_nonneg (hς x).le (sq_nonneg _)
  have hrα : 0 ≤ r ^ (2 * M.α) := Real.rpow_nonneg hr0.le _
  have hdual := costDual M hM r h hr u _ hgrad
  calc ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), G; torusCutLaw M.N M.ε M.g M.lam r h] ^ 2)
      ≤ .ofReal (M.sizeNormSq r h p) * .ofReal (∑ x, (M.smooth r *ᵥ m) x ^ 2 / M.size r x h) := by
        rw [← ENNReal.ofReal_mul hN]
        exact ENNReal.ofReal_le_ofReal hCS
    _ ≤ .ofReal (M.sizeNormSq r h p) * (M.cost r * .ofReal (r ^ (2 * M.α) * (X * c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G))) := by
        gcongr
        refine hdual.trans ?_
        gcongr
    _ = _ := by
        rw [show r ^ (2 * M.α) * (X * c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G) = X * c * (r ^ (2 * M.α) * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G) by ring,
          show r ^ (2 * M.α) * M.sizeNormSq r h p * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G =
            M.sizeNormSq r h p * (r ^ (2 * M.α) * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G) by ring,
          ENNReal.ofReal_mul (mul_nonneg hX0 hc), ENNReal.ofReal_mul hN]
        ring

/-- **Lemma A.3(ii)** with the constants `X ≥ χ_{s₀}` and `c`, if `var_{s₀,η}(F) ≤ c 𝓗_{s₀,η}(F)` for all `η` and `F`. -/
theorem covariance_le (hM : M.IsAdmissible) (hε : 0 < M.ε) (hg : M.g = ⊤) (hθ1 : M.θ ≤ 1) {X c : ℝ} (hc : 0 ≤ c)
    (hX : ∑ x, twoPoint (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x ≤ X)
    (hV : ∀ (η : M.Fld) (F : M.Fld → ℝ), Measurable F → Var[F; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ c * heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) F)
    {r : ℝ} (hr : 4 * M.s₀ ≤ r) (h p : M.Fld) {F : M.Fld → ℝ} (hF : Measurable F) :
    ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F; torusCutLaw M.N M.ε M.g M.lam r h] ^ 2) ≤
      .ofReal (X * c) * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) F) := by
  have hb : 0 < -M.lam := hM.param.2 hg
  have hr0 : 0 < r := by linarith [hM.s₀_pos]
  obtain ⟨G, B, hG, hB, e⟩ := exists_continuous hb F
  have hJ := (ObsEnergy.isFerromagnetic_torusMatrix_cut (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam hr0).1
  have hae : G =ᵐ[torusCutLaw M.N M.ε M.g M.lam r h] F := by
    rw [torusCutLaw, torusLaw, hg]
    exact (ae_law_iff _ _ hb).2 e
  have e1 : cov[fieldPairing (M.smooth r *ᵥ p), F; torusCutLaw M.N M.ε M.g M.lam r h] = cov[fieldPairing (M.smooth r *ᵥ p), G; torusCutLaw M.N M.ε M.g M.lam r h] := by
    rw [covariance, covariance, integral_congr_ae hae]
    refine integral_congr_ae ?_
    filter_upwards [hae] with φ h1
    rw [h1]
  have e2 : heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) F = heatBathForm (torusCutLaw M.N M.ε M.g M.lam r h) G := by
    rw [torusCutLaw, torusLaw, hg, heatBathForm_eq hb hJ h hF, heatBathForm_eq hb hJ h hG.measurable]
    simp only [e]
  rw [e1, e2]
  exact covariance_le_of_continuous hM hε hg hθ1 hc hX hG hB (fun η => hV η G hG.measurable) hr h p

end Phi44Eps.Proofs.ToIsing
