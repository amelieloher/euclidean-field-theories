module

public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.Dependence.Kernel
import Phi44Eps.Proofs.S16.Dependence.RowAverage
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Fast.Main
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Fourth
import Phi44Eps.Proofs.S16.Noise.Weights
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S17.TestVectors.Layers
import Phi44Eps.Proofs.S17.TestVectors.Scalars
import Phi44Eps.Proofs.S17.TestVectors.Settings
import Phi44Eps.Proofs.S9.Tangent.Moment

/-!
# Lemma 17.2, Test vectors

Paper `paper/phi44eps.tex`, `l.junc.test`, lines 6908–6952. The target is `testVectors`. The estimate `lintegral_testForm_le` bounds the mean of one form by `ℳ(u)²`; the response, the square of `v` and the variances of
the layers are bounded by this form (`S17/TestVectors/Layers`), and `σ_i` by the variance of the layer `i - 1` (Lemma 16.6). If `ℳ(u) = ∞`, every bound is trivial, because the factors on the right are positive.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace TestVector

open NoiseLayer

variable {M : ObsModel}

/-- The mean size at a shorter length (Lemma 16.2(i), `m = 1`). -/
private theorem sizeBound : ForObsSettings fun _ C M _ Rmax => M.IsAdmissible → SizeBound C M Rmax := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeMoments 1 fun c₁ C M _ Rmax H hM ρ s hρ hρs hs k x => ?_
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hb : M.IsSizedBase Rmax (.ofReal s) k := ⟨⟨ObsResponse.isBase_ofReal hM (by linarith) k, ENNReal.ofReal_le_ofReal (hρ.trans hρs)⟩, Or.inl (ENNReal.ofReal_le_ofReal hs)⟩
  have h1 := H (.ofReal s) k hb ρ (by linarith) (ENNReal.ofReal_le_ofReal hρs) (hρs.trans hs) x 1 zero_le_one
  simpa only [Real.rpow_one, ENNReal.toReal_ofReal hs0.le] using h1

/-- The supremum of the row sums (e.obs.gammabound). -/
private theorem rowResponse_le {c₁ C : ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (hC : 0 ≤ C) {ρ κ : ℝ} (hρ : 1 ≤ ρ) {k : M.Fld}
    (h : ∀ x y, M.smoothResponse ρ k κ x y ∈ Set.Icc 0 (C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y))) (x : TorusSite M.N) : M.rowResponse ρ k κ x ≤ C * (512 * (6 / c₁) ^ 3) * ρ ^ M.α := by
  have hρ0 : 0 < ρ := by linarith
  have h1 := Dependence.sum_decayWeight_le (N := M.N) hc (by linarith) hρ x
  calc M.rowResponse ρ k κ x ≤ ∑ y, C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y) := Finset.sum_le_sum fun y _ => (h x y).2
    _ = C * ρ ^ (M.α - 3) * ∑ y, decayWeight c₁ ρ (x - y) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ρ ^ (M.α - 3) * (512 * (6 / c₁) ^ 3 * ρ ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * (512 * (6 / c₁) ^ 3) * (ρ ^ (M.α - 3) * ρ ^ (3 : ℝ)) := by
      rw [show (ρ : ℝ) ^ (3 : ℝ) = ρ ^ 3 by exact_mod_cast Real.rpow_natCast ρ 3]
      ring
    _ = _ := by rw [← Real.rpow_add hρ0, sub_add_cancel]

/-- The bound of `(d σ²)^{1/2}` from those of `d V` and `d Z`, where `σ² ≤ C V^{1/2} Z^{1/2}` (line 6956). -/
private theorem sigma_le {d S C V Z P : ℝ≥0∞} {m : ℝ} (hm : 0 ≤ m) (h : S ≤ C * V ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ)) (hV : d * V ≤ .ofReal m * P) (hZ : d * Z ≤ P) :
    (d * S) ^ (1 / 2 : ℝ) ≤ C ^ (1 / 2 : ℝ) * .ofReal (m ^ (1 / 4 : ℝ)) * P ^ (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by rw [← sq, half_sq]
  have h1 : d * S ≤ C * .ofReal (m ^ (1 / 2 : ℝ)) * P := by
    calc d * S ≤ d * (C * V ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ)) := by gcongr
      _ = C * ((d * V) ^ (1 / 2 : ℝ) * (d * Z) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.mul_rpow_of_nonneg _ _ h2]
        nth_rewrite 1 [← e d]
        ring
      _ ≤ C * ((.ofReal m * P) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h2, mul_assoc (_ ^ _), e, ENNReal.ofReal_rpow_of_nonneg hm h2, mul_assoc]
  refine (ENNReal.rpow_le_rpow h1 h2).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hm _) h2, ← Real.rpow_mul hm]
  norm_num

private theorem rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h hp]
  · have := Real.rpow_le_rpow_of_exponent_le h hp1
    rw [Real.rpow_one] at this
    linarith

end TestVector

open TestVector NoiseLayer

/-- **Lemma 17.2, Test vectors** (`Phi44Eps.TestVectors.Stmt`, line 6908). -/
theorem testVectors : Phi44Eps.TestVectors.Stmt := by
  refine forJunctionSettings_of sizeBound responseRowAverage responseDependenceKernel fastPartShort noiseTermWeights ?_
  intro c₁ C₁ C₂ C₃ C₄ C₅ hc hc1 hC₁ hC₂ hC₃ hC₄ hC₅
  set A₃ : ℝ := C₃ * (512 * (6 / c₁) ^ 3) with hA₃
  have hA₃0 : 0 < A₃ := by positivity
  set D₀ : ℝ := (2 + 2 * C₁ + C₂) * heatConst with hD₀
  have hD₀0 : 0 < D₀ := mul_pos (by positivity) heatConst_pos
  set E : ℝ := 1 + A₃ + C₄ with hE
  have hE1 : 1 ≤ E := by linarith
  set F : ℝ := (1 + C₅) * (2 * E) * (1 + D₀) with hF
  have hF0 : 0 < F := by positivity
  have hED : 0 < E * D₀ := by positivity
  refine ⟨E * D₀ + F + (3 * E + 5) + D₀, by positivity, ?_⟩
  intro J M Rmax hM hs₀ hΛ hsize hrow hker hfast hnoise ρ r s R T κ h x₀ hρ hρr hrs hsR hRT hT hρR hκ hℓ hℓρ ℓ t v Msq
  set C : ℝ := E * D₀ + F + (3 * E + 5) + D₀ with hC
  have hC0 : 0 < C := by positivity
  replace hsize := hsize hM
  have h0 := hM.s₀_pos
  have hℓ0 : 0 < ℓ := (by linarith : (0 : ℝ) < 4 * M.s₀).trans_le hℓ
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < R := hρ0.trans hρR
  have hρs := hρr.trans hrs
  have hs0 : 0 < s := hρ0.trans_le hρs
  have hρmax : ρ ≤ Rmax := hρR.le.trans (hRT.trans hT)
  have hα : 3 / 2 ≤ M.α := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_nonneg]
  have hα2 : M.α ≤ 2 := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_le]
  have hα0 : 0 < M.α := by linarith
  have ht : 1 ≤ t := (one_le_div hℓ0).2 hℓρ
  have ht0 : 0 < t := one_pos.trans_le ht
  have hd : 0 ≤ M.d ρ := d_nonneg hM hρ0
  have hd1 : M.d ρ * ρ ^ M.α ≤ 1 := SourceTangent.cutMass_mul_rpow_le hM.ε_nonneg hM.ε_le hρ0
  have hX : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  have hY : 0 < ρ ^ M.α := Real.rpow_pos_of_pos hρ0 _
  -- the vector `u'`, the form and the basic facts for one `u`
  let U : (M.Fld → M.Fld) → M.Fld → M.Fld := fun u => coarseMean M (gapKernel M ρ r) s ρ R h u
  let φ : (M.Fld → M.Fld) → M.Fld → ℝ := fun u k => testForm M ρ κ ℓ x₀ k (U u k)
  have hP {u : M.Fld → M.Fld} (hu : Measurable u) : ∫⁻ k, .ofReal (φ u k) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal D₀ * Msq u :=
    lintegral_testForm_le hM hC₁.le hC₂.le hsize hrow (by linarith) hρ hρr hrs hsR hRT hT hρR hκ hℓ0 hℓρ h x₀ hu
  have hv {u : M.Fld → M.Fld} (hu : Measurable u) (hfin : Msq u < ⊤) : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, v u k = M.smooth ρ *ᵥ U u k := by
    refine testVector_eq hM hρ0 hρs hsR hρR (smooth_eq M ρ r) hu (ne_top_of_le_ne_top hfin.ne (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun y _ => ?_)))
    refine le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right ?_)
    have := size_nonneg hs0.le y k
    have := size_nonneg hs0.le x₀ k
    positivity
  have htest {u : M.Fld → M.Fld} (hu : Measurable u) (hfin : Msq u < ⊤) : M.IsTestVector ρ (.ofReal R) h (v u) := by
    have hm : Measurable (v u) := measurable_testVector r hu
    refine ⟨hm, ⟨(Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp hm).pow_const 2).aestronglyMeasurable, ?_⟩⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun k => sqNorm_nonneg _)]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hP hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
    filter_upwards [hv hu hfin] with k hk
    rw [hk]
    exact ENNReal.ofReal_le_ofReal (sqNorm_le_testForm hM hρ hκ hℓ0 x₀ k _)
  refine ⟨fun u hu => ⟨htest hu, ?_⟩, fun hcost => ?_⟩
  · -- e.junc.response
    rcases eq_or_lt_of_le (le_top : Msq u ≤ ⊤) with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    · calc _ ≤ ∫⁻ k, .ofReal (ℓ ^ M.α) * .ofReal (φ u k) ∂M.obsLaw ρ (.ofReal R) h := by
            refine lintegral_mono_ae ?_
            filter_upwards [hv hu hfin] with k hk
            rw [hk, ← ENNReal.ofReal_mul hX.le]
            exact ENNReal.ofReal_le_ofReal (response_le hM hρ hκ hℓ0 x₀ k _)
        _ = .ofReal (ℓ ^ M.α) * ∫⁻ k, .ofReal (φ u k) ∂M.obsLaw ρ (.ofReal R) h := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ .ofReal (ℓ ^ M.α) * (.ofReal D₀ * Msq u) := by
            gcongr
            exact hP hu
        _ = .ofReal (D₀ * ℓ ^ M.α) * Msq u := by rw [← mul_assoc, ← ENNReal.ofReal_mul hX.le, mul_comm D₀]
        _ ≤ _ := by
            gcongr
            rw [hC]
            linarith
  -- the number `i₁`
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hΛ0 : 0 ≤ J.Λ := by linarith
  refine ⟨⌈(3 * E + 4) * (J.Λ + Real.log t)⌉₊, ?_, fun u hu i hi => ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 * E + 4) * (J.Λ + Real.log t))).le
    have h2 : (3 * E + 5) * (J.Λ + Real.log t) ≤ C * (J.Λ + Real.log t) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
    linarith
  have hiρ (j : ℕ) (hj : 4 * M.s₀ ≤ layerLength ρ j) : 0 < layerLength ρ j / ℓ := div_pos (by linarith) hℓ0
  have hi₁ := Nat.le_ceil ((3 * E + 4) * (J.Λ + Real.log t))
  set i₁ := ⌈(3 * E + 4) * (J.Λ + Real.log t)⌉₊
  rcases eq_or_lt_of_le (le_top : Msq u ≤ ⊤) with htop | hfin
  · have hpos := hiρ i hi
    refine ⟨fun _ => ?_, ?_⟩ <;> rw [htop]
    · rw [ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
  have hvu := hv hu hfin
  have hTv := htest hu hfin
  have hT4 : 4 * M.s₀ ≤ T := hρ.trans (hρR.le.trans hRT)
  -- `d_ρ ℓ^α ≤ t^{-α}`
  have htα : ρ ^ M.α * t ^ (-M.α) = ℓ ^ M.α := by
    rw [Real.rpow_neg ht0.le, Real.div_rpow hρ0.le hℓ0.le]
    field_simp
  have hdℓ : M.d ρ * ℓ ^ M.α ≤ t ^ (-M.α) := by
    rw [← htα, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hd1
  refine ⟨fun hi1 => ?_, ?_⟩
  · -- e.junc.sigma
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : 4 * M.s₀ ≤ layerLength ρ j := hi.trans (layerLength_le hρ0 (Nat.le_succ j))
    have hbase : M.IsLongBase (.ofReal R) h := FastPart.isLongBase hM (hρ.trans hρR.le) h
    have hN := hnoise (.ofReal R) h hbase ρ hρ ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR) hρmax κ hκ (v u) hTv (j + 1) hi x₀ (1 / 2) (by norm_num) (by norm_num) (j + 1)
      (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [Nat.add_sub_cancel] at hN
    simp only [← Real.sqrt_eq_rpow] at hN ⊢
    set τ : ℝ := t ^ (-(M.α / 2)) with hτ
    set m : ℝ := min τ (Real.exp (J.Λ / 2) * t ^ E * (layerLength ρ j / ℓ) ^ (M.α / 4)) with hm
    have hpos := hiρ j hj
    have hm0 : 0 ≤ m := by positivity
    have hdB : M.d ρ * ((1 + A₃) * √(ρ ^ M.α * ℓ ^ M.α)) ≤ E * τ := by
      have e1 : √(ρ ^ M.α * ℓ ^ M.α) = ρ ^ M.α * τ := by
        rw [← htα, show ρ ^ M.α * (ρ ^ M.α * t ^ (-M.α)) = (ρ ^ M.α * τ) ^ 2 by
          rw [mul_pow, hτ, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht0.le, show -(M.α / 2) * ((2 : ℕ) : ℝ) = -M.α by push_cast; ring]
          ring]
        exact Real.sqrt_sq (by positivity)
      rw [e1]
      calc _ = (1 + A₃) * (M.d ρ * ρ ^ M.α) * τ := by ring
        _ ≤ (1 + A₃) * 1 * τ := by gcongr
        _ ≤ E * τ := by
          rw [mul_one]
          gcongr
          linarith
    have hV := d_mul_layerVarMean_le (φ := φ u) (U := U u) (v := v u) (R := .ofReal R) (h := h) (w := fun k => √(M.size ρ x₀ k)) hM hC₄.le (by linarith : C₄ ≤ E) hE1 hfast hΛ0 hκ hT4 hℓ hℓρ hρmax hcost
      (by positivity : 0 ≤ (1 + A₃) * √(ρ ^ M.α * ℓ ^ M.α)) hdB (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)) (fun k => Real.sqrt_nonneg _)
      (hvu.mono fun k hk => ⟨hk, by
        rw [hk]
        exact sqrt_mul_response_le hM hρ hκ hℓ0 x₀ k _ hA₃0.le fun x => rowResponse_le hc hc1 hC₃.le (by linarith) (hker ρ hρ hρmax κ hκ k k).1 x, sqrt_mul_sum_sqrt_size_le hM hρ hκ hℓ0 x₀ k _⟩) hj
    have hZ : .ofReal (M.d ρ) * ∫⁻ k, .ofReal (√(M.size ρ x₀ k) * (ρ ^ M.α * sqNorm (v u k))) ∂M.obsLaw ρ (.ofReal R) h ≤ ∫⁻ k, .ofReal (φ u k) ∂M.obsLaw ρ (.ofReal R) h := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hvu] with k hk
      rw [← ENNReal.ofReal_mul hd]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := sqrt_mul_sqNorm_le hM hρ hκ hℓ0 x₀ k (U u k)
      rw [← hk] at h1
      have h2 : 0 ≤ √(M.size ρ x₀ k) * sqNorm (v u k) := mul_nonneg (Real.sqrt_nonneg _) (sqNorm_nonneg _)
      calc _ = (M.d ρ * ρ ^ M.α) * (√(M.size ρ x₀ k) * sqNorm (v u k)) := by ring
        _ ≤ 1 * (√(M.size ρ x₀ k) * sqNorm (v u k)) := mul_le_mul_of_nonneg_right hd1 h2
        _ ≤ _ := by
          rw [one_mul]
          exact h1
    have hS := sigma_le (m := E * m) (by positivity) hN hV hZ
    refine hS.trans ?_
    have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hPr := ENNReal.rpow_le_rpow (hP hu) h2
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.ofReal_rpow_of_nonneg hD₀0.le h2] at hPr
    rw [ENNReal.ofReal_rpow_of_nonneg hC₅.le h2, ← ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right hPr _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have key := min_rpow_le (i := ((j + 1 : ℕ) : ℝ)) hα hα2 ht hΛ0 (by linarith : 0 ≤ E) hi₁
    have e2 : t * Real.exp (-(((j + 1 : ℕ) : ℝ) - 1)) = layerLength ρ j / ℓ := by
      rw [layerLength]
      push_cast
      rw [add_sub_cancel_right]
      simp only [t]
      ring
    rw [e2] at key
    change m ^ (1 / 4 : ℝ) ≤ _ at key
    set Z : ℝ := t ^ (-(M.α / 8)) * Real.exp (-(M.α * max (((j + 1 : ℕ) : ℝ) - i₁) 0 / 16)) with hZdef
    have hZ0 : 0 ≤ Z := by positivity
    have a1 : C₅ ^ (1 / 2 : ℝ) ≤ 1 + C₅ := rpow_le_one_add hC₅.le h2 (by norm_num)
    have a2 : D₀ ^ (1 / 2 : ℝ) ≤ 1 + D₀ := rpow_le_one_add hD₀0.le h2 (by norm_num)
    have a3 : E ^ (1 / 4 : ℝ) ≤ E := by
      have := Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have a4 : (E * m) ^ (1 / 4 : ℝ) ≤ E * (2 * Z) := by
      rw [Real.mul_rpow (by positivity) hm0]
      exact mul_le_mul a3 key (by positivity) (by positivity)
    calc _ ≤ (1 + C₅) * (E * (2 * Z)) * (1 + D₀) := mul_le_mul (mul_le_mul a1 a4 (by positivity) (by positivity)) a2 (by positivity) (by positivity)
      _ = F * Z := by rw [hF]; ring
      _ ≤ C * Z := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hZ0
      _ = _ := by rw [hZdef, mul_assoc]
  · -- e.junc.theta
    have hpos := hiρ i hi
    have hV := d_mul_layerVarMean_le (φ := φ u) (U := U u) (v := v u) (R := .ofReal R) (h := h) (w := fun _ => 1) (τ := t ^ (-M.α)) hM hC₄.le (by linarith : C₄ ≤ E) hE1 hfast hΛ0 hκ hT4 hℓ hℓρ hρmax hcost
      hX.le (hdℓ.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) hE1)) (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)) (fun k => zero_le_one)
      (hvu.mono fun k hk => ⟨hk, by
        rw [hk, one_mul]
        exact response_le hM hρ hκ hℓ0 x₀ k _, by
        rw [one_mul]
        exact sum_sqrt_size_le hM hρ hκ hℓ0 x₀ k _⟩) hi
    refine hV.trans ((mul_le_mul_right (hP hu) _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hEC : E ≤ C := by rw [hC]; linarith
    have h3 : t ^ E ≤ t ^ C := Real.rpow_le_rpow_of_exponent_le ht hEC
    have h4 : min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4)) ≤ min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4)) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (by positivity))
    change E * min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4)) * D₀ ≤ _
    rw [mul_right_comm]
    exact mul_le_mul (by rw [hC]; linarith) h4 (by positivity) hC0.le

end Phi44Eps.Proofs
