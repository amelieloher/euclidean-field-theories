module

public import SigmaModel.Proofs.Exp.IntegralBase.ProductJets
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The three exponent powers in SelectionIntegralBase, L1655–L1660. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set

private theorem complex_remainder : ∃ F : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ z, NormedSpace.exp z - 1 - z - z ^ 2 / 2 = z ^ 3 * F z := by
  have he : AnalyticAt ℂ Complex.exp 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_analytic 0
  obtain ⟨F, hF, heq⟩ := he.exists_eq_sum_add_pow_mul 3
  have hd (i : ℕ) : iteratedDeriv i Complex.exp 0 = 1 := by
    simpa using congrFun (iteratedDeriv_cexp_const_mul i 1) 0
  have he' (z : ℂ) : NormedSpace.exp z - 1 - z - z ^ 2 / 2 = z ^ 3 * F z := by
    have h := heq z
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd, smul_eq_mul, mul_one,
      Nat.factorial_succ, Nat.factorial_zero,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
    rw [← Complex.exp_eq_exp_ℂ]
    linear_combination h
  refine ⟨F, contDiff_iff_contDiffAt.mpr fun z => ?_, he'⟩
  by_cases hz : z = 0
  · subst z
    exact (hF.restrictScalars (𝕜 := ℝ)).contDiffAt
  · have heq' : F =ᶠ[nhds z] fun w => (NormedSpace.exp w - 1 - w - w ^ 2 / 2) / w ^ 3 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [he', mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
    have hnum : AnalyticAt ℂ (fun w => NormedSpace.exp w - 1 - w - w ^ 2 / 2) z := by
      exact (((NormedSpace.exp_analytic z).sub analyticAt_const).sub analyticAt_id).sub
        ((analyticAt_id.pow 2).div analyticAt_const (by norm_num))
    have hdiv := hnum.div (analyticAt_id.pow 3) (pow_ne_zero _ hz)
    exact ((hdiv.restrictScalars (𝕜 := ℝ)).contDiffAt).congr_of_eventuallyEq heq'

private noncomputable def toComplexRingHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun := RCLike.map 𝕜 ℂ
  map_one' := by simp [RCLike.map_apply]
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    simp only [RCLike.map_apply, RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_sub,
      RCLike.ofReal_mul, RCLike.ofReal_add]
    simp only [show (RCLike.I : ℂ) = Complex.I from rfl]
    ring_nf
    rw [Complex.I_sq]
    ring

private noncomputable def toComplexLI (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →ₗᵢ[ℝ] ℂ where
  toLinearMap := (RCLike.map 𝕜 ℂ).toLinearMap
  norm_map' := RCLike.norm_to_complex

private theorem map_powerPart {𝕜 : Type} [RCLike 𝕜] (p : Fin 3) (z : 𝕜) :
    RCLike.map 𝕜 ℂ (StepOn.powerPart p z) = StepOn.powerPart p (RCLike.map 𝕜 ℂ z) := by
  let L := toComplexRingHom 𝕜
  have hc : Continuous L := (RCLike.map 𝕜 ℂ).continuous
  change L (StepOn.powerPart p z) = StepOn.powerPart p (L z)
  fin_cases p <;> simp [StepOn.powerPart, NormedSpace.map_exp L hc,
    show L 2 = 2 by exact map_ofNat L 2]

private theorem factor_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → ℂ} {f : E → ℂ} {r : ℕ} {x : E} {w d C : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ContDiffAt ℝ r f x)
    (_hw : 0 ≤ w) (hw' : w ≤ 1) (_hd : 0 ≤ d) (_hC : 1 ≤ C)
    (hD : ∀ i ≤ r, ‖iteratedFDeriv ℝ i f x‖ ≤ w * d ^ i)
    (hC' : ∀ i ≤ r, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ i F z‖ ≤ C) :
    ContDiffAt ℝ r (F ∘ f) x ∧
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (F ∘ f) x‖ ≤ r.factorial * C * d ^ j := by
  have H := (hF.of_le (show (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp))
  refine ⟨H.contDiffAt.comp x hf, fun j hj => ?_⟩
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp hs
  have hfx : ‖f x‖ ≤ 1 := by
    have h := hD 0 (Nat.zero_le r)
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
    exact h.trans hw'
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have h := norm_iteratedFDerivWithin_comp_le H.contDiffOn (hfs.mono hu)
    hj' uniqueDiffOn_univ huo.uniqueDiffOn (mapsTo_univ _ _) hxu
    (C := C) (D := d) (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact hC' i (hi.trans hj) (f x) hfx)
    (fun i _ hi => by
      rw [iteratedFDerivWithin_of_isOpen i huo hxu]
      exact (hD i (hi.trans hj)).trans (mul_le_of_le_one_left (by positivity) hw'))
  rw [iteratedFDerivWithin_of_isOpen j huo hxu] at h
  refine h.trans ?_
  gcongr

private theorem complex_factor_bound (r : ℕ) :
    ∃ F : ℂ → ℂ, ∃ C : ℝ, 1 ≤ C ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ z, NormedSpace.exp z - 1 - z - z ^ 2 / 2 = z ^ 3 * F z) ∧
      ∀ j ≤ r, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ j F z‖ ≤ C := by
  obtain ⟨F, hF, hfactor⟩ := complex_remainder
  have h : ∀ j : ℕ, ∃ b : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ j F z‖ ≤ b := by
    intro j
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuousOn
    exact ⟨b, fun z hz => hb z (by simpa using hz)⟩
  choose b hb using h
  let C := 1 + ∑ j ∈ Finset.range (r + 1), |b j|
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨F, C, hC, hF, hfactor, ?_⟩
  intro j hj z hz
  refine (hb j z hz).trans ((le_abs_self _).trans ?_)
  have hs : j ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
  dsimp [C]
  exact (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) hs).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Derivatives of the linear, quadratic and cubic-remainder power parts, with the appropriate
power of the bound on the exponent. -/
theorem power_part_bound (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C * w ^ (p.val + 1)) * (4 * d) ^ j := by
  obtain ⟨F, C₀, hC₀, hF, hfactor, hbound⟩ := complex_factor_bound r
  let C := (r.factorial : ℝ) * C₀
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hC₀
  refine ⟨C, hC, ?_⟩
  intro 𝕜 E _ _ _ f x p w d hw hw' hd hf hb
  have hsmooth : ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x := by
    fin_cases p
    · simpa [StepOn.powerPart, Function.comp_def] using hf
    · simpa [StepOn.powerPart, Function.comp_def] using (hf.pow 2).div_const (2 : 𝕜)
    · simp only [StepOn.powerPart, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Function.comp_def]
      exact (((NormedSpace.exp_analytic (𝕂 := ℝ) (f x)).contDiffAt.comp x hf).sub
          contDiffAt_const).sub hf |>.sub ((hf.pow 2).div_const (2 : 𝕜))
  refine ⟨hsmooth, fun j hj => ?_⟩
  let L := toComplexLI 𝕜
  let f' := L ∘ f
  have hf' : ContDiffAt ℝ r f' x := L.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have hb' : ∀ i ≤ r, ‖iteratedFDeriv ℝ i f' x‖ ≤ w * d ^ i := by
    intro i hi
    rw [show f' = L.toContinuousLinearMap ∘ f from rfl,
      L.toContinuousLinearMap.iteratedFDeriv_comp_left hf (by exact_mod_cast hi),
      L.norm_compContinuousMultilinearMap]
    exact hb i hi
  have he : L ∘ (StepOn.powerPart p ∘ f) = StepOn.powerPart p ∘ f' := by
    funext z
    exact map_powerPart p (f z)
  have hn : ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ =
      ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f') x‖ := by
    rw [← he, show L ∘ (StepOn.powerPart p ∘ f) =
      L.toContinuousLinearMap ∘ (StepOn.powerPart p ∘ f) from rfl,
      L.toContinuousLinearMap.iteratedFDeriv_comp_left hsmooth (by exact_mod_cast hj),
      L.norm_compContinuousMultilinearMap]
  rw [hn]
  fin_cases p
  · simp only [StepOn.powerPart, Function.comp_def, zero_add, pow_one]
    exact (hb' j hj).trans (mul_le_mul (le_mul_of_one_le_left hw hC)
      (pow_le_pow_left₀ hd (by linarith) _) (by positivity) (by positivity))
  · change ‖iteratedFDeriv ℝ j (StepOn.powerPart 1 ∘ f') x‖ ≤ C * w ^ 2 * (4 * d) ^ j
    have hp := product_deriv_bound (f := fun _ : Fin 2 => f') (a := fun _ => w)
      (c := fun _ => d) Finset.univ (fun _ _ => hw) (fun _ _ => hd)
      (fun _ _ => hf') (fun _ _ => hb')
    have hpow : (fun z => ∏ _i : Fin 2, f' z) = fun z => f' z ^ 2 := by ext z; simp
    rw [hpow] at hp
    have hb2 := hp.2 j hj
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hb2
    have heq : StepOn.powerPart 1 ∘ f' = fun z => (2 : ℂ)⁻¹ • (f' z ^ 2) := by
      funext z
      simp [StepOn.powerPart, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    -- Use the real scalar 1/2 in the constant multiple.
    have heq' : (fun z => (2 : ℂ)⁻¹ • (f' z ^ 2)) =
        fun z => (2 : ℝ)⁻¹ • (f' z ^ 2) := by
      funext z
      simp [Complex.real_smul, smul_eq_mul]
    rw [heq']
    have heq'' : iteratedFDeriv ℝ j (fun z => (2 : ℝ)⁻¹ • (f' z ^ 2)) x =
        (2 : ℝ)⁻¹ • iteratedFDeriv ℝ j (fun z => f' z ^ 2) x :=
      iteratedFDeriv_const_smul_apply' (hp.1.of_le (by exact_mod_cast hj))
    rw [heq'', norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hb2.trans ?_)
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hC)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
  · change ‖iteratedFDeriv ℝ j (StepOn.powerPart 2 ∘ f') x‖ ≤ C * w ^ 3 * (4 * d) ^ j
    obtain ⟨hfF, hbF⟩ := factor_comp_bound hF hf' hw hw' hd hC₀ hb' hbound
    let g : Fin 4 → E → ℂ := fun i => if i = 3 then F ∘ f' else f'
    let a : Fin 4 → ℝ := fun i => if i = 3 then C else w
    have hp := product_deriv_bound (f := g) (a := a) (c := fun _ => d) Finset.univ
      (fun i _ => by simp only [a]; split <;> positivity)
      (fun _ _ => hd)
      (fun i _ => by simp only [g]; split <;> assumption)
      (fun i _ k hk => by
        simp only [g, a]
        split
        · exact hbF k hk
        · exact hb' k hk)
    have hprod : (fun z => ∏ i : Fin 4, g i z) = StepOn.powerPart 2 ∘ f' := by
      funext z
      simp [g, Fin.prod_univ_succ, StepOn.powerPart, Function.comp_def]
      linear_combination -(hfactor (f' z))
    rw [← hprod]
    refine (hp.2 j hj).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have ha : (∏ i : Fin 4, a i) = C * w ^ 3 := by
      simp only [Fin.prod_univ_succ, a]
      norm_num
      ring
    rw [ha]

end SigmaModel.IntegralBase

