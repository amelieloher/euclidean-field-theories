module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Partial
public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Flow.KernelBound.ExpJet
import KPZ.Proofs.Foundations.Flow.KernelBound.SmoothKernel
public import KPZ.Proofs.Foundations.Flow.Primitive.Profiles
import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Profile.Smoothness
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Flow.SmoothVersion
import KPZ.Proofs.Foundations.Flow.RegularDeriv

/-!
# Uniform Gaussian exponential bounds for the short-time bridge mixture

Translation of both endpoints leaves the free heat density unchanged.
The noise profiles along the translation have derivatives of order
`√(t - s)` in the noise Hilbert space. After division by this scale,
the existing smooth-version estimate controls their exponentials on a box.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.FlowExistence

open KernelProof

variable {l : ℝ≥0∞}

/-- An exponential noise field has an integrable spatial supremum on a box, uniformly over
test families whose first two coordinate jets have bounded Hilbert norm. -/
public theorem exists_lintegral_sup_exp_eval (L B : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ (g : (Fin 2 → ℝ) → NoiseSpace l), ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ α : List (Fin 2), α.length ≤ 2 → ∀ z, ‖coordinateDeriv α g z‖ ≤ B) →
      ∀ z : ℕ → Fin 2 → ℝ, (∀ n, z n ∈ Icc 0 (fun _ => L)) →
      ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (Real.exp (ξ (g (z n)) ω))) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨A, hA, hAmom⟩ := exists_expJetBound_moment (l := l) 2 2 1 B
  obtain ⟨D, hD⟩ := smoothVersion 2 0 1 L le_rfl hL
  refine ⟨D * A, ?_⟩
  intro Ω _ P _ ξ hξ g hg hgb z hzb
  let G (ω : Ω) (x : Fin 2 → ℝ) := ξ (g x) ω
  let F (p : (Fin 2 → ℝ) × Ω) := Real.exp (G p.2 p.1)
  have hFm : Measurable F :=
    (hξ.measurable_uncurry.comp ((hg.continuous.measurable.comp measurable_fst).prodMk measurable_snd)).exp
  let K (α : List (Fin 2)) (x : Fin 2 → ℝ) (ω : Ω) := jetField F α (x, ω)
  have hs : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (G ω) :=
    (regularDeriv l Ω P ξ hξ 2 g hg).mono fun _ he => he.1
  have he := ae_coordinateDeriv_noise hξ regularDeriv hg
  have hdecay (α : List (Fin 2)) (hα : α.length ≤ 2) (x : Fin 2 → ℝ) :
      ∫⁻ ω, ENNReal.ofReal (|K α x ω| ^ (1 : ℝ)) ∂P ≤ ENNReal.ofReal (A ^ (1 : ℝ)) := by
    refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (expJetBound 2 g ξ x ω ^ (1 : ℕ))) ?_).trans ?_
    · filter_upwards [hs, he] with ω hω hder
      rw [Real.rpow_one, pow_one]
      apply ENNReal.ofReal_le_ofReal
      rw [show K α x ω = jetField F α (x, ω) from rfl, jetField_eq _ _ hω.exp,
        ← Real.norm_eq_abs, coordinateDeriv_eq_iteratedFDeriv α hω.exp]
      refine (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le (b := 1) _ ?_).trans ?_
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
        intro i
        rw [Pi.norm_single, norm_one]
      · rw [one_pow, mul_one]
        exact norm_iteratedFDeriv_exp_noise_le 2 hω ω x (fun β => hder β x) _ hα
    · rw [Real.rpow_one]
      exact hAmom ξ hξ.toIsWhiteNoise g x (fun β hβ => hgb β hβ x)
  obtain ⟨U, _, hU, _, hUm⟩ := hD Ω P K A hA (measurable_jetField hFm)
    (fun α hα => hdecay α (by simpa only [zero_add] using hα)) (fun α _ i x r =>
      hs.mono fun ω hω => jetField_increment F ω hω.exp α i x r)
  refine (lintegral_mono_ae (g := fun ω =>
    (⨆ x ∈ Icc 0 (fun _ => L), ⨆ i ∈ Finset.range (0 + 1), ‖iteratedFDeriv ℝ i (U ω) x‖ₑ) ^ (1 : ℝ)) ?_).trans ?_
  · filter_upwards [ae_all_iff.2 (fun n => hU (z n))] with ω hω
    rw [ENNReal.rpow_one]
    apply iSup_le
    intro n
    have hu : U ω (z n) = Real.exp (ξ (g (z n)) ω) := by
      exact hω n
    have heq : ENNReal.ofReal (Real.exp (ξ (g (z n)) ω)) =
        ‖iteratedFDeriv ℝ 0 (U ω) (z n)‖ₑ := by
      rw [← ofReal_norm, norm_iteratedFDeriv_zero, hu, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [heq]
    exact le_iSup_of_le (z n) (le_iSup_of_le (hzb n)
      (le_iSup_of_le (0 : ℕ) (le_iSup_of_le (Finset.mem_range.mpr Nat.zero_lt_one) le_rfl)))
  · simpa only [Real.rpow_one] using hUm

private theorem abs_exp_sub_one_le_exp (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have H := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Complex.norm_real] at H
  exact_mod_cast H

private theorem abs_weight_sub_one_le {scale : ℝ} (hscale : 0 ≤ scale) (hscale₁ : scale ≤ 1) (c X : ℝ) :
    |Real.exp (scale * (X / 2) - c * scale ^ 2 / 2) - 1| ≤
      scale * Real.exp |c| * (Real.exp X + Real.exp (-X)) := by
  let z := scale * (X / 2) - c * scale ^ 2 / 2
  have ha : |z| ≤ scale * ((|X| + |c|) / 2) := by
    have H := abs_sub (scale * (X / 2)) (c * scale ^ 2 / 2)
    rw [abs_mul, abs_div, abs_of_nonneg hscale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_div, abs_mul, abs_of_nonneg (sq_nonneg scale), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at H
    exact H.trans (by nlinarith only [mul_nonneg (abs_nonneg c) (mul_nonneg hscale (sub_nonneg.mpr hscale₁))])
  have ha' : |z| ≤ (|X| + |c|) / 2 :=
    ha.trans (mul_le_of_le_one_left (by positivity) hscale₁)
  have he : |z| * Real.exp |z| ≤ scale * Real.exp (|X| + |c|) := by
    refine (mul_le_mul ha (Real.exp_le_exp.mpr ha') (Real.exp_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((|X| + |c|) / 2)))
      (Real.exp_nonneg ((|X| + |c|) / 2))
    have he : Real.exp ((|X| + |c|) / 2) * Real.exp ((|X| + |c|) / 2) =
        Real.exp (|X| + |c|) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left h hscale
  refine ((abs_exp_sub_one_le_exp z).trans he).trans ?_
  rw [add_comm |X|, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 X with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

open scoped unitInterval in
/-- Uniform short-time expectation of the largest error in the bridge weights along
a countable family of endpoint translations inside one box. -/
public theorem exists_lintegral_sup_weight_error (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ {s t : ℝ}, s < t → t - s ≤ 1 → ∀ (a : Plane) (b : C(unitInterval, Plane))
      (offset : Fin 2 → ℝ) (z : ℕ → Fin 2 → ℝ), (∀ n, z n ∈ Icc 0 (fun _ => L)) →
      ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
        |weight η d v ξ (Icc s t)
          (bridgePath s t (Primitive.plane (z n - offset) + a) (Primitive.plane (z n - offset)) b) ω - 1|)
        ∂P ≤ ENNReal.ofReal (C * Real.sqrt (t - s)) := by
  obtain ⟨C₀, hC₀⟩ := profileDerivBound η d l hd hl 2
  let A := Primitive.plane.toContinuousLinearMap.prod Primitive.plane.toContinuousLinearMap
  let M := max 1 ‖A‖
  let B := 2 * max C₀ 0 * Real.sqrt v * M ^ 2
  obtain ⟨D, hD⟩ := exists_lintegral_sup_exp_eval (l := l) L B hL
  let c := pairPotential η d v 0
  refine ⟨Real.exp |c| * (max D 0 + max D 0), ?_⟩
  intro Ω _ P _ ξ hξ s t hst hτ a b offset z hz
  let scale := Real.sqrt (t - s)
  have hscale : 0 < scale := Real.sqrt_pos.mpr (sub_pos.mpr hst)
  have hscale₁ : scale ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hτ
  have hscale₂ : scale ^ 2 = t - s := Real.sq_sqrt (sub_nonneg.mpr hst.le)
  let a₀ := (a, (0 : Plane)) - A offset
  let F (e : Plane × Plane) := pathProfile η d v l (Icc s t) (bridgePath s t e.1 e.2 b)
  let g (x : Fin 2 → ℝ) := (2 / scale) • F (A x + a₀)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    Profile.smooth_profile η hd hv hl measurableSet_Icc (isCompact_Icc.measure_lt_top) s t b
  have hform : g = (2 / scale) • ((fun x => F (x + a₀)) ∘ A) := rfl
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun x => F (x + a₀)) := hF.comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hform]
    exact (hshift.comp A.contDiff).const_smul (2 / scale)
  have hgb (α : List (Fin 2)) (hα : α.length ≤ 2) (x : Fin 2 → ℝ) :
      ‖coordinateDeriv α g x‖ ≤ B := by
    rw [coordinateDeriv_eq_iteratedFDeriv α hg, hform,
      iteratedFDeriv_const_smul_apply ((hshift.comp A.contDiff).of_le (by simp)).contDiffAt,
      A.iteratedFDeriv_comp_right hshift x (by simp), smul_apply,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / scale),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
    have hM : 1 ≤ M := le_max_left _ _
    have hvec (k : Fin α.length) : ‖A (Pi.single (α.get k) 1)‖ ≤ M := by
      exact (A.le_opNorm _).trans (by rw [Pi.norm_single, norm_one, mul_one]; exact le_max_right _ _)
    have hnorm := ContinuousMultilinearMap.le_opNorm_mul_pow_of_le
      (iteratedFDeriv ℝ α.length F (A x + a₀))
      ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hM)).2 hvec)
    have hbound := hC₀ v hv s t hst b (A x + a₀) α.length hα
    rw [Real.sqrt_mul hv] at hbound
    have hbound' : ‖iteratedFDeriv ℝ α.length F (A x + a₀)‖ ≤ max C₀ 0 * (Real.sqrt v * scale) :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      _ ≤ (2 / scale) * (max C₀ 0 * (Real.sqrt v * scale) * M ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul hbound' (pow_le_pow_right₀ hM hα)
          (by positivity) (by positivity))) (by positivity)
      _ = B := by dsimp [B]; field_simp
  have heq (x : Fin 2 → ℝ) :
      A x + a₀ = (Primitive.plane (x - offset) + a, Primitive.plane (x - offset)) := by
    rw [map_sub]
    apply Prod.ext
    · change Primitive.plane x + (a - Primitive.plane offset) =
        Primitive.plane x - Primitive.plane offset + a
      abel
    · change Primitive.plane x + (0 - Primitive.plane offset) =
        Primitive.plane x - Primitive.plane offset
      rw [zero_sub, sub_eq_add_neg]
  have hξlin (n : ℕ) : ∀ᵐ ω ∂P, ξ (F (A (z n) + a₀)) ω = scale * (ξ (g (z n)) ω / 2) := by
    have he := hξ.toIsWhiteNoise.ae_eval_smul_add (scale / 2) (g (z n)) 0
    have hz0 := hξ.toIsWhiteNoise.ae_eval_smul_add 1 0 0
    have hs : (scale / 2) • g (z n) = F (A (z n) + a₀) := by
      change (scale / 2) • ((2 / scale) • F (A (z n) + a₀)) = _
      rw [smul_smul, show scale / 2 * (2 / scale) = 1 by field_simp, one_smul]
    filter_upwards [he, hz0] with ω he hz
    have hz' : ξ 0 ω = 0 := by simpa only [one_smul, one_mul, add_zero, left_eq_add] using hz
    rw [add_zero, hs, hz', add_zero] at he
    rw [he]
    ring
  let Spos (ω : Ω) := ⨆ n : ℕ, ENNReal.ofReal (Real.exp (ξ (g (z n)) ω))
  let Sneg (ω : Ω) := ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-ξ (g (z n)) ω))
  have hS (h : ℝ → ℝ) (hm : Measurable h) :
      Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (Real.exp (h (ξ (g (z n)) ω)))) :=
    Measurable.iSup fun n => ((hm.comp (Noise.measurable_eval hξ.toIsWhiteNoise _)).exp).ennreal_ofReal
  have hSpos : Measurable Spos := hS id measurable_id
  have hpos := hD P ξ hξ g hg hgb z hz
  have hneg := hD P (fun f ω => -ξ f ω) (regularWhiteNoise_neg hξ) g hg hgb z hz
  have hscalec : 0 ≤ scale * Real.exp |c| := by positivity
  refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (scale * Real.exp |c|) * (Spos ω + Sneg ω)) ?_).trans ?_
  · filter_upwards [ae_all_iff.2 hξlin] with ω hlin
    apply iSup_le
    intro n
    rw [weight, ← measureReal_def, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hst.le), ← hscale₂]
    have hprofile : pathProfile η d v l (Icc s t)
        (bridgePath s t (Primitive.plane (z n - offset) + a) (Primitive.plane (z n - offset)) b) =
        F (A (z n) + a₀) := by rw [heq]
    rw [hprofile, hlin n]
    refine (ENNReal.ofReal_le_ofReal (abs_weight_sub_one_le hscale.le hscale₁ c _)).trans ?_
    rw [ENNReal.ofReal_mul hscalec, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact mul_le_mul_right (add_le_add (le_iSup (fun i => ENNReal.ofReal (Real.exp (ξ (g (z i)) ω))) n)
      (le_iSup (fun i => ENNReal.ofReal (Real.exp (-ξ (g (z i)) ω))) n)) _
  · have hSneg : Measurable Sneg := hS Neg.neg measurable_neg
    have hSum : Measurable (fun ω => Spos ω + Sneg ω) := hSpos.add hSneg
    rw [lintegral_const_mul _ hSum, lintegral_add_left hSpos]
    change ENNReal.ofReal (scale * Real.exp |c|) * ((∫⁻ ω, Spos ω ∂P) + ∫⁻ ω, Sneg ω ∂P) ≤ _
    have hD₀ : 0 ≤ max D 0 := le_max_right _ _
    refine (mul_le_mul_right (add_le_add (hpos.trans (ENNReal.ofReal_le_ofReal (le_max_left D 0)))
      (hneg.trans (ENNReal.ofReal_le_ofReal (le_max_left D 0)))) _).trans_eq ?_
    rw [← ENNReal.ofReal_add hD₀ hD₀, ← ENNReal.ofReal_mul hscalec]
    congr 1
    ring

end KPZ.Foundations.FlowExistence
