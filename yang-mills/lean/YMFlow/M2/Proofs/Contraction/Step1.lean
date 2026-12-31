module

public import YMFlow.M2.Proofs.Contraction.Cmp
public import YMFlow.M2.Proofs.Contraction.Dom
public import YMFlow.M2.Proofs.Contraction.Inv
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor16

/-!
# t.contraction, Step 1 (10:360-368): `E[D²𝓡_m(Z_m)] − D²𝓡_m(0)` is of order `u + 1/2`

On the event `|Z|_{f,E} ≤ L^E` the integrand is of order `u + 1/2` by the comparison (`cmp`,
l.thirdorder); off it, it is at most `Cβ^C` (l.localisation (i)), and the probability is of every order
(l.localisation (iii)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Gauss

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ}

omit [IsProbabilityMeasure P] in
theorem measurable_deriv_Z (hZ : IsCentredGaussianField P Z (scalarCov Γ)) {j' : ℕ} (hj : j' < 3)
    (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N) :
    Measurable fun ω => R.deriv (0 + Z ω) es Xs :=
  (Measurable.tsum fun t => Lib.Taylor.measurable_dirDeriv_term R (by omega) t es Xs).comp
    ((Lib.Haar.measurable_add_field 0).comp hZ.1)

/-- `‖E[D²𝓡(Z)] − D²𝓡(0)‖_{f,D} ≤ E[‖D²𝓡(Z) − D²𝓡(0)‖_{f,D}]`. -/
theorem gauss_sub_le (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hdec : HasDecayOf R.a β c C) (f : Link ℤ) (D : ℝ) :
    coefRowNorm (l' := 1) (fun es Xs => R.gaussDeriv Γ Kern.idK 0 es Xs - R.deriv 0 es Xs) f D ≤
      ∫⁻ ω, coefRowNorm (l' := 1) (fun es Xs => R.deriv (0 + Z ω) es Xs - R.deriv 0 es Xs) f D ∂P := by
  have hmeas := fun es Xs => measurable_deriv_Z R hZ (j' := 1) (by norm_num) es Xs
  have hcdm : ∀ es : Fin 2 → Link ℤ,
      Measurable fun ω => coordDerivMax (fun Xs => R.deriv (0 + Z ω) es Xs - R.deriv 0 es Xs) :=
    fun es => by
      simp only [Lib.Gaussian.coordDerivMax_eq]
      exact Measurable.iSup fun as => ((hmeas es (Lib.Gaussian.bas as)).sub_const _).enorm
  unfold coefRowNorm
  refine le_trans (ENNReal.tsum_le_tsum fun es => ?_)
    (lintegral_tsum fun es : Fin 1 → Link ℤ => (measurable_const.mul
      (hcdm (Fin.cons f es : Fin 2 → Link ℤ))).aemeasurable).symm.le
  refine le_trans ?_ (lintegral_const_mul _ (hcdm _)).symm.le
  refine mul_le_mul_right ?_ _
  rw [Lib.Gaussian.coordDerivMax_eq]
  refine iSup_le fun as => ?_
  have hint : Integrable (fun ω => R.deriv (0 + Z ω) (Fin.cons f es : Fin 2 → Link ℤ) (Lib.Gaussian.bas as)) P :=
    Integrable.of_bound (hmeas _ _).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => norm_deriv_le R hdec (by norm_num) (0 + Z ω) _ _)
  beta_reduce
  rw [(Lib.Taylor.gaussDeriv_eq_integral R hZ hdec (j' := 1) (by norm_num) 0 _ _).1]
  have hc : R.deriv 0 (Fin.cons f es : Fin 2 → Link ℤ) (Lib.Gaussian.bas as) =
      ∫ _, R.deriv 0 (Fin.cons f es : Fin 2 → Link ℤ) (Lib.Gaussian.bas as) ∂P := by simp
  rw [hc, ← integral_sub hint (integrable_const _)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
  exact Lib.Gaussian.le_coordDerivMax (fun Xs => R.deriv (0 + Z ω) _ Xs - R.deriv 0 _ Xs) as

end Gauss

/-- The near values on the good event. -/
theorem near_of_weighted {β : ℝ} (hβ : 3 ≤ β) {E Kx : ℝ} (hE : 0 ≤ E)
    (hK : 2 ^ E * Real.log β ^ (5 * E) ≤ Real.log β ^ Kx) {A : Field ℤ (Lie N)} {f : Link ℤ}
    (hA : weightedSup A f E ≤ ENNReal.ofReal (Real.log β ^ E)) :
    ∀ g ∈ nearLinks β f, ‖A g‖ ≤ Real.log β ^ Kx := fun g hg => by
  have hL := Lib.Gaussian.one_le_log hβ
  have hL0 : 0 < Real.log β := by linarith
  have hg' : (ldist f g : ℝ) ≤ Real.log β ^ 4 := hg
  have h1 : 1 ≤ Real.log β ^ 4 := one_le_pow₀ hL
  refine (Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg hL0.le _) hA g).trans (le_trans ?_ hK)
  calc Real.log β ^ E * (1 + (ldist f g : ℝ)) ^ E ≤ Real.log β ^ E * (2 * Real.log β ^ 4) ^ E := by
        gcongr; linarith
    _ = 2 ^ E * Real.log β ^ (5 * E) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
          mul_left_comm, ← Real.rpow_add hL0]
        congr 2
        push_cast; ring

/-- The numerical form of the two parts. -/
theorem split_real {β CB CT w x : ℝ} (hβ : 1 ≤ β) (hw : max CB 0 - w ≤ x) :
    (ENNReal.ofReal (CB * β ^ CB) + ENNReal.ofReal (CB * β ^ CB)) * ENNReal.ofReal (CT * β ^ (-w)) ≤
      ENNReal.ofReal (2 * max CB 0 * max CT 0 * β ^ x) := by
  have hβ0 : 0 < β := by linarith
  have h1 : CB * β ^ CB ≤ max CB 0 * β ^ max CB 0 := by
    calc CB * β ^ CB ≤ max CB 0 * β ^ CB :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ (le_max_left _ _))
          (le_max_right _ _)
  have h2 : CT * β ^ (-w) ≤ max CT 0 * β ^ (-w) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
  have hB0 : 0 ≤ max CB 0 * β ^ max CB 0 := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0.le _)
  calc _ ≤ (ENNReal.ofReal (max CB 0 * β ^ max CB 0) + ENNReal.ofReal (max CB 0 * β ^ max CB 0)) *
        ENNReal.ofReal (max CT 0 * β ^ (-w)) := by
        gcongr
    _ = ENNReal.ofReal (2 * max CB 0 * max CT 0 * (β ^ max CB 0 * β ^ (-w))) := by
        rw [← ENNReal.ofReal_add hB0 hB0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← Real.rpow_add hβ0]
        exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)

/-- The third derivative is of order `u + 1/2` at `|A| ≤ L^K`, in the norm with the weight `D`. -/
theorem third_next (h3 : _root_.YMFlow.M2.ThirdOrder.Stmt N ε K) (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ)
    {D : ℝ} (hD : 1 ≤ D) (Kx : ℝ) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ Cn : ℝ, ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ)
      (A : Field ℤ (Lie N)), (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ Kx) →
        wlRowNorm (Dt.R m) 2 A e D ≤ ENNReal.ofReal (Cn * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨Cn, hCn⟩ := h3 u cdec Cdec C2 C3 (max D Kx) (hD.trans (le_max_left _ _)) ε₁ hε
  refine ⟨Cn, fun Dt m hm e A hA => ?_⟩
  exact (Lib.Misc.coefRowNorm_mono _ e (le_max_left _ _)).trans (hCn Dt m hm e A fun f => (hA f).trans
    (Real.rpow_le_rpow_of_exponent_le (Lib.Gaussian.one_le_log (Dt.hyp.three_le m hm)) (le_max_right _ _)))

/-- **Step 1.** -/
theorem step1 (h3 : _root_.YMFlow.M2.ThirdOrder.Stmt N ε K)
    (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ f : Link ℤ,
      coefRowNorm (l' := 1) (fun es Xs => (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK 0 es Xs -
        (Dt.R m).deriv 0 es Xs) f D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨Da, -, hDa⟩ := Lib.Misc.absorb CF 0
  set D1 := max Da 1
  have hD1 : 1 ≤ D1 := le_max_right _ _
  obtain ⟨Kx, hKx0, hKx⟩ := Lib.Misc.absorb (2 ^ (D1 + 2)) (5 * (D1 + 2))
  obtain ⟨Cg, hCg0, hCg⟩ := cmp hloc (l' := 1) (by norm_num) u cdec Cdec C2 C3 hD
    (by linarith : 0 ≤ Kx) hε (third_next h3 u cdec Cdec C2 C3 hD Kx (half_pos hε))
  obtain ⟨CB, hCB⟩ := hloc.1 u cdec Cdec C2 C3 D hD
  obtain ⟨CT, hCT⟩ := hloc.2.2.2.2.2.1 u cdec Cdec C2 C3 D1 hD1 (max CB 0 + max (u + 1 / 2) 0)
    (by positivity)
  refine ⟨Cg + 2 * max CB 0 * max CT 0, by positivity, fun Dt m hm f => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hP, hZ, hvar⟩ := hset m
  have hβ3 := Dt.hyp.three_le m hm
  have hu := Dt.hyp.u_nonneg
  have hL := Lib.Gaussian.one_le_log hβ3
  set bad : Set Ω₀ := {ω | ENNReal.ofReal (Real.log (Dt.βs m) ^ (D1 + 2)) <
    weightedSup (0 + Z ω) f (D1 + 2)} with hbad
  have hPbad := hCT Dt m hm f 0 (by
      refine (Lib.Resolvent.weightedSup_le_of_bdd (M := 0) (by simp) f (by linarith)).trans ?_
      simp) Ω₀ P Z _ hP hZ fun g a => by
    refine (hvar g a).trans ?_
    have h1 := hDa _ hβ3
    rw [Real.rpow_zero, mul_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_max_left Da 1]))
  set a : ℝ≥0∞ := ENNReal.ofReal (Cg * Dt.βs m ^ (-(u + 1 / 2) + ε₁))
  set b : ℝ≥0∞ := ENNReal.ofReal (CB * Dt.βs m ^ CB) + ENNReal.ofReal (CB * Dt.βs m ^ CB)
  have hpt : ∀ ω, coefRowNorm (l' := 1) (fun es Xs => (Dt.R m).deriv (0 + Z ω) es Xs -
      (Dt.R m).deriv 0 es Xs) f D ≤ a + bad.indicator (fun _ => b) ω := fun ω => by
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      refine le_add_left ?_
      have h1 := (hCB Dt m hm 1 (by norm_num) (0 + Z ω) f).1
      have h2 := (hCB Dt m hm 1 (by norm_num) 0 f).1
      refine le_trans ?_ (add_le_add h1 h2)
      have := Lib.Gaussian.coefRowNorm_le_add (l' := 1) (d := fun es Xs => (Dt.R m).deriv (0 + Z ω) es Xs -
        (Dt.R m).deriv 0 es Xs) (d1 := fun es Xs => (Dt.R m).deriv (0 + Z ω) es Xs)
        (d2 := fun es Xs => (Dt.R m).deriv 0 es Xs) (a1 := 1) (a2 := 1) f D fun es as => by
          rw [one_mul, one_mul]; exact enorm_sub_le
      rwa [one_mul, one_mul] at this
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hCg Dt m hm f _ (near_of_weighted hβ3 (by linarith) (hKx _ hβ3) (not_lt.1 hω))
  refine (gauss_sub_le (Dt.R m) hZ (Dt.hyp.decay m hm) f D).trans ((lintegral_mono hpt).trans ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_mul,
    ENNReal.ofReal_add (by have := Real.rpow_nonneg (by linarith : 0 ≤ Dt.βs m) (-(u + 1 / 2) + ε₁); positivity)
      (by have := Real.rpow_nonneg (by linarith : 0 ≤ Dt.βs m) (-(u + 1 / 2) + ε₁); positivity)]
  refine add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans ((mul_le_mul_right hPbad _).trans
    (split_real (by linarith) ?_)))
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u + 1 / 2)]
  linarith

end YMFlow.M2.Proofs.Contraction
