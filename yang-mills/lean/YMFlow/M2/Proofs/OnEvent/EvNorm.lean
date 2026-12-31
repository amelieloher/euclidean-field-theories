module

public import YMFlow.Paper.Defs.S9
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# OnEvent: the norms on the event and the powers of `β_m` (09:325, 09:353-356)

A function which is dominated on `𝒰` by a constant and finitely many functions, and the powers of `β_m` and of its
logarithm in the error terms.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset
open scoped ENNReal

/-- **Domination on the event.** -/
theorem normPU_dom {X ι : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} (h𝒰 : MeasurableSet 𝒰)
    (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ∞) {p : ℝ} (hp : 1 ≤ p) (I : Finset ι) {Φ : ι → X → ℝ} {k b : ι → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hk : ∀ i ∈ I, 0 ≤ k i) (hb : ∀ i ∈ I, 0 ≤ b i) (hm : ∀ i ∈ I, AEMeasurable (Φ i) (P.restrict 𝒰))
    (hΦ : ∀ i ∈ I, normPU P 𝒰 p (Φ i) ≤ ENNReal.ofReal (b i)) {Ψ : X → ℝ}
    (h : ∀ V ∈ 𝒰, |Ψ V| ≤ A + ∑ i ∈ I, k i * |Φ i V|) :
    normPU P 𝒰 p Ψ ≤ ENNReal.ofReal (A + ∑ i ∈ I, k i * b i) := by
  have hp0 : 0 < p := by linarith
  set μ : Measure X := (P 𝒰)⁻¹ • P.restrict 𝒰 with hμ
  have hpr : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hT]⟩
  have he : ∀ Z : X → ℝ, normPU P 𝒰 p Z = eLpNorm' Z p μ := fun Z => by
    rw [normPU, eLpNorm', hμ, lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul]
  have hae : ∀ {f : X → ℝ}, AEMeasurable f (P.restrict 𝒰) → AEStronglyMeasurable f μ := fun hf =>
    (hf.smul_measure _).aestronglyMeasurable
  have hdom : ∀ᵐ V ∂μ, ‖Ψ V‖ ≤ A + ∑ i ∈ I, k i * |Φ i V| := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem h𝒰] with V hV using h V hV
  rw [he]
  have hm' : ∀ i ∈ I, AEStronglyMeasurable (fun V => k i * |Φ i V|) μ := fun i hi =>
    ((hae (hm i hi)).norm).const_mul (k i)
  calc eLpNorm' Ψ p μ ≤ eLpNorm' (fun V => A + ∑ i ∈ I, k i * |Φ i V|) p μ := by
        refine eLpNorm'_mono_ae hp0.le ?_
        filter_upwards [hdom] with V hV using hV.trans (le_abs_self _)
    _ ≤ eLpNorm' (fun _ => A) p μ + eLpNorm' (∑ i ∈ I, fun V => k i * |Φ i V|) p μ := by
        have := eLpNorm'_add_le (f := fun _ : X => A) (g := ∑ i ∈ I, fun V => k i * |Φ i V|) (μ := μ) (q := p)
          aestronglyMeasurable_const (Finset.aestronglyMeasurable_sum I hm') hp
        refine le_trans (le_of_eq ?_) this
        congr 1
        funext V
        simp [Finset.sum_apply]
    _ ≤ ENNReal.ofReal A + ∑ i ∈ I, eLpNorm' (fun V => k i * |Φ i V|) p μ := by
        refine add_le_add (le_of_eq ?_) (eLpNorm'_sum_le hm' hp)
        rw [eLpNorm'_const_of_isProbabilityMeasure A hp0, Real.enorm_eq_ofReal hA]
    _ ≤ ENNReal.ofReal A + ∑ i ∈ I, ENNReal.ofReal (k i * b i) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
        have h1 := eLpNorm'_const_smul (f := fun V => |Φ i V|) (μ := μ) (k i) hp0
        have h2 : eLpNorm' (fun V => |Φ i V|) p μ = eLpNorm' (Φ i) p μ := by
          simp only [eLpNorm', ← Real.norm_eq_abs, enorm_norm]
        rw [show (fun V => k i * |Φ i V|) = k i • fun V => |Φ i V| from rfl, h1, h2, ENNReal.ofReal_mul (hk i hi),
          Real.enorm_eq_ofReal (hk i hi), ← he]
        exact mul_le_mul_right (hΦ i hi) _
    _ = ENNReal.ofReal (A + ∑ i ∈ I, k i * b i) := by
        rw [ENNReal.ofReal_add hA (Finset.sum_nonneg fun i hi => mul_nonneg (hk i hi) (hb i hi)),
          ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (hk i hi) (hb i hi)]

/-- A power of the logarithm is at most a small power. -/
theorem polylog_le (a : ℝ) (ha : 0 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β : ℝ, 3 ≤ β → Real.log β ^ a ≤ C * β ^ η := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact ⟨1, le_rfl, fun β hβ => by
      rw [Real.rpow_zero, one_mul]; exact Real.one_le_rpow (by linarith) hη.le⟩
  · refine ⟨max 1 ((a / η) ^ a), le_max_left _ _, fun β hβ => ?_⟩
    have h1 : Real.log β ≤ β ^ (η / a) / (η / a) := Real.log_le_rpow_div (by linarith) (by positivity)
    have h2 := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h1 ha
    refine h2.trans ?_
    rw [show β ^ (η / a) / (η / a) = a / η * β ^ (η / a) by field_simp, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ ha'.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The error terms of the expansion** are at most `β^{-v+4η}`. -/
theorem asym_main (n : ℕ) {u : ℝ} (hu : 1 / 2 ≤ u) {η κ : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ β : ℝ, 1 ≤ β → ∀ s P E δ : ℝ, s = β ^ (-(1 / 2 : ℝ)) → 1 ≤ P → P ≤ κ * β ^ η → 0 ≤ E →
      E ≤ κ * β ^ η * s ^ (n + 1) → 0 ≤ δ → δ ≤ κ * β ^ (-u + η) →
      100 * (((n : ℝ) + 1) ^ 2 * P + 1) ^ 2 * (E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P) + δ ^ 2 +
        s * (((n : ℝ) + 1) ^ 2 * P) * δ + s * δ) + s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * P) ^ 3)) ≤
      C * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + 4 * η) := by
  set a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by have := Nat.cast_nonneg (α := ℝ) n; simp only [a]; linarith
  refine ⟨400 * a ^ 4 * κ ^ 2 * (κ + a ^ 2 * κ + κ ^ 2 + a ^ 2 * κ ^ 2 + κ) + 7 * a ^ 6 * κ ^ 3, by positivity, ?_⟩
  intro β hβ s P E δ hs hP1 hP hE0 hE hδ0 hδ
  set v := min (u + 1 / 2) (a / 2) with hv
  set X := β ^ η with hX
  set w := β ^ (-v) with hw
  have hβ0 : 0 < β := by linarith
  have hX1 : 1 ≤ X := Real.one_le_rpow hβ hη.le
  have hw0 : 0 < w := Real.rpow_pos_of_pos hβ0 _
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hβ0 _
  have hsn : s ^ (n + 1) ≤ w := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hβ ?_
    have := min_le_right (u + 1 / 2) (a / 2)
    push_cast
    simp only [a] at this hv ⊢
    linarith
  have hsu : s * β ^ (-u) ≤ w := by
    rw [hs, ← Real.rpow_add hβ0]
    refine Real.rpow_le_rpow_of_exponent_le hβ ?_
    have := min_le_left (u + 1 / 2) (a / 2)
    linarith
  have huu : β ^ (-u) * β ^ (-u) ≤ w := by
    rw [← Real.rpow_add hβ0]
    refine Real.rpow_le_rpow_of_exponent_le hβ ?_
    have := min_le_left (u + 1 / 2) (a / 2)
    linarith
  set t := β ^ (-u) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hβ0 _
  have hδ' : δ ≤ κ * (t * X) := by rwa [Real.rpow_add hβ0] at hδ
  have hfin : β ^ (-v + 4 * η) = w * X ^ 4 := by
    rw [Real.rpow_add hβ0, hX, ← Real.rpow_natCast (β ^ η) 4, ← Real.rpow_mul hβ0.le]
    congr 2; push_cast; ring
  rw [hfin]
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have x12 : X ≤ X ^ 2 := hX2
  have hsq : (a ^ 2 * P + 1) ^ 2 ≤ 4 * a ^ 4 * κ ^ 2 * X ^ 2 := by
    have h1 : 1 ≤ a ^ 2 * (κ * X) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_mul_of_one_le_of_one_le hκ hX1)
    have h2 : a ^ 2 * P + 1 ≤ 2 * (a ^ 2 * (κ * X)) := by
      have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ a ^ 2)
      linarith
    calc (a ^ 2 * P + 1) ^ 2 ≤ (2 * (a ^ 2 * (κ * X))) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := by ring
  have i1 : E ≤ κ * (w * X ^ 2) := by
    refine hE.trans ?_
    calc κ * X * s ^ (n + 1) ≤ κ * X * w := by gcongr
      _ ≤ κ * X ^ 2 * w := by gcongr
      _ = _ := by ring
  have i2 : s ^ (n + 1) * (a ^ 2 * P) ≤ a ^ 2 * κ * (w * X ^ 2) := by
    calc s ^ (n + 1) * (a ^ 2 * P) ≤ w * (a ^ 2 * (κ * X)) := by gcongr
      _ ≤ w * (a ^ 2 * (κ * X ^ 2)) := by gcongr
      _ = _ := by ring
  have i3 : δ ^ 2 ≤ κ ^ 2 * (w * X ^ 2) := by
    calc δ ^ 2 ≤ (κ * (t * X)) ^ 2 := pow_le_pow_left₀ hδ0 hδ' 2
      _ = κ ^ 2 * (t * t * X ^ 2) := by ring
      _ ≤ _ := by gcongr
  have i5 : s * δ ≤ κ * (w * X) := by
    calc s * δ ≤ s * (κ * (t * X)) := by gcongr
      _ = κ * (s * t * X) := by ring
      _ ≤ _ := by gcongr
  have i4 : s * (a ^ 2 * P) * δ ≤ a ^ 2 * κ ^ 2 * (w * X ^ 2) := by
    calc s * (a ^ 2 * P) * δ = a ^ 2 * P * (s * δ) := by ring
      _ ≤ a ^ 2 * (κ * X) * (κ * (w * X)) := by gcongr
      _ = _ := by ring
  have i5' : s * δ ≤ κ * (w * X ^ 2) := i5.trans (by gcongr)
  have hsum : E + s ^ (n + 1) * (a ^ 2 * P) + δ ^ 2 + s * (a ^ 2 * P) * δ + s * δ ≤
      (κ + a ^ 2 * κ + κ ^ 2 + a ^ 2 * κ ^ 2 + κ) * (w * X ^ 2) := by linarith
  have h3 : s ^ (n + 1) * (7 * (a ^ 3 * (a * P) ^ 3)) ≤ 7 * a ^ 6 * κ ^ 3 * (w * X ^ 4) := by
    calc s ^ (n + 1) * (7 * (a ^ 3 * (a * P) ^ 3)) ≤ w * (7 * (a ^ 3 * (a * (κ * X)) ^ 3)) := by gcongr
      _ = 7 * a ^ 6 * κ ^ 3 * (w * X ^ 3) := by ring
      _ ≤ _ := by gcongr; norm_num
  calc _ ≤ 100 * (4 * a ^ 4 * κ ^ 2 * X ^ 2) * ((κ + a ^ 2 * κ + κ ^ 2 + a ^ 2 * κ ^ 2 + κ) * (w * X ^ 2)) +
        7 * a ^ 6 * κ ^ 3 * (w * X ^ 4) := by gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.OnEvent
