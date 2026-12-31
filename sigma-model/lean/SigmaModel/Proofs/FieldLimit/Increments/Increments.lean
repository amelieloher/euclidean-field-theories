module

public import SigmaModel.Proofs.FieldLimit.Increments.SpinAverage
public import SigmaModel.Proofs.FieldLimit.Increments.ReverseBridge
public import SigmaModel.Proofs.FieldLimit.Increments.Stationary
public import SigmaModel.Proofs.Field.Reverse.FieldReverse

/-! # FieldIncrements (L8095–L8098, L8131–L8137) -/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace SigmaModel.FieldIncrement

private theorem scaled_energy_product {C D δ : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hδ : 0 < δ) (S : ℝ≥0∞) :
    ENNReal.ofReal (D * Real.sqrt δ) *
        (ENNReal.ofReal (C / Real.sqrt δ) * S ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((D * Real.sqrt C) * δ ^ (1 / 4 : ℝ)) * S := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div hC.le, Real.sqrt_eq_rpow δ,
    Real.sqrt_eq_rpow (δ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hδ.le]
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  have he := Real.rpow_add hδ (1 / 4 : ℝ) (1 / 4)
  rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at he
  rw [he]
  field_simp [Real.rpow_pos_of_pos hδ]

private theorem norm_reverse {n R : ℕ} [NeZero R] {β r : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0 → Ω → Config (Site R R) n} (hq : IsLangevin β R P q)
    {G : (Site R R → Amb n) → Amb n} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (p : ℕ) (D : ℝ) (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hrev :
      let τ := (r ^ 2 / β).toNNReal
      eLpNorm (fun o => (WithLp.toLp 2 fun i =>
        (coordTest G hG i).val (q ((t.toNNReal + δ.toNNReal) * τ) o) -
        (coordTest G hG i).val (q (t.toNNReal * τ) o) : EuclideanSpace ℂ (Fin n)))
        (2 * p : ℝ≥0∞) P ≤
        ENNReal.ofReal (D * Real.sqrt (δ.toNNReal : ℝ)) *
          (eLpNorm (fun η => (τ : ℝ) *
            ∑ i, ∑ x : Site R R, ‖(coordTest G hG i).grad η x‖ ^ 2)
            (p : ℝ≥0∞) (torusLaw β R R n)) ^ (1 / 2 : ℝ)) :
    eLpNorm (fun o =>
      G (ambient (q (((t + δ) * pointTime β r).toNNReal) o)) -
      G (ambient (q ((t * pointTime β r).toNNReal) o))) (2 * p : ℝ≥0∞) P ≤
      ENNReal.ofReal (D * Real.sqrt δ) *
        (eLpNorm (fun η => (fieldGamma (pointTime β r) G G η).trace)
          (p : ℝ≥0∞) (torusLaw β R R n)) ^ (1 / 2 : ℝ) := by
  dsimp only at hrev
  have hT : 0 ≤ pointTime β r := by unfold pointTime; positivity
  change 0 ≤ r ^ 2 / β at hT
  simp only [Real.coe_toNNReal _ hT, Real.coe_toNNReal _ hδ.le,
    coordTest_trace, coordTest_val] at hrev
  rw [Real.toNNReal_mul (add_nonneg ht hδ.le), Real.toNNReal_add ht hδ.le,
    Real.toNNReal_mul ht]
  refine le_trans (eLpNorm_mono ?_ fun o => ?_) hrev
  · have hcont : Continuous fun x : Config (Site R R) n => G (ambient x) :=
      hG.continuous.comp (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
    exact ((hcont.measurable.comp (hq.measurable _)).sub
      (hcont.measurable.comp (hq.measurable _))).aestronglyMeasurable
  · apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [pointTime, ← Complex.ofReal_sub, Complex.norm_real]

private theorem endpoint_triangle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (X₁ X₂ Y₁ Y₂ : Ω → Amb n)
    {a b : ℝ≥0∞}
    (h₁ : eLpNorm (X₁ - Y₁) p P ≤ a)
    (h₂ : eLpNorm (X₂ - Y₂) p P ≤ a)
    (hY : eLpNorm (Y₁ - Y₂) p P ≤ b) :
    eLpNorm (X₁ - X₂) p P ≤ a + b + a := by
  have he : X₁ - X₂ = ((X₁ - Y₁) + (Y₁ - Y₂)) - (X₂ - Y₂) := by abel
  rw [he]
  exact (eLpNorm_sub_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add h₁ hY)) h₂)

private theorem increment_coefficient {C D δ : ℝ} (hC : 0 < C) (hD : 0 < D) (hδ : 0 < δ)
    (S : ℝ≥0∞) :
    ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * S +
      ENNReal.ofReal ((D * Real.sqrt C) * δ ^ (1 / 4 : ℝ)) * S +
      ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * S =
        ENNReal.ofReal ((C + D * Real.sqrt C + C) * δ ^ (1 / 4 : ℝ)) * S := by
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end SigmaModel.FieldIncrement

namespace SigmaModel

open FieldIncrement

theorem FieldIncrements.proof_of (hrefine : FieldShortRefinement.Stmt) :
    FieldIncrements.Stmt := by
  intro n hn a ha
  obtain ⟨β₀, hβ₀, hrefine⟩ := hrefine n hn a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro A hA p hp
  obtain ⟨C, M, hC, hM, hrefine⟩ := hrefine A hA p hp
  obtain ⟨D, hD, hrev⟩ := FieldReverse.proof n n p hn hp
  refine ⟨C + D * Real.sqrt C + C, M, by positivity, hM, ?_⟩
  intro β R _ r B hrange Ω _ P _ q hq f V t δ hf ht hδ hδle
  have hβ : 0 < β := hβ₀.trans_le hrange.1
  have hr : 0 < r := by linarith [hrange.2.2.2.1]
  have hR : 3 ≤ R := hrange.2.1
  obtain ⟨G, hG, herr, henergy⟩ := hrefine β R r B hrange f V δ hf hδ hδle
  have hrev' := hrev R hR β r hβ hr Ω P q hq (coordTest G hG)
    t.toNNReal δ.toNNReal
  have hGinc := norm_reverse hβ hq hG p D t δ ht hδ hrev'
  let S := fieldBVSize f V
  let u := ((t + δ) * pointTime β r).toNNReal
  let v := (t * pointTime β r).toNNReal
  let X := fieldSpinValue (R := R) (n := n) β r B f
  let Y : Config (Site R R) n → Amb n := fun x => G (ambient x)
  have hX : Continuous X := by
    have he : X = fun x => spinAverage β r B f (ambient x) :=
      funext fun x => (spinAverage_eq β r B hf.2.1 x).symm
    rw [he]
    exact (spinAverage β r B f).continuous.comp
      (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
  have hY : Continuous Y := hG.continuous.comp
    (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
  let E := fun x => X x - Y x
  have hE : Continuous E := hX.sub hY
  have hend (w : ℝ≥0) :
      eLpNorm (fun o => E (q w o)) (2 * p : ℝ≥0∞) P ≤
        ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * S := by
    rw [show (fun o => E (q w o)) = E ∘ q w from rfl,
      ← eLpNorm_map_measure hE.aestronglyMeasurable (hq.measurable w).aemeasurable,
      stationary_map hq hn hR hβ w]
    exact herr
  have hmid : eLpNorm (fun o => Y (q u o) - Y (q v o)) (2 * p : ℝ≥0∞) P ≤
      ENNReal.ofReal ((D * Real.sqrt C) * δ ^ (1 / 4 : ℝ)) * S := by
    refine hGinc.trans ?_
    rw [← scaled_energy_product hC hD hδ]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow henergy (by norm_num)) _
  have hp' : 1 ≤ (2 * p : ℝ≥0∞) := by
    have hp'' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
    calc
      1 ≤ (↑p : ℝ≥0∞) := hp''
      _ = 1 * (↑p : ℝ≥0∞) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) _
  exact (endpoint_triangle hp' (X ∘ q u) (X ∘ q v) (Y ∘ q u) (Y ∘ q v)
    (hend u) (hend v) hmid).trans_eq (increment_coefficient hC hD hδ S)

end SigmaModel
