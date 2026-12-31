module

public import SigmaModel.Proofs.Range.BondDerivatives.NormBounds
public import SigmaModel.Proofs.Range.BondDerivatives.RotationPairing

/-! Uniform moments of the heat average and radial drift, P2:L6381–6414. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.BondDerivatives

noncomputable section

variable {R n : ℕ} [NeZero R]
local notation "State" => Config (Site R R) n

/-- Scaled nearest-neighbour chord. -/
@[expose] def chord (β : ℝ) (x y : Site R R) (q : State) : Amb n :=
  √β • ((q x : Amb n) - (q y : Amb n))

omit [NeZero R] in
theorem continuous_chord (β : ℝ) (x y : Site R R) :
    Continuous (chord (n := n) β x y) := by
  unfold chord
  fun_prop

theorem bondF_sum_abs (R : ℕ) [NeZero R] :
    ∑ x, |relaxBondF R x| ≤ 2 := by
  classical
  calc
    _ ≤ ∑ x : Site R R, (|(if x = 0 then (1 : ℝ) else 0)| +
        |(if x = step R R 1 then (1 : ℝ) else 0)|) :=
      Finset.sum_le_sum fun x _ => abs_sub _ _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [apply_ite, abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num

theorem heatV_bound (hl : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (μ : Measure State) (β t : ℝ) (ht : 0 ≤ t) {M : ℝ}
    (hm : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M) :
    eLpNorm (relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R))) 8 μ ≤
      ENNReal.ofReal M := by
  obtain ⟨_, h, _, _, _⟩ := hl R hR t ht (relaxBondF R)
  let p := relaxBondHeat (R := R) t (fun x => if x = 0 then 1 else 0)
  obtain ⟨hp, hm₁, he⟩ := h
  change (∀ x, 0 ≤ p x) at hp
  change ∑ x, p x = 1 at hm₁
  have hv : relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R)) =
      fun q => ∑ y, p y • chord β y (y + step R R 1) q := by
    funext q
    unfold relaxBondV
    simp_rw [he, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hh := bondV_translate β y q
    unfold relaxBondV at hh
    rw [← Finset.smul_sum]
    change √β • (∑ x, (p y * relaxBondF R (x - y)) • (q x : Amb n)) = _
    calc
      _ = √β • (p y • ∑ x, relaxBondF R (x - y) • (q x : Amb n)) := by
        simp_rw [mul_smul, Finset.smul_sum]
      _ = p y • (√β • ∑ x, relaxBondF R (x - y) • (q x : Amb n)) := smul_comm _ _ _
      _ = _ := by rw [hh]; rfl
  rw [hv]
  have hb := eLpNorm_weighted_finset_le (by norm_num : (1 : ℝ≥0∞) ≤ 8)
    Finset.univ p (fun y => chord (n := n) β y (y + step R R 1)) (fun i _ => hm i 1)
  simp_rw [abs_of_nonneg (hp _)] at hb
  rw [hm₁, one_mul] at hb
  exact hb

omit [NeZero R] in
theorem radialCorrection_bound (μ : Measure State) [IsProbabilityMeasure μ]
    (β : ℝ) (hβ : 0 < β) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M)
    (x : Site R R) :
    eLpNorm (fun q => radialCorrection β q x) 4 μ ≤
      ENNReal.ofReal (((n : ℝ) + 1 + 2 * M ^ 2) / β) := by
  have hb (i : Fin 2) :
      eLpNorm (chord (n := n) β x (x - step R R i)) 8 μ ≤ ENNReal.ofReal M := by
    have he : chord (n := n) β x (x - step R R i) =
        -chord β (x - step R R i) ((x - step R R i) + step R R i) := by
      funext q
      simp [chord, ← smul_neg, neg_sub]
    rw [he, eLpNorm_neg]
    exact hm _ _
  have hs (y : Site R R)
      (hy : eLpNorm (chord (n := n) β x y) 8 μ ≤ ENNReal.ofReal M) :
      eLpNorm (fun q : State => ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2) 4 μ ≤
        ENNReal.ofReal (M ^ 2 / β) := by
    have he : (fun q : State => ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2) =
        β⁻¹ • (fun q => ‖chord β x y q‖ ^ 2) := by
      funext q
      simp only [Pi.smul_apply, smul_eq_mul, chord, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ.le]
      field_simp
    rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hβ.le)]
    have h := eLpNorm_norm_rpow (μ := μ) (p := 4) (chord (n := n) β x y)
      (continuous_chord β x y).aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    rw [h, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hβ.le)]
    gcongr
    exact (pow_le_pow_left' hy 2).trans_eq (by rw [ENNReal.ofReal_pow hM])
  let v (i : Fin 2) := fun q : State =>
    ‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
      ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2
  have hv (i : Fin 2) : eLpNorm (v i) 4 μ ≤ ENNReal.ofReal (2 * (M ^ 2 / β)) := by
    change eLpNorm ((fun q : State => ‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2) +
      (fun q : State => ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) 4 μ ≤ _
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hs _ (hm x i)) (hs _ (hb i))
  have hsum : eLpNorm (∑ i, v i) 4 μ ≤ ENNReal.ofReal (4 * (M ^ 2 / β)) := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ENNReal.ofReal (2 * (M ^ 2 / β)) :=
        Finset.sum_le_sum fun i _ => hv i
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        congr 1
        simp
        ring
  let u : State → ℝ := fun q => ((n : ℝ) - 1) / β - (∑ i, v i q) / 2
  have hu : eLpNorm u 4 μ ≤ ENNReal.ofReal (((n : ℝ) + 1 + 2 * M ^ 2) / β) := by
    have he : u = (fun _ => ((n : ℝ) - 1) / β) - (1/2 : ℝ) • ∑ i, v i := by
      funext q
      simp [u, div_eq_mul_inv, mul_comm]
      ring
    rw [he]
    refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, eLpNorm_const_smul,
      Real.enorm_eq_ofReal (by norm_num : 0 ≤ (1/2 : ℝ)), ← ofReal_norm, Real.norm_eq_abs]
    have hconst : |((n : ℝ) - 1) / β| ≤ ((n : ℝ) + 1) / β := by
      rw [abs_div, abs_of_pos hβ]
      exact div_le_div_of_nonneg_right (by
        have hh : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        exact (abs_sub (n : ℝ) 1).trans (by simp [abs_of_nonneg hh])) hβ.le
    refine (add_le_add (ENNReal.ofReal_le_ofReal hconst)
      (mul_le_mul' le_rfl hsum)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    linarith
  refine (eLpNorm_mono (f := fun q => radialCorrection β q x)
    (g := u) (by unfold radialCorrection; fun_prop) ?_).trans hu
  intro q
  change ‖u q • (q x : Amb n)‖ ≤ ‖u q‖
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one]

theorem driftError_bound (μ : Measure State) [IsProbabilityMeasure μ]
    (β : ℝ) (hβ : 0 < β) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M)
    (f : Site R R → ℝ) (hf : ∑ x, |f x| ≤ 2) :
    eLpNorm (fun q => √β • ∑ x, f x • radialCorrection β q x) 4 μ ≤
      ENNReal.ofReal (2 * ((n : ℝ) + 1 + 2 * M ^ 2) / √β) := by
  let D : ℝ := (n : ℝ) + 1 + 2 * M ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb := eLpNorm_weighted_finset_le (by norm_num : (1 : ℝ≥0∞) ≤ 4) Finset.univ
    f (fun x q => radialCorrection (n := n) β q x)
    (fun x _ => radialCorrection_bound μ β hβ hM hm x)
  change eLpNorm (√β • (fun q => ∑ x, f x • radialCorrection β q x)) 4 μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg β)]
  apply (mul_le_mul' le_rfl hb).trans
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg β)]
  apply ENNReal.ofReal_le_ofReal
  change √β * ((∑ x, |f x|) * (D / β)) ≤ 2 * D / √β
  have hs := Real.sq_sqrt hβ.le
  have hp := Real.sqrt_pos.2 hβ
  calc
    _ ≤ √β * (2 * (D / β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) hp.le
    _ = _ := by
      field_simp
      nlinarith [congrArg (fun x => 2 * D * x) hs]

theorem bondG_moment (μ : Measure State) (β : ℝ) {M : ℝ}
    (hm : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M) :
    eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 8 μ ≤ ENNReal.ofReal M := by
  have he : relaxBondV (n := n) β (relaxBondG R) =
      chord β (step R R 0) (step R R 0 + step R R 1) := by
    funext q
    exact bondV_translate β _ q
  rw [he]
  exact hm _ _


end

end SigmaModel.BondDerivatives
