module

public import SigmaModel.Proofs.Spin.Rough.Kinetic
public import SigmaModel.Proofs.Spin.Smoothing.Kernel
public import SigmaModel.Proofs.Spin.Prediction.MomentBounds
public import SigmaModel.Proofs.Obs.FreeStep.Taylor

/-! Kinetic derivative and radial defect for FieldKineticScore (L8036–L8049). -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.FieldKinetic

open Bg LocScore
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

theorem cut_kernel_support {σ : ℝ} (hσ : 1 ≤ σ) (κ : Lattice → ℝ)
    {z : Lattice} (hz : z ∉ spinActionSites σ) : spinActionKernel σ κ z = 0 := by
  have hzero : (0 : Lattice) ∈ spinActionSites σ :=
    SpinRough.mem_actionSites.mpr (by simp [euclNorm]; positivity)
  have hn : z ≠ 0 := fun e => hz (e ▸ hzero)
  simp [spinActionKernel, hn, hz]

theorem cut_kernel_mass {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z = 0 := by
  obtain ⟨_, _, _, _, hK⟩ := SpinActionKernelSpec.proof F
  exact (hasSum_sum_of_ne_finset_zero (fun _ hz =>
    cut_kernel_support hσ κ hz)).unique (hK κ hκ σ hσ).2.1

/-- The exact derivative of the finite kinetic energy in any site rotation. -/
theorem cut_energy_derivative (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {σ : ℝ} (hσ : 1 ≤ σ) (b : ℝ)
    (q : Config G n) (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) :
    HasDerivAt (fun t => SpinRough.cutEnergy T b σ κ (siteCurve x R q t))
      (b * inner ℝ (R (q x))
        (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z •
          (q (x + T.proj z) : Amb n))) 0 := by
  classical
  let S := spinActionSites σ
  let k := spinActionKernel σ κ
  let v : G → Amb n := fun y => if y = x then R (q x) else 0
  have hv (y : G) := hasDerivAt_siteCurve x hR q y
  have h (z : Lattice) :
      HasDerivAt (fun t => ∑ y : G, inner ℝ (siteCurve x R q t y : Amb n)
        (siteCurve x R q t (y + T.proj z) : Amb n))
        (inner ℝ (R (q x)) (q (x + T.proj z) : Amb n) +
          inner ℝ (R (q x)) (q (x - T.proj z) : Amb n)) 0 := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
      (hv y).inner ℝ (hv (y + T.proj z))
    simp only [siteCurve_zero x hR] at hd
    convert hd using 1
    change _ = ∑ y : G, (inner ℝ (q y : Amb n) (v (y + T.proj z)) +
      inner ℝ (v y) (q (y + T.proj z) : Amb n))
    rw [Finset.sum_add_distrib]
    have h₁ : (∑ y : G, inner ℝ (v y) (q (y + T.proj z) : Amb n)) =
        inner ℝ (R (q x)) (q (x + T.proj z) : Amb n) := by
      rw [Finset.sum_eq_single x]
      · simp [v]
      · intro y _ hy
        simp [v, hy]
      · simp
    have h₂ : (∑ y : G, inner ℝ (q y : Amb n) (v (y + T.proj z))) =
        inner ℝ (R (q x)) (q (x - T.proj z) : Amb n) := by
      rw [Finset.sum_eq_single (x - T.proj z)]
      · simp [v, real_inner_comm]
      · intro y _ hy
        have hne : y + T.proj z ≠ x := fun e => hy (eq_sub_of_add_eq e)
        simp [v, hne]
      · simp
    rw [h₁, h₂, add_comm]
  have hd := (HasDerivAt.fun_sum (u := S) fun z _ => (h z).const_mul (k z)).const_mul (b / 2)
  have he : (fun t => SpinRough.cutEnergy T b σ κ (siteCurve x R q t)) =
      fun t => (b / 2) * ∑ z ∈ S, k z * ∑ y : G,
        inner ℝ (siteCurve x R q t y : Amb n) (siteCurve x R q t (y + T.proj z)) := by
    funext t
    unfold SpinRough.cutEnergy
    congr 1
    simp only [S, k, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  convert hd using 1
  obtain ⟨_, _, _, _, hK⟩ := SpinActionKernelSpec.proof F
  have hEven := (hK κ hκ σ hσ).1
  have hneg : ∑ z ∈ S, k z * inner ℝ (R (q x)) (q (x - T.proj z) : Amb n) =
      ∑ z ∈ S, k z * inner ℝ (R (q x)) (q (x + T.proj z) : Amb n) := by
    apply Finset.sum_bij (fun z _ => -z)
    · intro z hz
      exact SpinRough.mem_actionSites.mpr (by
        rw [ObsTorus.euclNorm_neg]; exact SpinRough.mem_actionSites.mp hz)
    · intro z _ z' _ hzz
      exact neg_injective hzz
    · intro z hz
      exact ⟨-z, SpinRough.mem_actionSites.mpr (by
        rw [ObsTorus.euclNorm_neg]; exact SpinRough.mem_actionSites.mp hz), neg_neg z⟩
    · intro z _
      simp [k, hEven, sub_eq_add_neg]
  simp only [inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib]
  rw [hneg]
  ring

/-- A uniform quadratic moment of the truncated form, including its restored diagonal. -/
theorem cut_kernel_second {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (σ : ℝ) :
    ∑ z ∈ spinActionSites σ, |spinActionKernel σ κ z| * euclNorm z ^ 2 ≤
      (2 / F.rate ^ 2) * F.upper := by
  have hw (z : Lattice) : euclNorm z ^ 2 ≤
      (2 / F.rate ^ 2) * Real.exp (F.rate * euclNorm z) := by
    have h := Real.pow_div_factorial_le_exp (F.rate * euclNorm z)
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)) 2
    norm_num [mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos F.rate_pos 2)]
    linarith only [h]
  have he (z : Lattice) (hz : z ∈ spinActionSites σ) :
      |spinActionKernel σ κ z| * euclNorm z ^ 2 = |κ z| * euclNorm z ^ 2 := by
    by_cases h : z = 0
    · simp [h, euclNorm]
    · simp [spinActionKernel, h, hz]
  calc
    _ = ∑ z ∈ spinActionSites σ, |κ z| * euclNorm z ^ 2 := Finset.sum_congr rfl he
    _ ≤ ∑ z ∈ spinActionSites σ,
        (2 / F.rate ^ 2) * (Real.exp (F.rate * euclNorm z) * |κ z|) := by
      apply Finset.sum_le_sum
      intro z _
      calc
        _ ≤ |κ z| * ((2 / F.rate ^ 2) * Real.exp (F.rate * euclNorm z)) := by
          gcongr
          exact hw z
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      gcongr
      exact hκ.decay _

omit [Fintype G] in
/-- Zero mass removes the order-one radial term of the projected kinetic force. -/
theorem radial_identity (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {σ : ℝ} (hσ : 1 ≤ σ) (q : Config G n) (x : G) :
    inner ℝ (q x : Amb n) (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z •
      (q (x + T.proj z) : Amb n)) =
      -(1 / 2 : ℝ) * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
        ‖(q (x + T.proj z) : Amb n) - q x‖ ^ 2 := by
  have he (z : Lattice) : ‖(q (x + T.proj z) : Amb n) - q x‖ ^ 2 =
      2 - 2 * inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n) := by
    rw [norm_sub_sq_real, real_inner_comm]
    simp
    ring
  simp_rw [inner_sum, real_inner_smul_right, he, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, cut_kernel_mass hκ hσ, zero_mul, zero_sub]
  simp_rw [mul_left_comm (spinActionKernel σ κ _) 2, ← Finset.mul_sum]
  ring

/-- The radial error is bounded by chord moments of order twice the desired order. -/
theorem radial_lp (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {σ : ℝ} (hσ : 1 ≤ σ) {b : ℝ} (hb : 0 < b)
    (μ : Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p) (x : G)
    {D : ℝ} (hD : 0 ≤ D)
    (hch : ∀ z, eLpNorm (fun q : Config G n => (q (x + T.proj z) : Amb n) - q x)
      ((2 * p : ℝ≥0) : ℝ≥0∞) μ ≤
        ENNReal.ofReal (D * euclNorm z * spinNoise b)) :
    eLpNorm (fun q : Config G n => b * inner ℝ (q x : Amb n)
      (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z • (q (x + T.proj z) : Amb n)))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (D ^ 2 * F.upper / F.rate ^ 2) := by
  classical
  let S := spinActionSites σ
  let k := spinActionKernel σ κ
  let f (z : Lattice) (q : Config G n) := (q (x + T.proj z) : Amb n) - q x
  have hsm (z : Lattice) : Continuous (f z) := by dsimp [f]; fun_prop
  have hnoise : spinNoise b ^ 2 = b⁻¹ := by
    unfold spinNoise
    rw [inv_pow, Real.sq_sqrt hb.le]
  have hq (z : Lattice) :
      eLpNorm (fun q => ‖f z q‖ ^ 2) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal ((D * euclNorm z) ^ 2 / b) := by
    have hh := eLpNorm_norm_rpow (μ := μ) (p := (p : ℝ≥0∞)) (f z)
      (hsm z).stronglyMeasurable.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
    norm_cast at hh
    rw [hh, mul_comm p 2]
    refine (pow_le_pow_left' (hch z) 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg hD (ObsTorus.euclNorm_nonneg z))
      (by unfold spinNoise; positivity)), mul_pow, hnoise, div_eq_mul_inv]
  let g z : Config G n → ℝ := k z • (fun q => ‖f z q‖ ^ 2)
  have he : (fun q : Config G n => b * inner ℝ (q x : Amb n)
      (∑ z ∈ S, k z • (q (x + T.proj z) : Amb n))) =
      (-b / 2) • ∑ z ∈ S, g z := by
    funext q
    rw [radial_identity T hκ hσ q x]
    simp [g, S, k, f, Finset.sum_apply]
    ring
  change eLpNorm (fun q : Config G n => b * inner ℝ (q x : Amb n)
    (∑ z ∈ S, k z • (q (x + T.proj z) : Amb n))) _ _ ≤ _
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_div, abs_neg,
    abs_of_pos hb, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_left (eLpNorm_sum_le hp') zero_le).trans ?_
  have hg (z : Lattice) :
      eLpNorm (g z) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (|k z| * ((D * euclNorm z) ^ 2 / b)) := by
    dsimp only [g]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact hq z
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hg z) zero_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hEq : b / 2 * ∑ z ∈ S, |k z| * ((D * euclNorm z) ^ 2 / b) =
      D ^ 2 / 2 * ∑ z ∈ S, |k z| * euclNorm z ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    field_simp
  rw [hEq]
  have h := mul_le_mul_of_nonneg_left (cut_kernel_second hκ σ)
    (show 0 ≤ D ^ 2 / 2 by positivity)
  convert h using 1; ring

omit [Fintype G] in
/-- Uniform error from cutting the kernel and changing the stiffness. -/
theorem force_error (T : Periods G) {κ k : Lattice → ℝ} (S : Finset Lattice)
    (hk : ∀ z ∉ S, k z = 0)
    (hκ : Summable fun z => |κ z|) (hδ : Summable fun z => |k z - κ z|)
    {b B M C D : ℝ} (hb : 0 ≤ b) (hB : |b - B| ≤ M)
    (hC : ∑' z, |κ z| ≤ C) (hD : ∑' z, |k z - κ z| ≤ D)
    (q : Config G n) (x : G) :
    ‖b • (∑ z ∈ S, k z • (q (x + T.proj z) : Amb n)) -
      B • (∑' z, κ z • (q (x + T.proj z) : Amb n))‖ ≤ b * D + M * C := by
  let v (z : Lattice) : Amb n := q (x + T.proj z)
  have hs (a : Lattice → ℝ) (ha : Summable fun z => |a z|) :
      Summable fun z => a z • v z := by
    apply ha.of_norm_bounded
    intro z
    simp [v, norm_smul, Real.norm_eq_abs]
  have hsκ := hs κ hκ
  have hsδ := hs (fun z => k z - κ z) hδ
  have he : (∑ z ∈ S, k z • v z) =
      (∑' z, (k z - κ z) • v z) + ∑' z, κ z • v z := by
    have hf : (∑' z : Lattice, k z • v z) = ∑ z ∈ S, k z • v z :=
      tsum_eq_sum (fun z hz => by rw [hk z hz, zero_smul])
    rw [← hsδ.tsum_add hsκ, ← hf]
    exact tsum_congr fun z => by rw [← add_smul, sub_add_cancel]
  have hnorm (a : Lattice → ℝ) (ha : Summable fun z => |a z|) :
      ‖∑' z, a z • v z‖ ≤ ∑' z, |a z| := by
    have hnorm : (fun z => ‖a z • v z‖) = fun z => |a z| := by
      funext z
      simp [v, norm_smul, Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hnorm.symm ▸ ha)).trans_eq (congrArg tsum hnorm)
  change ‖b • (∑ z ∈ S, k z • v z) - B • (∑' z, κ z • v z)‖ ≤ _
  rw [he, smul_add, add_sub_assoc, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hnorm _ hδ).trans hD) hb)
    (mul_le_mul hB ((hnorm _ hκ).trans hC) (norm_nonneg _) ((abs_nonneg _).trans hB))

end
end SigmaModel.FieldKinetic
