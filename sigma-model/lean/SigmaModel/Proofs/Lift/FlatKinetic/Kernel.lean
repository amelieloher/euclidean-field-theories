module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Spin.Smoothing.Kernel
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# The kernel estimates for `LiftFlatKinetic`

L3870 and L3892–L3894 use the compensated kernel in the action and the full
kernel in the comparison quadratic. Folding preserves the absolute tail bound.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftFlatProof

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

@[expose] def foldConv (T : Periods G) (κ : Lattice → ℝ) : Matrix G G ℝ :=
  Matrix.of (foldKernel T.lift T.proj (convKer κ))

private theorem shift_summable {κ : Lattice → ℝ}
    (hκ : Summable fun z => |κ z|) (a : Lattice) :
    Summable (fun z => |κ (z - a)|) :=
  (Equiv.subRight a).summable_iff.mpr hκ

theorem foldConv_row (T : Periods G) {κ : Lattice → ℝ}
    (hκ : Summable fun z => |κ z|) (x : G) (f : G → ℝ) :
    ∑ y, foldConv T κ x y * f y = ∑' z, κ z * f (x + T.proj z) := by
  let a := T.lift x
  let P := fun z => κ (z - a) * f (T.proj z)
  let C := ∑ y, |f y|
  have hP : Summable P := ((shift_summable hκ a).mul_right C).of_norm_bounded fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ (T.proj z)))
      (abs_nonneg _)
  calc
    _ = ∑' z, P z := by
      rw [← (hP.hasSum.tsum_fiberwise T.proj).tsum_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [foldConv, Matrix.of_apply, foldKernel, convKer, ← tsum_mul_right]
      exact tsum_congr fun z => by
        change κ (z.val - a) * f y = κ (z.val - a) * f (T.proj z.val)
        rw [z.property]
    _ = _ := by
      rw [← (Equiv.addLeft a).tsum_eq P]
      refine tsum_congr fun z => ?_
      simp [P, a, add_sub_cancel_left, T.proj_lift]

theorem foldConv_abs (T : Periods G) {κ : Lattice → ℝ}
    (hκ : Summable fun z => |κ z|) (x : G) :
    ∑ y, |foldConv T κ x y| ≤ ∑' z, |κ z| := by
  classical
  have hs := shift_summable hκ (T.lift x)
  calc
    _ ≤ ∑ y, ∑' z : {z // T.proj z = y}, |κ (z - T.lift x)| := by
      refine Finset.sum_le_sum fun y _ => ?_
      have h := hs.subtype (fun z => T.proj z = y)
      have hn : Summable fun z : {z // T.proj z = y} => ‖κ (z.val - T.lift x)‖ := by
        rw [show (fun z : {z // T.proj z = y} => ‖κ (z.val - T.lift x)‖) =
            (fun z => |κ (z - T.lift x)|) ∘ Subtype.val by
          funext z; exact Real.norm_eq_abs _]
        exact h
      simpa only [foldConv, Matrix.of_apply, foldKernel, convKer, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm hn
    _ = ∑' z, |κ (z - T.lift x)| := by
      exact (tsum_fintype _).symm.trans (hs.hasSum.tsum_fiberwise T.proj).tsum_eq
    _ = _ := (Equiv.subRight (T.lift x)).tsum_eq (fun z => |κ z|)

omit [Fintype G] in
theorem foldConv_sub (T : Periods G) {κ ν : Lattice → ℝ}
    (hκ : Summable fun z => |κ z|) (hν : Summable fun z => |ν z|) (x y : G) :
    foldConv T κ x y - foldConv T ν x y = foldConv T (fun z => κ z - ν z) x y := by
  have hs (μ : Lattice → ℝ) (hμ : Summable fun z => |μ z|) :
      Summable fun z : {z // T.proj z = y} => μ (z.val - T.lift x) := by
    apply Summable.of_norm
    rw [show (fun z : {z // T.proj z = y} => ‖μ (z.val - T.lift x)‖) =
        (fun z => |μ (z - T.lift x)|) ∘ Subtype.val by
      funext z; exact Real.norm_eq_abs _]
    exact (shift_summable hμ (T.lift x)).subtype (fun z => T.proj z = y)
  exact ((hs κ hκ).tsum_sub (hs ν hν)).symm

theorem form_abs_summable {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Summable fun z => |κ z| := by
  apply summable_of_sum_le (fun z => abs_nonneg (κ z))
  intro S
  refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))

theorem kernel_zero_mem {σ : ℝ} (hσ : 1 ≤ σ) : (0 : Lattice) ∈ spinActionSites σ := by
  refine Finset.mem_filter.mpr ⟨spinWindow_centre 0 _, ?_⟩
  simpa [euclNorm] using (pow_nonneg (zero_le_one.trans hσ) 5)

theorem kernel_abs_weighted {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    ∑ z ∈ spinActionSites σ, Real.exp (F.rate * euclNorm z) * |spinActionKernel σ κ z| ≤
      2 * max 1 F.upper := by
  classical
  let S := spinActionSites σ
  have h0 : (0 : Lattice) ∈ S := kernel_zero_mem hσ
  have h1 (z) (hz : z ∈ S.erase 0) : spinActionKernel σ κ z = κ z := by
    obtain ⟨hne, hz'⟩ := Finset.mem_erase.mp hz
    simp [spinActionKernel, hne, (show z ∈ spinActionSites σ from hz')]
  have hh : ∑ z ∈ S.erase 0, |κ z| ≤ F.upper := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay (S.erase 0))
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  rw [← Finset.sum_erase_add _ _ h0]
  have hd : Real.exp (F.rate * euclNorm (0 : Lattice)) * |spinActionKernel σ κ 0| ≤
      F.upper := by
    simp only [euclNorm, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_zero, mul_zero, Real.exp_zero, one_mul, spinActionKernel, ite_true, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hh
  have hmain : ∑ z ∈ S.erase 0, Real.exp (F.rate * euclNorm z) *
      |spinActionKernel σ κ z| ≤ F.upper := by
    calc
      _ = ∑ z ∈ S.erase 0, Real.exp (F.rate * euclNorm z) * |κ z| :=
        Finset.sum_congr rfl fun z hz => by rw [h1 z hz]
      _ ≤ _ := hκ.decay (S.erase 0)
  exact (add_le_add hmain hd).trans (by linarith [le_max_right 1 F.upper])

theorem kernel_summable {κ : Lattice → ℝ} {σ : ℝ} (hσ : 1 ≤ σ) :
    HasSum (fun z => |spinActionKernel σ κ z|) (∑ z ∈ spinActionSites σ,
      |spinActionKernel σ κ z|) := by
  classical
  refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
  have hne : z ≠ 0 := fun e => hz (e ▸ kernel_zero_mem hσ)
  simp [spinActionKernel, hne, hz]

theorem kernel_fold_row (T : Periods G) (κ : Lattice → ℝ) {σ : ℝ} (hσ : 1 ≤ σ)
    (x : G) (f : G → ℝ) :
    ∑ y, foldConv T (spinActionKernel σ κ) x y * f y =
      ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * f (x + T.proj z) := by
  classical
  rw [foldConv_row T (kernel_summable hσ).summable]
  refine tsum_eq_sum fun z hz => ?_
  have hne : z ≠ 0 := fun e => hz (e ▸ kernel_zero_mem hσ)
  simp [spinActionKernel, hne, hz]

theorem kernel_sum_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) : ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z = 0 := by
  obtain ⟨_, _, _, _, h⟩ := SpinActionKernelSpec.proof F
  refine (h κ hκ σ hσ).2.1.unique ?_ |>.symm
  classical
  refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
  have hne : z ≠ 0 := fun e => hz (e ▸ kernel_zero_mem hσ)
  simp [spinActionKernel, hne, hz]

theorem folded_tail (F : FormClass) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (κ : Lattice → ℝ),
      IsForm F κ → ∀ σ ≥ 1, ∀ x,
      ∑ y, |foldConv T (spinActionKernel σ κ) x y - foldConv T κ x y| ≤
        C * Real.exp (-c * σ ^ 5) := by
  obtain ⟨c, C, hc, hC, h⟩ := SpinActionKernelSpec.proof F
  refine ⟨c, C, hc, hC, ?_⟩
  intro G _ _ T κ hκ σ hσ x
  obtain ⟨-, -, hs, hsum⟩ := h κ hκ σ hσ
  simp_rw [foldConv_sub T (kernel_summable hσ).summable (form_abs_summable hκ)]
  exact (foldConv_abs T hs x).trans hsum

end
end SigmaModel.LiftFlatProof
