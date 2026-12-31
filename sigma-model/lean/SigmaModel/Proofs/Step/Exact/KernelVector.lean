module

public import SigmaModel.Proofs.Step.PolynomialSums.Vector
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Coefficientwise kernel algebra for the exact formal identities (L1899–L1903). -/

public section

namespace SigmaModel.ExactKernel

open ObsFold PolynomialSums

variable {X X' A B D : Type}

theorem kerVec_coeff (K : A → B → ℝ) (U : B → FormalVec X X') (x : A)
    (a : Leg X X') (j : ℕ) (m : Monomial X X') :
    MvPowerSeries.coeff m (PowerSeries.coeff j (kerVec K U x a)) =
      ∑' y, K x y * MvPowerSeries.coeff m (PowerSeries.coeff j (U y a)) := by
  rw [kerVec, formalSum, PowerSeries.coeff_mk]
  rfl

theorem summable_mul_coeff {K : A → B → ℝ} (hK : AbsBound K)
    {U : B → FormalVec X X'} (hU : UniformVec U) (x : A) (a : Leg X X') (j : ℕ)
    (m : Monomial X X') :
    Summable (fun y => K x y * MvPowerSeries.coeff m (PowerSeries.coeff j (U y a))) := by
  obtain ⟨C, hC, hc⟩ := hU j m
  apply Summable.of_norm_bounded ((hK.row x).mul_right C)
  intro y
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc (y,a)) (abs_nonneg _)

theorem kerVec_sub {K : A → B → ℝ} (hK : AbsBound K)
    {U V : B → FormalVec X X'} (hU : UniformVec U) (hV : UniformVec V) :
    kerVec K (fun y => U y - V y) = fun x => kerVec K U x - kerVec K V x := by
  funext x a
  ext j m
  simp only [kerVec_coeff, Pi.sub_apply, map_sub, mul_sub]
  exact (summable_mul_coeff hK hU x a j m).tsum_sub
    (summable_mul_coeff hK hV x a j m)

theorem kerVec_mul {K : A → B → ℝ} {L : B → D → ℝ} (hK : AbsBound K)
    (hL : AbsBound L) {U : D → FormalVec X X'} (hU : UniformVec U) :
    kerVec K (kerVec L U) = kerVec (kerMul K L) U := by
  funext x a
  ext j m
  let f := fun z => MvPowerSeries.coeff m (PowerSeries.coeff j (U z a))
  obtain ⟨C, hC, hc⟩ := hU j m
  have hs : Summable (fun p : B × D => K x p.1 * L p.1 p.2 * f p.2) := by
    apply Summable.of_norm_bounded ((hK.rowProduct hL x).mul_right C)
    intro p
    rw [norm_mul, Real.norm_eq_abs (f p.2)]
    exact mul_le_mul_of_nonneg_left (hc (p.2,a)) (norm_nonneg _)
  simp only [kerVec_coeff, kerMul, ← tsum_mul_left, ← tsum_mul_right]
  change (∑' y, ∑' z, K x y * (L y z * f z)) =
    ∑' z, ∑' y, K x y * L y z * f z
  simp only [← mul_assoc]
  exact hs.tsum_comm.symm

theorem kerVec_one (U : A → FormalVec X X') : kerVec kerOne U = U := by
  classical
  funext x a
  ext j m
  rw [kerVec_coeff, tsum_eq_single x]
  · simp [kerOne]
  · intro y hy
    simp [kerOne, Ne.symm hy]

theorem kerVec_zero (U : B → FormalVec X X') :
    kerVec (fun (_ : A) (_ : B) => 0) U = 0 := by
  funext x a
  ext j m
  simp [kerVec_coeff]

theorem kerVec_add_kernel {K L : A → B → ℝ} (hK : AbsBound K) (hL : AbsBound L)
    {U : B → FormalVec X X'} (hU : UniformVec U) :
    kerVec (fun x y => K x y + L x y) U = fun x => kerVec K U x + kerVec L U x := by
  funext x a
  ext j m
  simp only [kerVec_coeff, Pi.add_apply, map_add, add_mul]
  exact (summable_mul_coeff hK hU x a j m).tsum_add
    (summable_mul_coeff hL hU x a j m)

theorem kerVec_sub_kernel {K L : A → B → ℝ} (hK : AbsBound K) (hL : AbsBound L)
    {U : B → FormalVec X X'} (hU : UniformVec U) :
    kerVec (fun x y => K x y - L x y) U = fun x => kerVec K U x - kerVec L U x := by
  funext x a
  ext j m
  simp only [kerVec_coeff, Pi.sub_apply, map_sub, sub_mul]
  exact (summable_mul_coeff hK hU x a j m).tsum_sub
    (summable_mul_coeff hL hU x a j m)

theorem kerVec_sum_elim {E : Type} {K : A → B → ℝ} {L : A → E → ℝ}
    (hK : AbsBound K) (hL : AbsBound L) {U : B → FormalVec X X'}
    {V : E → FormalVec X X'} (hU : UniformVec U) (hV : UniformVec V) :
    kerVec (fun x => Sum.elim (K x) (L x)) (Sum.elim U V) =
      fun x => kerVec K U x + kerVec L V x := by
  funext x a
  ext j m
  simp only [kerVec_coeff, Pi.add_apply, map_add]
  let f : B ⊕ E → ℝ := fun y => Sum.elim (K x) (L x) y *
    MvPowerSeries.coeff m (PowerSeries.coeff j (Sum.elim U V y a))
  change (∑' y, f y) = (∑' y, f (Sum.inl y)) + ∑' y, f (Sum.inr y)
  have hs : Summable (f ∘ Sum.inl) := summable_mul_coeff hK hU x a j m
  have ht : Summable (f ∘ Sum.inr) := summable_mul_coeff hL hV x a j m
  exact hs.tsum_sum ht

end SigmaModel.ExactKernel
