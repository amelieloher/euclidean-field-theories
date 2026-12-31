module

public import SigmaModel.Proofs.Spin.SameAncestor.Sharp
public import SigmaModel.Proofs.Spin.Source.SharpRows
public import SigmaModel.Proofs.Spin.Contraction.WindowRows

/-! L3723–L3727: canonical pushforwards of the mass-restored rows onto
the auxiliary fine quotient retain their weighted differences. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace SpinSource SpinContraction ObsTorus

/-- A finite row pushed through a label function. -/
@[expose] noncomputable def pushRow {I J : Type} [Fintype I] (ι : I → J) (p : I → ℝ) :
    J → ℝ := by
  classical
  exact fun j => ∑ i, if ι i = j then p i else 0

theorem pushRow_read {I J E : Type} [Fintype I] [Fintype J]
    [AddCommMonoid E] [Module ℝ E] (ι : I → J) (p : I → ℝ) (f : J → E) :
    ∑ j, pushRow ι p j • f j = ∑ i, p i • f (ι i) := by
  classical
  simp only [pushRow,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_smul]

theorem pushRow_sub {I J : Type} [Fintype I] (ι : I → J) (p q : I → ℝ) :
    pushRow ι (p-q) = pushRow ι p - pushRow ι q := by
  classical
  funext j
  simp only [pushRow,Pi.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

/-- Nonnegative weighted absolute mass does not increase in pushforward. -/
theorem pushRow_weight {I J : Type} [Fintype I] [Fintype J] (ι : I → J) (p : I → ℝ)
    (w : J → ℝ) (h : ∀ j, 0 ≤ w j) :
    ∑ j, w j*|pushRow ι p j| ≤ ∑ i, w (ι i) * |p i| := by
  classical
  calc
    _ ≤ ∑ j, w j*∑ i, |if ι i = j then p i else 0| := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (h j)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [abs_ite,mul_ite]

/-- The auxiliary row family has uniform mass and budget, and differences
are bounded by twice the planar common-centre defect. -/
theorem push_sharp_rows {L r : ℕ} [NeZero L] (g : StepGrid) (o : Lattice)
    (Y : spinWindow o r) (hY : Y.1 = o)
    {c B δ : ℝ} (hc : 0 < c) (_hB : 0 ≤ B) (_hδ : 0 ≤ δ)
    {U : Type} (s : Finset U) (p : U → Lattice → ℝ)
    (hp : ∀ x ∈ s, HasSum (p x) 1 ∧ StarLe c o (p x) B)
    (hd : ∀ x ∈ s, ∀ y ∈ s, StarLe c o (fun z => p x z-p y z) δ) :
    let T := (spinAux L r).per 0
    let ι := fun y : spinWindow o r => inputLabel g o y.1
    let q := fun x => pushRow ι (spinSharp Y r (p x))
    (∀ x ∈ s, (∑ y, q x y) = 1 ∧
      (∑ y, Real.exp (c*T.dist (inputLabel g o o) y) * |q x y|) ≤ 1+2*B) ∧
    (∀ x ∈ s, ∀ y ∈ s,
      (∑ v, Real.exp (c*T.dist (inputLabel g o o) v) * |q x v-q y v|) ≤ 2*δ) := by
  intro T ι q
  let w := fun y => Real.exp (c*T.dist (inputLabel g o o) y)
  have hweight (y : spinWindow o r) :
      w (ι y) ≤ weight c (euclNorm (y.1-Y.1)) := by
    have h := inputLabel_dist_le (L := L) (r := r) g o y.1
    rw [hY]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc.le)).trans
      (by
        unfold weight
        exact le_mul_of_one_le_left (Real.exp_nonneg _)
          (one_le_pow₀ (by linarith [euclNorm_nonneg (y.1-o)])))
  constructor
  · intro x hx
    have hmass := pushRow_read ι (spinSharp Y r (p x)) (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at hmass
    refine ⟨hmass.trans (SpinLinearBounds.sharp_mass Y r (hp x hx).1),?_⟩
    have h := sharp_weight_bound Y r hc.le (hY.symm ▸ (hp x hx).2)
    rw [(hp x hx).1.tsum_eq,abs_one] at h
    exact (pushRow_weight ι _ w (fun _ => Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hweight y) (abs_nonneg _)).trans h)
  · intro x hx y hy
    change (∑ v, w v * |(q x-q y) v|) ≤ _
    rw [show q x-q y = pushRow ι (spinSharp Y r (p x)-spinSharp Y r (p y)) from
      (pushRow_sub ι _ _).symm]
    have h := sharp_sub_weight Y r hc.le (hp x hx).1 (hp y hy).1 (hY.symm ▸ hd x hx y hy)
    exact (pushRow_weight ι _ w (fun _ => Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hweight v) (abs_nonneg _)).trans h)

end SigmaModel.SpinSameAncestor
