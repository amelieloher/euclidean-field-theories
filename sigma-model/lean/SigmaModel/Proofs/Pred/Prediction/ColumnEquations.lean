module

public import SigmaModel.Proofs.Pred.Prediction.Average
public import SigmaModel.Proofs.Pred.Prediction.RowProduct

/-! Plane normal equations and row mass, P2:L2433. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact ObsFold

private theorem liftA_row (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (K : Lattice → Lattice → ℝ)
    (hK : ∃ N : ℝ, ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ N) :
    ∃ N : ℝ, ∀ x, Summable (fun y => |g.liftA φ K x y|) ∧
      (∑' y, |g.liftA φ K x y|) ≤ N := by
  obtain ⟨N,hN⟩ := hK
  obtain ⟨r,_,_,_,hQ⟩ := ((liftQ_abs g hφ).transpose.mul (liftQ_abs g hφ)).2
  simp only [KernelLe,Bg.KernelBound,zero_mul,Real.exp_zero,one_mul,Real.norm_eq_abs] at hQ
  refine ⟨N+r,fun x => ?_⟩
  rw [liftA_eq]
  have hS := (hN x).1.add (hQ.1 x).1
  have hle (y : Lattice) : |K x y + kerMul (kerT (g.liftQ φ)) (g.liftQ φ) x y| ≤
      |K x y| + |kerMul (kerT (g.liftQ φ)) (g.liftQ φ) x y| := abs_add_le _ _
  have hs := hS.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hs,(hs.tsum_le_tsum hle hS).trans ?_⟩
  rw [(hN x).1.tsum_add (hQ.1 x).1]
  exact add_le_add (hN x).2 (hQ.1 x).2

private theorem liftA_mass (g : Grid) {φ : ℝ → ℝ}
    (K : Lattice → Lattice → ℝ) (hK : ∀ x, HasSum (K x) 0)
    (hQ : ∀ Y, HasSum (g.liftQ φ Y) 1) (x : Lattice) :
    HasSum (g.liftA φ K x) (g.liftQ φ (g.liftIndex x) x) := by
  let q := g.liftQ φ (g.liftIndex x)
  have he : g.liftA φ K x = fun y => K x y + q x * q y := by
    funext y
    unfold Grid.liftA
    by_cases h : g.liftIndex x = g.liftIndex y
    · simp [h,q]
    · simp [h,q,liftQ_eq_zero g φ (Ne.symm h)]
  rw [he]
  simpa only [zero_add,mul_one] using (hK x).add ((hQ (g.liftIndex x)).mul_left (q x))

theorem column_solves (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (K G : Lattice → Lattice → ℝ)
    (hG : g.IsLiftInverse φ K G) (hGb : AbsBound G)
    (hK : ∃ N : ℝ, ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ N)
    (Y : Lattice) :
    Solves (g.liftA φ K) (fun x => g.liftP φ G x Y) (g.liftQ φ Y) 0 := by
  let A := g.liftA φ K
  let q := g.liftQ φ Y
  let P := g.liftP φ G
  have hP : P = kerMul G (kerT (g.liftQ φ)) := rfl
  have hPb : AbsBound P := hP ▸ (hGb.mul (liftQ_abs g hφ).transpose).2
  have hPc : Summable (fun x => |P x Y|) := by
    simpa only [Real.norm_eq_abs] using hPb.col Y
  let m := ∑' x, |P x Y|
  have hm (x : Lattice) : |P x Y| ≤ m := hPc.le_tsum x (fun _ _ => abs_nonneg _)
  have hs : Summable (fun x => P x Y ^ 2) :=
    (hPc.mul_left m).of_nonneg_of_le (fun _ => sq_nonneg _) fun x => by
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hm x) (abs_nonneg _)
  refine ⟨hs,fun x => ?_⟩
  obtain ⟨N,hN⟩ := liftA_row g hφ K hK
  obtain ⟨r,_,_,_,hGr⟩ := hGb
  simp only [KernelLe,Bg.KernelBound,zero_mul,Real.exp_zero,one_mul,Real.norm_eq_abs] at hGr
  have hJ (y : Lattice) : Summable (fun z => |G y z * q z|) ∧
      (∑' z, |G y z * q z|) ≤ r := by
    have hle (z : Lattice) : |G y z * q z| ≤ |G y z| := by
      rw [abs_mul,abs_of_nonneg (liftQ_nonnegative g hφ Y z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (liftQ_le_one g hφ Y z)
    have hs := (hGr.1 y).1.of_nonneg_of_le (fun _ => abs_nonneg _) hle
    exact ⟨hs,(hs.tsum_le_tsum hle (hGr.1 y).1).trans (hGr.1 y).2⟩
  obtain ⟨hp,he⟩ := row_product_sum (hN x).1 hJ
  have hs' : Summable (fun y => A x y * P y Y) := by
    have hh := hp.prod
    simpa only [P,Grid.liftP,q,← tsum_mul_left] using hh
  have hsum : (∑' y, A x y * P y Y) = q x + div 0 x := by
    simp only [div,Pi.zero_apply,sub_self,Finset.sum_const_zero,add_zero]
    calc
      _ = ∑' y, ∑' z, A x y * (G y z * q z) := by simp [P,Grid.liftP,q,tsum_mul_left]
      _ = ∑' z, ∑' y, A x y * (G y z * q z) := hp.tsum_comm.symm
      _ = ∑' z, (if x = z then 1 else 0) * q z := by
        apply tsum_congr
        intro z
        simp only [← mul_assoc,tsum_mul_right]
        rw [(hG x z).1.tsum_eq]
      _ = q x := by rw [tsum_eq_single x] <;> simp_all [eq_comm]
  rw [← hsum]
  exact hs'.hasSum

theorem column_row_mass (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (K G : Lattice → Lattice → ℝ)
    (hG : g.IsLiftInverse φ K G) (hGb : AbsBound G)
    (hK : ∀ x, HasSum (K x) 0)
    (hKr : ∃ N : ℝ, ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ N)
    (hQ : ∀ Y, HasSum (g.liftQ φ Y) 1) (x : Lattice) :
    HasSum (g.liftP φ G x) 1 := by
  let A := g.liftA φ K
  let q := g.liftQ φ
  let P := g.liftP φ G
  have hP : P = kerMul G (kerT q) := rfl
  have hPb : AbsBound P := hP ▸ (hGb.mul (liftQ_abs g hφ).transpose).2
  obtain ⟨N,hN⟩ := liftA_row g hφ K hKr
  have hx : Summable (fun y => |G x y|) := by
    simpa only [Real.norm_eq_abs] using hGb.row x
  have hA := (row_product_sum hx hN).2
  have he : (∑' y, G x y * q (g.liftIndex y) y) = 1 := by
    calc
      _ = ∑' y, G x y * ∑' z, A y z := by
        apply tsum_congr
        intro y
        rw [(liftA_mass g K hK hQ y).tsum_eq]
      _ = ∑' z, ∑' y, G x y * A y z := hA.symm
      _ = ∑' z : Lattice, if x = z then 1 else 0 := by
        exact tsum_congr fun z => (hG x z).2.tsum_eq
      _ = 1 := by rw [tsum_eq_single x] <;> simp_all [eq_comm]
  have hqrow (y : Lattice) : Summable (fun Z => |q Z y|) ∧ (∑' Z, |q Z y|) ≤ 1 := by
    change Summable (fun Z => |g.liftQ φ Z y|) ∧ (∑' Z, |g.liftQ φ Z y|) ≤ 1
    simp only [abs_of_nonneg (liftQ_nonnegative g hφ _ _)]
    exact ⟨(liftQ_column_sum g φ y).summable,
      (liftQ_column_sum g φ y).tsum_eq.le.trans (liftQ_le_one g hφ _ _)⟩
  have hsum := (row_product_sum hx hqrow).2
  have hs : Summable (P x) := (hPb.row x).of_norm
  have hh : (∑' Y, P x Y) = 1 := by
    change (∑' Y, ∑' y, G x y * q Y y) = 1
    rw [hsum]
    exact (tsum_congr fun y => by rw [(liftQ_column_sum g φ y).tsum_eq]).trans he
  rw [← hh]
  exact hs.hasSum

end SigmaModel.Pred.Prediction


