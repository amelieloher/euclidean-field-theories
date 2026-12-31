module

public import SigmaModel.Proofs.Compact.Covariance.Coercivity
public import SigmaModel.Proofs.Compact.Covariance.Distance
public import SigmaModel.Proofs.Compact.Covariance.RealResolvent

/-! Covariance and constant reproduction on cut grids (P2:L1029, L1035–1039, L1049).
-/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel

namespace CompactCovarianceAux

private theorem precision_decay (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {c C rate : ℝ} (hr : 0 < rate) (hC : 0 < C)
    (K : Matrix g.X g.X ℝ) (hK : IsQuadratic c C rate K) (x y : g.X) :
    |g.A φ K x y| ≤ (C + Real.exp (rate * (2 * (g.L + 1) : ℕ))) *
      Real.exp (-rate * siteDist x y) := by
  obtain ⟨hn, hs, hz⟩ := weights g hg hL hφ
  have hQ (Y : g.Y) (z : g.X) : g.Q φ Y z ≤ 1 := by
    rw [← hs Y]
    exact Finset.single_le_sum (fun z _ => hn Y z) (Finset.mem_univ z)
  have hterm : ((g.Q φ).transpose * g.Q φ) x y =
      g.Q φ (g.index x) x * g.Q φ (g.index x) y := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    apply Finset.sum_eq_single (g.index x)
    · intro Y _ hY
      rw [hz Y x (Ne.symm hY), zero_mul]
    · simp
  have hQdecay : |g.Q φ (g.index x) x * g.Q φ (g.index x) y| ≤
      Real.exp (rate * (2 * (g.L + 1) : ℕ)) * Real.exp (-rate * siteDist x y) := by
    by_cases hi : g.index y = g.index x
    · rw [abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
      have hh : g.Q φ (g.index x) x * g.Q φ (g.index x) y ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (hQ _ x) (hQ _ y) (hn _ _) zero_le_one
      refine hh.trans ?_
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hd : (siteDist x y : ℝ) ≤ ((2 * (g.L + 1) : ℕ) : ℝ) := by
        exact_mod_cast blockDiameter g hg hi.symm
      nlinarith [mul_le_mul_of_nonneg_left hd hr.le]
    · rw [hz _ _ hi, mul_zero, abs_zero]
      positivity
  have hk := hK.2.2.2 x y
  have hk' : |K x y| ≤ C * Real.exp (-rate * siteDist x y) := hk.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hd : 0 ≤ (siteDist x y : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hr.le hd])) hC.le)
  rw [Grid.A, Matrix.add_apply, hterm]
  exact (abs_add_le _ _).trans ((add_le_add hk' hQdecay).trans_eq (by ring))

private theorem prediction_constant (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hK : ∀ x, ∑ y, K x y = 0) (hQ : ∀ Y, ∑ x, g.Q φ Y x = 1)
    (hC : g.C φ K * g.A φ K = 1) : ∀ x, ∑ Y, g.P φ K x Y = 1 := by
  classical
  let e : g.X → ℝ := fun _ => 1
  let E : g.Y → ℝ := fun _ => 1
  have hKe : K *ᵥ e = 0 := by
    funext x
    simpa [Matrix.mulVec, dotProduct, e] using hK x
  have hQe : g.Q φ *ᵥ e = E := by
    funext Y
    simpa [Matrix.mulVec, dotProduct, e, E] using hQ Y
  have hAe : g.A φ K *ᵥ e = (g.Q φ).transpose *ᵥ E := by
    rw [Grid.A, Matrix.add_mulVec, hKe, zero_add, ← Matrix.mulVec_mulVec, hQe]
  have hPe : g.P φ K *ᵥ E = e := by
    rw [Grid.P, ← Matrix.mulVec_mulVec, ← hAe, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]
  intro x
  simpa [Matrix.mulVec, dotProduct, E, e] using congrFun hPe x

end CompactCovarianceAux

open CompactCovarianceAux

theorem CompactCovariance.proof : CompactCovariance.Stmt := by
  intro φ hφ c C rate hc hC hr L hL
  let d := 2 * (L + 1)
  let N := ((2 * d + 1 : ℕ) : ℝ) ^ 2
  let a := min (2 * c / (d : ℝ) ^ 2) 1 / (2 * N)
  let C' := C + Real.exp (rate * d)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := div_pos (lt_min (by positivity) zero_lt_one) (by positivity)
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  obtain ⟨κ, hκ, hmass⟩ := expMass (show 0 < rate / 4 by positivity)
  obtain ⟨hη, hct⟩ := realCombesThomas C' rate a κ hC' hr ha hκ.le
  refine ⟨a, 2 * a⁻¹, Bg.combesThomasRate C' rate a κ, ha, by positivity, hη, ?_⟩
  intro g K hg hLg hK
  have hcoer (f : g.X → ℝ) : a * ∑ x, f x ^ 2 ≤ quadratic (g.A φ K) f := by
    simpa only [a, N, d, hLg] using coercive g hg (hLg ▸ hL) hφ hc K hK f
  let : PseudoMetricSpace g.X :=
    { dist := fun x y => siteDist x y
      dist_self := fun x => by simp [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl]
      dist_comm := fun x y => by rw [Bg.PathGeometry.dist_comm x y]
      dist_triangle := fun x y z => by exact_mod_cast Bg.PathGeometry.dist_triangle x y z }
  have hdec (x y : g.X) : |g.A φ K x y| ≤ C' * Real.exp (-rate * dist x y) := by
    change _ ≤ C' * Real.exp (-rate * (siteDist x y : ℝ))
    simpa only [C', d, hLg] using precision_decay g hg (hLg ▸ hL) hφ hr hC K hK x y
  have hm (x : g.X) : ∑ y, Real.exp (-(rate / 4) * dist x y) ≤ κ := hmass g.fine x
  obtain ⟨hu, hInv⟩ := hct g.X (g.A φ K) hdec hm hcoer
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hleft : g.C φ K * g.A φ K = 1 := Matrix.nonsing_inv_mul _ hdet
  have hright : g.A φ K * g.C φ K = 1 := Matrix.mul_nonsing_inv _ hdet
  refine ⟨hcoer, hleft, hright, hInv, ?_, ?_⟩
  · rw [Grid.P, ← Matrix.mul_assoc, hright, Matrix.one_mul]
  · exact prediction_constant g φ K hK.2.1 (weights g hg (hLg ▸ hL) hφ).2.1 hleft

end SigmaModel
