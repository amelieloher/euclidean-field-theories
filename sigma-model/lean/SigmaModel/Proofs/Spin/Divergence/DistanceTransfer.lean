module

public import SigmaModel.Proofs.Spin.Divergence.LiftGeometry
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# Distances from source sites after lifting the auxiliary square

L3360. The source is separated from the cut in the period, so its distance
to any lifted input site increases by at most a fixed factor.
-/

public section

namespace SigmaModel.SpinDivergence

open ObsTorus SpinContraction
open scoped Matrix

theorem square_representative_bound {m r : ℕ} [NeZero m] (hm : 8*r ≤ m)
    (v : Lattice) (hv : ∀ j, |(v j : ℝ)| ≤ 7*r) :
    euclNorm v ≤ 14 * (Periods.square m m).dist 0 ((Periods.square m m).proj v) := by
  let T := Periods.square m m
  let w := T.lift (T.proj v)
  have he : T.dist 0 (T.proj v) = euclNorm w := by
    rw [square_dist_eq_lift, sub_zero]
  rw [he]
  by_cases h : (r : ℝ) ≤ euclNorm w
  · have hv' : euclNorm v ≤ 14*r := by
      unfold euclNorm
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h₀ := sq_le_sq.mpr ((hv 0).trans_eq (abs_of_nonneg (by positivity)).symm)
      have h₁ := sq_le_sq.mpr ((hv 1).trans_eq (abs_of_nonneg (by positivity)).symm)
      nlinarith
    exact hv'.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  · push Not at h
    have hproj : T.proj w = T.proj v := T.proj_lift _
    have hcoord (j : Fin 2) : |(w j : ℝ)| < r := (coord_abs_le w j).trans_lt h
    have hk (j : Fin 2) : (m : ℤ) ∣ v j - w j := by
      have hc : (v j : ZMod m) = (w j : ZMod m) := by
        fin_cases j
        · exact congrArg Prod.fst hproj.symm
        · exact congrArg Prod.snd hproj.symm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,hc,sub_self])
    have heq : v = w := by
      funext j
      obtain ⟨k,hk⟩ := hk j
      by_contra! hne
      have hk₀ : k ≠ 0 := by
        intro hk₀
        apply hne
        exact sub_eq_zero.mp (by simp [hk₀] at hk; exact hk)
      have hlow : (m : ℝ) ≤ |(v j : ℝ) - w j| := by
        have hh : (m : ℤ) ≤ |v j - w j| := by
          rw [hk,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
          exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hk₀)
        exact_mod_cast hh
      have hup := abs_sub (v j : ℝ) (w j : ℝ)
      have hm' : (8 : ℝ)*r ≤ m := by exact_mod_cast hm
      linarith [hv j,hcoord j]
    rw [heq]
    exact le_mul_of_one_le_left (euclNorm_nonneg _) (by norm_num)

theorem lifted_distance_bound {L r : ℕ} [NeZero L] {G : Type} [AddCommGroup G]
    (g : StepGrid) (T : Periods G) (o : Lattice)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (hwin : ∀ x : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6*r))
    (y : spinWindow o r) (x : (spinAux L r).Grp 0) :
    let S := (spinAux L r).per 0
    let ι := S.proj (y.1 - g.mat *ᵥ g.index o)
    let v := SpinAuxiliary.inputLift g (g.index o) x
    T.dist (T.proj v) (T.proj y.1) ≤ 14 * S.dist x ι := by
  intro S ι v
  let m := towerSide L (spinAuxSide L r) 1 0
  have hm : 8*r ≤ m := by
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have hceil : 4*(r : ℝ)/L ≤ (⌈4*(r : ℝ)/L⌉₊ : ℝ) := Nat.le_ceil _
    have h := (div_le_iff₀ hL).mp hceil
    have hm' : m = L * (2 * ⌈4*(r : ℝ)/L⌉₊ + 1) := by simp [m,towerSide,spinAuxSide]
    rw [hm']
    exact_mod_cast (show 8*(r : ℝ) ≤ (L : ℝ)*(2*(⌈4*(r : ℝ)/L⌉₊ : ℝ)+1) by
      nlinarith)
  have hv (j : Fin 2) : |((y.1 - v) j : ℝ)| ≤ 7*r := by
    have hy := y.2
    have hx := hwin x
    simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hy hx
    obtain ⟨h₁,h₂⟩ := hy j
    obtain ⟨h₃,h₄⟩ := hx j
    change o j - (6*r : ℕ) ≤ v j at h₃
    change v j ≤ o j + (6*r : ℕ) at h₄
    rw [Pi.sub_apply,Int.cast_sub]
    apply abs_le.mpr
    push_cast at h₁ h₂ h₃ h₄
    exact ⟨by exact_mod_cast (show -(7*(r : ℤ)) ≤ y.1 j - v j by omega),
      by exact_mod_cast (show y.1 j - v j ≤ 7*(r : ℤ) by omega)⟩
  have he : S.proj (y.1-v) = ι-x := by
    have hx := inputLift_project g (g.index o) hc x
    change S.proj (v - g.mat *ᵥ g.index o) = x at hx
    rw [← hx, ← map_sub]
    change _ = S.proj ((y.1 - g.mat *ᵥ g.index o) - (v - g.mat *ᵥ g.index o))
    rw [sub_sub_sub_cancel_right]
  have hd := square_representative_bound (m := m) hm (y.1-v) hv
  change euclNorm (y.1-v) ≤ 14 * S.dist 0 (S.proj (y.1-v)) at hd
  have he' : S.dist 0 (ι - x) = S.dist x ι := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using Tools.dist_translate S x ι (-x)
  rw [he, he'] at hd
  -- Euclidean shortest displacement on the actual period is at most this lift.
  exact (ObsTorus.dist_le T (z := y.1-v) (map_sub _ _ _)).trans hd

/-- The spatial decay survives the fixed distortion of the lifted period. -/
theorem inverse_weight_transfer {α σ d e : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : e ≤ 14*d) :
    (spinInverseWeight α σ d)⁻¹ ≤
      (max 1 (14/α))^10 * Real.exp (-(α/14)*e/σ^6) * spinDecay e := by
  let C := max 1 (14/α)
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 14 ≤ C*α := by
    have h := (div_le_iff₀ hα).mp (le_max_right 1 (14/α))
    exact h
  have hp : 1+e ≤ C*(1+α*d) := by
    nlinarith only [h,hC,mul_le_mul_of_nonneg_right hC' hd]
  have hp' : (1+α*d)⁻¹ ≤ C*(1+e)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hp
  have h_exp : Real.exp (-(α*d/σ^6)) ≤ Real.exp (-(α/14)*e/σ^6) := by
    apply Real.exp_le_exp.mpr
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ α/14 by positivity)
    have h'' : α/14*e ≤ α*d := by linarith only [h']
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold spinInverseWeight spinDecay
  rw [mul_inv,← inv_pow,← Real.exp_neg]
  calc
    _ ≤ (C*(1+e)⁻¹)^10 * Real.exp (-(α/14)*e/σ^6) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp' _) h_exp (Real.exp_pos _).le
        (by positivity)
    _ = _ := by rw [mul_pow,inv_pow]; ring

end SigmaModel.SpinDivergence
