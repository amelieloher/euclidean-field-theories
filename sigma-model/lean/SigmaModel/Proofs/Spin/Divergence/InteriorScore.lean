module

public import SigmaModel.Proofs.Spin.Divergence.DistanceTransfer
public import SigmaModel.Proofs.Spin.Divergence.FoldedScore

/-!
# Interior equality of the outer and auxiliary patch scores

L3364–L3367. If the inverse source is close in the auxiliary distance,
the entire local score patch has the same labels in the actual torus.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg ObsTorus

noncomputable section

variable {L r : ℕ} [NeZero L]

theorem patch_diff_norm_le (R : ℕ) (j k : spinWindow 0 R) :
    euclNorm (k.1-j.1) ≤ 4*R := by
  have hcoord (μ : Fin 2) : |((k.1-j.1) μ : ℝ)| ≤ 2*R := by
    have hj := j.2
    have hk := k.2
    simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc,Pi.zero_apply,
      zero_sub,zero_add] at hj hk
    rw [Pi.sub_apply,Int.cast_sub]
    apply abs_le.mpr
    exact ⟨by exact_mod_cast (show -(2*(R : ℤ)) ≤ k.1 μ - j.1 μ by
      have := (hj μ).2; have := (hk μ).1; omega),
      by exact_mod_cast (show k.1 μ - j.1 μ ≤ 2*(R : ℤ) by
        have := (hk μ).2; have := (hj μ).1; omega)⟩
  unfold euclNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h₀ := sq_le_sq.mpr ((hcoord 0).trans_eq (abs_of_nonneg (by positivity)).symm)
  have h₁ := sq_le_sq.mpr ((hcoord 1).trans_eq (abs_of_nonneg (by positivity)).symm)
  nlinarith

theorem representative_distance {L r : ℕ} [NeZero L] (g : StepGrid) (o : Lattice)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (hwin : ∀ x : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6*r))
    (y : spinWindow o r) (x : (spinAux L r).Grp 0) :
    let S := (spinAux L r).per 0
    let ι := S.proj (y.1 - g.mat *ᵥ g.index o)
    let v := SpinAuxiliary.inputLift g (g.index o) x
    euclNorm (y.1-v) ≤ 14*S.dist x ι := by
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
  rwa [he,he'] at hd

theorem label_shift_near_source (g : StepGrid) (o : Lattice) (R : ℕ)
    (hr : 0 < r) (hR : 8*R ≤ r)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (hwin : ∀ x : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6*r))
    (hmargin : ∀ y ∈ spinWindow o r, ∀ v : Lattice,
      v ∉ Set.range (SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o)) →
        2*r ≤ max (v 0-y 0).natAbs (v 1-y 1).natAbs)
    (y : spinWindow o r) (x : (spinAux L r).Grp 0)
    (hnear : ((spinAux L r).per 0).dist x
        (((spinAux L r).per 0).proj (y.1 - g.mat *ᵥ g.index o)) ≤ (r : ℝ)/28)
    (j k : spinWindow 0 R) :
    SpinAuxiliary.inputLift g (g.index o) (x+((spinAux L r).per 0).proj (k.1-j.1)) =
      SpinAuxiliary.inputLift g (g.index o) x + (k.1-j.1) := by
  let S := (spinAux L r).per 0
  let lift := SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o)
  let v := lift x
  let δ := k.1-j.1
  have hd := representative_distance g o hc hwin y x
  have hd' : euclNorm (y.1-v) ≤ (r : ℝ)/2 := by
    refine hd.trans ?_
    linarith [hnear]
  have hδ : euclNorm δ ≤ (r : ℝ)/2 := by
    refine (patch_diff_norm_le R j k).trans ?_
    have ht : (8 : ℝ)*R ≤ r := by exact_mod_cast hR
    linarith
  have hsum : euclNorm ((v+δ)-y.1) ≤ r := by
    rw [show v+δ-y.1 = δ + -(y.1-v) by abel]
    exact (ObsTorus.euclNorm_add_le _ _).trans (by rw [euclNorm_neg]; linarith)
  have hmem : v+δ ∈ Set.range lift := by
    by_contra! h
    have hm := hmargin y.1 y.2 _ h
    have hh (μ : Fin 2) : ((v+δ) μ-y.1 μ).natAbs ≤ r := by
      have h := (coord_abs_le ((v+δ)-y.1) μ).trans hsum
      have habs : |(v+δ) μ-y.1 μ| ≤ (r : ℤ) := by exact_mod_cast h
      exact_mod_cast (show (((v+δ) μ-y.1 μ).natAbs : ℤ) ≤ (r : ℤ) by
        rw [Int.natCast_natAbs]; exact habs)
    have hm' := max_le (hh 0) (hh 1)
    omega
  obtain ⟨z,hz⟩ := hmem
  have hp := inputLift_project g (g.index o) hc z
  change S.proj (lift z - g.mat *ᵥ g.index o) = z at hp
  rw [hz,show v+δ-g.mat *ᵥ g.index o = (v-g.mat *ᵥ g.index o)+δ by abel,map_add,
    inputLift_project g (g.index o) hc] at hp
  change lift (x+S.proj δ) = v+δ
  rw [hp]
  exact hz

end

end SigmaModel.SpinDivergence
