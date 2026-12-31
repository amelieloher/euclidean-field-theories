module

public import SigmaModel.Proofs.Spin.Covariance.NearPair

/-! L3688–L3691. The two auxiliary pushed rows give the leading
periodic bilinear form up to exponentially small tails. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg ObsTorus SpinContraction SpinSource
open scoped Matrix

/-- Comparison of a near auxiliary entry and its planar entry, allowing the
second row to lie away from the square centre. -/
theorem aux_near_entry {L r : ℕ} [NeZero L] (g : StepGrid)
    (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (C : Lattice → Lattice → ℝ) (a B : ℝ) (ha : 0 ≤ a)
    (hC : KernelLe (fun x y => euclNorm (x-y)) a C B B)
    (hCi : ∀ x y Z, C (x+g.mat *ᵥ Z) (y+g.mat *ᵥ Z) = C x y)
    (o u v : Lattice) (hu : euclNorm (u-o) ≤ (r:ℝ)/10)
    (huv : euclNorm (u-v) ≤ r) :
    |foldKernel ((spinAux L r).per 0).lift ((spinAux L r).per 0).proj C
      (inputLabel g o u) (inputLabel g o v)-C u v| ≤ B*Real.exp (-a*r) := by
  let T := (spinAux L r).per 0
  let s := g.mat *ᵥ g.index o
  let m := towerSide L (spinAuxSide L r) 1 0
  have hLong : T.Long m := DriftMapFold.square_long m
  have hdist : euclNorm ((u-s)-(v-s)) ≤ (m:ℝ)-r := by
    rw [sub_sub_sub_cancel_right]
    have hm := aux_fine_side (L := L) (r := r)
    linarith only [hm,huv,Nat.cast_nonneg (α := ℝ) r]
  have hx : T.lift (T.proj (u-s)) = u-s := aux_fine_short_lift hg hside hr o u hu
  have H := folded_short_entry T C ha hC hLong (u-s) (v-s) hx hdist
  have he := hCi (u-s) (v-s) (g.index o)
  change C (u-s+s) (v-s+s) = C (u-s) (v-s) at he
  rw [sub_add_cancel,sub_add_cancel] at he
  rw [← he] at H
  change |foldKernel T.lift T.proj C (T.proj (u-s)) (T.proj (v-s))-C u v| ≤ _
  exact H.trans_eq (by ring)

/-- Replacing the auxiliary covariance by the actual folded covariance on
the lifted common window costs one tail per kernel. -/
theorem near_pair_leading {L r : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
    {Γ : Type} [AddGroup Γ] (T : Periods G) (P : PeriodQuotient Γ Lattice G)
    (hproj : P.proj = T.proj) (hlift : P.lift = T.lift) (hLong : T.Long (24*r))
    (g : StepGrid) (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (o o' : Lattice) (x : spinWindow o r) (y : spinWindow o' r) (hx : x.1 = o)
    (p q : Lattice → ℝ) (a B K : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : StarLe a o p B) (hpm : HasSum p 1)
    (A : NearPairRows (L := L) T g o o' x y p q a (1+2*B))
    (hnear : T.dist (T.proj o) (T.proj o') ≤ (r:ℝ)/2)
    (C : Lattice → Lattice → ℝ)
    (hC : KernelLe (fun x y => euclNorm (x-y)) a C K K)
    (hCi : P.Invariant P C)
    (hblock : ∀ x y Z, C (x+g.mat *ᵥ Z) (y+g.mat *ᵥ Z) = C x y) :
    let U := (spinAux L r).per 0
    let C₀ := foldKernel U.lift U.proj C
    let C₁ := foldKernel T.lift T.proj C
    |(∑ u, ∑ v, A.fineFirst u*C₀ u v*A.fineSecond v) -
      ∑ u : spinWindow o r, ∑ v : spinWindow o' r,
        spinSharp x r p u*C₁ (T.proj u.1) (T.proj v.1)*spinSharp y r q v| ≤
        (2*K*Real.exp (-a*r))*(1+2*B)^2 := by
  intro U C₀ C₁
  let ι := fun u : spinWindow o r => inputLabel (L := L) (r := r) g o u.1
  have hread₁ (f : (spinAux L r).Grp 0 → ℝ) :=
    A.fineFirstRead f
  have hread₂ (f : (spinAux L r).Grp 0 → ℝ) :=
    A.fineSecondRead f
  have hpush := pushforward_bilinear (spinSharp x r p) A.second A.fineFirst A.fineSecond ι C₀
    hread₁ hread₂
  rw [hpush]
  have he : (∑ u : spinWindow o r, ∑ v : spinWindow o' r,
      spinSharp x r p u*C₁ (T.proj u.1) (T.proj v.1)*spinSharp y r q v) =
      ∑ u : spinWindow o r, ∑ v : spinWindow o r,
        spinSharp x r p u*C₁ (T.proj u.1) (T.proj v.1)*A.second v := by
    apply Finset.sum_congr rfl
    intro u _
    have h := A.secondRead (C₁ (T.proj u.1))
    change (∑ v, A.second v*C₁ (T.proj u.1) (T.proj v.1)) =
      ∑ v : spinWindow o' r, spinSharp y r q v*C₁ (T.proj u.1) (T.proj v.1) at h
    rw [show (∑ v : spinWindow o' r, spinSharp x r p u*C₁ (T.proj u.1) (T.proj v.1)*
      spinSharp y r q v) = spinSharp x r p u*(∑ v : spinWindow o' r,
        spinSharp y r q v*C₁ (T.proj u.1) (T.proj v.1)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring,
      ← h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [he]
  have hmass₁ := SpinLinearBounds.sharp_abs (r := (r:ℝ)) x ha (by rwa [hx]) hpm
  have hmass₂ : (∑ v, |A.second v|) ≤ 1+2*B :=
    (Finset.sum_le_sum (fun v _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (euclNorm_nonneg _))))).trans A.secondBudget
  refine (finite_bilinear_kernel_error (spinSharp x r p) A.second
    (fun u v => C₀ (ι u) (ι v)) (fun u v => C₁ (T.proj u.1) (T.proj v.1))
    (2*K*Real.exp (-a*r)) (fun u v hu hv => ?_)).trans ?_
  · have hu' := sharp_support_distance x hx p u hu
    have hv' := A.secondSupport v hv
    have hdist := A.centreDistance
    have htriangle := euclNorm_add_le (u.1-o) (o-v.1)
    rw [show u.1-o+(o-v.1)=u.1-v.1 by abel,show o-v.1 = -(v.1-o) by abel,
      euclNorm_neg] at htriangle
    have hvd := euclNorm_add_le (v.1-A.centre.1) (A.centre.1-o)
    rw [show v.1-A.centre.1+(A.centre.1-o)=v.1-o by abel] at hvd
    have huv : euclNorm (u.1-v.1) ≤ r := by
      linarith only [hu',hv',hdist,hnear,htriangle,hvd,Nat.cast_nonneg (α := ℝ) r]
    have haux := aux_near_entry g hg hside hr C a K ha.le hC hblock o u.1 v.1 hu' huv
    have htor := folded_short_invariant T P hproj hlift C hCi ha.le hC hLong u.1 v.1
      (show euclNorm (u.1-v.1) ≤ 24*(r:ℝ)-r by
        linarith only [huv,Nat.cast_nonneg (α := ℝ) r])
    change |C₀ (ι u) (ι v)-C u.1 v.1| ≤ _ at haux
    change |C₁ (T.proj u.1) (T.proj v.1)-C u.1 v.1| ≤ _ at htor
    rw [show C₀ (ι u) (ι v)-C₁ (T.proj u.1) (T.proj v.1) =
      (C₀ (ι u) (ι v)-C u.1 v.1)-(C₁ (T.proj u.1) (T.proj v.1)-C u.1 v.1) by ring]
    exact (abs_sub _ _).trans ((add_le_add haux htor).trans_eq (by ring))
  · rw [pow_two]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hmass₁ hmass₂
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      (show 0 ≤ 2*K*Real.exp (-a*(r:ℝ)) by positivity)

end SigmaModel.SpinCovarianceProof
