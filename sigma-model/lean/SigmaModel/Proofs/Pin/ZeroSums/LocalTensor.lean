module

public import SigmaModel.Proofs.Pin.ZeroSums.Folding
public import SigmaModel.Proofs.Pin.ZeroSums.Geometry

/-! Folding the pair tensor on the common completion, L4523 and L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Finset
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)
variable (X : TorusChain) (i : ℕ)

theorem local_tensor_sums (order : ℕ) (H : LiftOneSmoothProof.Geometry D X i 2)
    (hL : (L : ℝ) ≤ H.s)
    (h : ∀ e V' (q' : Config ((liftAux L D.strength).Grp 0) n),
      D.chart.IsCoherent e V' →
      ∀ (a b : Bg.RotPlane n) (Y Z : (liftAux L D.strength).Grp 1) x y,
        (∑ u, D.pinUncutTensor order q' V' (.inr ((u,a),(Z,b))) x y) = 0 ∧
        (∑ v, D.pinUncutTensor order q' V' (.inr ((Y,a),(v,b))) x y) = 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x y : LiftLabel (X.Grp i) n) (a b : Bg.RotPlane n) (Y Z : X.Grp (i + 1)) :
    (∑ u, D.pinLocalTensor order X i q V (.inr ((u,a),(Z,b))) x y) = 0 ∧
    (∑ v, D.pinLocalTensor order X i q V (.inr ((Y,a),(v,b))) x y) = 0 := by
  classical
  let s := Real.log D.strength
  let χ := D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q V
  by_cases hc : s ^ 13 < (X.per i).dist x.1 y.1 ∨ χ = 0
  · simp [LiftStepData.pinLocalTensor, hc, χ, s]
  have hd := not_lt.mp (not_or.mp hc).1
  have hχ := (not_or.mp hc).2
  let A := liftAux L D.strength
  let v := (X.per i).lift x.1
  let o := D.grid.index v
  let center := D.grid.mat *ᵥ o
  let patch := X.liftBlocks D.grid i x.1 (s ^ 20) ∪ X.liftBlocks D.grid i y.1 (s ^ 20)
  let pull := fun j => (X.per (i + 1)).proj (o + (A.per 1).lift j)
  let V' : Config (A.Grp 1) n := fun j =>
    if pull j ∈ patch then V (pull j) else V ((X.per (i + 1)).proj o)
  let q' : Config (A.Grp 0) n := fun j =>
    let a := (X.per i).proj (center + D.inputLift j)
    if (X.per i).blockOf D.grid (X.per (i + 1)) a ∈ patch then q a
    else V' (D.chart.parent j)
  let x' : LiftLabel (A.Grp 0) n := ((A.per 0).proj (v - center), x.2)
  let d := ∑ z ∈ spinWindow 0 ⌈s ^ 13⌉₊,
    if (X.per i).proj z = y.1 - x.1 ∧ euclNorm z ≤ s ^ 13 then z else 0
  let y' : LiftLabel (A.Grp 0) n := ((A.per 0).proj (v - center + d), y.2)
  let K := fun j k => D.pinUncutTensor order q' V' (.inr (j,k)) x' y'
  have hV : D.chart.IsCoherent (V ((X.per i).blockOf D.grid (X.per (i + 1)) x.1)) V' := by
    simpa only [pairOutput] using pair_output_coherent H hL q V x.1 y.1 hd hχ
  have h₁ (τ : Bg.RotPlane n) (k : LiftLabel (A.Grp 1) n) :
      (∑ u : A.Grp 1, K (u,τ) k) = 0 :=
    (h _ V' q' hV τ k.2 0 k.1 x' y').1
  have h₂ (j : LiftLabel (A.Grp 1) n) (τ : Bg.RotPlane n) :
      (∑ v : A.Grp 1, K j (v,τ)) = 0 :=
    (h _ V' q' hV j.2 τ j.1 0 x' y').2
  have hh := folded_zero_sums pull K h₁ h₂ a b Y Z
  have he (u z : X.Grp (i + 1)) :
      D.pinLocalTensor order X i q V (.inr ((u,a),(z,b))) x y =
        χ * ∑ j : A.Grp 1, ∑ k : A.Grp 1,
          if pull j = u ∧ pull k = z then K (j,a) (k,b) else 0 := by
    simp only [LiftStepData.pinLocalTensor, Matrix.of_apply]
    rw [ite_eq_right (show ¬(Real.log D.strength ^ 13 < (X.per i).dist x.1 y.1 ∨
      D.pinCutoff X i x.1 y.1 (Real.log D.strength ^ 20) (Real.log D.strength)
        (2 * Real.log D.strength) q V = 0) from hc)]
    change χ * (∑ j : LiftLabel (A.Grp 1) n, ∑ k : LiftLabel (A.Grp 1) n,
        if (pull j.1, j.2) = (u,a) ∧ (pull k.1,k.2) = (z,b) then K j k else 0) = _
    congr 1
    simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    by_cases hj : pull j = u <;> by_cases hk : pull k = z <;> simp [hj,hk]
    simp_rw [ite_and]
    simp
  simp only [he, ← mul_sum, hh.1, hh.2, mul_zero, and_self]

end

end SigmaModel.PinZeroSums

