module

public import SigmaModel.Proofs.Lift.CopyMatrices.Entries

/-!
# Copying matrices

LiftCopyMatrices, L4158–L4164. Assemble the site majorants and the two
ordered-degree estimates with a common uniform constant.
-/

public section

namespace SigmaModel

open scoped Matrix

noncomputable section

/-- L4158–L4164: the row and column majorants for the full and first-copy error matrices. -/
theorem LiftCopyMatrices.proof : LiftCopyMatrices.Stmt := by
  intro n ρ H₀ hρ hρ' hH
  let c := (Fintype.card (Bg.RotPlane n) + 1 : ℝ)
  let r := c*(1+2*H₀/(1-ρ))
  let s₀ := c*(2*H₀)
  let C := r^2 + 2*r*s₀ + 1
  have hc : 1 ≤ c := by
    dsimp [c]
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card (Bg.RotPlane n))
    linarith
  have hr : 1 ≤ r := by
    have hh : 0 ≤ 2*H₀/(1-ρ) := by positivity
    dsimp [r]
    nlinarith
  have hs₀ : 0 ≤ s₀ := by positivity
  have hC : 0 < C := by positivity
  refine ⟨C,hC,?_⟩
  intro φ L _ hL g X i m h hh hX U hU Ω q
  let V := fun ω j => U j (q j ω) (q (j+1) ω)
  let s := s₀*ρ^m
  let N := (L : ℝ)^(2*(m+1))
  have hs : 0 ≤ s := by positivity
  have hN : 0 ≤ N := by positivity
  obtain ⟨K,D,hK,hD,hb⟩ := LiftCopyProof.entry_bounds (by omega : 0 < L)
    hρ.le hρ' hH.le hX U hU q
  obtain ⟨J,E,hJ,hE,hJE⟩ := LiftCopyProof.degree_majorants h hh
    (fun ω => X.liftProduct (V ω) i (m+1)) (fun ω => X.liftTailCopy g (V ω) i m)
    K D hr hs hN hK hD (fun ω x y => (hb ω x y).1)
    (fun ω x y => (hb ω x y).2.1) (fun ω x y => (hb ω x y).2.2)
  have hR : r^2 ≤ C := by dsimp [C]; nlinarith
  have hS : 2*r*s ≤ C*ρ^m := by
    have he : 2*r*s₀ ≤ C := by dsimp [C]; nlinarith
    dsimp [s]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg hρ.le _)
  have hpow : N^h = (L : ℝ)^(2*h*(m+1)) := by
    dsimp [N]
    rw [← pow_mul]
    congr 1
    ring
  refine ⟨J,E,fun x y => ⟨hJ.nonneg x y,hE.nonneg x y⟩, hJE, ?_, ?_⟩
  · apply (hJ.weaken hR ?_).kernelLe
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hR (pow_nonneg hN _)
  · apply (hE.weaken hS ?_).kernelLe
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hS (pow_nonneg hN _)

end
end SigmaModel
