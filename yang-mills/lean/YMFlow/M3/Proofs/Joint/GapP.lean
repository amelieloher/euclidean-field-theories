module

public import YMFlow.Lib.Resolvent.RX2
public import YMFlow.M3.Proofs.Joint.Mfd
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Critical.Critical08
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Ward.RL2

/-!
# x.joint, helper: clause (6), `Π` at `t⁰` on a finitely supported field

`ΠA = A - ∇φ` with `φ = S∘𝒟∘*A` (`PiCirc_apply`), and `𝒟∘*ΠA = 0` at the internal points (`Dadj_PiA`), from
`(𝒟∘*𝒟∘)S∘ = 1` on the internal functions. All sums are finite (`apply_mul_of`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (apply_fin apply_mul_of ends fineD_zero_eq_zero fineD_zero_eq_zero' gA gA_eq_zero mul_zero_apply phiA_coarse tsum_fineD_zero zero_matAct)
open scoped Topology
open Filter

variable {N : ℕ} {ε : ℝ}

theorem fineD_zero_eq_zero_sL (b : ℕ) (X : Lie N) (e : Link ℤ) (x : Pt ℤ) (he : e ∉ YMFlow.Lib.Misc.sL x) :
    fineD b X 0 e x = 0 :=
  fineD_zero_eq_zero b X e x fun hx => he (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact YMFlow.Lib.Misc.mem_Sx_iff.2 (hx.imp Eq.symm Eq.symm))

/-- `L = 𝒟∘*𝒟∘` at `t⁰` has finite rows. -/
theorem L_zero_eq_zero (b : ℕ) (X : Lie N) (x z : Pt ℤ) (hz : z ∉ ends (YMFlow.Lib.Misc.sL x)) :
    ((fineD b X).adj.mul (fineD b X)) 0 x z = 0 := by
  rw [mul_zero_apply]
  refine (tsum_congr fun e => ?_).trans tsum_zero
  by_cases he : e ∈ YMFlow.Lib.Misc.sL x
  · rw [fineD_zero_eq_zero' b X _ e he z hz, Matrix.mul_zero]
  · show (fineD b X 0 e x).transpose * _ = 0
    rw [fineD_zero_eq_zero_sL b X e x he, Matrix.transpose_zero, Matrix.zero_mul]

/-- **`𝒟∘*ΠA = 0`** at the internal points, at `t⁰`. -/
theorem Dadj_PiA {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0)
    (x : Pt ℤ) (hx : ¬ InCoarseZ K.b x) :
    ∑ e ∈ YMFlow.Lib.Misc.sL x, matAct ((fineD K.b X 0 e x).transpose)
      (A e - (YMFlow.Lib.Ward.phiA K.b X So A e.tgt - YMFlow.Lib.Ward.phiA K.b X So A e.1)) = 0 := by
  classical
  set φ := YMFlow.Lib.Ward.phiA K.b X So A
  set T := YMFlow.Lib.Misc.sL x
  have hint := phiA_coarse K X So hS A
  have hT : ∀ (f : Link ℤ → Lie N), ∀ e ∉ T, matAct ((fineD K.b X).adj 0 x e) (f e) = 0 := fun f e he => by
    show matAct (fineD K.b X 0 e x).transpose (f e) = 0
    rw [fineD_zero_eq_zero_sL K.b X e x he, Matrix.transpose_zero, zero_matAct]
  -- the two parts
  have hA' : (fineD K.b X).adj.apply 0 A x = ∑ e ∈ T, matAct ((fineD K.b X 0 e x).transpose) (A e) := apply_fin _ _ _ T (hT A)
  have hgrad : (fineD K.b X).adj.apply 0 (fun e => φ e.tgt - φ e.1) x =
      ∑ e ∈ T, matAct ((fineD K.b X 0 e x).transpose) (φ e.tgt - φ e.1) := apply_fin _ _ _ T (hT _)
  have hDφ : (fun e => φ e.tgt - φ e.1) = (fineD K.b X).apply 0 φ := funext fun e => (tsum_fineD_zero K.b X e φ hint).symm
  have hL : (fineD K.b X).adj.apply 0 ((fineD K.b X).apply 0 φ) x = ((fineD K.b X).adj.mul (fineD K.b X)).apply 0 φ x := by
    refine (apply_mul_of _ _ _ _ T (ends T) (fun z hz => by rw [L_zero_eq_zero K.b X x z hz, zero_matAct])
      (fun z _ e he => ?_) (fun e he => hT _ e he) (fun e he z hz => by
        rw [fineD_zero_eq_zero' K.b X T e he z hz, zero_matAct])).symm
    show (fineD K.b X 0 e x).transpose * _ = 0
    rw [fineD_zero_eq_zero_sL K.b X e x he, Matrix.transpose_zero, Matrix.zero_mul]
  have hLS : ((fineD K.b X).adj.mul (fineD K.b X)).apply 0 φ x = (((fineD K.b X).adj.mul (fineD K.b X)).mul So).apply 0 (gA K.b X A) x := by
    refine (apply_mul_of _ _ _ _ (ends T) (ends s) (fun y hy => by
        rw [gA_eq_zero K.b X A s hA y hy, YMFlow.Lib.Misc.matAct_zero])
      (fun y _ z hz => by rw [L_zero_eq_zero K.b X x z hz, Matrix.zero_mul])
      (fun z hz => by rw [L_zero_eq_zero K.b X x z hz, zero_matAct])
      (fun z _ y hy => by rw [gA_eq_zero K.b X A s hA y hy, YMFlow.Lib.Misc.matAct_zero])).symm
  have hone : (((fineD K.b X).adj.mul (fineD K.b X)).mul So).apply 0 (gA K.b X A) x = gA K.b X A x := by
    rw [hS.2.2.2.2.2]
    rw [apply_fin _ _ _ {x} fun y hy => by
      rw [Finset.mem_singleton] at hy
      simp [intOne, Ne.symm hy, zero_matAct]]
    simp [intOne, hx, YMFlow.Lib.SUChart.matAct_one]
  have hsplit : ∑ e ∈ T, matAct ((fineD K.b X 0 e x).transpose) (A e - (φ e.tgt - φ e.1)) =
      (fineD K.b X).adj.apply 0 A x - (fineD K.b X).adj.apply 0 (fun e => φ e.tgt - φ e.1) x := by
    rw [hA', hgrad, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => map_sub (YMFlow.Lib.SUChart.matActLin _) _ _
  rw [hsplit, hDφ, hL, hLS, hone]
  unfold gA
  exact sub_self _

end YMFlow.M3.Proofs.Joint
