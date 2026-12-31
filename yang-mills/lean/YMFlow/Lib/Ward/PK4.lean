module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Taylor.Taylor22

/-!
# YMFlow.Lib.Ward.PK4

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Clause2`
- `YMFlow.M3.Proofs.Joint.Djoint`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- `transDA` at the zero field is the transported covariant gradient. -/
theorem transDA_zero_eq (X : Lie N) (t : ℝ) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    transDA X t 0 φ e = matAct (Upsilon X t (midpt e) (ptR e.1)) (YMFlow.Lib.Laplace.Dphi (magField X t) φ e) := by
  unfold transDA
  rw [matAct_zero_field, gaugeDerivD_zero]
  rfl

/-- The product with a kernel which has a single entry one at `t⁰` in the column `x`, at the row `y0`. -/
theorem mul_single_col {S : Type} (F : TKer N S (Pt ℤ)) (G : TKer N (Pt ℤ) (Pt ℤ)) (x y0 : Pt ℤ)
    (hG : ∀ (b : Fin 3) y, G b y x = if b = 0 ∧ y = y0 then 1 else 0) (n : Fin 3) (s : S) :
    F.mul G n s x = F n s y0 := by
  have h : ∀ a b : Fin 3, ∑' y, F a s y * G b y x = if b = 0 then F a s y0 else 0 := by
    intro a b
    rw [tsum_eq_single y0 fun y hy => by simp [hG, hy]]
    by_cases hb : b = 0 <;> simp [hG, hb]
  unfold TKer.mul
  simp only [h]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem mul_zero_col {S : Type} (F : TKer N S (Pt ℤ)) (G : TKer N (Pt ℤ) (Pt ℤ)) (x : Pt ℤ)
    (hG : ∀ (b : Fin 3) y, G b y x = 0) (n : Fin 3) (s : S) : F.mul G n s x = 0 := by
  unfold TKer.mul
  simp [hG]

/-- **`𝒟_c(·|_{ℤ⁴})`** at `(f,x)`: the coefficients of the transported coarse covariant gradient of the restriction of
`1_x u_β`. -/
theorem Dc_mul_restrZ_eq (K : Construction N ε) (X : Lie N) (n : Fin 3) (f : Link ℤ) (x : Pt ℤ) :
    (Dker0 X).mul (M3.Joint.restrZ K.b) n f x = tcM n (fun t α β => inner ℝ (lieBasis N α)
      (transDA X t 0 (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ K.b y)) f)) := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  by_cases hx : ∃ y0, coarseZ K.b y0 = x
  · obtain ⟨y0, rfl⟩ := hx
    rw [mul_single_col _ _ _ y0 (fun b y => by
      simp only [M3.Joint.restrZ, (YMFlow.Lib.Misc.coarseZ_injective hb).eq_iff, eq_comm (a := y0)])]
    rw [YMFlow.Lib.Taylor.Dker0_eq]
    congr 1
    funext t
    ext α β
    rw [← YMFlow.Lib.Taylor.Dm_entry]
    congr 3
    funext y
    simp only [Pi.single_apply, (YMFlow.Lib.Misc.coarseZ_injective hb).eq_iff]
  · rw [mul_zero_col _ _ _ (fun b y => by
      simp only [M3.Joint.restrZ]
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hx ⟨y, h.symm⟩)]
    have h0 : ∀ β, (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ K.b y)) = 0 := by
      intro β
      funext y
      simp only [Pi.single_apply, Pi.zero_apply]
      rw [if_neg fun h => hx ⟨y, h⟩]
    simp only [h0, transDA_zero_eq]
    rw [show (fun t : ℝ => fun α β : LieIdx N => inner ℝ (lieBasis N α)
        (matAct (Upsilon X t (midpt f) (ptR f.1)) (YMFlow.Lib.Laplace.Dphi (magField X t) (0 : Pt ℤ → Lie N) f))) = fun _ => 0 from
      funext fun t => by
        ext α β
        simp [YMFlow.Lib.Laplace.Dphi, YMFlow.Lib.SUChart.adSU_zero, YMFlow.Lib.Misc.matAct_zero]]
    exact (YMFlow.Lib.Taylor.tcM_zero_fun n).symm

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ}

theorem jFine_zero : jFine (0 : JLink → Lie N) = 0 := rfl

theorem jCoarse_zero : jCoarse (0 : JLink → Lie N) = 0 := rfl

/-- The derivative of order `0` is the value at `0`. -/
theorem labDeriv_nil {ι : Type} [DecidableEq ι] (F : (ι → Lie N) → ℝ) : labDeriv F ![] = F 0 := by
  simp [labDeriv]

/-- **`𝒟 = (𝒟_f, 𝒟_c(·|_{ℤ⁴}))`** on the joint space. -/
theorem jointDker_eq {ε : ℝ} (K : Construction N ε) (X : Lie N) :
    jointDker K.b X (l := 0) ![] =
      TKer.jcol (Dker0 (fineX K.b X)) ((Dker0 X).mul (M3.Joint.restrZ K.b)) := by
  funext n e x
  cases e with
  | inl e =>
    ext α β
    simp only [jointDker, labDeriv_nil, jointDA, Sum.elim_inl, jFine_zero, TKer.jcol, Dker0, Dker,
      dirDeriv_zero']
  | inr e =>
    rw [show TKer.jcol (Dker0 (fineX K.b X)) ((Dker0 X).mul (M3.Joint.restrZ K.b)) n (.inr e) x =
      (Dker0 X).mul (M3.Joint.restrZ K.b) n e x from rfl]
    rw [Dc_mul_restrZ_eq K X n e x]
    ext α β
    simp only [jointDker, labDeriv_nil, jointDA, Sum.elim_inr, jCoarse_zero, tcM]

end YMFlow.Lib.Ward
