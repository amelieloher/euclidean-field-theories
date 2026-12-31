module

public import YMFlow.M3.Proofs.Joint.GapP
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Ward.RL2

/-!
# x.joint, helper: clause (6), bounds and orthogonality at `t⁰`

`|S∘(x,z)| ≤ Ce^{-c|x-z|}` (from the decay in transport frames at `t = 0`), so `φ = S∘𝒟∘*A` and `ΠA = A - ∇φ`
are summable (`ℓ¹`) for `A` of finite support, and `Σ_e ⟨ΠA_e, (∇χ)_e⟩ = 0` for every bounded internal `χ`
(summation by parts with `𝒟∘*ΠA = 0`, `Dadj_PiA`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (PiA_summable fineD_zero_eq_zero mx_fineD_zero_le mx_one_nonneg norm_matAct_le tsum_fineD_zero zero_matAct)

variable {N : ℕ} {ε : ℝ}

/-- A summable nonnegative function is bounded by its sum. -/
theorem le_tsum_of_summable {ι : Type*} {f : ι → ℝ} (hf : Summable f) (h0 : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ ∑' j, f j :=
  hf.le_tsum i fun j _ => h0 j

/-- **`⟨ΠA, ∇χ⟩ = 0`** for every bounded internal `χ`. -/
theorem PiA_orth {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0)
    (χ : Pt ℤ → Lie N) (hχ : ∀ x, InCoarseZ K.b x → χ x = 0) (M : ℝ) (hM : ∀ x, ‖χ x‖ ≤ M) :
    ∑' e, inner ℝ (A e - (YMFlow.Lib.Ward.phiA K.b X So A e.tgt - YMFlow.Lib.Ward.phiA K.b X So A e.1)) (χ e.tgt - χ e.1) = 0 := by
  set P : Link ℤ → Lie N := fun e => A e - (YMFlow.Lib.Ward.phiA K.b X So A e.tgt - YMFlow.Lib.Ward.phiA K.b X So A e.1)
  set D := fineD K.b X 0
  set g : Link ℤ → Pt ℤ → ℝ := fun e x => inner ℝ (P e) (matAct (D e x) (χ x))
  have hP := PiA_summable K X So hS A s hA
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgx : ∀ e x, x ∉ ({e.1, e.tgt} : Finset (Pt ℤ)) → g e x = 0 := fun e x hx => by
    simp only [g, D, fineD_zero_eq_zero K.b _ e x hx, zero_matAct, inner_zero_right]
  have hge : ∀ x e, e ∉ YMFlow.Lib.Misc.sL x → g e x = 0 := fun x e he => by
    refine hgx e x fun hx => he ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact YMFlow.Lib.Misc.mem_Sx_iff.2 (hx.imp Eq.symm Eq.symm)
  have hbd : ∀ e x, ‖g e x‖ ≤ ‖P e‖ * mx (1 : LieEnd N) * M *
      (if x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)) then 1 else 0) := fun e x => by
    split_ifs with hx
    · rw [mul_one, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_matAct_le _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul (mx_fineD_zero_le _ _ _ _) (hM x) (norm_nonneg _) mx_one_nonneg
    · rw [hgx e x hx, norm_zero, mul_zero]
  have hsum : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded (g := fun p : Link ℤ × Pt ℤ => ‖P p.1‖ * mx (1 : LieEnd N) * M *
      (if p.2 ∈ ({p.1.1, p.1.tgt} : Finset (Pt ℤ)) then 1 else 0)) ?_ fun p => hbd p.1 p.2
    refine (summable_prod_of_nonneg fun p => ?_).2 ⟨fun e => ?_, ?_⟩
    · have := mx_one_nonneg (N := N)
      positivity
    · exact summable_of_ne_finset_zero (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => by simp [hx]
    · refine ((hP.mul_right (mx (1 : LieEnd N) * M * 2))).of_nonneg_of_le (fun e => ?_) fun e => ?_
      · exact tsum_nonneg fun x => by
          have := mx_one_nonneg (N := N)
          positivity
      · rw [tsum_eq_sum (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => by simp [hx]]
        have hc : (({e.1, e.tgt} : Finset (Pt ℤ))).card ≤ 2 := Finset.card_le_two
        have h1 : ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), ‖P e‖ * mx (1 : LieEnd N) * M *
            (if x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)) then (1 : ℝ) else 0) =
            ‖P e‖ * mx (1 : LieEnd N) * M * (({e.1, e.tgt} : Finset (Pt ℤ))).card := by
          rw [Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_one], Finset.sum_const, nsmul_eq_mul]
          ring
        rw [h1]
        have hc' : ((({e.1, e.tgt} : Finset (Pt ℤ))).card : ℝ) ≤ 2 := by exact_mod_cast hc
        have h3 : 0 ≤ ‖P e‖ * mx (1 : LieEnd N) * M := by
          have := mx_one_nonneg (N := N)
          positivity
        nlinarith
  have h1 : ∀ e, Summable (g e) := fun e => summable_of_ne_finset_zero (hgx e)
  have h2 : ∀ x, Summable fun e => g e x := fun x => summable_of_ne_finset_zero (hge x)
  have hL : ∀ e, ∑' x, g e x = inner ℝ (P e) (χ e.tgt - χ e.1) := fun e => by
    rw [← tsum_fineD_zero K.b X e χ hχ, tsum_eq_sum (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => hgx e x hx,
      tsum_eq_sum (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => by
        rw [fineD_zero_eq_zero K.b X e x hx, zero_matAct], inner_sum]
  have hR : ∀ x, ∑' e, g e x = 0 := fun x => by
    by_cases hx : InCoarseZ K.b x
    · exact (tsum_congr fun e => by simp only [g, hχ x hx, YMFlow.Lib.Misc.matAct_zero, inner_zero_right]).trans
        tsum_zero
    rw [tsum_eq_sum (s := YMFlow.Lib.Misc.sL x) fun e he => hge x e he]
    have h0 := Dadj_PiA K X So hS A s hA x hx
    calc ∑ e ∈ YMFlow.Lib.Misc.sL x, g e x
        = inner ℝ (∑ e ∈ YMFlow.Lib.Misc.sL x, matAct ((D e x).transpose) (P e)) (χ x) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [g]
          rw [YMFlow.Lib.Ward.inner_matAct_left, Matrix.transpose_transpose]
      _ = 0 := by
          simp only [D, P]
          rw [h0, inner_zero_left]
  calc ∑' e, inner ℝ (P e) (χ e.tgt - χ e.1) = ∑' e, ∑' x, g e x := tsum_congr fun e => (hL e).symm
    _ = ∑' x, ∑' e, g e x := (hsum.tsum_comm' h1 h2).symm
    _ = 0 := by simp [hR]

end YMFlow.M3.Proofs.Joint
