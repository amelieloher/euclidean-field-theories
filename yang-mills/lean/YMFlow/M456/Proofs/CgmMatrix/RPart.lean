module

public import YMFlow.M456.Proofs.CgmMatrix.WPart
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.RR1

/-!
# c.matrix, helper: the remainder

The rows of the second derivative and the first derivative of `𝓡` on the torus at the fields
`|A| ≤ (log β_m)^D`, from the norm `‖𝓡‖_D` and the periodisation of x.remainder.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow
open scoped ENNReal

variable {N : ℕ}

/-- The size of the block at `(e,f)` of a bilinear form on torus fields: the sum of its entries. -/
@[expose] def bsize {L : ℕ+} (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ)
    (e f : Link (Torus L)) : ℝ :=
  ∑ a : LieIdx N, ∑ b : LieIdx N, |T ![atLink e (lieBasis N a), atLink f (lieBasis N b)]|

theorem bsize_nonneg {L : ℕ+} (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ)
    (e f : Link (Torus L)) : 0 ≤ bsize T e f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coord_le (X : Lie N) (a : LieIdx N) : |inner ℝ (lieBasis N a) X| ≤ ‖X‖ := by
  have := abs_real_inner_le_norm (lieBasis N a) X
  rwa [(lieBasis N).orthonormal.1 a, one_mul] at this

theorem le_bsize {L : ℕ+} (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ)
    (e f : Link (Torus L)) (X Y : Lie N) :
    |T ![atLink e X, atLink f Y]| ≤ bsize T e f * (‖X‖ * ‖Y‖) := by
  rw [Lib.Misc.atLink_expand e X, Lib.Misc.atLink_expand f Y, YMFlow.Lib.OneStep.map_sum_two]
  unfold bsize
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  have h : T ![inner ℝ (lieBasis N a) X • atLink e (lieBasis N a), inner ℝ (lieBasis N b) Y • atLink f (lieBasis N b)]
      = (inner ℝ (lieBasis N a) X * inner ℝ (lieBasis N b) Y) *
        T ![atLink e (lieBasis N a), atLink f (lieBasis N b)] := by
    have h := T.map_smul_univ ![inner ℝ (lieBasis N a) X, inner ℝ (lieBasis N b) Y]
      ![atLink e (lieBasis N a), atLink f (lieBasis N b)]
    rw [Fin.prod_univ_two] at h
    refine Eq.trans ?_ h
    congr 1
    funext i; fin_cases i <;> rfl
  rw [h, abs_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_coord_le X a) (abs_coord_le Y b) (abs_nonneg _)
    (norm_nonneg _)) (abs_nonneg _)

/-- A common bound of the weighted rows of the entries bounds the weighted rows of the blocks. -/
theorem bsize_row {L : ℕ+} (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ)
    (e : Link (Torus L)) {D M : ℝ} (h : ∀ a b : LieIdx N, ∑ f, (1 + (ldist e f : ℝ)) ^ D *
      |T ![atLink e (lieBasis N a), atLink f (lieBasis N b)]| ≤ M) :
    ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize T e f ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * M := by
  unfold bsize
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ a : LieIdx N, ∑ b : LieIdx N, ∑ f, (1 + (ldist e f : ℝ)) ^ D *
        |T ![atLink e (lieBasis N a), atLink f (lieBasis N b)]| :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ _a : LieIdx N, ∑ _b : LieIdx N, M :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem row_of_weighted {L : ℕ+} {g : Link (Torus L) → Link (Torus L) → ℝ} (h0 : ∀ e f, 0 ≤ g e f)
    {D M : ℝ} (hD : 0 ≤ D) (e : Link (Torus L))
    (h : ∑ f, (1 + (ldist e f : ℝ)) ^ D * g e f ≤ M) : ∑ f, g e f ≤ M :=
  (Finset.sum_le_sum fun f _ => le_mul_of_one_le_left (h0 e f) (one_le_weight _ hD)).trans h

section Rem

variable {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem dir_two {L : ℕ+} {G : Field (Torus L) (Lie N) → ℝ} {A : Field (Torus L) (Lie N)}
    (hG : ContDiffAt ℝ 2 G A) (e : Link (Torus L)) (es : Fin 1 → Link (Torus L)) (X Y : Lie N) :
    dirDeriv G A (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ![X, Y] =
      iteratedFDeriv ℝ 2 G A ![atLink e X, atLink (es 0) Y] := by
  have h := YMFlow.Lib.Taylor.dirDeriv_comp_aff G (ContinuousLinearMap.id ℝ _) 0 A (j := 2)
    (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ![X, Y] (by simpa using hG)
  simp only [zero_add, ContinuousLinearMap.id_apply] at h
  refine h.trans ?_
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The weighted rows of `D²𝓡`** on the torus. -/
theorem rem_row (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hnorm : F.remNormD m hm q W D ≤ ENNReal.ofReal M) (A : Field (Torus (F.side m)) (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) (e : Link (Torus (F.side m))) (a b : LieIdx N) :
    ∑ f, (1 + (ldist e f : ℝ)) ^ D * |iteratedFDeriv ℝ 2 (remainderR F m hm W) A
      ![atLink e (lieBasis N a), atLink f (lieBasis N b)]| ≤ M := by
  classical
  obtain ⟨hS, hP⟩ := hPer q c Cj F m hm W A
  have hR : ContDiffAt ℝ 2 (remainderR F m hm W) A :=
    ((YMFlow.Lib.Taylor.contDiff_of_smoothSlices hS).of_le (by norm_num)).contDiffAt
  set Φ : (Fin 1 → Link ℤ) → ℝ≥0∞ := fun es =>
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons (liftLink e) es : Fin (1 + 1) → Link ℤ) : ℝ)) ^ D) *
      coordDerivMax fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) (periodic (F.side m) A)
        (Fin.cons (liftLink e) es : Fin (1 + 1) → Link ℤ) Xs with hΦ
  have hΦM : ∑' es, Φ es ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hnorm
    unfold Flow.remNormD normDOf
    exact le_iSup₂_of_le 1 (by simp) (le_iSup₂_of_le (periodic (F.side m) A) (fun _ => hA _)
      (le_iSup_of_le (liftLink e) le_rfl))
  have hterm : ∀ f : Link (Torus (F.side m)), ENNReal.ofReal ((1 + (ldist e f : ℝ)) ^ D *
      |iteratedFDeriv ℝ 2 (remainderR F m hm W) A ![atLink e (lieBasis N a), atLink f (lieBasis N b)]|) ≤
      ∑' fs : (i : Fin 1) → {f' : Link ℤ // projLink (F.side m) f' = (fun _ => f : Fin 1 → _) i},
        Φ fun i => (fs i).1 := by
    intro f
    obtain ⟨-, -, h⟩ := hP 1 (by norm_num) (liftLink e) (fun _ => f) ![lieBasis N a, lieBasis N b]
    rw [projLink_liftLink, dir_two hR] at h
    rw [h, ENNReal.ofReal_mul (zero_le_one.trans (one_le_weight _ hD)), ← Real.enorm_eq_ofReal_abs]
    refine (mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm)).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun fs => mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_mono ?_ hD)) ?_
    · have h1 := YMFlow.Lib.Misc.ldist_le_diam
        (Fin.cons (liftLink e) (fun i => (fs i).1) : Fin (1 + 1) → Link ℤ) 0 1
      have h2 := ldist_proj_le e (fs 0).1
      rw [(fs 0).2] at h2
      exact h2.trans h1
    · rw [enorm_eq_nnnorm]
      unfold coordDerivMax
      refine le_iSup_of_le ![a, b] (le_of_eq ?_)
      have : (fun i => lieBasis N ((![a, b] : Fin 2 → LieIdx N) i)) = ![lieBasis N a, lieBasis N b] := by
        funext i; fin_cases i <;> rfl
      rw [this]
  have hinj : Function.Injective fun p : (f : Link (Torus (F.side m))) × ((i : Fin 1) →
      {f' : Link ℤ // projLink (F.side m) f' = (fun _ => f : Fin 1 → _) i}) => fun i => (p.2 i).1 := by
    rintro ⟨f, fs⟩ ⟨g, gs⟩ h
    have h0 : (fs 0).1 = (gs 0).1 := congrFun h 0
    have hf : projLink (F.side m) (fs 0).1 = f := (fs 0).2
    have hg : projLink (F.side m) (gs 0).1 = g := (gs 0).2
    have hfg : f = g := by rw [← hf, ← hg, h0]
    subst hfg
    congr 1
    funext i
    exact Subtype.ext (congrFun h i)
  have hsum : ∑ f, ENNReal.ofReal ((1 + (ldist e f : ℝ)) ^ D * |iteratedFDeriv ℝ 2 (remainderR F m hm W) A
      ![atLink e (lieBasis N a), atLink f (lieBasis N b)]|) ≤ ENNReal.ofReal M := by
    refine (Finset.sum_le_sum fun f _ => hterm f).trans ?_
    rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_sigma]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hinj Φ).trans hΦM
  rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => mul_nonneg (zero_le_one.trans (one_le_weight _ hD))
    (abs_nonneg _)] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hsum

/-- **The first derivative of `𝓡`** on the torus. -/
theorem rem_d1 (hPer : YMFlow.M2.Remainder.Periodisation N ε K)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) {u : ℝ}
    {CR : ℝ → ℝ → ℝ} (hDat : YMFlow.M2.DataOfOrderWith K q W u CR) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) (Z : Field (Torus (F.side m)) (Lie N)) :
    |fderiv ℝ (remainderR F m hm (W F m hm)) A Z| ≤
      Fintype.card (LieIdx N) * (max (CR D ε₁) 0 * F.βs m ^ (-u + ε₁)) * ∑ e, ‖Z e‖ := by
  classical
  have hR : ContDiff ℝ 6 (remainderR F m hm (W F m hm)) :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm (W F m hm) A).1
  have hd : DifferentiableAt ℝ (remainderR F m hm (W F m hm)) A := hR.differentiable (by norm_num) A
  rw [YMFlow.Lib.Misc.field_eq_sum_atLink Z, map_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h := YMFlow.Lib.Taylor.dR_bound hPer W hDat hD hε₁ F m hm A hA e (Z e)
  let J : Lie N →L[ℝ] Field (Torus (F.side m)) (Lie N) :=
    ContinuousLinearMap.single ℝ (fun _ : Link (Torus (F.side m)) => Lie N) e
  have hJ : ∀ Y, J Y = atLink e Y := fun Y => rfl
  have hin : HasFDerivAt (fun Y : Lie N => A + atLink e Y) J 0 := J.hasFDerivAt.const_add A
  have hA0 : A + atLink e (0 : Lie N) = A := by rw [← hJ, map_zero, add_zero]
  have hcomp : HasFDerivAt (fun Y : Lie N => remainderR F m hm (W F m hm) (A + atLink e Y))
      ((fderiv ℝ (remainderR F m hm (W F m hm)) A).comp J) 0 := by
    refine HasFDerivAt.comp (g := remainderR F m hm (W F m hm)) (f := fun Y : Lie N => A + atLink e Y) 0 ?_ hin
    rw [hA0]; exact hd.hasFDerivAt
  rw [hcomp.fderiv] at h
  rw [← YMFlow.Lib.Misc.field_eq_sum_atLink Z]
  exact h

end Rem

end YMFlow.M456.Proofs.CgmMatrix
