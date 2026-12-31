module

public import YMFlow.M2.Proofs.Contraction.Pull
public import YMFlow.M2.Proofs.Contraction.Maxw
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent06

/-!
# t.contraction: the row norm and `‖·‖_(4)` for degree two

The row norm of a coefficient function of degree two is a sum over one link; `‖F‖_(4)` is at most a constant
times the supremum of the row norms with `D = 4`; the averages over the basis are bounded by the row norm;
`‖F‖_(4) < ∞` gives `‖F‖_0 < ∞` for symmetric `F`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem tupleDiam_pair (es : Fin 2 → Link ℤ) : tupleDiam es = ldist (es 0) (es 1) := by
  refine le_antisymm (Finset.sup_le fun st _ => ?_)
    (Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (es st.1) (es st.2)) (Finset.mem_univ (0, 1)))
  obtain ⟨s, t⟩ := st
  fin_cases s <;> fin_cases t
  · simp [Lib.Misc.ldist_self']
  · exact le_rfl
  · exact (ldist_comm _ _).le
  · simp [Lib.Misc.ldist_self']

theorem cons_one (e : Link ℤ) (es : Fin 1 → Link ℤ) :
    (Fin.cons e es : Fin 2 → Link ℤ) = ![e, es 0] := by
  funext i; fin_cases i <;> rfl

/-- The row norm of degree two as a sum over one link. -/
theorem coefRowNorm_two (d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ) (e : Link ℤ) (D : ℝ) :
    coefRowNorm (l' := 1) d e D = ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
      coordDerivMax fun Xs => d ![e, e'] Xs := by
  unfold coefRowNorm
  rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).tsum_eq]
  refine tsum_congr fun es => ?_
  rw [tupleDiam_pair, cons_one]
  rfl

theorem rowNorm_eq (F : Form N 2) (e : Link ℤ) (D : ℝ) :
    F.rowNorm e D = coefRowNorm (l' := 1) (fun es Xs => F es Xs) e D := rfl

theorem basis_expand {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    F es Xs = ∑ α : Fin l → LieIdx N, F es (Lib.Gaussian.bas α) * ∏ i, inner ℝ (lieBasis N (α i)) (Xs i) := by
  have h : (F es).toMultilinearMap = (Lib.OneStep.formOf (fun es Xs => F es Xs) es).toMultilinearMap := by
    refine Module.Basis.ext_multilinear (fun _ => (lieBasis N).toBasis) fun v => ?_
    simp only [OrthonormalBasis.coe_toBasis]
    exact (Lib.OneStep.formOf_bas (fun es Xs => F es Xs) es v).symm
  have h2 : F es Xs = Lib.OneStep.formOf (fun es Xs => F es Xs) es Xs := congrArg (fun m => m Xs) h
  rw [h2]
  simp [Lib.OneStep.formOf, Lib.OneStep.basM, sum_apply, smul_apply]

/-- The norm of a coefficient is at most the sum of its basis values. -/
theorem norm_le_basis {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) :
    ‖F es‖ ≤ ∑ α : Fin l → LieIdx N, |F es (Lib.Gaussian.bas α)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun Xs => ?_
  rw [basis_expand F es Xs, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_)
    (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1, one_mul]

/-- The number of pairs of basis vectors. -/
@[expose] def dim2 (N : ℕ) : ℝ := ((Fintype.card (Fin 2 → LieIdx N) : ℕ) : ℝ)

theorem dim2_nonneg : 0 ≤ dim2 N := Nat.cast_nonneg _

theorem enorm_le_coord (F : Form N 2) (es : Fin 2 → Link ℤ) :
    (‖F es‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (dim2 N) * coordDerivMax fun Xs => F es Xs := by
  have h1 : (‖F es‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖F es‖ :=
    (ENNReal.ofReal_coe_nnreal (p := ‖F es‖₊)).symm
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal (norm_le_basis F es)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  calc ∑ α : Fin 2 → LieIdx N, ENNReal.ofReal |F es (Lib.Gaussian.bas α)|
      ≤ ∑ _α : Fin 2 → LieIdx N, coordDerivMax fun Xs => F es Xs := Finset.sum_le_sum fun α _ => by
        rw [← Real.enorm_eq_ofReal_abs]
        exact Lib.Gaussian.le_coordDerivMax (fun Xs => F es Xs) α
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, dim2, ENNReal.ofReal_natCast]

/-- `‖F‖_(4) ≤ dim² sup_e ‖F‖_{e,4}`. -/
theorem formNorm4_le (F : Form N 2) {S : ℝ≥0∞} (h : ∀ e, F.rowNorm e 4 ≤ S) :
    QuadForm.formNorm4 F ≤ ENNReal.ofReal (dim2 N) * S := by
  unfold QuadForm.formNorm4
  refine iSup_le fun e => le_trans ?_ (mul_le_mul_right (h e) _)
  rw [rowNorm_eq, coefRowNorm_two, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e' => ?_
  rw [mul_left_comm]
  refine mul_le_mul' (le_of_eq ?_) (enorm_le_coord F _)
  rw [← Real.rpow_natCast]; norm_num

/-- The average over the basis of a coefficient function of degree two. -/
theorem scalar_row_le (d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ) (hN : 2 ≤ N) (e : Link ℤ) :
    ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
      ‖scalarPart (fun e e' X Y => d ![e, e'] ![X, Y]) e e'‖ₑ ≤ coefRowNorm (l' := 1) d e 4 := by
  rw [coefRowNorm_two]
  refine ENNReal.tsum_le_tsum fun e' => mul_le_mul' (le_of_eq ?_) ?_
  · rw [← Real.rpow_natCast]; norm_num
  · unfold scalarPart
    have hd := Lib.Resolvent.finrank_Lie_ne_zero hN
    set M := coordDerivMax fun Xs => d ![e, e'] Xs
    rw [enorm_mul]
    have h1 : ‖∑ a, d ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]‖ₑ ≤
        (Module.finrank ℝ (Lie N) : ℝ≥0∞) * M := by
      refine (enorm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (b := ∑ _a : LieIdx N, M) (by simp)
      have h2 : (![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] : Fin 2 → Lie N) =
          Lib.Gaussian.bas (fun _ => a) := by
        funext i; fin_cases i <;> rfl
      rw [h2]
      exact Lib.Gaussian.le_coordDerivMax (fun Xs => d ![e, e'] Xs) _
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← mul_assoc, enorm_inv hd, Real.enorm_natCast, ENNReal.inv_mul_cancel, one_mul]
    · exact_mod_cast hd
    · exact ENNReal.natCast_ne_top _

/-- A symmetric form with `‖F‖_(4) < ∞` has `‖F‖_0 < ∞`. -/
theorem wnorm_zero_ne_top {F : Form N 2} (hs : F.IsSymm) (h : QuadForm.formNorm4 F ≠ ⊤) :
    F.wnorm 0 ≠ ⊤ := by
  have hrow : ∀ e, ∑' e' : Link ℤ, (‖F ![e, e']‖₊ : ℝ≥0∞) ≤ QuadForm.formNorm4 F := fun e => by
    refine le_trans (ENNReal.tsum_le_tsum fun e' => ?_) (le_iSup (fun e : Link ℤ => ∑' e' : Link ℤ,
      ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F ![e, e']‖₊ : ℝ≥0∞)) e)
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_))
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ldist e e')]
  have hsw : ∀ e e', (‖F ![e', e]‖₊ : ℝ≥0∞) ≤ ‖F ![e, e']‖₊ := fun e e' => by
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    refine ContinuousMultilinearMap.opNorm_le_bound (NNReal.coe_nonneg _) fun X => ?_
    have h1 := hs (Equiv.swap 0 1) ![e', e] X
    have e1 : (![e', e] ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) = ![e, e'] := by
      funext i; fin_cases i <;> simp
    rw [e1] at h1
    rw [← h1]
    refine ((F ![e, e']).le_opNorm _).trans (le_of_eq ?_)
    rw [← Equiv.prod_comp (Equiv.swap 0 1) fun i => ‖X i‖]
    rfl
  refine ne_top_of_le_ne_top h (iSup_le fun e => iSup_le fun i => ?_)
  refine le_trans (ENNReal.tsum_le_tsum (g := fun es : {es : Fin 2 → Link ℤ // es i = e} =>
    (‖F ![e, es.1 (1 - i)]‖₊ : ℝ≥0∞)) fun es => ?_) ((ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun es : {es : Fin 2 → Link ℤ // es i = e} => es.1 (1 - i)) ?_
      fun e' => (‖F ![e, e']‖₊ : ℝ≥0∞)).trans (hrow e))
  · rw [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    obtain ⟨es, he⟩ := es
    have e0 : es = ![es 0, es 1] := by funext k; fin_cases k <;> rfl
    fin_cases i
    · simp only [Fin.zero_eta, sub_zero] at he ⊢
      rw [← he, ← e0]
    · simp only [Fin.mk_one, sub_self] at he ⊢
      rw [← he]
      conv_lhs => rw [e0]
      exact hsw _ _
  · intro x y hxy
    refine Subtype.ext (funext fun k => ?_)
    have hx := x.2
    have hy := y.2
    fin_cases i <;> fin_cases k <;> simp_all

end YMFlow.M2.Proofs.Contraction
