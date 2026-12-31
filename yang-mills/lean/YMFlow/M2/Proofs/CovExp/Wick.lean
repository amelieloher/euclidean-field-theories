module

public import YMFlow.M1.Statements.Local
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.Coupling
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.covexp, helper: the Gaussian averages of the second and the fourth derivative

`gaussLeading` of order two and four as finite sums over the indices `(e, a)`, `e ∈ Y`, `a` an index of
the basis of the Lie algebra (`lead_two`, `lead_four`), Wick's rule for the product of two quadratic
forms (`wick_alg`), and the positivity of the covariance `C_m` from l.km(i) (`goodSym_of_km`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder

namespace YMFlow.M2.Proofs.CovExp

variable {N : ℕ} {ε : ℝ}

/-! ## Finite sums -/

section Alg

variable {ι : Type} [Fintype ι]

/-- The sum over four indices. -/
def sum4 (f : ι → ι → ι → ι → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, f i j k l

theorem sum4_s12 (f : ι → ι → ι → ι → ℝ) : sum4 f = sum4 fun i j k l => f j i k l :=
  Finset.sum_comm

theorem sum4_s23 (f : ι → ι → ι → ι → ℝ) : sum4 f = sum4 fun i j k l => f i k j l :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum4_s34 (f : ι → ι → ι → ι → ℝ) : sum4 f = sum4 fun i j k l => f i j l k :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum4_congr {f g : ι → ι → ι → ι → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
    sum4 f = sum4 g := by
  rw [show f = g from funext fun i => funext fun j => funext fun k => funext fun l => h i j k l]

theorem sum4_add (f g : ι → ι → ι → ι → ℝ) :
    sum4 (fun i j k l => f i j k l + g i j k l) = sum4 f + sum4 g := by
  simp only [sum4, Finset.sum_add_distrib]

theorem sum_fin_four (g : (Fin 4 → ι) → ℝ) : ∑ r, g r = sum4 fun i j k l => g ![i, j, k, l] := by
  unfold sum4
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  simp only [YMFlow.Lib.Gaussian.sum_pi_succ, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg g ?_
  funext s
  fin_cases s <;> rfl

/-- **Wick's rule** for the product of two quadratic forms, each of the six terms of the polarised
Leibniz rule giving `tr(PS) tr(P'S) + 2 tr(PSP'S)`. -/
theorem wick_alg (P P' S : ι → ι → ℝ) (hP' : ∀ i j, P' i j = P' j i) (hS : ∀ i j, S i j = S j i) :
    sum4 (fun i j k l => (P i j * P' k l + P k l * P' i j + P i k * P' j l + P j l * P' i k +
        P i l * P' j k + P j k * P' i l) * (S i j * S k l + S i k * S j l + S i l * S j k)) =
      6 * ((∑ i, ∑ j, P i j * S i j) * ∑ i, ∑ j, P' i j * S i j) +
        12 * sum4 fun i j k l => P i j * S j k * P' k l * S l i := by
  set A := sum4 fun i j k l => P i j * P' k l * (S i j * S k l + S i k * S j l + S i l * S j k) with hA
  have e2 : sum4 (fun i j k l => P k l * P' i j * (S i j * S k l + S i k * S j l + S i l * S j k)) = A := by
    rw [sum4_s23, sum4_s12, sum4_s34, sum4_s23]
    exact sum4_congr fun i j k l => by rw [hS k i, hS l j, hS k j, hS l i]; ring
  have e3 : sum4 (fun i j k l => P i k * P' j l * (S i j * S k l + S i k * S j l + S i l * S j k)) = A := by
    rw [sum4_s23]
    exact sum4_congr fun i j k l => by rw [hS k j]; ring
  have e4 : sum4 (fun i j k l => P j l * P' i k * (S i j * S k l + S i k * S j l + S i l * S j k)) = A := by
    rw [sum4_s12, sum4_s34, sum4_s23]
    exact sum4_congr fun i j k l => by rw [hS k i, hS l j, hS k j]; ring
  have e5 : sum4 (fun i j k l => P i l * P' j k * (S i j * S k l + S i k * S j l + S i l * S j k)) = A := by
    rw [sum4_s34, sum4_s23]
    exact sum4_congr fun i j k l => by rw [hS l j, hS k j]; ring
  have e6 : sum4 (fun i j k l => P j k * P' i l * (S i j * S k l + S i k * S j l + S i l * S j k)) = A := by
    rw [sum4_s12, sum4_s23]
    exact sum4_congr fun i j k l => by rw [hS k i, hS k j]; ring
  have h1 : sum4 (fun i j k l => P i j * P' k l * (S i j * S k l)) =
      (∑ i, ∑ j, P i j * S i j) * ∑ i, ∑ j, P' i j * S i j := by
    unfold sum4
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : sum4 (fun i j k l => P i j * P' k l * (S i k * S j l)) =
      sum4 fun i j k l => P i j * S j k * P' k l * S l i := by
    rw [sum4_s34]
    exact sum4_congr fun i j k l => by rw [hP' l k, hS i l]; ring
  have h3 : sum4 (fun i j k l => P i j * P' k l * (S i l * S j k)) =
      sum4 fun i j k l => P i j * S j k * P' k l * S l i :=
    sum4_congr fun i j k l => by rw [hS i l]; ring
  have hA' : A = (∑ i, ∑ j, P i j * S i j) * (∑ i, ∑ j, P' i j * S i j) +
      2 * sum4 fun i j k l => P i j * S j k * P' k l * S l i := by
    rw [hA]
    simp only [mul_add, sum4_add]
    rw [h1, h2, h3]
    ring
  simp only [add_mul, sum4_add]
  rw [e2, e3, e4, e5, e6, ← hA, hA']
  ring

end Alg

/-! ## The averages as finite sums -/

/-- The indices of the coordinates of a field on the links of `Y`. -/
abbrev Idx (N : ℕ) (Y : Finset (Link ℤ)) : Type := Y × LieIdx N

/-- The field with the basis vector `u_a` at the link `e`. -/
def bv {Y : Finset (Link ℤ)} (i : Idx N Y) : Y → Lie N := Pi.single i.1 (lieBasis N i.2)

/-- The covariance `δ_ab Γ(e,f)` of the coordinates. -/
def cv (Γ : Kern) {Y : Finset (Link ℤ)} (i j : Idx N Y) : ℝ := if i.2 = j.2 then Γ i.1 j.1 else 0

/-- `E[D^lG(1)[A,…,A]]` as a finite sum over the coordinates. -/
theorem formGaussExp_eq_sum (Γ : Kern)
    (hpsd : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef)
    (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (l : ℕ) :
    formGaussExp (derivForm G Y l) 0 Γ = ∑ r : Fin l → Idx N Y, derivX G Y 1 l (fun s => bv (r s)) *
      ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), ∏ s, x (s, (r s).2)
        ∂(multivariateGaussian 0 (covMat Γ fun s => ((r s).1 : Link ℤ))) := by
  unfold formGaussExp
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin l => Y) fun es hes => by
      rw [YMFlow.Lib.Taylor.derivForm_of_not_mem G Y l es fun h => hes (Fintype.mem_piFinset.2 h)]
      simp [gaussTerm],
    YMFlow.Lib.Gaussian.sum_piFinset_eq,
    ← (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => Y) (fun _ => LieIdx N)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [YMFlow.Lib.Gaussian.gaussTerm_eq_sum YMFlow.Lib.Misc.momentStmt Γ _ (hpsd l _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [YMFlow.Lib.Taylor.derivForm_apply_mem G Y l _ fun i => (es i).2]
  rfl

theorem moment_two (Γ : Kern) {Y : Finset (Link ℤ)} (r : Fin 2 → Idx N Y)
    (hpsd : (covMat (N := N) Γ fun s => ((r s).1 : Link ℤ)).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin 2 × LieIdx N), ∏ s, x (s, (r s).2)
        ∂(multivariateGaussian 0 (covMat Γ fun s => ((r s).1 : Link ℤ))) = cv Γ (r 0) (r 1) := by
  simp only [Fin.prod_univ_two]
  rw [YMFlow.Lib.Gaussian.integral_coord_mul hpsd]
  rfl

theorem moment_four (Γ : Kern) {Y : Finset (Link ℤ)} (r : Fin 4 → Idx N Y)
    (hpsd : (covMat (N := N) Γ fun s => ((r s).1 : Link ℤ)).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin 4 × LieIdx N), ∏ s, x (s, (r s).2)
        ∂(multivariateGaussian 0 (covMat Γ fun s => ((r s).1 : Link ℤ))) =
      cv Γ (r 0) (r 1) * cv Γ (r 2) (r 3) + cv Γ (r 0) (r 2) * cv Γ (r 1) (r 3) +
        cv Γ (r 0) (r 3) * cv Γ (r 1) (r 2) := by
  simp only [Fin.prod_univ_four]
  rw [YMFlow.Lib.Gaussian.integral_coord_mul4 YMFlow.Lib.Misc.momentStmt hpsd]
  rfl

/-- `½E[D²G(1)[A,A]] = ½ Σ D²G(1)[i,j] S(i,j)`. -/
theorem lead_two (p : BlockParams) (m : ℕ)
    (hpsd : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      (covMat (N := N) (covKernel (Kseq p m).transInv) es).PosSemidef)
    (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) :
    gaussLeading p m 2 G Y = 1 / 2 * ∑ i : Idx N Y, ∑ j : Idx N Y,
      derivX G Y 1 2 ![bv i, bv j] * cv (covKernel (Kseq p m).transInv) i j := by
  unfold gaussLeading
  rw [formGaussExp_eq_sum _ hpsd, YMFlow.Lib.Gaussian.sum_pi_succ]
  simp only [YMFlow.Lib.Gaussian.sum_pi_succ, Fintype.sum_unique]
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [moment_two _ _ (hpsd 2 _)]
  have e : (fun s => bv ((Fin.cons i (Fin.cons j default) : Fin 2 → Idx N Y) s)) = ![bv i, bv j] := by
    funext s
    fin_cases s <;> rfl
  rw [e]
  rfl

/-- `E[D⁴G(1)[A,A,A,A]]/24` by Wick's rule. -/
theorem lead_four (p : BlockParams) (m : ℕ)
    (hpsd : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      (covMat (N := N) (covKernel (Kseq p m).transInv) es).PosSemidef)
    (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) :
    gaussLeading p m 4 G Y = 1 / 24 * sum4 fun i j k l : Idx N Y =>
      derivX G Y 1 4 ![bv i, bv j, bv k, bv l] *
        (cv (covKernel (Kseq p m).transInv) i j * cv (covKernel (Kseq p m).transInv) k l +
          cv (covKernel (Kseq p m).transInv) i k * cv (covKernel (Kseq p m).transInv) j l +
          cv (covKernel (Kseq p m).transInv) i l * cv (covKernel (Kseq p m).transInv) j k) := by
  unfold gaussLeading
  rw [formGaussExp_eq_sum _ hpsd, sum_fin_four, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by
    norm_num [Nat.factorial], div_eq_inv_mul, one_div]
  refine congrArg (fun t : ℝ => 24⁻¹ * t) (sum4_congr fun i j k l => ?_)
  rw [moment_four _ _ (hpsd 4 _)]
  have e : (fun s => bv ((![i, j, k, l] : Fin 4 → Idx N Y) s)) = ![bv i, bv j, bv k, bv l] := by
    funext s
    fin_cases s <;> rfl
  rw [e]
  rfl

/-! ## The covariance of the linear model -/

/-- `C_m(k) = ΠĜ_mΠ` is positive and at most `C|h|⁻²` (l.km(i)). -/
theorem goodSym_of_km {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (m : ℕ) :
    ∃ Cq : ℝ, YMFlow.Lib.SUChart.GoodSym Cq (Kseq K.params m).transInv := by
  obtain ⟨-, -, c, ν, C, hc, -, -, hC, hall, -⟩ := hKm
  obtain ⟨hi, -, -, -, -, -, -, -, hint, -⟩ := (hall m 0).1
  refine ⟨C, fun k hk hk0 => ?_, hint, fun k hk hk0 v => ?_⟩
  · have hpos := YMFlow.Lib.Misc.hsq_pos hk hk0
    obtain ⟨hT, hlo, -, -⟩ := hi k hpos.ne'
    have h0 : (0 : Matrix Dir Dir ℂ) ≤ (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by
      rw [smul_smul, show (c : ℂ) * (hsq k : ℂ)⁻¹ = ((c * (hsq k)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact smul_nonneg (Complex.zero_le_real.2 (by positivity)) zero_le_one
    rw [hT, Matrix.nonneg_iff_posSemidef]
    have hG := (Matrix.nonneg_iff_posSemidef.1 (h0.trans hlo)).mul_mul_conjTranspose_same (piK k)
    rwa [show (piK k)ᴴ = piK k from YMFlow.Lib.Misc.piOf_herm (hvec k)] at hG
  · have hpos := YMFlow.Lib.Misc.hsq_pos hk hk0
    obtain ⟨hT, -, hup, -⟩ := hi k hpos.ne'
    rw [hT]
    refine YMFlow.Lib.SUChart.re_sandwich_le (YMFlow.Lib.Misc.piOf_herm (hvec k))
      (YMFlow.Lib.Misc.piOf_idem (hvec k)) (by positivity) ?_ v
    rw [smul_smul] at hup
    push_cast
    exact hup

/-- The covariance matrices of the coordinates are positive semidefinite. -/
theorem covMat_psd_of_km {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (m l : ℕ)
    (es : Fin l → Link ℤ) : (covMat (N := N) (covKernel (Kseq K.params m).transInv) es).PosSemidef := by
  obtain ⟨Cq, hG⟩ := goodSym_of_km hKm m
  exact covMat_posSemidef _ es (YMFlow.Lib.SUChart.covKernel_psd hG l es)

theorem cv_symm {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (m : ℕ) {Y : Finset (Link ℤ)}
    (i j : Idx N Y) : cv (covKernel (Kseq K.params m).transInv) i j =
      cv (covKernel (Kseq K.params m).transInv) j i := by
  obtain ⟨Cq, hG⟩ := goodSym_of_km hKm m
  unfold cv
  by_cases h : i.2 = j.2
  · rw [if_pos h, if_pos h.symm, YMFlow.Lib.SUChart.covKernel_symm hG]
  · rw [if_neg h, if_neg (Ne.symm h)]

end YMFlow.M2.Proofs.CovExp
