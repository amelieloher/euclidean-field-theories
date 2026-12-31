module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.OneStep.OneStep01

/-!
# x.blocksymbols: the symbols at `t = 0`, read from the row `y = 0`

The coefficient of `t⁰` of a covariant `t`-kernel is translation invariant: `𝒪_{z,0} = 𝒪^{[0]}(0,z)`. So its symbol
`𝒪̂_0` does not depend on the family of coefficients, and it is `rs 𝒪`, the Fourier series of the row `y = 0` of
`𝒪^{[0]}`. Rules: products (l.covariant (i)), sums (the absolute convergence of `PartDom`), multiples, blocks, `1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2

variable {ι ι' ι'' κ κ' : Type}

/-- The symbol of the coefficient of `t⁰`, read from the row `y = 0` (11:111). -/
def rs (O : TKernel ι ι') (k : Dir → ℝ) : Matrix ι ι' ℂ :=
  fun i j => ∑' z, ((O 0 0 z i j : ℝ) : ℂ) * ewave k z

section Cov

variable [Fintype ι] [Fintype ι'] [Fintype ι''] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {adE'' : Matrix ι'' ι'' ℝ}

theorem coeff0 {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (z : Pt ℤ) : Oz z 0 = O 0 0 z := by
  have := h.2.2 0 z 0
  rw [zero_add, YMFlow.Lib.Taylor.covCoeff_eq, YMFlow.Lib.Taylor.rexp_0] at this
  exact this.symm

theorem sym0_eq {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) :
    tSymbol Oz 0 = rs O := by
  funext k; ext i j; simp [tSymbol, rs, coeff0 h]

/-- The product rule at `t = 0` (l.covariant (i)). -/
theorem rs_mul (hC : Covariant.Stmt) (h1 : adE.transpose = -adE) (h2 : adE'.transpose = -adE')
    (h3 : adE''.transpose = -adE'') {O : TKernel ι ι'} {O' : TKernel ι' ι''} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ} (hO : O.IsCovariantWith adE adE' Oz)
    (hO' : O'.IsCovariantWith adE' adE'' Oz') :
    IsCov adE adE'' (O.mul O') ∧ ∀ k, rs (O.mul O') k = rs O k * rs O' k := by
  have P := hC.2.1 ι ι' ι'' adE adE' adE'' h1 h2 h3 O O' Oz Oz' hO hO'
  refine ⟨P.1, fun k => ?_⟩
  obtain ⟨Pz, hP⟩ := P.1
  have e := (P.2.2.2 Pz hP k).1
  rwa [sym0_eq hP, sym0_eq hO, sym0_eq hO'] at e

theorem summable_rs (hC : Covariant.Stmt) {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hO : O.IsCovariantWith adE adE' Oz) (k : Dir → ℝ) (i : ι) (j : ι') :
    Summable fun z => ((O 0 0 z i j : ℝ) : ℂ) * ewave k z := by
  have s := ((hC.2.2.2.2.2.2.2.2.2.1 ι ι' adE adE' O Oz hO 0 i j).1 k).1
  simp only [coeff0 hO] at s
  exact s.of_norm

theorem rs_add (hC : Covariant.Stmt) {O O' : TKernel ι ι'} {Oz Oz' : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hO : O.IsCovariantWith adE adE' Oz) (hO' : O'.IsCovariantWith adE adE' Oz') (k : Dir → ℝ) :
    rs (O + O') k = rs O k + rs O' k := by
  ext i j
  simp only [rs, Pi.add_apply, Matrix.add_apply, Complex.ofReal_add, add_mul]
  exact (summable_rs hC hO k i j).tsum_add (summable_rs hC hO' k i j)

/-- Block rows of covariant `t`-kernels are covariant (`ad_X` on the sum of the targets). -/
theorem cov_fromRows {adF : Matrix κ κ ℝ} [Fintype κ] {O : TKernel ι ι'} {O' : TKernel κ ι'}
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Oz' : Pt ℤ → Fin 3 → Matrix κ ι' ℝ}
    (hO : O.IsCovariantWith adE adE' Oz) (hO' : O'.IsCovariantWith adF adE' Oz') :
    (TKernel.fromRows O O').IsCovariantWith (adSum adE adF) adE'
      (fun z n => Matrix.fromRows (Oz z n) (Oz' z n)) := by
  obtain ⟨c, C, hc, hC0, hCb⟩ := YMFlow.Lib.Taylor.decay_nonneg hO.2.1
  obtain ⟨c', C', hc', hC0', hCb'⟩ := YMFlow.Lib.Taylor.decay_nonneg hO'.2.1
  refine YMFlow.Lib.Taylor.isCovariantWith_of (fun z n => ?_)
    ⟨min c c', C + C', lt_min hc hc', fun z n i j => ?_⟩ (fun y z n => ?_)
  · have e1 := hO.1 z n
    have e2 := hO'.1 z n
    simp only [adOp, sub_eq_zero] at e1 e2
    rw [adSum, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp [e1, e2]
  · have m1 : C * Real.exp (-(c * pdist z 0)) ≤ (C + C') * Real.exp (-(min c c' * pdist z 0)) :=
      mul_le_mul (by linarith) (YMFlow.Lib.Misc.exp_mono_le (min_le_left _ _) _) (Real.exp_pos _).le
        (by linarith)
    have m2 : C' * Real.exp (-(c' * pdist z 0)) ≤ (C + C') * Real.exp (-(min c c' * pdist z 0)) :=
      mul_le_mul (by linarith) (YMFlow.Lib.Misc.exp_mono_le (min_le_right _ _) _) (Real.exp_pos _).le
        (by linarith)
    rcases i with i | i
    · simpa using (hCb z n i j).trans m1
    · simpa using (hCb' z n i j).trans m2
  · have e1 := hO.2.2 y z n
    have e2 := hO'.2.2 y z n
    rw [YMFlow.Lib.Taylor.covCoeff_eq] at e1 e2
    ext i j
    rcases i with i | i
    · simp only [TKernel.fromRows, Matrix.fromRows_apply_inl, e1]
      fin_cases n <;> simp [YMFlow.Lib.Taylor.rexp, adSum, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp only [TKernel.fromRows, Matrix.fromRows_apply_inr, e2]
      fin_cases n <;> simp [YMFlow.Lib.Taylor.rexp, adSum, Matrix.mul_apply, Fintype.sum_sum_type]

end Cov

theorem rs_smul (r : ℝ) (O : TKernel ι ι') (k : Dir → ℝ) : rs (r • O) k = (r : ℂ) • rs O k := by
  ext i j
  simp only [rs, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  exact tsum_mul_left

theorem rs_fromRows (O : TKernel ι κ) (O' : TKernel ι' κ) (k : Dir → ℝ) :
    rs (TKernel.fromRows O O') k = Matrix.fromRows (rs O k) (rs O' k) := by
  ext i j; rcases i with i | i <;> simp [rs, TKernel.fromRows]

theorem rs_fromCols (O : TKernel ι κ) (O' : TKernel ι κ') (k : Dir → ℝ) :
    rs (TKernel.fromCols O O') k = Matrix.fromCols (rs O k) (rs O' k) := by
  ext i j; rcases j with j | j <;> simp [rs, TKernel.fromCols]

theorem rs_zero (k : Dir → ℝ) : rs (0 : TKernel ι ι') k = 0 := by
  ext i j; simp [rs]

theorem rs_one [DecidableEq ι] (k : Dir → ℝ) : rs (TKernel.one : TKernel ι ι) k = 1 := by
  ext i j
  have e : ∀ z : Pt ℤ, ((((TKernel.one : TKernel ι ι) 0 0 z i j : ℝ)) : ℂ) * ewave k z =
      if z = 0 then ((1 : Matrix ι ι ℂ) i j) else 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz; by_cases hij : i = j <;> simp [TKernel.one, Lib.OneStep.ewave_zero, Matrix.one_apply, hij]
    · have : ¬ ((0 : Pt ℤ) = z) := fun h => hz h.symm
      simp [TKernel.one, hz, this]
  simp only [rs, e, tsum_ite_eq]

end YMFlow.M2.Proofs.BlockSymbols
