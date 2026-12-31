module

public import YMFlow.M2.Proofs.FlowSeries.Cover
public import YMFlow.M2.Proofs.FlowSeries.Norm
public import YMFlow.M2.Proofs.FlowSeries.MaxLim
public import YMFlow.M2.Statements.Flow
public import YMFlow.Defs.Group
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.SUChart.SUChart01

/-!
# The limits of the flow at the flat field (l.flowseries, helper)

For a perturbative flow `Fd` and limits `W_{∞,h}`, `a_{∞,h}` (`IsLimitActions`): the coefficients of the forms
`D^lW_{m,h}(1)` converge to those of `D^lW_{∞,h}(1)`, hence the Hessians and the kernels; the weighted rows of the
kernels converge (`IsLimitActions` with `‖F‖_ν ≥` weighted rows, `(1+r)³ ≤ C e^{νr}`). Consequences: `(W_{∞,0})`
has the kernel `K_∞`, the bounds of part (ii) of d.admissible, and the Maxwell coefficients of the limits.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem finrank_ne_zero (K : Construction N ε) : (Module.finrank ℝ (Lie N) : ℝ) ≠ 0 := by
  rw [Lib.SUChart.finrank_lie]
  have h2 := K.two_le_N
  have : 1 ≤ N ^ 2 - 1 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  exact_mod_cast (show N ^ 2 - 1 ≠ 0 by omega)

/-- The scalar part of `K(e,e')⟨X,Y⟩` is `K`. -/
theorem scalarPart_eq (K : Construction N ε) (F : Link ℤ → Link ℤ → Lie N → Lie N → ℝ) (Kk : Kern)
    (hF : ∀ e e' X Y, F e e' X Y = Kk e e' * inner ℝ X Y) : scalarPart F = Kk := by
  funext e e'
  unfold scalarPart
  simp only [hF]
  have h1 : ∀ a, inner ℝ (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) = (1 : ℝ) := by
    intro a
    rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ (Lie N)).orthonormal.1 a, one_pow]
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (finrank_ne_zero K), one_mul]

/-- The kernel of local terms is the scalar kernel of their form of degree two. -/
theorem kernel_eq_formKern (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) :
    W.kernel = QuadForm.formKern (coverForm W.a 2 one_le_two) := by
  funext e e'
  simp only [LocalTerms.kernel, QuadForm.formKern, scalarPart, coverForm_eq_hessian hD]

variable (Fd : PertFlow K q)

/-- `(W m 0).kernel = K_m`. -/
theorem kernel_W0 (m : ℕ) : (Fd.W m 0).kernel = Kseq K.params m :=
  scalarPart_eq K _ _ (Fd.isFlow.2.2.2.1 m).1

variable {Fd} {Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj} {ainf : ℕ → ℝ}

/-- The coefficients of `D^lW_{m,h}(1)` converge. -/
theorem coverForm_tendsto (hlim : IsLimitActions Fd.a Fd.W Winf ainf) (h : Fin (q + 1)) (l : ℕ)
    (hl : 1 ≤ l) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun m => coverForm (Fd.W m h).a l hl es Xs) atTop (𝓝 (coverForm (Winf h).a l hl es Xs)) := by
  obtain ⟨c', ν, hc', hν, -, hW⟩ := hlim
  obtain ⟨C, hC⟩ := hW l hl
  exact tendsto_of_wnorm hl hν.le (fun m => coverForm (Fd.W m h).a l hl) _ _ (Lib.Misc.tendsto_rate C c' hc')
    (fun m => hC m h) es Xs

theorem hessian_tendsto (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (h : Fin (q + 1)) (e e' : Link ℤ) (X Y : Lie N) :
    Tendsto (fun m => (Fd.W m h).hessian e e' X Y) atTop (𝓝 ((Winf h).hessian e e' X Y)) := by
  have := coverForm_tendsto hlim h 2 one_le_two ![e, e'] ![X, Y]
  simp only [coverForm_eq_hessian hD] at this
  exact this

theorem kernel_tendsto (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (h : Fin (q + 1)) (e e' : Link ℤ) :
    Tendsto (fun m => (Fd.W m h).kernel e e') atTop (𝓝 ((Winf h).kernel e e')) := by
  simp only [LocalTerms.kernel, scalarPart]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun a _ => ?_)
  exact hessian_tendsto hD hlim h e e' _ _

/-- `(W_{∞,0}).kernel` is a limit of the `K_m`. -/
theorem isKinf_kernel (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) :
    IsKinf K.params (Winf 0).kernel := by
  intro e e'
  have := kernel_tendsto hD hlim 0 e e'
  simp only [kernel_W0] at this
  exact this

theorem kernel_eq_Kinf (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    {Kinf : Kern} (hK : IsKinf K.params Kinf) : (Winf 0).kernel = Kinf := by
  funext e e'
  exact tendsto_nhds_unique (isKinf_kernel hD hlim e e') (hK e e')

theorem hessian_Winf0 (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    {Kinf : Kern} (hK : IsKinf K.params Kinf) (e e' : Link ℤ) (X Y : Lie N) :
    (Winf 0).hessian e e' X Y = Kinf e e' * inner ℝ X Y := by
  refine tendsto_nhds_unique (hessian_tendsto hD hlim 0 e e' X Y) ?_
  simp only [(Fd.isFlow.2.2.2.1 _).1]
  exact (hK e e').mul_const _

/-! ## The weighted rows of the kernels -/

theorem poly_le_exp {ν : ℝ} (hν : 0 < ν) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ 3 ≤ 6 * Real.exp ν / ν ^ 3 * Real.exp (ν * r) := by
  have h := Real.pow_div_factorial_le_exp (x := ν * (1 + r)) (by positivity) 3
  have e : Real.exp (ν * (1 + r)) = Real.exp ν * Real.exp (ν * r) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, mul_pow] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  have hν3 : 0 < ν ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hν3]
  nlinarith

theorem row_formKern_bound (G : Form N 2) {ν : ℝ} (hν : 0 < ν) (hG : G.wnorm ν ≠ ⊤) (i i' : Dir) :
    Summable (fun z => wz z * |row (QuadForm.formKern G) i i' z|) ∧
      ∑' z, wz z * |row (QuadForm.formKern G) i i' z| ≤ 6 * Real.exp ν / ν ^ 3 * (G.wnorm ν).toReal := by
  set g : Pt ℤ → ℝ := fun z => Real.exp (ν * rz z) * ‖G ![((0 : Pt ℤ), i), (z, i')]‖
  have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
  have hrow := row_le_wnorm G hν.le ((0 : Pt ℤ), i) i'
  have heq : ∀ z, ENNReal.ofReal (g z) = ENNReal.ofReal (Real.exp (ν * ldist ((0 : Pt ℤ), i) (z, i'))) *
      (‖G ![((0 : Pt ℤ), i), (z, i')]‖₊ : ℝ≥0∞) := fun z => by
    simp only [g]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    exact ENNReal.ofReal_coe_nnreal (p := ‖G ![((0 : Pt ℤ), i), (z, i')]‖₊)
  have hsum : ∑' z, ENNReal.ofReal (g z) ≤ G.wnorm ν := by
    simp only [heq]; exact hrow
  have hne : ∑' z, ENNReal.ofReal (g z) ≠ ⊤ := ne_top_of_le_ne_top hG hsum
  have hgs : Summable g := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hg0 _)] using this
  have hgt : ∑' z, g z ≤ (G.wnorm ν).toReal := by
    rw [← ENNReal.toReal_ofReal (tsum_nonneg hg0), ENNReal.ofReal_tsum_of_nonneg hg0 hgs]
    exact ENNReal.toReal_mono hG hsum
  set Cw := 6 * Real.exp ν / ν ^ 3
  have hpt : ∀ z, wz z * |row (QuadForm.formKern G) i i' z| ≤ Cw * g z := fun z => by
    have h1 := poly_le_exp hν (rz_nonneg z)
    have h2 := Lib.Resolvent.abs_formKern_le G ((0 : Pt ℤ), i) (z, i')
    simp only [g, row]
    calc wz z * |QuadForm.formKern G ((0 : Pt ℤ), i) (z, i')|
        ≤ (Cw * Real.exp (ν * rz z)) * ‖G ![((0 : Pt ℤ), i), (z, i')]‖ :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = Cw * (Real.exp (ν * rz z) * ‖G ![((0 : Pt ℤ), i), (z, i')]‖) := by ring
  have hs : Summable (fun z => wz z * |row (QuadForm.formKern G) i i' z|) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)) hpt (hgs.mul_left Cw)
  refine ⟨hs, (hs.tsum_le_tsum hpt (hgs.mul_left Cw)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hgt (by positivity)

end YMFlow.M2.Proofs.FlowSeries
