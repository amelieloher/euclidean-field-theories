module

public import YMFlow.M2.Proofs.Slope.Res
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the derivative of `Tr log(□ + η²)` (11:415-417)

By l.covariant (iii) for the family `η ↦ □ + η²` (locally uniform decay on `(0,∞)`, `PartDom`) and (ii):
`∂_η [t²]Tr log(□ + η²) = [t²]Tr((□ + η²)⁻¹ 2η) = 2η(2π)⁻⁴∫ tr 𝒪̂_2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff ComplexOrder

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem one_adj (a : ℝ) : (a • (TKernel.one : TKernel ι ι)).adj = a • TKernel.one := by
  funext n y y'
  simp only [TKernel.adj, Pi.smul_apply, TKernel.one, eq_comm (a := y) (b := y')]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem add_adj (O O' : TKernel ι ι) : (O + O').adj = O.adj + O'.adj := by
  funext n y y'
  simp [TKernel.adj]

omit [Fintype ι] in
theorem abs_cz_le (a : ℝ) {c : ℝ} (z : Pt ℤ) (n : Fin 3) (i j : ι) :
    |Lib.Torus.cz ι a z n i j| ≤ |a| * Real.exp (-(c * pdist z 0)) := by
  unfold Lib.Torus.cz
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [Lib.LatticeSym.pdist_self']
    by_cases hij : i = j <;> simp [hij]
  · simpa using mul_nonneg (abs_nonneg a) (Real.exp_pos _).le

namespace SqData

variable {Λ : Type} {e : Λ → ℝ} {A : Λ → Matrix ι ι ℝ} {Po : Λ → Matrix ι ι ℂ} {B : Λ → TKernel ι ι}
  {Bz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ} {D : Λ → Lib.Torus.MF ι ι}

theorem family (H : SqData e A Po B Bz D) (l : Λ) :
    M2.IsCovDiffFamilyLoc (A l) (A l) (fun s => B l + (s ^ 2) • TKernel.one)
      (fun s => (2 * s) • TKernel.one) (Set.Ioi 0) := by
  refine ⟨fun s => Bz l + Lib.Torus.cz ι (s ^ 2), fun s => Lib.Torus.cz ι (2 * s),
    fun s _ => ⟨H.cov_shift l _, Lib.Torus.cov_cz _ _⟩, fun s₀ hs₀ => ?_, fun s _ n y y' i j => ?_⟩
  · obtain ⟨c, C, hc, hC0, hC⟩ := Lib.Taylor.decay_nonneg (H.cov l).2.1
    have h0 : 0 < s₀ := hs₀
    refine ⟨1, c, C + (s₀ + 1) ^ 2 + 2 * (s₀ + 1), one_pos, hc, fun s hs hd z n i j => ?_⟩
    have h1 : 0 < s := hs
    have h2 : s ≤ s₀ + 1 := by linarith [(abs_lt.1 hd).2]
    have hE := Real.exp_pos (-(c * pdist z 0))
    have h3 : s ^ 2 ≤ (s₀ + 1) ^ 2 := pow_le_pow_left₀ h1.le h2 2
    constructor
    · refine (abs_add_le _ _).trans ((add_le_add (hC z n i j) (abs_cz_le (s ^ 2) (c := c) z n i j)).trans ?_)
      rw [abs_of_pos (pow_pos h1 2), ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hE.le
    · refine (abs_cz_le (2 * s) (c := c) z n i j).trans ?_
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s₀ + 1)]) hE.le
  · have h := (((hasDerivAt_id s).pow 2).mul_const ((TKernel.one : TKernel ι ι) n y y' i j)).const_add
      (B l n y y' i j)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp

omit [DecidableEq ι] in
theorem integrable_trace (hC : M2.Covariant.Stmt) {O : TKernel ι ι} {A : Matrix ι ι ℝ}
    {Rz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} (h : O.IsCovariantWith A A Rz) (n : Fin 3) :
    IntegrableOn (fun k => (tSymbol Rz n k).trace) kbox :=
  integrable_finsetSum _ fun i _ => (hC.2.2.2.2.2.2.2.2.2.1 ι ι A A O Rz h n i i).2

/-- **The derivative in `η`**. -/
theorem hasDeriv (hC : M2.Covariant.Stmt) (H : SqData e A Po B Bz D) (l : Λ) (hadj : (B l).adj = B l)
    {Rz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (hR : (B l + (e l ^ 2) • TKernel.one).inv.IsCovariantWith (A l) (A l) Rz) :
    HasDerivAt (fun s => (B l + (s ^ 2) • TKernel.one).trLog 2)
      (2 * e l * (((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, (tSymbol Rz 2 k).trace.re)) (e l) := by
  have hpos : e l ∈ Set.Ioi (0 : ℝ) := (H.he l).1
  have h := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ι (A l) (H.hAt l) _ _ (Set.Ioi 0) (convex_Ioi 0) (H.family l)
    (fun s hs => ⟨by rw [add_adj, hadj, one_adj], fun Oz hO k => H.posDef hC l (pow_pos hs 2) hO k⟩)
    (e l) hpos 2
  refine (h.hasDerivAt (Ioi_mem_nhds hpos)).congr_deriv ?_
  have h2 := (hC.2.2.1.2 ι ι (A l) (A l) (H.hAt l) (H.hAt l) _ _ _ _ hR (Lib.Torus.cov_cz (A l) (2 * e l)) 2).2
  have e1 : ∀ k, (∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = (2 : Fin 3) then
      (tSymbol Rz a k * tSymbol (Lib.Torus.cz ι (2 * e l)) b k).trace else 0) =
      ((2 * e l : ℝ) : ℂ) * (tSymbol Rz 2 k).trace := fun k => by
    simp [Fin.sum_univ_three, Lib.Torus.tSymbol_cz]
  simp only [e1] at h2
  rw [integral_const_mul] at h2
  have h3 := congrArg Complex.re h2
  have h4 : (∫ k in kbox, (tSymbol Rz 2 k).trace).re = ∫ k in kbox, (tSymbol Rz 2 k).trace.re :=
    (integral_re (integrable_trace hC hR 2)).symm
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h4] at h3
  rw [h3]
  ring

end SqData

end YMFlow.M2.Proofs.Slope
