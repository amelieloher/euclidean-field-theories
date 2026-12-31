module
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Taylor.Taylor06

/-!
# x.scaling, helper: part (i), the families at the flux `b⁻²t`

If `G`, `S` are families of l.kernels for `X`, then their `fluxScale` are families of l.kernels for `X/b²`:
`Kker` and `Dker0` for `X/b²` are the `fluxScale` of those for `X`, `fluxScale` is multiplicative, the values in
transport frames at `t` are those for `X` at `b⁻²t`, so their coefficients `[t^j]` carry the factor `b^{-2j}`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ContDiff

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem tc_frame_fluxScale {S S' : Type} (b : ℕ) (X : Lie N) (dS : SiteData S) (dS' : SiteData S')
    (F : TKer N S S') (M : ℝ → LieEnd N) (j : ℕ) (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => ((F.fluxScale b).frame (fineX b X) dS dS' t s s' - M (Lib.Gaussian.cb b * t)) α β) =
      Lib.Gaussian.cb b ^ j * taylorCoeff j (fun t => (F.frame X dS dS' t s s' - M t) α β) := by
  simp only [Lib.Gaussian.frame_fluxScale]
  exact Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => (F.frame X dS dS' t s s' - M t) α β) j

theorem tc_frame_fluxScale' {S S' : Type} (b : ℕ) (X : Lie N) (dS : SiteData S) (dS' : SiteData S')
    (F : TKer N S S') (j : ℕ) (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => ((F.fluxScale b).frame (fineX b X) dS dS' t s s') α β) =
      Lib.Gaussian.cb b ^ j * taylorCoeff j (fun t => (F.frame X dS dS' t s s') α β) := by
  simp only [Lib.Gaussian.frame_fluxScale]
  exact Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => (F.frame X dS dS' t s s') α β) j

theorem IsFundSolBound.const_mul {a : ℤ} {j : ℕ} {F : (Dir → ℝ) → ℝ} (h : IsFundSolBound a j F) (r : ℝ) :
    IsFundSolBound a j (fun x => r * F x) := by
  obtain ⟨hF, hb⟩ := h
  refine ⟨contDiff_const.mul hF, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hb q
  refine ⟨|r| * C, fun x hx => ?_⟩
  have h1 : iteratedFDeriv ℝ q (fun x => r * F x) x = r • iteratedFDeriv ℝ q F x := by
    rw [← iteratedFDeriv_const_smul_apply' ((hF.of_le (by exact_mod_cast le_top)).contDiffAt)]
    rfl
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hC x hx) (abs_nonneg r)

/-- **Part (i)** of x.scaling. -/
theorem isFundSol_fluxScale {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') {b : ℕ} (hb : 1 ≤ b)
    {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (h : IsFundSol W0 X G S) :
    IsFundSol W0 (fineX b X) (fun R => (G R).fluxScale b) (fun R => (S R).fluxScale b) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [IsFundSol, Lib.Gaussian.Kker_fineX, Lib.Gaussian.Dker0_fineX, Lib.Gaussian.fluxScale_adj, Lib.Gaussian.fluxScale_mul, ← Lib.Gaussian.fluxScale_add]
  refine ⟨fun R hR => ?_, fun j => ?_, fun R hR j => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21,
      a22, a23, a24, a25⟩ := h1 R hR
    refine ⟨fun n e e' => ?_, fun n x x' => ?_, Lib.Gaussian.CommMagneticBy.fluxScale b a3,
      Lib.Gaussian.CommMagneticBy.fluxScale b a4, Lib.Gaussian.PolyGrowth.fluxScale hb a5, Lib.Gaussian.PolyGrowth.fluxScale hb a6,
      Lib.Gaussian.MulSummable.fluxScale b a7, Lib.Gaussian.MulSummable.fluxScale b a8, Lib.Gaussian.MulSummable.fluxScale b a9,
      Lib.Gaussian.MulSummable.fluxScale b a10, Lib.Gaussian.MulSummable.fluxScale b a11, Lib.Gaussian.MulSummable.fluxScale b a12,
      Lib.Gaussian.MulSummable.fluxScale b a13, Lib.Gaussian.MulSummable.fluxScale b a14, by rw [a15, Lib.Gaussian.fluxScale_one],
      by rw [a16, Lib.Gaussian.fluxScale_one], by rw [a17], by rw [a18, Lib.Gaussian.fluxScale_one], by rw [a19, Lib.Gaussian.fluxScale_one],
      Lib.Gaussian.CommInversion.fluxScale b a20, Lib.Gaussian.CommInversion.fluxScale b a21, Lib.Gaussian.CommCentraliser.fluxScale hb a22,
      Lib.Gaussian.CommCentraliser.fluxScale hb a23, Lib.Gaussian.LatticeSymmAtZero.fluxScale b a24, Lib.Gaussian.LatticeSymmAtZero.fluxScale b a25⟩
    · rw [Lib.Gaussian.fluxScale_apply, Lib.Gaussian.fluxScale_apply, a1 n e e', Matrix.transpose_smul]
    · rw [Lib.Gaussian.fluxScale_apply, Lib.Gaussian.fluxScale_apply, a2 n x x', Matrix.transpose_smul]
  · obtain ⟨FG, FS, FN, hFG, hFS, hFN, hR⟩ := h2 j
    refine ⟨fun i i' α β x => Lib.Gaussian.cb b ^ (j : ℕ) * FG i i' α β x, fun α β x => Lib.Gaussian.cb b ^ (j : ℕ) * FS α β x,
      fun i' α β x => Lib.Gaussian.cb b ^ (j : ℕ) * FN i' α β x, fun i i' α β => IsFundSolBound.const_mul (hFG i i' α β) _,
      fun α β => IsFundSolBound.const_mul (hFS α β) _, fun i' α β => IsFundSolBound.const_mul (hFN i' α β) _, fun R hR' => ?_⟩
    obtain ⟨hG, hS, hN⟩ := hR R hR'
    refine ⟨fun e e' α β he => ?_, fun x x' α β hx => ?_, fun x e' α β hx => ?_⟩
    · simp only [Lib.Gaussian.Gcirc_fineX]
      rw [tc_frame_fluxScale b X linkSites linkSites (G R)
        (fun t => Gcirc X t R e.2 e'.2 (midpt e - midpt e')), hG e e' α β he]
    · simp only [Lib.Gaussian.Scirc_fineX]
      rw [tc_frame_fluxScale b X ptSites ptSites (S R)
        (fun t => Scirc X t R (ptR x - ptR x')), hS x x' α β hx]
    · simp only [Lib.Gaussian.Ncirc_fineX]
      rw [tc_frame_fluxScale b X ptSites linkSites ((S R).mul (Dker0 X).adj)
        (fun t => Ncirc X t R e'.2 (ptR x - midpt e')), hN x e' α β hx]
  · obtain ⟨hG, hS⟩ := h3 R hR j
    refine ⟨fun e e' α β => ?_, fun x x' α β => ?_⟩
    · have := (hG e e' α β).const_mul (Lib.Gaussian.cb b ^ (j : ℕ))
      simp only [tc_frame_fluxScale', Lib.Gaussian.Gdot_fineX]
      rw [Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => Gdot X t e.2 e'.2 (midpt e - midpt e') α β)]
      exact this
    · have := (hS x x' α β).const_mul (Lib.Gaussian.cb b ^ (j : ℕ))
      simp only [tc_frame_fluxScale', Lib.Gaussian.Sdot_fineX]
      rw [Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => Sdot X t (ptR x - ptR x') α β)]
      exact this

end YMFlow.M3.Proofs.Scaling
