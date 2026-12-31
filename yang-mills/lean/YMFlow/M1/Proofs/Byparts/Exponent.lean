module

public import YMFlow.M1.Proofs.Byparts.Weight
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor02

/-!
# Byparts, helper: the logarithmic derivative of the weight on one link

With `Υ = S - S(1) - H + H(1)` (Statement 5.7), `-H = Υ - (S - S̄) - S̄ + S(1) - H(1)`, and on the slice
`S̄(U_X) = S̄(exp(sÃ_X))` for a logarithm `Ã` of `U₀` off the link `e'`. Hence
`s ∂_v Λ + ∂_v Y₀ = s ∂Υ - s ∂(S - S̄) - (∂S̄(Ã_X) - ∂S̄(A_X)) - ∂Ē(A_X) - ∂(Y^s - Y₀)(A_X)`,
the terms E1, E2, E3 and the Taylor remainder of the note (Step 2).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `A ↦ S̄_m(exp(sA))`. -/
def SbE (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.Sbar m hm (expField (s • A))

/-- `A ↦ β_m W̃_m(exp(sA))`. -/
def WtE (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.βs m * F.Wt m hm (expField (s • A))

/-- `A ↦ Ē_m(exp(sA))`. -/
def EbE (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.Ebar m hm (expField (s • A))

/-- The pieces of `Λ`: `Λ(X) = S(1) - H(1) + Υ(U_X) - (S - S̄)(U_X) - S̄(exp(sÃ_X)) + βW̃(exp(sA_X))
- Y^s(A_X, B)`, if `exp(sÃ_X) = U_X`. -/
theorem Lam_eq (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N) (U₀ : F.Fine m)
    (A₀ Ã₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (Bc : Field (Torus (F.side (m + 1))) (Lie N))
    (hexp : ∀ X, expField (S.s • Lib.Graphs.AX (F := F) S.s Ã₀ e' X) = Lib.Graphs.UX U₀ e' X) :
    Lam S H U₀ A₀ e' Bc = fun X =>
      (F.S m hm1.prev 1 - F.energyAt m hm1.prev 1) + F.Upsilon m hm1.prev (Lib.Graphs.UX U₀ e' X) -
        (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (Lib.Graphs.UX U₀ e' X) -
        Lib.Taylor.sl (SbE F m hm1.prev S.s) Ã₀ e' (S.s⁻¹ • X) +
        Lib.Taylor.sl (WtE F m hm1.prev S.s) A₀ e' (S.s⁻¹ • X) -
        Lib.Taylor.sl (fun A => F.Ys m hm1 H S.s A Bc) A₀ e' (S.s⁻¹ • X) := by
  funext X
  have h1 : Lib.Taylor.sl (SbE F m hm1.prev S.s) Ã₀ e' (S.s⁻¹ • X) = F.Sbar m hm1.prev (Lib.Graphs.UX U₀ e' X) := by
    rw [← hexp X]; rfl
  rw [h1]
  simp only [Lam, Lib.Taylor.sl, WtE, Lib.Graphs.AX, Flow.Upsilon]
  ring

/-- The derivative of `X ↦ G(U_X)` through the multiplicative slice (the chain rule with `logExp`). -/
theorem hasFDerivAt_UX (hN : 0 < N) (hc : LogRadius N c₁) {G : F.Fine m → ℝ} (U₀ : F.Fine m)
    (e' : Link (Torus (F.side m))) (X : Lie N)
    (hm : DifferentiableAt ℝ (Lib.Taylor.mslice G (Lib.Graphs.UX U₀ e' X) e') 0) (hl : DifferentiableAt ℝ (Lib.Misc.logExp 1 X) 0) :
    HasFDerivAt (fun X' => G (Lib.Graphs.UX U₀ e' X'))
      ((fderiv ℝ (Lib.Taylor.mslice G (Lib.Graphs.UX U₀ e' X) e') 0).comp (fderiv ℝ (Lib.Misc.logExp 1 X) 0)) X := by
  have h1 : Lib.Graphs.UX U₀ e' X = Function.update U₀ e' (expSU ((1 : ℝ) • X)) := by simp [Lib.Graphs.UX]
  have h := Lib.Taylor.hasFDerivAt_aslice hN hc (G := G) U₀ e' 1 X (by rw [← h1]; exact hm) hl
  rw [← h1] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X' => ?_)
  simp [Lib.Taylor.aslice, Lib.Graphs.UX]

/-- The derivative of `X ↦ F(A₀[e' := s⁻¹X])`. -/
theorem hasFDerivAt_slX {G : Field (Torus (F.side m)) (Lie N) → ℝ}
    (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m))) (s : ℝ) (X : Lie N)
    (hd : DifferentiableAt ℝ (Lib.Taylor.sl G A₀ e') (s⁻¹ • X)) :
    HasFDerivAt (fun X' => Lib.Taylor.sl G A₀ e' (s⁻¹ • X'))
      ((fderiv ℝ (Lib.Taylor.sl G A₀ e') (s⁻¹ • X)).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Lie N))) X :=
  hd.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul s⁻¹)

/-- **The split of the logarithmic derivative of the weight.** -/
theorem lam_deriv_split (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (H : HaarChart N) (U₀ : F.Fine m) (A₀ Ã₀ : Field (Torus (F.side m)) (Lie N))
    (e' : Link (Torus (F.side m))) (Bc : Field (Torus (F.side (m + 1))) (Lie N))
    (hexp : ∀ X, expField (S.s • Lib.Graphs.AX (F := F) S.s Ã₀ e' X) = Lib.Graphs.UX U₀ e' X) (X : Lie N)
    (d1 : DifferentiableAt ℝ (Lib.Taylor.mslice (F.Upsilon m hm1.prev) (Lib.Graphs.UX U₀ e' X) e') 0)
    (d2 : DifferentiableAt ℝ (Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U)
      (Lib.Graphs.UX U₀ e' X) e') 0)
    (d3 : DifferentiableAt ℝ (Lib.Taylor.sl (SbE F m hm1.prev S.s) Ã₀ e') (S.s⁻¹ • X))
    (d4 : DifferentiableAt ℝ (Lib.Taylor.sl (WtE F m hm1.prev S.s) A₀ e') (S.s⁻¹ • X))
    (d4' : DifferentiableAt ℝ (Lib.Taylor.sl (EbE F m hm1.prev S.s) A₀ e') (S.s⁻¹ • X))
    (d5 : DifferentiableAt ℝ (Lib.Taylor.sl (fun A => F.Ys m hm1 H S.s A Bc) A₀ e') (S.s⁻¹ • X))
    (d5' : DifferentiableAt ℝ (Lib.Taylor.sl (fun A => F.Y0 m hm1 A Bc) A₀ e') (S.s⁻¹ • X))
    (dL : DifferentiableAt ℝ (Lib.Misc.logExp 1 X) 0) {CL : ℝ} (hCL : ‖fderiv ℝ (Lib.Misc.logExp 1 X) 0‖ ≤ CL)
    (v : Lie N) (hv : ‖v‖ ≤ 1) :
    |S.s * fderiv ℝ (Lam S H U₀ A₀ e' Bc) X v +
        dirDeriv (fun A => F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) S.s A₀ e' X) ![e'] ![v]| ≤
      S.s * CL * ‖lieGrad (F.Upsilon m hm1.prev) (Lib.Graphs.UX U₀ e' X) e'‖ +
      S.s * CL * ‖fderiv ℝ (Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U)
        (Lib.Graphs.UX U₀ e' X) e') 0‖ +
      |dirDeriv (SbE F m hm1.prev S.s) (Lib.Graphs.AX (F := F) S.s Ã₀ e' X) ![e'] ![v] -
        dirDeriv (SbE F m hm1.prev S.s) (Lib.Graphs.AX (F := F) S.s A₀ e' X) ![e'] ![v]| +
      |dirDeriv (EbE F m hm1.prev S.s) (Lib.Graphs.AX (F := F) S.s A₀ e' X) ![e'] ![v]| +
      |dirDeriv (fun A => F.Ys m hm1 H S.s A Bc - F.Y0 m hm1 A Bc)
        (Lib.Graphs.AX (F := F) S.s A₀ e' X) ![e'] ![v]| := by
  set s := S.s
  have hs : 0 < s := Lib.Graphs.s_pos S
  set M1 := fderiv ℝ (Lib.Taylor.mslice (F.Upsilon m hm1.prev) (Lib.Graphs.UX U₀ e' X) e') 0
  set M2 := fderiv ℝ (Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (Lib.Graphs.UX U₀ e' X) e') 0
  set Lx := fderiv ℝ (Lib.Misc.logExp 1 X) 0
  set D3 := fderiv ℝ (Lib.Taylor.sl (SbE F m hm1.prev s) Ã₀ e') (s⁻¹ • X)
  set D4 := fderiv ℝ (Lib.Taylor.sl (WtE F m hm1.prev s) A₀ e') (s⁻¹ • X)
  set D5 := fderiv ℝ (Lib.Taylor.sl (fun A => F.Ys m hm1 H s A Bc) A₀ e') (s⁻¹ • X)
  set sm := s⁻¹ • ContinuousLinearMap.id ℝ (Lie N)
  have h1 := hasFDerivAt_UX (F := F) hN hc U₀ e' X d1 dL
  have h2 := hasFDerivAt_UX (F := F) hN hc U₀ e' X d2 dL
  have h3 := hasFDerivAt_slX A₀ e' s X d4
  have h3' := hasFDerivAt_slX Ã₀ e' s X d3
  have h5 := hasFDerivAt_slX A₀ e' s X d5
  have hsum := (((((h1.const_add (F.S m hm1.prev 1 - F.energyAt m hm1.prev 1)).sub h2).sub
    h3').add h3).sub h5)
  have hLam : HasFDerivAt (Lam S H U₀ A₀ e' Bc) _ X :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X' => by
      simp only [Lam_eq S H U₀ A₀ Ã₀ e' Bc hexp, Pi.add_apply, Pi.sub_apply]; rfl)
  rw [hLam.fderiv]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply]
  have hsm : ∀ L : Lie N →L[ℝ] ℝ, s * L (sm v) = L v := by
    intro L
    simp only [sm, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul]
    field_simp
  -- the derivatives of the slices as `dirDeriv`
  have e3 : D3 v = dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s Ã₀ e' X) ![e'] ![v] :=
    (Lib.Taylor.dirDeriv_eq_fderiv_sl d3 v).symm
  have hS : Lib.Taylor.sl (SbE F m hm1.prev s) A₀ e' =
      fun a => Lib.Taylor.sl (WtE F m hm1.prev s) A₀ e' a + Lib.Taylor.sl (EbE F m hm1.prev s) A₀ e' a := rfl
  have dS : DifferentiableAt ℝ (Lib.Taylor.sl (SbE F m hm1.prev s) A₀ e') (s⁻¹ • X) := by
    rw [hS]; exact d4.add d4'
  have e4 : dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v] =
      D4 v + dirDeriv (EbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v] := by
    rw [Lib.Graphs.AX, Lib.Taylor.dirDeriv_eq_fderiv_sl dS, Lib.Taylor.dirDeriv_eq_fderiv_sl d4', hS,
      fderiv_fun_add d4 d4']
    rfl
  have dY : DifferentiableAt ℝ (Lib.Taylor.sl (fun A => F.Ys m hm1 H s A Bc - F.Y0 m hm1 A Bc) A₀ e')
      (s⁻¹ • X) := d5.sub d5'
  have e5 : dirDeriv (fun A => F.Ys m hm1 H s A Bc - F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) s A₀ e' X)
      ![e'] ![v] = D5 v - dirDeriv (fun A => F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v] := by
    rw [Lib.Graphs.AX, Lib.Taylor.dirDeriv_eq_fderiv_sl dY, Lib.Taylor.dirDeriv_eq_fderiv_sl d5']
    have : Lib.Taylor.sl (fun A => F.Ys m hm1 H s A Bc - F.Y0 m hm1 A Bc) A₀ e' =
        fun a => Lib.Taylor.sl (fun A => F.Ys m hm1 H s A Bc) A₀ e' a - Lib.Taylor.sl (fun A => F.Y0 m hm1 A Bc) A₀ e' a :=
      rfl
    rw [this, fderiv_fun_sub d5 d5']
    rfl
  -- the two multiplicative terms
  have b1 : |s * M1 (Lx v)| ≤ s * CL * ‖lieGrad (F.Upsilon m hm1.prev) (Lib.Graphs.UX U₀ e' X) e'‖ := by
    rw [abs_mul, abs_of_pos hs, Lib.Taylor.norm_lieGrad_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    calc |M1 (Lx v)| ≤ ‖M1‖ * ‖Lx v‖ := by rw [← Real.norm_eq_abs]; exact M1.le_opNorm _
      _ ≤ ‖M1‖ * (CL * 1) := by
          refine mul_le_mul_of_nonneg_left ((Lx.le_opNorm v).trans ?_) (by positivity)
          exact mul_le_mul hCL hv (norm_nonneg v) ((norm_nonneg Lx).trans hCL)
      _ = CL * ‖M1‖ := by ring
  have b2 : |s * M2 (Lx v)| ≤ s * CL * ‖M2‖ := by
    rw [abs_mul, abs_of_pos hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    calc |M2 (Lx v)| ≤ ‖M2‖ * ‖Lx v‖ := by rw [← Real.norm_eq_abs]; exact M2.le_opNorm _
      _ ≤ ‖M2‖ * (CL * 1) := by
          refine mul_le_mul_of_nonneg_left ((Lx.le_opNorm v).trans ?_) (by positivity)
          exact mul_le_mul hCL hv (norm_nonneg v) ((norm_nonneg Lx).trans hCL)
      _ = CL * ‖M2‖ := by ring
  have key : s * (M1 (Lx v) - M2 (Lx v) - D3 (sm v) + D4 (sm v) - D5 (sm v)) +
      dirDeriv (fun A => F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v] =
      s * M1 (Lx v) - s * M2 (Lx v) -
        (dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s Ã₀ e' X) ![e'] ![v] -
          dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v]) -
        dirDeriv (EbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v] -
        dirDeriv (fun A => F.Ys m hm1 H s A Bc - F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) s A₀ e' X)
          ![e'] ![v] := by
    have q3 := hsm D3
    have q4 := hsm D4
    have q5 := hsm D5
    rw [e4, e5, ← e3]
    linear_combination q3 * (-1 : ℝ) + q4 - q5
  rw [key]
  set c3 := dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s Ã₀ e' X) ![e'] ![v] -
    dirDeriv (SbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v]
  set c4 := dirDeriv (EbE F m hm1.prev s) (Lib.Graphs.AX (F := F) s A₀ e' X) ![e'] ![v]
  set c5 := dirDeriv (fun A => F.Ys m hm1 H s A Bc - F.Y0 m hm1 A Bc) (Lib.Graphs.AX (F := F) s A₀ e' X)
    ![e'] ![v]
  have a1' := abs_le.1 (le_refl |s * M1 (Lx v)|)
  have a2' := abs_le.1 (le_refl |s * M2 (Lx v)|)
  have a3 := abs_le.1 (le_refl |c3|)
  have a4 := abs_le.1 (le_refl |c4|)
  have a5 := abs_le.1 (le_refl |c5|)
  rw [abs_le]
  constructor <;> linarith [a1'.1, a1'.2, a2'.1, a2'.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

/-- `Λ` is `C¹` where its three pieces are. -/
theorem lam_contDiffAt (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N) (U₀ : F.Fine m)
    (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (Bc : Field (Torus (F.side (m + 1))) (Lie N)) (X : Lie N)
    (c1 : ContDiffAt ℝ 1 (fun X' => F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e' X')) X)
    (c2 : ContDiffAt ℝ 1 (Lib.Taylor.sl (WtE F m hm1.prev S.s) A₀ e') (S.s⁻¹ • X))
    (c3 : ContDiffAt ℝ 1 (Lib.Taylor.sl (fun A => F.Ys m hm1 H S.s A Bc) A₀ e') (S.s⁻¹ • X)) :
    ContDiffAt ℝ 1 (Lam S H U₀ A₀ e' Bc) X := by
  have hl : ContDiffAt ℝ 1 (fun X' : Lie N => S.s⁻¹ • X') X := contDiffAt_id.const_smul _
  have h2 := c2.comp X hl
  have h3 := c3.comp X hl
  exact (c1.neg.add h2).sub h3

end YMFlow.M1.Byparts
