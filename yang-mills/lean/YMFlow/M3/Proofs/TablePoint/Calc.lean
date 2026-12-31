module

public import YMFlow.M3.Proofs.TablePoint.Poly
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# x.table.point, helper: jets of order two on the punctured space

`Dd v f y = fderiv ℝ f y v`. A function `f`, `C^∞` on `U0 = {y ≠ 0}`, has the jet `J` at `x` in the directions `u`,
`v` (`JetOf`) when `f x`, `∂_u f(x)`, `∂_v f(x)`, `∂_u∂_v f(x)` are the values of `J.a`, `J.u`, `J.v`, `J.uv`. The
operations `+`, `*`, `Jet.smul`, `Jet.const`, `Jet.zero` of Comp are sound (the product rule, twice: the first
derivatives agree on the open set `U0`, so their derivatives agree at `x`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

/-- The punctured space. -/
def U0 : Set (Dir → ℝ) := {y | y ≠ 0}

theorem isOpen_U0 : IsOpen U0 := isOpen_ne

/-- Smooth on the punctured space. -/
def Sm (f : (Dir → ℝ) → ℝ) : Prop := ContDiffOn ℝ ∞ f U0

/-- The derivative in the direction `v`. -/
def Dd (v : Dir → ℝ) (f : (Dir → ℝ) → ℝ) (y : Dir → ℝ) : ℝ := fderiv ℝ f y v

variable {f g : (Dir → ℝ) → ℝ} {x y u v : Dir → ℝ}

theorem Sm.diff (hf : Sm f) (hy : y ∈ U0) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (isOpen_U0.mem_nhds hy)).differentiableAt (by simp)

theorem Sm.dd (hf : Sm f) (v : Dir → ℝ) : Sm (Dd v f) := by
  have h := hf.fderiv_of_isOpen isOpen_U0 (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

theorem Sm.add (hf : Sm f) (hg : Sm g) : Sm (fun y => f y + g y) := ContDiffOn.add hf hg

theorem Sm.mul (hf : Sm f) (hg : Sm g) : Sm (fun y => f y * g y) := ContDiffOn.mul hf hg

theorem Sm.const_mul (c : ℝ) (hf : Sm f) : Sm (fun y => c * f y) := contDiffOn_const.mul hf

theorem Sm.const (c : ℝ) : Sm (fun _ => c) := contDiffOn_const

theorem Sm.congr (hg : Sm g) (h : ∀ y ∈ U0, f y = g y) : Sm f := ContDiffOn.congr hg h

theorem Dd_congr (h : ∀ y ∈ U0, f y = g y) (hx : x ∈ U0) : Dd u f x = Dd u g x := by
  unfold Dd
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_U0.mem_nhds hx) h)]

theorem Dd_add (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    Dd v (fun y => f y + g y) y = Dd v f y + Dd v g y := by
  unfold Dd
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

theorem Dd_mul (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    Dd v (fun y => f y * g y) y = f y * Dd v g y + g y * Dd v f y := by
  unfold Dd
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]

theorem Dd_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f y) : Dd v (fun y => c * f y) y = c * Dd v f y := by
  unfold Dd
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp [smul_eq_mul]

theorem Dd_const (c : ℝ) : Dd v (fun _ => c) y = 0 := by
  simp [Dd]

/-! ## Jets -/

/-- `f` has the jet `J` at `x` in the directions `u`, `v`. -/
structure JetOf (env : ℕ → ℝ) (x u v : Dir → ℝ) (f : (Dir → ℝ) → ℝ) (J : Jet) : Prop where
  sm : Sm f
  a : f x = peval env J.a
  du : Dd u f x = peval env J.u
  dv : Dd v f x = peval env J.v
  duv : Dd u (Dd v f) x = peval env J.uv

variable {env : ℕ → ℝ} {J K : Jet}

theorem JetOf.add (hx : x ∈ U0) (hf : JetOf env x u v f J) (hg : JetOf env x u v g K) :
    JetOf env x u v (fun y => f y + g y) (J + K) where
  sm := hf.sm.add hg.sm
  a := by
    change _ = peval env (padd J.a K.a)
    rw [peval_padd, ← hf.a, ← hg.a]
  du := by
    change _ = peval env (padd J.u K.u)
    rw [peval_padd, ← hf.du, ← hg.du, Dd_add (hf.sm.diff hx) (hg.sm.diff hx)]
  dv := by
    change _ = peval env (padd J.v K.v)
    rw [peval_padd, ← hf.dv, ← hg.dv, Dd_add (hf.sm.diff hx) (hg.sm.diff hx)]
  duv := by
    change _ = peval env (padd J.uv K.uv)
    rw [peval_padd, ← hf.duv, ← hg.duv,
      Dd_congr (g := fun y => Dd v f y + Dd v g y) (fun y hy => Dd_add (hf.sm.diff hy) (hg.sm.diff hy)) hx,
      Dd_add ((hf.sm.dd v).diff hx) ((hg.sm.dd v).diff hx)]

theorem JetOf.mul (hx : x ∈ U0) (hf : JetOf env x u v f J) (hg : JetOf env x u v g K) :
    JetOf env x u v (fun y => f y * g y) (J * K) where
  sm := hf.sm.mul hg.sm
  a := by
    change _ = peval env (pmul J.a K.a)
    rw [peval_pmul, ← hf.a, ← hg.a]
  du := by
    change _ = peval env (padd (pmul J.u K.a) (pmul J.a K.u))
    rw [peval_padd, peval_pmul, peval_pmul, ← hf.a, ← hg.a, ← hf.du, ← hg.du, Dd_mul (hf.sm.diff hx) (hg.sm.diff hx)]
    ring
  dv := by
    change _ = peval env (padd (pmul J.v K.a) (pmul J.a K.v))
    rw [peval_padd, peval_pmul, peval_pmul, ← hf.a, ← hg.a, ← hf.dv, ← hg.dv, Dd_mul (hf.sm.diff hx) (hg.sm.diff hx)]
    ring
  duv := by
    change _ = peval env (padd (padd (pmul J.uv K.a) (pmul J.u K.v)) (padd (pmul J.v K.u) (pmul J.a K.uv)))
    simp only [peval_padd, peval_pmul]
    rw [← hf.a, ← hg.a, ← hf.du, ← hg.du, ← hf.dv, ← hg.dv, ← hf.duv, ← hg.duv,
      Dd_congr (g := fun y => f y * Dd v g y + g y * Dd v f y) (fun y hy => Dd_mul (hf.sm.diff hy) (hg.sm.diff hy)) hx,
      Dd_add ((hf.sm.mul (hg.sm.dd v)).diff hx) ((hg.sm.mul (hf.sm.dd v)).diff hx),
      Dd_mul (hf.sm.diff hx) ((hg.sm.dd v).diff hx), Dd_mul (hg.sm.diff hx) ((hf.sm.dd v).diff hx)]
    ring

theorem JetOf.smul (hx : x ∈ U0) (c : ℚ) (hf : JetOf env x u v f J) :
    JetOf env x u v (fun y => (c : ℝ) * f y) (Jet.smul c J) where
  sm := hf.sm.const_mul c
  a := by
    change _ = peval env (psmul c J.a)
    rw [peval_psmul, ← hf.a]
  du := by
    change _ = peval env (psmul c J.u)
    rw [peval_psmul, ← hf.du, Dd_const_mul _ (hf.sm.diff hx)]
  dv := by
    change _ = peval env (psmul c J.v)
    rw [peval_psmul, ← hf.dv, Dd_const_mul _ (hf.sm.diff hx)]
  duv := by
    change _ = peval env (psmul c J.uv)
    rw [peval_psmul, ← hf.duv, Dd_congr (g := fun y => (c : ℝ) * Dd v f y)
      (fun y hy => Dd_const_mul _ (hf.sm.diff hy)) hx, Dd_const_mul _ ((hf.sm.dd v).diff hx)]

theorem JetOf.const (hx : x ∈ U0) (c : ℚ) : JetOf env x u v (fun _ => (c : ℝ)) (Jet.const c) where
  sm := Sm.const _
  a := by
    change _ = peval env (pconst c)
    rw [peval_pconst]
  du := by
    change _ = peval env []
    rw [peval_nil, Dd_const]
  dv := by
    change _ = peval env []
    rw [peval_nil, Dd_const]
  duv := by
    change _ = peval env []
    rw [peval_nil, Dd_congr (g := fun _ => 0) (fun y _ => Dd_const _) hx, Dd_const]

theorem JetOf.zero (hx : x ∈ U0) : JetOf env x u v (fun _ => 0) Jet.zero where
  sm := Sm.const _
  a := by
    change _ = peval env []
    rw [peval_nil]
  du := by
    change _ = peval env []
    rw [peval_nil, Dd_const]
  dv := by
    change _ = peval env []
    rw [peval_nil, Dd_const]
  duv := by
    change _ = peval env []
    rw [peval_nil, Dd_congr (g := fun _ => 0) (fun y _ => Dd_const _) hx, Dd_const]

/-- Replace the function by one equal to it on `U0`. -/
theorem JetOf.congr (hx : x ∈ U0) (hg : JetOf env x u v g J) (h : ∀ y ∈ U0, f y = g y) : JetOf env x u v f J where
  sm := hg.sm.congr h
  a := by rw [h x hx, hg.a]
  du := by rw [Dd_congr h hx, hg.du]
  dv := by rw [Dd_congr h hx, hg.dv]
  duv := by
    rw [Dd_congr (g := Dd v g) (fun y hy => Dd_congr h hy) hx, hg.duv]

end YMFlow.M3.Proofs.TablePoint
