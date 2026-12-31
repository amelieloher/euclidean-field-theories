module

public import YMFlow.M3.Proofs.TablePoint.Gens
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# x.table.point, helper: the jets of the generators

`jY`, `jW`, `jS`, `jK` (with `k₁` and with `e₀ = χ_R(y) - χ_R(x)`) and `perpJ` of Comp are the jets at `x` of
`y_a`, `|y|⁻²`, `ς`, `k₁`, `e₀`, `y^⊥_a` in the directions `optDir i`, `optDir k`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

variable (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (i k : Option (Fin 4))

theorem envOf_6 : envOf χ R x 6 = kF χ R 1 x := envOf_k χ R x 1 le_rfl

theorem envOf_7 : envOf χ R x 7 = kF χ R 2 x := envOf_k χ R x 2 (by norm_num)

theorem envOf_8 : envOf χ R x 8 = kF χ R 3 x := envOf_k χ R x 3 (by norm_num)

theorem perpV_eq (y : Dir → ℝ) (a : Fin 4) :
    perpV y a = if a = 0 then y 1 else if a = 1 then -y 0 else 0 := by
  fin_cases a <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct]

variable {x}

theorem jet_Y (hx : x ∈ U0) (a : Fin 4) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (fun y => y a) (jY (i.map Fin.val) (k.map Fin.val) a.val) where
  sm := Sm_coord a
  a := by
    simp only [ud_jY]
    rw [peval_xP _ _ a.isLt, envOf_x]
  du := by
    simp only [ud_jY]
    rw [peval_pconst, Dd_coord, optDir_apply]
  dv := by
    simp only [ud_jY]
    rw [peval_pconst, Dd_coord, optDir_apply]
  duv := by
    simp only [ud_jY]
    rw [peval_nil, Dd_congr (g := fun _ => optDir k a) (fun y _ => Dd_coord a) hx, Dd_const]

theorem jet_W (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (fun y => (esq y)⁻¹) (jW (i.map Fin.val) (k.map Fin.val)) where
  sm := Sm_w
  a := by
    simp only [ud_jW]
    rw [peval_pvar _ 4 (by norm_num), envOf_4]
  du := by
    simp only [ud_jW]
    rw [Dd_w hx]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
    push_cast
    ring
  dv := by
    simp only [ud_jW]
    rw [Dd_w hx]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
    push_cast
    ring
  duv := by
    simp only [ud_jW]
    have hw := Sm_w
    rw [Dd_congr (fun y hy => Dd_w hy) hx, Dd_const_mul _ (((Sm_dot _).mul (hw.mul hw)).diff hx),
      Dd_mul ((Sm_dot _).diff hx) ((hw.mul hw).diff hx), Dd_mul (hw.diff hx) (hw.diff hx), Dd_dot, Dd_w hx,
      dot_optDir_optDir]
    simp only [peval_padd, peval_psmul, peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
    push_cast
    ring

theorem jet_S (hR : 0 < R) (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (fun y => varsig R y) (jS (i.map Fin.val) (k.map Fin.val)) where
  sm := Sm_s R hR
  a := by
    simp only [ud_jS]
    rw [peval_pvar _ 5 (by norm_num), envOf_5]
  du := by
    simp only [ud_jS]
    rw [Dd_s R hR hx]
    simp only [peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
  dv := by
    simp only [ud_jS]
    rw [Dd_s R hR hx]
    simp only [peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
  duv := by
    simp only [ud_jS]
    have hw := Sm_w
    rw [Dd_congr (fun y hy => Dd_s R hR hy) hx, Dd_mul ((Sm_dot _).diff hx) (hw.diff hx), Dd_dot, Dd_w hx,
      dot_optDir_optDir]
    simp only [peval_padd, peval_psmul, peval_pmul, peval_pvar _ 4 (by norm_num : 4 < 9), peval_xO, envOf_4]
    push_cast
    ring

variable {χ}

theorem jet_K (hχ : ContDiff ℝ ∞ χ) (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (kF χ R 1) (jK (i.map Fin.val) (k.map Fin.val) (some 6)) where
  sm := Sm_k R hχ 1
  a := by
    simp only [ud_jK_some]
    rw [peval_pvar _ 6 (by norm_num), envOf_6]
  du := by
    simp only [ud_jK_some]
    rw [Dd_k R hχ]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 7 (by norm_num : 7 < 9), peval_xO, envOf_7]
    push_cast
    ring
  dv := by
    simp only [ud_jK_some]
    rw [Dd_k R hχ]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 7 (by norm_num : 7 < 9), peval_xO, envOf_7]
    push_cast
    ring
  duv := by
    simp only [ud_jK_some]
    rw [Dd_congr (g := fun y => 2 * (Lib.Misc.dot y (optDir k) * kF χ R 2 y)) (fun y _ => Dd_k R hχ 1) hx,
      Dd_const_mul _ (((Sm_dot _).mul (Sm_k R hχ 2)).diff hx), Dd_mul ((Sm_dot _).diff hx) ((Sm_k R hχ 2).diff hx),
      Dd_dot, Dd_k R hχ, dot_optDir_optDir]
    simp only [peval_padd, peval_psmul, peval_pmul, peval_pvar _ 7 (by norm_num : 7 < 9),
      peval_pvar _ 8 (by norm_num : 8 < 9), peval_xO, envOf_7, envOf_8]
    push_cast
    ring

theorem Dd_e0 (hχ : ContDiff ℝ ∞ χ) (u y : Dir → ℝ) :
    Dd u (fun y => chiR χ R y - chiR χ R x) y = 2 * (Lib.Misc.dot y u * kF χ R 1 y) := by
  have e : (fun y => chiR χ R y - chiR χ R x) = fun y => kF χ R 0 y + -chiR χ R x := funext (e0_eq χ R x)
  rw [e, Dd_add (diff_k R hχ 0) (differentiableAt_const _), Dd_const, add_zero, Dd_k R hχ]

theorem jet_E0 (hχ : ContDiff ℝ ∞ χ) (hx : x ∈ U0) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (fun y => chiR χ R y - chiR χ R x)
      (jK (i.map Fin.val) (k.map Fin.val) none) where
  sm := ((Sm_k R hχ 0).add (Sm.const (-chiR χ R x))).congr fun y _ => e0_eq χ R x y
  a := by
    simp only [ud_jK_none]
    rw [peval_nil, sub_self]
  du := by
    simp only [ud_jK_none]
    rw [Dd_e0 R hχ]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 6 (by norm_num : 6 < 9), peval_xO, envOf_6]
    push_cast
    ring
  dv := by
    simp only [ud_jK_none]
    rw [Dd_e0 R hχ]
    simp only [peval_psmul, peval_pmul, peval_pvar _ 6 (by norm_num : 6 < 9), peval_xO, envOf_6]
    push_cast
    ring
  duv := by
    simp only [ud_jK_none]
    rw [Dd_congr (g := fun y => 2 * (Lib.Misc.dot y (optDir k) * kF χ R 1 y)) (fun y _ => Dd_e0 R hχ _ y) hx,
      Dd_const_mul _ (((Sm_dot _).mul (Sm_k R hχ 1)).diff hx), Dd_mul ((Sm_dot _).diff hx) ((Sm_k R hχ 1).diff hx),
      Dd_dot, Dd_k R hχ, dot_optDir_optDir]
    simp only [peval_padd, peval_psmul, peval_pmul, peval_pvar _ 6 (by norm_num : 6 < 9),
      peval_pvar _ 7 (by norm_num : 7 < 9), peval_xO, envOf_6, envOf_7]
    push_cast
    ring

variable (χ)

theorem jet_perp (hx : x ∈ U0) (a : Fin 4) :
    JetOf (envOf χ R x) x (optDir i) (optDir k) (fun y => perpV y a) (perpJ (i.map Fin.val) (k.map Fin.val) a.val) := by
  fin_cases a
  · exact (jet_Y χ R i k hx 1).congr hx fun y _ => by rw [perpV_eq]; rfl
  · exact (JetOf.smul hx (-1) (jet_Y χ R i k hx 0)).congr hx fun y _ => by rw [perpV_eq]; simp
  · exact (JetOf.zero hx).congr hx fun y _ => by rw [perpV_eq]; rfl
  · exact (JetOf.zero hx).congr hx fun y _ => by rw [perpV_eq]; rfl

end YMFlow.M3.Proofs.TablePoint
