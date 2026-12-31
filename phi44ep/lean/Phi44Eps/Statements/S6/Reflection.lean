module

public import Phi44Eps.Defs.Core.FreeState
import Mathlib.Tactic.Ring

/-!
# Reflections of `ℤ³` and the monotonicity they give (paper, lines 1522–1534)

`LatticePlane` are the planes `x_i = k`, `x_i = k + ½` and `x_i - x_j = k` with an integer `k` (line 1522). `KernelReflection.Stmt` and `TwoPointReflection.Stmt` are the displays
(e.bubble.Jreflect) and (e.bubble.Greflect). The paper proves them in the text; Lemmas 6.8 and 6.9 use them.
-/

@[expose] public section

open scoped ENNReal

namespace Phi44Eps

/-- The planes of line 1522. `coord i m` is the plane `x_i = m/2` (`x_i = k` for `m = 2k`, `x_i = k + ½` for `m = 2k + 1`), and `diag i j m` is the plane `x_i - x_j = m`. -/
inductive LatticePlane where
  | coord (i : Fin 3) (m : ℤ)
  | diag (i j : Fin 3) (hij : i ≠ j) (m : ℤ)

namespace LatticePlane

/-- An integer that is zero on the plane and whose sign tells the side of a site: `2x_i - m` or `x_i - x_j - m`. -/
def height : LatticePlane → Site → ℤ
  | coord i m, x => 2 * x i - m
  | diag i j _ m, x => x i - x j - m

/-- The reflection `ϑ` in the plane. -/
def reflect : LatticePlane → Site → Site
  | coord i m, x => fun k => if k = i then m - x i else x k
  | diag i j _ m, x => fun k => if k = i then x j + m else if k = j then x i - m else x k

/-- `x` and `y` are strictly on the same side of the plane. -/
def SameSide (P : LatticePlane) (x y : Site) : Prop := 0 < P.height x * P.height y

theorem height_reflect (P : LatticePlane) (x : Site) : P.height (P.reflect x) = -P.height x := by
  cases P with
  | coord i m => simp only [height, reflect, ite_true]; ring
  | diag i j hij m => simp [height, reflect, hij.symm]; ring

theorem reflect_reflect (P : LatticePlane) (x : Site) : P.reflect (P.reflect x) = x := by
  cases P with
  | coord i m =>
    funext k
    by_cases h : k = i <;> simp [reflect, h]
  | diag i j hij m =>
    funext k
    by_cases h : k = i
    · subst h; simp [reflect, hij.symm]
    · by_cases h' : k = j
      · subst h'; simp [reflect, h]
      · simp [reflect, h, h']

end LatticePlane

/-- **Reflection of the interaction** (unnumbered fact, e.bubble.Jreflect, line 1524; proof line 1527). Paper: "Let `x ≠ y` be strictly on the same side of this plane.
Then `J_R(x,y) ≥ J_R(x,ϑy)`."

Form. `J_R(x,y) = interactionKernel ε lam D (x - y)` with `D = D_R`, `0 < R ≤ ∞` (`IsCutoff ε D`). The mass sits on the diagonal, which is not read: `x ≠ y`, and `x ≠ ϑy`
because these points are on different sides. The range `0 ≤ ε ≤ 1/5` is that of Sections 5 and 6 (line 737). -/
def KernelReflection.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (lam : ℝ) (D : Site → ℝ), IsCutoff ε D →
    ∀ (P : LatticePlane) (x y : Site), x ≠ y → P.SameSide x y →
      interactionKernel ε lam D (x - P.reflect y) ≤ interactionKernel ε lam D (x - y)

/-- **Reflection of the two-point function** (unnumbered fact, e.bubble.Greflect, line 1531; proof lines 1529–1534, by Lemma 6.7 for the free laws in symmetric sets).
Paper: "`G_R(x-y) ≥ G_R(x-ϑy)` if `x` and `y` are strictly on the same side."

Form. `G_R(x) = twoPoint (latticeLaw ε g lam D 0) x` with `D = D_R`, `0 < R ≤ ∞`; the mass is arbitrary, and `b = -lam > 0` for `g = ∞`. No finite susceptibility is assumed. The free
state that is read exists, and this is asserted (rule J). `x = y` is allowed. -/
def TwoPointReflection.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ D : Site → ℝ, IsCutoff ε D →
    LatticeLawExists ε g lam D 0 ∧
    ∀ (P : LatticePlane) (x y : Site), P.SameSide x y →
      twoPoint (latticeLaw ε g lam D 0) (x - P.reflect y) ≤ twoPoint (latticeLaw ε g lam D 0) (x - y)

end Phi44Eps
