module

public import Mathlib.Tactic.Group
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Torus.Torus06

/-!
# The vertices are invariant under `exp(r ad_X)` and `Φ'''` under the lattice translations (from l.vertex)

From the proof of l.vertex (M3, `YMFlow.M3.Proofs.Vertex`, file `Sym.lean`), for l.annulus,
moved unchanged except for the namespace and the library names of what they use:
the vertices are invariant under the constant gauge transformation `exp(rX)` on all slots (`transDerivW_rot`, with
`rotA`, `transField_rotA`, `tTerm_rotA`, `rotA_sum`), and `Φ'''_{e+u}(t) = Φ'''_e(t)` (`Phi3_shL`, with `Phi3_eq`,
`centre3_shL`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.Lib.Ward

open YMFlow
open YMFlow.Lib.SUChart (Ex Ex_add Upsilon_eq_Ex adSU_expSU_eq commute_Ex gaugeG matActL_apply matAct_mul mul_expSU)
open YMFlow.Lib.Misc (magField_th1 tl translate_gaugeAct_Remainder)
open YMFlow.Lib.Taylor (midpt_shL_Ward phT tTerm transDerivW_shift)
open YMFlow.Lib.Torus (expSU_add_smul)

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Phi3_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    Phi3 W X t e Y = transDerivW W X t e (fun b => matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b)) := rfl

/-! ## The constant gauge transformation `exp(rX)` -/

/-- The rotation of all coordinates by `exp(r ad_X)`. -/
def rotA (X : Lie N) (r : ℝ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e => matAct (Ex X r) (A e)

theorem transField_rotA (X : Lie N) (t r : ℝ) (A : Field ℤ (Lie N)) :
    transField X t (rotA X r A) = gaugeAct (gaugeG X 0 r) (transField X t A) := by
  funext e
  have hg : ∀ x, gaugeG X 0 r x = expSU (r • X) := fun x => by
    show expSU ((0 * _ + r) • X) = _
    rw [zero_mul, zero_add]
  have hm : expSU (r • X) * magField X t e = magField X t e * expSU (r • X) := by
    rw [magField_th1, ← expSU_add_smul, ← expSU_add_smul, add_comm]
  simp only [gaugeAct, transField, hg]
  rw [show expSU (r • X) * (expSU (matAct (Upsilon X t (ptR e.1) (midpt e)) (A e)) * magField X t e) *
      (expSU (r • X))⁻¹ = expSU (adSU (expSU (r • X)) (matAct (Upsilon X t (ptR e.1) (midpt e)) (A e))) *
      (expSU (r • X) * magField X t e * (expSU (r • X))⁻¹) by
    rw [← mul_assoc, mul_expSU]; group]
  rw [hm, mul_inv_cancel_right, adSU_expSU_eq, rotA, ← matAct_mul, ← matAct_mul, Upsilon_eq_Ex,
    (commute_Ex X _ r).eq]

theorem tTerm_rotA (W : LocalTerms N c Cj) (X : Lie N) (t r : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) : tTerm W X t p (rotA X r A) = tTerm W X t p A := by
  unfold tTerm
  rw [transField_rotA, translate_gaugeAct_Remainder, W.gauge]

theorem rotA_sum (X : Lie N) (r : ℝ) {k : ℕ} (y : Fin k → ℝ) (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    rotA X r (0 + ∑ i, y i • atLink (es i) (Ys i)) =
      0 + ∑ i, y i • atLink (es i) (matAct (Ex X r) (Ys i)) := by
  funext f
  simp only [rotA, zero_add, Finset.sum_apply, Pi.smul_apply, ← matActL_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases h : f = es i
  · subst h; simp [atLink]
  · simp [atLink, h]

/-- **Invariance of the vertices under the constant gauge transformation `exp(rX)`.** -/
theorem transDerivW_rot (W : LocalTerms N c Cj) (X : Lie N) (t r : ℝ) {l : ℕ} [NeZero l]
    (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) :
    transDerivW W X t es (fun m => matAct (Ex X r) (Ys m)) = transDerivW W X t es Ys := by
  unfold transDerivW
  refine tsum_congr fun q => ?_
  have hf : (fun y : Fin l → ℝ => tTerm W X t q (0 + ∑ i, y i • atLink (es i) (matAct (Ex X r) (Ys i)))) =
      fun y => tTerm W X t q (0 + ∑ i, y i • atLink (es i) (Ys i)) := by
    funext y
    rw [← rotA_sum, tTerm_rotA]
  exact congrArg (fun f : (Fin l → ℝ) → ℝ => iteratedFDeriv ℝ l f 0 fun i => Pi.single i 1) hf

/-! ## Translations -/

theorem centre3_shL (u : Pt ℤ) (e : Fin 3 → Link ℤ) : centre3 (fun m => tl u (e m)) = centre3 e + ptR u := by
  funext k
  simp only [centre3, midpt_shL_Ward, Finset.sum_add_distrib, Pi.smul_apply, Pi.add_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, Finset.sum_apply, Pi.mul_apply]
  simp
  ring

/-- **`Φ'''_{e+u}(t) = Φ'''_e(t)`.** -/
theorem Phi3_shL (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (u : Pt ℤ) (e : Fin 3 → Link ℤ)
    (Y : Fin 3 → Lie N) : Phi3 W X t (fun m => tl u (e m)) Y = Phi3 W X t e Y := by
  rw [Phi3_eq, Phi3_eq, transDerivW_shift, centre3_shL]
  rw [← transDerivW_rot W X t (t * ((u 0 : ℝ) * centre3 e 1)) e
    (fun b => matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b))]
  congr 1
  funext m
  rw [← matAct_mul, ← matAct_mul, Upsilon_eq_Ex, Upsilon_eq_Ex, phT, ← Ex_add, ← Ex_add, midpt_shL_Ward]
  congr 2
  simp only [Pi.add_apply]
  have h2 : ptR u 0 = (u 0 : ℝ) := rfl
  rw [h2]
  ring

end YMFlow.Lib.Ward
