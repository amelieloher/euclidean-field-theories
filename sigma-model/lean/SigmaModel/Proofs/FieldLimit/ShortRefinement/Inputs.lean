module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Transfer
public import SigmaModel.Statements.FieldLimit.Increments

/-! FieldShortRefinement, L8116–L8125 and L8131.
Use the period comparison to supply all cell moments at the selected scale. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

/-- The three cell estimates used by the short-time approximant. -/
structure CellBounds (n R s d : ℕ) [NeZero R] (β p b Z α : ℝ)
    (y : (MobOffset s → Amb n) → Amb n) (D E J : ℝ) : Prop where
  error : ∀ o : Site R R,
    eLpNorm (fun q => errorTest Z α y (mobCellSpins o q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal D
  average : ∀ o : Site R R,
    eLpNorm (fun q => mobAverage o s d (fun a => errorTest Z α y (mobCellSpins a q)))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (E / b^4)
  gram : ∀ o : Site R R,
    eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (J / ((s : ℝ) * Real.sqrt (b / β)))

/-- Transfer the three estimates from a common comparison period. -/
theorem cell_bounds {n R P s d : ℕ} [NeZero R] [NeZero P] [NeZero s] [NeZero d]
    [NeZero (s*d)] (hn : 3 ≤ n) {β p b Z α U Cm Cc Cr Cg : ℝ}
    (hβ : 0 < β) (hp : 2 ≤ p) (hb : 1 ≤ b) (hα : 1 / 2 ≤ α)
    (hU : 0 ≤ U) (hCm : 0 ≤ Cm) (hCc : 0 ≤ Cc) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg)
    (hsP : s ≤ P) (hfit : 4 * (s*d) ≤ R)
    {y : (MobOffset s → Amb n) → Amb n} (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (hy₀ : ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1)
    (transfer : ∀ (ℓ : ℕ), 4*ℓ ≤ R → ∀ (a : Site 0 0)
      (F : Config (square a ℓ) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal U *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (hm : ∀ a : Site P P, eLpNorm (fun q =>
      mobMean Z (square a s) q - meanDir q (square a s))
      (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤ ENNReal.ofReal (Cm / b))
    (hc : ∀ a : Site P P, eLpNorm (fun q => y (ambient (mobCellSpins a q)) -
      meanDir q (square a s)) (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
      ENNReal.ofReal (Cc / b^4))
    (hrad : ∀ a : Site P P, eLpNorm (fun q => mobAverage a s d (fun a' =>
      meanDir q (square a' s) - α • mobMean Z (square a' s) q))
      (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤ ENNReal.ofReal (Cr / b^4))
    (hg : ∀ a : Site P P, eLpNorm (fun q => mobGram (b / β) y (mobCellSpins a q) -
      mobProjection (mobRightDir a s q)) (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
      ENNReal.ofReal (Cg * mobEpsilon b)) :
    CellBounds n R s d β p b Z α y (U*(Cm+3)) (2*U*(Cc+Cr))
      (U * ((n : ℝ)*(1+Cg))) := by
  have hs : 0 < s := NeZero.pos _
  have hd : 0 < d := NeZero.pos _
  have hsmall : 4*s ≤ R := by
    have hm := Nat.mul_le_mul_left s (show 1 ≤ d by omega)
    omega
  have hp' : 1 ≤ 4*p := by linarith
  have hb' : 0 < b := by linarith
  have hF := errorTest_measurable Z α hy.continuous
  refine ⟨?_, ?_, ?_⟩
  · have hmean (o : Site P P) := (hm o).trans (ENNReal.ofReal_le_ofReal
      (div_le_self hCm hb))
    exact vector_transfer hU (transfer s hsmall) (errorTest Z α y) hF
      (error_moment hn hp' hsP hα hCm hy.continuous hy₀ hmean)
  · intro o
    have hP (a : Site P P) : eLpNorm (fun q =>
        averageTest (d := d) (errorTest Z α y) (mobCellSpins a q))
        (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
        ENNReal.ofReal (2 * (Cc / b^4 + Cr / b^4)) := by
      simp_rw [averageTest_read]
      exact error_average_moment hp' hsP hd hα (by positivity) (by positivity) hc hrad a
    have h := vector_transfer hU (transfer (s*d) hfit)
      (averageTest (d := d) (errorTest Z α y)) (averageTest_measurable hF) hP o
    simp_rw [averageTest_read] at h
    convert h using 2
    ring
  · intro o
    have hε : mobEpsilon b ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    have hP (a : Site P P) : eLpNorm (fun q =>
        MassLocalDirection.jacobianSize y (mobCellSpins a q))
        (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
        ENNReal.ofReal ((n : ℝ)*(1+Cg) / ((s : ℝ)*Real.sqrt (b/β))) :=
      MassLocalDirection.gram_moment hn hβ hb' hp' hCg hs hy a
        ((hg a).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCg hε)))
    have h := vector_transfer hU (transfer s hsmall)
      (MassLocalDirection.jacobianSize y)
      (MassLocalDirection.continuous_jacobianSize hy).measurable hP o
    convert h using 2
    ring

end SigmaModel.FieldShortRefinementAux
