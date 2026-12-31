module

public import SigmaModel.Proofs.Spin.Contraction.PointRows

/-!
# Polynomial growth of the chart mean and the translated direction
L3489. A shortest lifted displacement extends the fixed-centre row
bounds to every point of the auxiliary period.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus
open scoped Matrix

/-- A bound on every planar representative gives the corresponding bound at
quotient distance, by choosing a shortest displacement. -/
theorem quotient_quadratic_growth {G E : Type} [AddCommGroup G] [NormedAddCommGroup E]
    (T : Periods G) (o s : Lattice) (f : G → E) (A B : ℝ)
    (h : ∀ x : Lattice, ‖f (T.proj (x - s))‖ ≤ A + B * euclNorm (x - o) ^ 2)
    (y : G) :
    ‖f y‖ ≤ A + B * T.dist (T.proj (o - s)) y ^ 2 := by
  obtain ⟨z, hz, hd⟩ := exists_shortest T (T.proj (o - s)) y
  have he : T.proj (o + z - s) = y := by
    rw [show o + z - s = (o - s) + z by abel, map_add, hz]
    abel
  have H := h (o + z)
  rw [he, show o + z - o = z by abel, hd] at H
  exact H

/-- The scaled mean and its directional derivative have quadratic growth in
the fine auxiliary distance from the centre, uniformly on the whole torus. -/
theorem point_mean_growth {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hx : P.x.1 = P.o)
    (hY : P.Y.1 = P.grid.index P.o) (hb : 0 < spinNoise P.b')
    (hJ : 0 < P.J) (hg : 0 < spinNoise P.D.b)
    (hRatio : spinNoise P.b' / spinNoise P.D.b ≤ 2) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, P.D.ops.pred (inputLabel P.grid P.o x) y • w y
      ‖v P.o‖ ≤ B ∧ ∀ x, ‖v x - v P.o‖ ≤ B / L * euclNorm (x - P.o) ^ 2)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    ∀ y : (spinAux L r).Grp 0,
      let dist := ((spinAux L r).per 0).dist (P.inLabel P.x) y
      ‖P.meanAt y‖ ≤ (2 * P.J * B + 2 * B / L * P.J) * P.outputSize * (1 + dist) ^ 2 ∧
      ‖P.translatedAt u y‖ ≤ (2 * B + 2 * B / L) * (1 + dist) ^ 2 := by
  obtain ⟨hm, hU, hmd, hUd⟩ := step_mean_bounds P.D P.grid P.o P.Y hY P.hS
    P.V P.b' P.J hb hJ hg hRatio u hu hB hrow
  let T := (spinAux L r).per 0
  let s := P.grid.mat *ᵥ P.grid.index P.o
  let a := P.outputSize
  have ha : 1 ≤ a := (spinSize_chord_weight P.Y hb hJ P.V).1
  have hm' (x : Lattice) : ‖P.meanAt (T.proj (x - s))‖ ≤
      2 * P.J * (a - 1) * B + (2 * B / L) * P.J * (a - 1) * euclNorm (x - P.o) ^ 2 := by
    have H := hmd x
    have H' := hm
    change ‖P.meanAt (T.proj (x - s)) - P.meanAt (T.proj (P.o - s))‖ ≤
      (2 * B / L) * P.J * (a - 1) * euclNorm (x - P.o) ^ 2 at H
    change ‖P.meanAt (T.proj (P.o - s))‖ ≤ 2 * P.J * (a - 1) * B at H'
    exact (norm_le_norm_add_norm_sub' (P.meanAt (T.proj (x - s)))
      (P.meanAt (T.proj (P.o - s)))).trans (add_le_add H' H)
  have hU' (x : Lattice) : ‖P.translatedAt u (T.proj (x - s))‖ ≤
      2 * B + (2 * B / L) * euclNorm (x - P.o) ^ 2 := by
    have H := hUd x
    have H' := hU
    have he : P.pole = P.V P.Y := P.pole_eq hY
    simp only [← he] at H H'
    change ‖P.translatedAt u (T.proj (x - s)) - P.translatedAt u (T.proj (P.o - s))‖ ≤ _ at H
    change ‖P.translatedAt u (T.proj (P.o - s))‖ ≤ _ at H'
    exact (norm_le_norm_add_norm_sub' (P.translatedAt u (T.proj (x - s)))
      (P.translatedAt u (T.proj (P.o - s)))).trans (add_le_add H' H)
  intro y dist
  have hc : T.proj (P.o - s) = P.inLabel P.x := by
    simp [PredictionPoint.inLabel, inputLabel, T, s, hx]
  have hm'' := quotient_quadratic_growth T P.o s P.meanAt _ _ hm' y
  have hU'' := quotient_quadratic_growth T P.o s (P.translatedAt u) _ _ hU' y
  rw [hc] at hm'' hU''
  change ‖P.meanAt y‖ ≤ _ ∧ ‖P.translatedAt u y‖ ≤ _
  have hdist : 0 ≤ dist := by
    obtain ⟨z, _, hz⟩ := exists_shortest T (P.inLabel P.x) y
    change 0 ≤ T.dist (P.inLabel P.x) y
    rw [← hz]
    exact euclNorm_nonneg _
  have hpow : 1 ≤ (1 + dist) ^ 2 := by nlinarith
  have hpow' : dist ^ 2 ≤ (1 + dist) ^ 2 := by nlinarith
  have h₁ : 0 ≤ 2 * P.J * B := by positivity
  have h₂ : 0 ≤ (2 * B / L) * P.J := by positivity
  have h₃ : 0 ≤ 2 * B / L := by positivity
  have ha' : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hA : (a - 1) * dist ^ 2 ≤ a * (1 + dist) ^ 2 :=
    mul_le_mul (by linarith) hpow' (sq_nonneg _) (by linarith)
  have hA' : a - 1 ≤ a * (1 + dist) ^ 2 :=
    (by linarith : a - 1 ≤ a).trans (le_mul_of_one_le_right (by linarith) hpow)
  constructor
  · refine hm''.trans ?_
    change 2 * P.J * (a - 1) * B + (2 * B / L) * P.J * (a - 1) * dist ^ 2 ≤ _
    have h := add_le_add (mul_le_mul_of_nonneg_left hA' h₁)
      (mul_le_mul_of_nonneg_left hA h₂)
    convert h using 1 <;> ring
  · refine hU''.trans ?_
    change 2 * B + (2 * B / L) * dist ^ 2 ≤ _
    have h := add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * B) hpow)
      (mul_le_mul_of_nonneg_left hpow' h₃)
    convert h using 1
    ring

end SigmaModel.SpinSource
