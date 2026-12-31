module

public import SigmaModel.Proofs.Grad.MassPair.Local
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Signed pair cancellation for GradVelocityMassPair
Replacement under the signed rows and summation of the two brackets, P2:L3394–3409.
-/

@[expose] public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The prediction preserves constants and has a weighted absolute row bound. -/
structure PredictionControl (g : Grid) (P : Matrix g.X g.Y ℝ) (ε K : ℝ) : Prop where
  row : ∀ x, ∑ Y, P x Y = 1
  budget : ∀ x, ∑ Y, |P x Y| * Real.exp (4 * ε * siteDist (g.index x) Y) ≤ K

/-- Signed within-row area bracket with the velocity at the parent. -/
def areaBracket (P : Matrix g.X g.Y ℝ) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (x : g.X) : ℝ :=
  bracket (P x) (Bg.ambientConfig V) (area (w (g.index x)))

/-- The combined pair replacement, before summing over the signed fine weights. -/
private theorem pair_at {D : ConditionalData g d} {α ε C K : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    {P : Matrix g.X g.Y ℝ} (hP : PredictionControl g P ε K) (hK : 0 ≤ K)
    (hg : g.Legal) (x y : g.X) :
    let a := fun x => ∑ Y, P x Y • (V Y : Amb (d+1))
    let F := fun Y Z => area (w Y) ((V Z : Amb (d+1)) - V Y)
    |area (w (g.index x)) (a y - a x) -
      ((∑ Y, ∑ Z, P x Y * P y Z * F Y Z) - areaBracket P V w x -
        areaBracket P V w y)| ≤
      (128 * (C+1)^2 * K^2 * gradError D α V w x) * Real.exp (4*ε*siteDist x y) := by
  intro a F
  let u := w (g.index x)
  let G := fun Y Z => area u ((V Y : Amb (d+1)) - V Z)
  let R := fun (s : g.X) (Y : g.Y) => siteDist (g.index s) Y
  let r := siteDist x y
  let E := 64 * (C+1)^2 * gradError D α V w x * Real.exp (4*ε*r)
  have hE : 0 ≤ E := by have := error_nonneg (α := α) (V := V) (w := w) h.strength x; positivity
  have hxy : siteDist (g.index x) (g.index y) ≤ r := CompactMargins.index_dist g hg x y
  have hdist (s Y Z) (hs : siteDist (g.index x) (g.index s) ≤ r) :
      siteDist (g.index x) Y ≤ r + R s Y + R y Z ∧
      siteDist (g.index x) Z ≤ r + R s Y + R y Z := by
    have hY := Bg.PathGeometry.dist_triangle (g.index x) (g.index s) Y
    have hZ := Bg.PathGeometry.dist_triangle (g.index x) (g.index y) Z
    change siteDist (g.index x) Y ≤ r + R s Y + R y Z ∧
      siteDist (g.index x) Z ≤ r + R s Y + R y Z
    change siteDist (g.index x) Y ≤ siteDist (g.index x) (g.index s) + R s Y at hY
    change siteDist (g.index x) Z ≤ siteDist (g.index x) (g.index y) + R y Z at hZ
    omega
  have hexp (s Y Z) :
      Real.exp (4*ε*((r + R s Y + R y Z : ℕ) : ℝ)) =
        Real.exp (4*ε*r) * (Real.exp (4*ε*R s Y) * Real.exp (4*ε*R y Z)) := by
    push_cast
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hrev (v s t : Amb (d+1)) : area v (t - s) = area v (s - t) := by
    unfold area
    rw [norm_sub_rev t s]
    simp only [inner_sub_right]
    ring
  have hcross : |(∑ Y, ∑ Z, P x Y * P y Z * F Y Z) -
      ∑ Y, ∑ Z, P x Y * P y Z * G Y Z| ≤ E * (K*K) := by
    refine abs_double_weighted_sum_le _ _ _ _ _ _ hE hK (fun _ => Real.exp_nonneg _)
      (fun Y Z => ?_) (hP.budget x) (hP.budget y)
    have ⟨hY,hZ⟩ := hdist x Y Z (by simp [siteDist])
    have h' := h.area_replace x hY hY hZ
    rw [hexp x Y Z] at h'
    dsimp only [F, G, u]
    rw [hrev]
    exact h'.trans_eq (by dsimp [E]; ring)
  have hlast : |(∑ Y, ∑ Z, P y Y * P y Z * G Y Z) -
      ∑ Y, ∑ Z, P y Y * P y Z * area (w (g.index y)) ((V Y : Amb (d+1)) - V Z)| ≤
      E * (K*K) := by
    refine abs_double_weighted_sum_le _ _ _ _ _ _ hE hK (fun _ => Real.exp_nonneg _)
      (fun Y Z => ?_) (hP.budget y) (hP.budget y)
    have ⟨hY,hZ⟩ := hdist y Y Z hxy
    have h' := h.area_replace x (show siteDist (g.index x) (g.index y) ≤
      r + R y Y + R y Z by omega) hY hZ
    rw [hexp y Y Z, abs_sub_comm] at h'
    exact h'.trans_eq (by dsimp [E]; ring)
  have hpol : (∑ Y, ∑ Z, P x Y * P y Z * G Y Z) =
      area u (a y - a x) + areaBracket P V w x +
        (∑ Y, ∑ Z, P y Y * P y Z * G Y Z) / 2 :=
    area_polarization (P x) (P y) (hP.row x) (hP.row y) (Bg.ambientConfig V) u
  rw [hpol] at hcross
  let A := ∑ Y, ∑ Z, P x Y * P y Z * F Y Z
  let Z := ∑ Y, ∑ Z, P y Y * P y Z * G Y Z
  have hlast' : |Z / 2 - areaBracket P V w y| ≤ E * (K*K) / 2 := by
    unfold areaBracket bracket
    rw [← sub_div, abs_div, abs_two]
    exact div_le_div_of_nonneg_right hlast (by norm_num)
  rw [show area u (a y - a x) - (A - areaBracket P V w x - areaBracket P V w y) =
    -(A - (area u (a y - a x) + areaBracket P V w x + Z / 2)) -
      (Z / 2 - areaBracket P V w y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have hK' : 0 ≤ E * (K*K) := by positivity
  have heq : 2 * (E * (K*K)) =
      128 * (C+1)^2 * K^2 * gradError D α V w x * Real.exp (4*ε*siteDist x y) := by
    dsimp [E, r]
    ring
  linarith [hcross, hlast', heq]

/-- The two row brackets each carry half of the fine mass after summation. -/
theorem pair_sum {D : ConditionalData g d} {α ε C K BW : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    {P : Matrix g.X g.Y ℝ} (hP : PredictionControl g P ε K) (hK : 0 ≤ K)
    (hg : g.Legal) (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ)
    (hW : W.transpose = W)
    (hW' : ∀ Y Z, Y ≠ Z → W' Y Z = pushWeight g.L P W Y Z)
    (hb : ∀ x, ∑ y, |W x y| * Real.exp (4*ε*siteDist x y) ≤ BW) :
    let a := fun x => ∑ Y, P x Y • (V Y : Amb (d+1))
    (∑ x, ∑ y, W x y * area (w (g.index x)) (a y - a x)) / 2 ≤
      (g.L : ℝ)^2 * pairForm W' V w - (∑ x, rowMass W x * areaBracket P V w x) +
        (64 * (C+1)^2 * K^2 * BW) * ∑ x, gradError D α V w x := by
  intro a
  let F := fun Y Z => area (w Y) ((V Z : Amb (d+1)) - V Y)
  let Q := fun x y => ∑ Y, ∑ Z, P x Y * P y Z * F Y Z
  let A := areaBracket P V w
  have hrow (x : g.X) :
      (∑ y, W x y * area (w (g.index x)) (a y - a x)) ≤
        (∑ y, W x y * (Q x y - A x - A y)) +
          (128 * (C+1)^2 * K^2 * gradError D α V w x) * BW := by
    have hC : 0 ≤ 128 * (C+1)^2 * K^2 * gradError D α V w x := by
      have := error_nonneg (α := α) (V := V) (w := w) h.strength x
      positivity
    have h' := abs_weighted_sum_le (W x) _ _ _ hC
      (fun y => pair_at h hP hK hg x y) (hb x)
    dsimp only at h'
    linarith [(le_abs_self _).trans h']
  have hL : g.L ≠ 0 := by have := hg.2.1; omega
  have hpush := sum_pushWeight g.L hL P W F
  have hdiag : (∑ Y, ∑ Z, pushWeight g.L P W Y Z * F Y Z) =
      ∑ Y, ∑ Z, W' Y Z * F Y Z := by
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
    by_cases he : Y = Z
    · subst Z; simp [F, area]
    · rw [hW' Y Z he]
  rw [hdiag] at hpush
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hrow x)
  simp only [Finset.sum_add_distrib] at htotal
  have hbr := sum_symmetric_brackets W hW A
  have heq : (∑ x, ∑ y, W x y * (Q x y - A x - A y)) =
      (g.L : ℝ)^2 * (2 * pairForm W' V w) - 2 * ∑ x, rowMass W x * A x := by
    simp_rw [sub_sub, mul_sub, Finset.sum_sub_distrib, hbr]
    rw [show (∑ x, ∑ y, W x y * Q x y) = _ from hpush]
    unfold pairForm
    ring
  rw [heq] at htotal
  have herr : (∑ x, 128 * (C+1)^2 * K^2 * gradError D α V w x * BW) =
      (128 * (C+1)^2 * K^2 * BW) * ∑ x, gradError D α V w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [herr] at htotal
  linarith

end
end SigmaModel.GradVelocityMassPair


