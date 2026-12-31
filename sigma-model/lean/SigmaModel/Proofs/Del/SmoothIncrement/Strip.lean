module

public import SigmaModel.Proofs.Del.SmoothIncrement.ChordBudget
public import SigmaModel.Proofs.Pred.Divergence.Strip
public import SigmaModel.Proofs.Drift.FiniteSide.Scales
public import SigmaModel.Proofs.Pred.Poincare.StripSums

/-!
# The strip correction in DelSmoothIncrement
P2:L4480 and P2:L4486. The strip count comes from this repository's
`SigmaModel/Proofs/Pred/Poincare/StripSparsity.lean`. Exponential decay charges each pair to
either endpoint. The strip mass in a coordinate square grows linearly in its radius.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact CompactQuartic Del Bg.PathGeometry
open SigmaModel.Pred

noncomputable section

/-- One-dimensional summation along each axis of a square, including wrapped squares. -/
theorem ball_strip_sum {R : ℕ} [NeZero R] (x : Site R R) (l : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (∑ z ∈ ball x l, Real.exp (-a * cutDistance z)) ≤
      4 * (2 * l + 1 : ℕ) * (1 + 1 / a) := by
  classical
  let w (z : ZMod R) := Real.exp (-a * z.valMinAbs.natAbs)
  let s (v : ZMod R) := (Finset.range (2 * l + 1)).image
    (fun k : ℕ => v - (l : ZMod R) + (k : ZMod R))
  have hcard (v : ZMod R) : (s v).card ≤ 2 * l + 1 := by
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hsub : ball x l ⊆ (s x.1) ×ˢ (s x.2) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp hk
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨k.1, hk1, rfl⟩,
        Finset.mem_image.mpr ⟨k.2, hk2, rfl⟩⟩
  have hpoint (z : Site R R) : Real.exp (-a * cutDistance z) ≤ w z.1 + w z.2 := by
    simp only [cutDistance, siteDist, sub_zero, sub_self, ZMod.valMinAbs_zero,
      Int.natAbs_zero, add_zero, zero_add]
    rcases le_total z.1.valMinAbs.natAbs z.2.valMinAbs.natAbs with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hw (v : ZMod R) : ∑ z ∈ s v, w z ≤ 2 * (1 + 1 / a) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Real.exp_nonneg _).trans (Pred.Poincare.axis_exp_sum ha)
  have hsum₁ : (∑ z ∈ (s x.1) ×ˢ (s x.2), w z.1) ≤
      (2 * l + 1 : ℕ) * (2 * (1 + 1 / a)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul (by exact_mod_cast hcard x.2) (hw x.1)
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
  have hsum₂ : (∑ z ∈ (s x.1) ×ˢ (s x.2), w z.2) ≤
      (2 * l + 1 : ℕ) * (2 * (1 + 1 / a)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hcard x.1) (hw x.2)
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ ∑ z ∈ ball x l, (w z.1 + w z.2) :=
      Finset.sum_le_sum fun z _ => hpoint z
    _ ≤ ∑ z ∈ (s x.1) ×ˢ (s x.2), (w z.1 + w z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
        dsimp [w]; positivity
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

private theorem strip_transport {R L : ℕ} {α A E rate a : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (haL : a ≤ α / L) (haα : a ≤ α) (har : a ≤ rate / 2)
    {K K₀ : Matrix (Site R R) (Site R R) ℝ} (H : StripBound L α A E rate K K₀)
    (x y : Site R R) :
    |K x y - K₀ x y| ≤ (A / L * (1 + E)) * Real.exp (-rate / 2 * siteDist x y) *
      Real.exp (-a * cutDistance x) ∧
    |K x y - K₀ x y| ≤ (A / L * (1 + E)) * Real.exp (-rate / 2 * siteDist x y) *
      Real.exp (-a * cutDistance y) := by
  have hk : |K x y - K₀ x y| ≤
      (A / L * (1 + E)) * Real.exp (-rate * siteDist x y) * Real.exp (-a * cutDistance x) := by
    refine (H x y).trans ?_
    have hcut : (0 : ℝ) ≤ cutDistance x := by positivity
    have h₁ : Real.exp (-α * cutDistance x / L) ≤ Real.exp (-a * cutDistance x) := by
      rw [Real.exp_le_exp, show -α * (cutDistance x : ℝ) / L = -(α / L) * cutDistance x by ring]
      nlinarith
    have h₂ : Real.exp (-α * cutDistance x) ≤ Real.exp (-a * cutDistance x) := by
      rw [Real.exp_le_exp]
      nlinarith
    unfold stripWeight
    calc
      _ ≤ A / L * (Real.exp (-a * cutDistance x) + E * Real.exp (-a * cutDistance x)) *
          Real.exp (-rate * siteDist x y) := by gcongr
      _ = _ := by ring
  have hb : 0 ≤ A / L * (1 + E) := by positivity
  have hd : (0 : ℝ) ≤ siteDist x y := by positivity
  have hcut : (cutDistance y : ℝ) ≤ cutDistance x + siteDist x y := by
    rw [dist_comm]
    exact_mod_cast CutDiv.cutDistance_le y x
  constructor <;> refine hk.trans ?_ <;> rw [mul_assoc (A / L * (1 + E)), ← Real.exp_add,
      mul_assoc (A / L * (1 + E)), ← Real.exp_add] <;>
    apply mul_le_mul_of_nonneg_left _ hb <;> rw [Real.exp_le_exp]
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hcut ha]

/-- The strip part of the squared-chord increment is uniformly of order h. -/
theorem strip_increment_small {L : ℕ} (hL : 0 < L) {α A E rate : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hE : 0 ≤ E) (hrate : 0 < rate) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}
        {K K₀ : Matrix (Site R R) (Site R R) ℝ} {v w : JoinContField} {q q' : Spins R 3},
        StripBound L α A E rate K K₀ → Window r h R → 0 ≤ B →
        agreesOff (ball o (Nat.ceil (r / h))) q q' →
        Sample r h B o v q → Sample r h B o w q' →
        |∑ x, ∑ y, (K x y - K₀ x y) * chordIncrement q q' x y| ≤
          C * (B + 2) ^ 2 * (2 * r + 3) * h := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let a := min (α / L) (min α (rate / 2))
  have ha : 0 < a := lt_min (div_pos hα hL') (lt_min hα (half_pos hrate))
  obtain ⟨M, hM, hmass⟩ := exp_mass (show 0 < rate / 4 by positivity)
  let D := (A / L * (1 + E)) * (2 / (rate / 4) ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨16 * M * D * (1 + 1 / a), by positivity, ?_⟩
  intro R _ r h B o K K₀ v w q q' H G hB he Q Q'
  let S := ball o (Nat.ceil (r / h))
  let w (x : Site R R) := 2 * D * (B + 2) ^ 2 * h ^ 2 * Real.exp (-a * cutDistance x)
  let k (x y : Site R R) := Real.exp (-(rate / 4) * siteDist x y)
  have hpos (x : Site R R) : 0 ≤ w x := by dsimp [w]; positivity
  have htransport := strip_transport hA.le hE ha.le (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) H
  have hpoly (d : ℕ) : (d : ℝ) ^ 2 * Real.exp (-rate / 2 * d) ≤
      (2 / (rate / 4) ^ 2) * Real.exp (-(rate / 4) * d) := by
    simpa [Nat.factorial, show -(rate / 2) = -rate / 2 by ring,
      show rate / 2 / 2 = rate / 4 by ring, show -(rate / 2 / 2) = -(rate / 4) by ring] using
      DriftFiniteSide.absorb_side_power (half_pos hrate) (Nat.cast_nonneg (α := ℝ) d) 2
  have hbound (x y : Site R R) (hxy : x ∈ S ∨ y ∈ S) (z : Site R R)
      (hk : |K x y - K₀ x y| ≤
        (A / L * (1 + E)) * Real.exp (-rate / 2 * siteDist x y) * Real.exp (-a * cutDistance z)) :
      |(K x y - K₀ x y) * chordIncrement q q' x y| ≤ w z * k x y := by
    rw [abs_mul]
    have hch := chordIncrement_bound G Q Q' hB hxy
    refine (mul_le_mul hk hch (abs_nonneg _) (by positivity)).trans ?_
    dsimp [w, k, D]
    calc
      _ = (2 * (A / L * (1 + E)) * (B + 2) ^ 2 * h ^ 2 * Real.exp (-a * cutDistance z)) *
          ((siteDist x y : ℝ) ^ 2 * Real.exp (-rate / 2 * siteDist x y)) := by ring
      _ ≤ (2 * (A / L * (1 + E)) * (B + 2) ^ 2 * h ^ 2 * Real.exp (-a * cutDistance z)) *
          ((2 / (rate / 4) ^ 2) * Real.exp (-(rate / 4) * siteDist x y)) :=
        mul_le_mul_of_nonneg_left (hpoly _) (by positivity)
      _ = _ := by ring
  have hpair (x y : Site R R) : |(K x y - K₀ x y) * chordIncrement q q' x y| ≤
      ((if x ∈ S then w x else 0) + (if y ∈ S then w y else 0)) * k x y := by
    have hk0 : 0 ≤ k x y := Real.exp_nonneg _
    by_cases hx : x ∈ S
    · refine (hbound x y (Or.inl hx) x (htransport x y).1).trans ?_
      rw [ite_eq_left hx]
      apply mul_le_mul_of_nonneg_right _ hk0
      split <;> simp [hpos]
    · by_cases hy : y ∈ S
      · simpa [hx, hy] using hbound x y (Or.inr hy) y (htransport x y).2
      · simp [hx, hy, chordIncrement_eq_zero he hx hy]
  have hh := sum_endpoint_bound S (fun x y => (K x y - K₀ x y) * chordIncrement q q' x y)
    k w (fun x y => by simp [k, dist_comm x y]) hpos (hmass R) hpair
  have hmassS := ball_strip_sum o (Nat.ceil (r / h)) ha
  have hhpos := G.spacing
  have hsize : (2 * (Nat.ceil (r / h) : ℝ) + 1) * h ≤ 2 * r + 3 := by
    linarith [G.ceil_bound, G.spacing_le]
  refine hh.trans ?_
  change 2 * M * (∑ x ∈ S, w x) ≤ _
  simp only [w, ← Finset.mul_sum]
  have hmassS' : (∑ z ∈ S, Real.exp (-a * (cutDistance z : ℝ))) ≤
      4 * (2 * (Nat.ceil (r / h) : ℝ) + 1) * (1 + 1 / a) := by
    exact_mod_cast hmassS
  calc
    _ ≤ 2 * M * (2 * D * (B + 2) ^ 2 * h ^ 2 *
        (4 * (2 * (Nat.ceil (r / h) : ℝ) + 1) * (1 + 1 / a))) := by gcongr
    _ = (16 * M * D * (1 + 1 / a) * (B + 2) ^ 2 * h) *
        ((2 * (Nat.ceil (r / h) : ℝ) + 1) * h) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsize (by positivity)).trans_eq (by ring)

end
end SigmaModel.DelSmoothIncrement
