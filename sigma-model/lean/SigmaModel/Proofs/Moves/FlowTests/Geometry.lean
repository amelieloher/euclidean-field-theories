module

public import SigmaModel.Proofs.Moves.FlowTests.BondPower
public import SigmaModel.Proofs.Moves.PairTrace.Geometry
public import SigmaModel.Proofs.Moves.SpinTrace.Cutoff
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Cutoffs and squares of the two flows (CompactRegularFlowTests)

P2:L1606–1622. The cutoff of the mass square, supports of the cutoffs, chords below the running
bound, the square power against the weighted energy, and the sum of the bond sizes.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ}

theorem card_ball_le_sq (y : Site R R) (r : ℕ) : (ball y r).card ≤ (2 * r + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

theorem dist_le_of_mem_ball {y x : Site R R} {r : ℕ} (h : x ∈ ball y r) :
    siteDist y x ≤ 2 * r := by
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist] at h
  rw [Bg.PathGeometry.dist_comm]
  unfold siteMaxDist at h
  unfold siteDist
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  omega

/-! ### The cutoffs -/

theorem mass_bounds (y : Site R R) (l : ℕ) (x : Site R R) :
    massMoveCutoff y l x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem mass_one {y x : Site R R} {l : ℕ} (hl : 0 < l) (h : x ∈ ball y l) :
    massMoveCutoff y l x = 1 := by
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist] at h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : (siteMaxDist x y : ℝ) / l ≤ 1 := (div_le_one hl').mpr (by exact_mod_cast h)
  rw [massMoveCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem mass_zero {y x : Site R R} {l : ℕ} (hl : 0 < l) (h : x ∉ ball y (2 * l)) :
    massMoveCutoff y l x = 0 := by
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist, not_le] at h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : 2 ≤ (siteMaxDist x y : ℝ) / l := by
    rw [le_div_iff₀ hl']
    exact_mod_cast h.le
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem mass_slope (y : Site R R) {l : ℕ} (hl : 0 < l) (e : Bond R) :
    |massMoveCutoff y l e.1 - massMoveCutoff y l e.tip| ≤ 1 / (l : ℝ) := by
  obtain ⟨h1, h2⟩ := JoinCutoff.radius_step y e.1 e.2
  simp only [JoinCutoff.radius_eq_maxDist] at h1 h2
  change siteMaxDist e.tip y ≤ siteMaxDist e.1 y + 1 at h1
  change siteMaxDist e.1 y ≤ siteMaxDist e.tip y + 1 at h2
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1' : (siteMaxDist e.tip y : ℝ) ≤ siteMaxDist e.1 y + 1 := by exact_mod_cast h1
  have h2' : (siteMaxDist e.1 y : ℝ) ≤ siteMaxDist e.tip y + 1 := by exact_mod_cast h2
  have hd : |(2 - (siteMaxDist e.1 y : ℝ) / l) - (2 - (siteMaxDist e.tip y : ℝ) / l)| ≤
      1 / l := by
    rw [show (2 - (siteMaxDist e.1 y : ℝ) / l) - (2 - (siteMaxDist e.tip y : ℝ) / l) =
      ((siteMaxDist e.tip y : ℝ) - siteMaxDist e.1 y) / l by ring, abs_div, abs_of_pos hl']
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hl'.le
  unfold massMoveCutoff
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (by positivity) hd

/-- A bond with a moved end lies in the square of radius one more. -/
theorem bond_in_square {η : Site R R → ℝ} {y : Site R R} {r : ℕ}
    (h0 : ∀ x ∉ ball y r, η x = 0) (e : Bond R) (h : ¬ (η e.1 = 0 ∧ η e.tip = 0)) :
    e.1 ∈ ball y (r + 1) ∧ e.tip ∈ ball y (r + 1) := by
  refine bond_endpoints_ball y e ?_
  by_contra hh
  rw [not_or] at hh
  exact h ⟨h0 _ hh.1, h0 _ hh.2⟩

/-! ### Chords and weighted energies -/

variable [NeZero R]

omit [NeZero R] in
theorem chord_nonneg' (q : Config (Site R R) n) (e : Bond R) : 0 ≤ chord q e := norm_nonneg _

theorem chord_pow_le_energy (rate : ℝ) (q : Config (Site R R) n) (e : Bond R) :
    chord q e ^ p ≤ weightedEnergy rate q e.1 := by
  have h : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun e' : Bond R => Real.exp (-rate * bondDistance e.1 e') * chord q e' ^ p)
    (fun e' _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (chord_nonneg' q e') _))
    (Finset.mem_univ e)
  simpa [h, weightedEnergy] using hs

theorem energy_le_cut (rate : ℝ) (q : Config (Site R R) n) (x : Site R R) :
    weightedEnergy rate q x ≤ Ecut rate q :=
  le_ciSup (Finite.bddAbove_range fun x => weightedEnergy rate q x) x

/-- Below the running bound every chord is as small as wished. -/
theorem chord_lt_of_cut {rate T c : ℝ} {q : Config (Site R R) n} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT : 6 * T < c ^ 3) (h : Ecut rate q ≤ 6 * T) (e : Bond R) : chord q e < c := by
  by_contra hh
  rw [not_lt] at hh
  have h1 : c ^ (3 : ℝ) ≤ c ^ p :=
    Real.rpow_le_rpow_of_exponent_ge hc hc1 (by norm_num [p])
  have h2 : c ^ p ≤ chord q e ^ p :=
    Real.rpow_le_rpow hc.le hh (by norm_num [p])
  have h3 := (chord_pow_le_energy rate q e).trans ((energy_le_cut rate q e.1).trans h)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  linarith

theorem square_le_energy {rate : ℝ} (hr : 0 ≤ rate) (q : Config (Site R R) n)
    (y : Site R R) (l : ℕ) :
    squarePower q y l ≤ Real.exp (rate * (2 * l)) * weightedEnergy rate q y := by
  unfold squarePower weightedEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have h0 : 0 ≤ chord q e ^ p := Real.rpow_nonneg (chord_nonneg' q e) _
  split
  · rename_i h
    have hd : bondDistance y e ≤ 2 * l := (min_le_left _ _).trans (dist_le_of_mem_ball h.1)
    have hd' : (bondDistance y e : ℝ) ≤ 2 * l := by exact_mod_cast hd
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left h0 (Real.one_le_exp ?_)
    nlinarith [mul_le_mul_of_nonneg_left hd' hr]
  · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) h0)

theorem squarePower_nonneg' (q : Config (Site R R) n) (y : Site R R) (l : ℕ) :
    0 ≤ squarePower q y l := by
  unfold squarePower
  refine Finset.sum_nonneg fun e _ => ?_
  split
  · exact Real.rpow_nonneg (chord_nonneg' q e) _
  · exact le_rfl

theorem squarePower_mono (q : Config (Site R R) n) (y : Site R R) {r s : ℕ} (h : r ≤ s) :
    squarePower q y r ≤ squarePower q y s := by
  unfold squarePower
  refine Finset.sum_le_sum fun e _ => ?_
  split
  · rename_i h'
    rw [ite_eq_left ⟨ball_subset y h h'.1, ball_subset y h h'.2⟩]
  · split
    · exact Real.rpow_nonneg (chord_nonneg' q e) _
    · exact le_rfl

/-! ### The sum of the bond sizes -/

omit [NeZero R] in
private theorem add_rpow_le_six {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (5 / 2 : ℝ) ≤ 6 * (a ^ (5 / 2 : ℝ) + b ^ (5 / 2 : ℝ)) := by
  have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := by
    rw [rpow_five_halves (by norm_num)]
    have : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h1 : (a + b) ^ (5 / 2 : ℝ) ≤ (2 * max a b) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b])
      (by norm_num)
  rw [Real.mul_rpow (by norm_num) hm] at h1
  have h3 : max a b ^ (5 / 2 : ℝ) ≤ a ^ (5 / 2 : ℝ) + b ^ (5 / 2 : ℝ) := by
    have hA := Real.rpow_nonneg ha (5 / 2 : ℝ)
    have hB := Real.rpow_nonneg hb (5 / 2 : ℝ)
    rcases max_choice a b with h | h <;> rw [h] <;> linarith
  exact h1.trans (mul_le_mul h2 h3 (Real.rpow_nonneg hm _) (by norm_num))

/-- The sizes of the bonds are controlled on the bonds of a square. -/
theorem sum_size_le {η : Site R R → ℝ} {y : Site R R} {r : ℕ} (h0 : ∀ x ∉ ball y r, η x = 0)
    (q : Config (Site R R) n) {s : ℝ} (hs : 0 ≤ s) (hslope : ∀ e : Bond R, |η e.1 - η e.tip| ≤ s)
    (hR : 2 * (r + 1) + 1 ≤ R) :
    ∑ e : Bond R, bondSize (η e.1) (η e.tip) (q e.1) (q e.tip) ^ (5 / 2 : ℝ) ≤
      6 * (squarePower q y (r + 1) + 2 * (2 * (r + 1) + 1) ^ 2 * s ^ (5 / 2 : ℝ)) := by
  classical
  set S := Finset.univ.filter fun e : Bond R => e.1 ∈ ball y (r + 1) ∧ e.tip ∈ ball y (r + 1)
    with hS
  have hterm (e : Bond R) : bondSize (η e.1) (η e.tip) (q e.1) (q e.tip) ^ (5 / 2 : ℝ) ≤
      if e.1 ∈ ball y (r + 1) ∧ e.tip ∈ ball y (r + 1) then
        6 * (chord q e ^ p + s ^ (5 / 2 : ℝ)) else 0 := by
    unfold bondSize
    by_cases h : η e.1 = 0 ∧ η e.tip = 0
    · rw [ite_eq_left h, Real.zero_rpow (by norm_num)]
      split
      · have := Real.rpow_nonneg (chord_nonneg' q e) p
        have := Real.rpow_nonneg hs (5 / 2 : ℝ)
        positivity
      · exact le_rfl
    · rw [ite_eq_right h, ite_eq_left (bond_in_square h0 e h)]
      refine (add_rpow_le_six (norm_nonneg _) (abs_nonneg _)).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
      · exact le_rfl
      · exact Real.rpow_le_rpow (abs_nonneg _) (hslope e) (by norm_num)
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [← Finset.sum_filter, ← hS, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ e ∈ S, chord q e ^ p = squarePower q y (r + 1) := by
    unfold squarePower
    exact Finset.sum_filter _ _
  have h2 : (S.card : ℝ) ≤ 2 * (2 * (r + 1) + 1) ^ 2 := by
    exact_mod_cast square_bonds_card y hR
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs (5 / 2 : ℝ))
  linarith

end SigmaModel.CompactRegularFlowTests
