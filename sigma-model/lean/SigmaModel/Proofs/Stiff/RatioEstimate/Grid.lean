module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# The compact grid without a remainder, for `ReferenceRatioEstimate`

P2:L2995--L2999. On a grid with `fine = L * coarse` the observation matrix of the cut grid
is the periodised average of the ordinary grid of Paper 1.
-/

public section

open scoped Matrix

namespace SigmaModel.ReferenceRatioEstimate

open Compact

variable {φ : ℝ → ℝ} {L : ℕ}

private theorem mat_apply (hL : 0 < L) (x : Lattice) (μ : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ x) μ = (L : ℤ) * x μ ∧
      (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  constructor
  · fin_cases μ <;>
      simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs (i : Fin 2) : (ordinaryGrid φ L).slope x i + (L : ℤ) ^ 2 = L * (2 * x i + 1) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases i
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ) ^ 2 = _
      rw [a]
      simp [ordinaryGrid]
      ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ) ^ 2 = _
      rw [b]
      simp [ordinaryGrid]
      ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
  rw [hs, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring, Int.mul_ediv_mul_of_pos _ _ hL',
    ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem coord_apply (hL : 0 < L) (x : Lattice) (μ : Fin 2) :
    (ordinaryGrid φ L).coord x μ = ((x μ : ℝ) - ((L : ℝ) - 1) / 2) / L := by
  have hs : (ordinaryGrid φ L).slope x μ = L * (2 * x μ - (L - 1)) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · change (ordinaryGrid φ L).slope x 0 = _
      rw [a]
      simp [ordinaryGrid]
    · change (ordinaryGrid φ L).slope x 1 = _
      rw [b]
      simp [ordinaryGrid]
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [StepGrid.coord, hs, show (ordinaryGrid φ L).side = L from rfl]
  push_cast
  field_simp

private theorem site_iff {w n : ℕ} [NeZero w] [NeZero n] (hn : n = L * w) (hL : 0 < L)
    (y : ZMod w) (x : ZMod n) {k : ℤ} (hk : 0 ≤ k) (hkL : k < L) :
    (((L : ℤ) * y.valMinAbs + k : ℤ) : ZMod n) = x ↔
      x.val / L = y.val ∧ k = (x.val % L : ℕ) := by
  have hshift : (((L : ℤ) * y.valMinAbs + k : ℤ) : ZMod n) =
      (((L : ℤ) * y.val + k : ℤ) : ZMod n) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h : (w : ℤ) ∣ (y.val : ℤ) - y.valMinAbs := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    have h' := mul_dvd_mul_left (L : ℤ) h
    rw [hn, Nat.cast_mul]
    exact h'.trans (dvd_of_eq (by ring))
  lift k to ℕ using hk
  have hkL' : k < L := by exact_mod_cast hkL
  have hlt : L * y.val + k < n := by
    have h1 := Nat.mul_le_mul_left L (Nat.succ_le_of_lt (ZMod.val_lt y))
    rw [Nat.mul_succ] at h1
    omega
  have hcast : (((L : ℤ) * y.val + (k : ℤ) : ℤ) : ZMod n) = ((L * y.val + k : ℕ) : ZMod n) := by
    simp
  rw [hshift, hcast]
  constructor
  · intro h
    have hv : x.val = L * y.val + k := by rw [← h, ZMod.val_natCast_of_lt hlt]
    rw [hv, Nat.mul_add_div hL, Nat.div_eq_of_lt hkL', Nat.mul_add_mod,
      Nat.mod_eq_of_lt hkL']
    simp
  · rintro ⟨h1, h2⟩
    have h2' : k = x.val % L := by exact_mod_cast h2
    have hv : L * y.val + k = x.val := by rw [← h1, h2', Nat.div_add_mod]
    rw [hv, ZMod.natCast_zmod_val]

/-- The quotient of a side `L * w` by blocks of side `L`, with the side given by an equation. -/
theorem isCoarse_of_side [NeZero L] {n w : ℕ} (hn : n = L * w) :
    (Periods.square n n).IsCoarse (ordinaryGrid φ L) (Periods.square w w) := by
  subst hn
  exact ObsFold.square_coarse φ L w

private theorem ordinary_mem {q : StepGrid} (hq : q = ordinaryGrid φ L) (hlaw : q.IsLawful)
    (hL : 0 < L) (k : Lattice) : k ∈ q.block ↔ ∀ μ, 0 ≤ k μ ∧ k μ < (L : ℤ) := by
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL
  rw [ObsFold.mem_block hlaw, funext_iff]
  refine forall_congr' fun μ => ?_
  rw [hq, (mat_apply hL k μ).2, Pi.zero_apply]
  constructor
  · intro h
    have h1 := Int.emod_add_mul_ediv (k μ) L
    rw [h, mul_zero, add_zero] at h1
    rw [← h1]
    exact ⟨Int.emod_nonneg _ hLz.ne', Int.emod_lt_of_pos _ hLz⟩
  · exact fun h => Int.ediv_eq_zero_of_lt h.1 h.2

private theorem ordinary_site {q : StepGrid} (hq : q = ordinaryGrid φ L) {n w : ℕ} [NeZero n]
    [NeZero w] (hn : n = L * w) (hL : 0 < L) (Y : Site w w) (x : Site n n) (k : Lattice)
    (hk : ∀ μ, 0 ≤ k μ ∧ k μ < (L : ℤ)) :
    (Periods.square n n).siteOf q (Periods.square w w) Y k = x ↔
      (x.1.val / L = Y.1.val ∧ x.2.val / L = Y.2.val) ∧
        k = ![((x.1.val % L : ℕ) : ℤ), ((x.2.val % L : ℕ) : ℤ)] := by
  have h1 := site_iff hn hL Y.1 x.1 (hk 0).1 (hk 0).2
  have h2 := site_iff hn hL Y.2 x.2 (hk 1).1 (hk 1).2
  have hv (μ : Fin 2) : (q.mat *ᵥ (Periods.square w w).lift Y + k) μ =
      (L : ℤ) * (Periods.square w w).lift Y μ + k μ := by
    rw [Pi.add_apply, hq, (mat_apply hL _ μ).1]
  have he : (Periods.square n n).siteOf q (Periods.square w w) Y k =
      ((((L : ℤ) * Y.1.valMinAbs + k 0 : ℤ) : ZMod n),
        (((L : ℤ) * Y.2.valMinAbs + k 1 : ℤ) : ZMod n)) := by
    change (((q.mat *ᵥ (Periods.square w w).lift Y + k) 0 : ZMod n),
      ((q.mat *ᵥ (Periods.square w w).lift Y + k) 1 : ZMod n)) = _
    rw [hv, hv]
    rfl
  have hk₀ : k = ![((x.1.val % L : ℕ) : ℤ), ((x.2.val % L : ℕ) : ℤ)] ↔
      k 0 = (x.1.val % L : ℕ) ∧ k 1 = (x.2.val % L : ℕ) := by
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  rw [he, Prod.ext_iff]
  dsimp only
  rw [h1, h2, hk₀]
  tauto

private theorem average_entry {q : StepGrid} (hq : q = ordinaryGrid φ L) (hlaw : q.IsLawful)
    {n w : ℕ} [NeZero n] [NeZero w] (hn : n = L * w) (hL : 0 < L) (Y : Site w w)
    (x : Site n n) :
    driftAverageMatrix q (Periods.square n n) (Periods.square w w) Y x =
      if x.1.val / L = Y.1.val ∧ x.2.val / L = Y.2.val then
        q.weight ![((x.1.val % L : ℕ) : ℤ), ((x.2.val % L : ℕ) : ℤ)] else 0 := by
  have hk₀ : ![((x.1.val % L : ℕ) : ℤ), ((x.2.val % L : ℕ) : ℤ)] ∈ q.block := by
    rw [ordinary_mem hq hlaw hL]
    intro μ
    have h1 := Nat.mod_lt x.1.val hL
    have h2 := Nat.mod_lt x.2.val hL
    fin_cases μ
    · change 0 ≤ ((x.1.val % L : ℕ) : ℤ) ∧ ((x.1.val % L : ℕ) : ℤ) < L
      omega
    · change 0 ≤ ((x.2.val % L : ℕ) : ℤ) ∧ ((x.2.val % L : ℕ) : ℤ) < L
      omega
  have hsite (k : Lattice) (hk : k ∈ q.block) :=
    ordinary_site hq hn hL Y x k ((ordinary_mem hq hlaw hL k).1 hk)
  unfold driftAverageMatrix
  rw [Finset.sum_eq_single ![((x.1.val % L : ℕ) : ℤ), ((x.2.val % L : ℕ) : ℤ)]]
  · exact if_congr ((hsite _ hk₀).trans (and_iff_left rfl)) rfl rfl
  · intro k hk hne
    exact ite_eq_right fun h => hne ((hsite k hk).1 h).2
  · exact fun h => absurd hk₀ h

/-- Rows of the periodised average have unit mass. -/
theorem average_row_sum {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] {q : StepGrid} {A : ℕ → ℝ} (hq : q.IsRegular A) (P : Periods X)
    (P' : Periods Y) (y : Y) : ∑ x, driftAverageMatrix q P P' y x = 1 := by
  unfold driftAverageMatrix
  rw [Finset.sum_comm]
  have h (k : Lattice) : (∑ x, if P.siteOf q P' y k = x then q.weight k else 0) =
      q.weight k := by
    rw [Finset.sum_ite_eq]
    exact ite_eq_left (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun k _ => h k]
  unfold StepGrid.weight
  rw [← Finset.sum_div]
  exact div_self hq.mass_pos.ne'

private theorem raw_eq (g : Grid) (hL : 0 < g.L) (hfine : g.fine = g.L * g.coarse)
    {q : StepGrid} (hq : q = ordinaryGrid φ g.L) {A : ℕ → ℝ} (hreg : q.IsRegular A)
    (Y : g.Y) (x : g.X) :
    g.raw φ Y x = (∑ z ∈ q.block, q.rawWeight z) *
      driftAverageMatrix q (Periods.square g.fine g.fine)
        (Periods.square g.coarse g.coarse) Y x := by
    have hrem : g.remainder = 0 := by rw [Grid.remainder]; omega
    have hN : (∑ z ∈ q.block, q.rawWeight z) ≠ 0 := hreg.mass_pos.ne'
    let k₀ : Lattice := ![((x.1.val % g.L : ℕ) : ℤ), ((x.2.val % g.L : ℕ) : ℤ)]
    have haxis (a : ZMod g.fine) (y : ZMod g.coarse) :
        ((axisIndex g.L g.remainder a.val : ℕ) : ZMod g.coarse) = y ↔ a.val / g.L = y.val := by
      have hlt : a.val / g.L < g.coarse :=
        Nat.div_lt_of_lt_mul (hfine ▸ ZMod.val_lt a)
      have hax : axisIndex g.L g.remainder a.val = a.val / g.L := by
        simp [axisIndex, hrem]
      rw [hax]
      constructor
      · intro h
        rw [← h, ZMod.val_natCast_of_lt hlt]
      · intro h
        rw [h, ZMod.natCast_zmod_val]
    have hidx : g.index x = Y ↔ x.1.val / g.L = Y.1.val ∧ x.2.val / g.L = Y.2.val := by
      rw [Grid.index, Prod.ext_iff, haxis, haxis]
    rw [average_entry hq hreg.lawful hfine hL, Grid.raw]
    refine (if_congr hidx rfl rfl).trans ?_
    split_ifs with h
    · have hk₀ : k₀ ∈ q.block := by
        rw [ordinary_mem hq hreg.lawful hL]
        intro μ
        have h1 := Nat.mod_lt x.1.val hL
        have h2 := Nat.mod_lt x.2.val hL
        fin_cases μ
        · change 0 ≤ ((x.1.val % g.L : ℕ) : ℤ) ∧ ((x.1.val % g.L : ℕ) : ℤ) < g.L
          omega
        · change 0 ≤ ((x.2.val % g.L : ℕ) : ℤ) ∧ ((x.2.val % g.L : ℕ) : ℤ) < g.L
          omega
      have hcoord (a y : ℕ) (hay : a / g.L = y) (μ : Fin 2)
          (hμ : k₀ μ = ((a % g.L : ℕ) : ℤ)) : g.coord y a = q.coord k₀ μ := by
        have hstart : axisStart g.L g.remainder y = g.L * y := by simp [axisStart, hrem]
        have hwidth : g.width y = g.L := by simp [Grid.width, hrem]
        rw [Grid.coord, hstart, hwidth, hq, coord_apply hL, hμ, Int.cast_natCast]
        have hdec : (a : ℝ) = (g.L : ℝ) * y + ((a % g.L : ℕ) : ℝ) := by
          exact_mod_cast (hay ▸ (Nat.div_add_mod a g.L).symm)
        rw [hdec, Nat.cast_mul]
        ring
      have hidx0 : q.index k₀ = 0 := (ObsFold.mem_block hreg.lawful k₀).1 hk₀
      have hbump : q.bump = φ := by rw [hq]; rfl
      have hw : q.rawWeight k₀ = φ (q.coord k₀ 0) * φ (q.coord k₀ 1) := by
        rw [StepGrid.rawWeight, ite_eq_left hidx0, hbump]
      rw [hcoord x.1.val Y.1.val h.1 0 rfl, hcoord x.2.val Y.2.val h.2 1 rfl, ← hw,
        StepGrid.weight]
      exact (mul_div_cancel₀ _ hN).symm
    · rw [mul_zero]

/-- The observation matrix of a grid without a remainder is the periodised ordinary average. -/
theorem grid_Q_eq (g : Grid) (hL : 0 < g.L) (hfine : g.fine = g.L * g.coarse) {A : ℕ → ℝ}
    (hreg : (ordinaryGrid φ g.L).IsRegular A) :
    g.Q φ = driftAverageMatrix (ordinaryGrid φ g.L) (Periods.square g.fine g.fine)
      (Periods.square g.coarse g.coarse) := by
  generalize hq : ordinaryGrid φ g.L = q at hreg ⊢
  have hraw := raw_eq g hL hfine hq.symm hreg
  have hN : (∑ z ∈ q.block, q.rawWeight z) ≠ 0 := hreg.mass_pos.ne'
  funext Y x
  change g.raw φ Y x / ∑ z, g.raw φ Y z = _
  rw [hraw Y x, Finset.sum_congr rfl fun z _ => hraw Y z, ← Finset.mul_sum,
    average_row_sum hreg, mul_one, mul_div_cancel_left₀ _ hN]

end SigmaModel.ReferenceRatioEstimate
