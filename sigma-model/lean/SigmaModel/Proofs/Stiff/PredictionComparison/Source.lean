module

public import SigmaModel.Proofs.Stiff.PredictionComparison.Weights
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Pred.Prediction.Average
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The source of the changed-interval equation, for `GridPredictionComparison`
P2:L2918–2927. The equal partition aligned at the block `Y` is the regular partition of
`gbar` translated to the actual lower-left corner of `Y`. The two partitions differ only at
blocks separated from `Y` by a long interval, so the source of the equation for the change of
the column is of size `L⁻³` and decays from the cuts. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff

/-- The translation which carries the block `Y` of the regular partition to the block `Y`
of the cut partition. -/
@[expose] def shiftOf (g : Grid) (Y : Lattice) : Lattice := blockStart g Y - g.L • Y

/-- The averaging weights of the equal partition aligned at `Y`. -/
@[expose] noncomputable def alignedQ (g gbar : Grid) (φ : ℝ → ℝ) (Y X z : Lattice) : ℝ :=
  gbar.liftQ φ X (z - shiftOf g Y)

/-- The source of the equation for the change of the column, P2:L2924. -/
@[expose] noncomputable def source (g gbar : Grid) (φ : ℝ → ℝ) (Y : Lattice)
    (v : Lattice → ℝ) (x : Lattice) : ℝ :=
  g.liftQ φ Y x - alignedQ g gbar φ Y Y x -
    (g.liftQ φ (g.liftIndex x) x * (∑' z, g.liftQ φ (g.liftIndex x) z * v z) -
      alignedQ g gbar φ Y (gbar.liftIndex (x - shiftOf g Y)) x *
        ∑' z, alignedQ g gbar φ Y (gbar.liftIndex (x - shiftOf g Y)) z * v z)

/-- The site `z` lies where the block `X` of either partition can be. -/
private def Near (g : Grid) (Y X z : Lattice) : Prop :=
  ∀ j, |z j - start g (Y j) - g.L * (X j - Y j)| ≤ |X j - Y j| + g.L + 1

variable {φ : ℝ → ℝ} {g gbar : Grid}

private theorem shift_apply (hg : g.Legal) (Y : Lattice) (j : Fin 2) :
    shiftOf g Y j = start g (Y j) - g.L * Y j := by
  rw [shiftOf, Pi.sub_apply, blockStart_apply g hg, Pi.smul_apply, nsmul_eq_mul]

private theorem near_left (hg : g.Legal) (Y X z : Lattice) (h : g.liftIndex z = X) :
    Near g Y X z := by
  intro j
  have hm := liftAxis_mem g hg (z j)
  rw [show g.liftAxis (z j) = X j from congrFun h j] at hm
  have hw := wid_le g (X j)
  have hd := abs_le.1 (longCount_dist g hg (X j) (Y j))
  have e : z j - start g (Y j) - g.L * (X j - Y j) =
      (z j - start g (X j)) + (longCount g (X j) - longCount g (Y j)) := by
    unfold start; ring
  rw [e]
  exact abs_le.2 ⟨by omega, by omega⟩

private theorem gbar_index (hbar : gbar.Legal) (hL : gbar.L = g.L) (hr : gbar.remainder = 0)
    (x : Lattice) (j : Fin 2) : gbar.liftIndex x j = x j / (g.L : ℤ) := by
  rw [← hL]
  exact liftAxis_regular gbar hbar hr (x j)

private theorem aligned_mem (hg : g.Legal) (hbar : gbar.Legal) (hL : gbar.L = g.L)
    (hr : gbar.remainder = 0) (Y X z : Lattice)
    (h : gbar.liftIndex (z - shiftOf g Y) = X) (j : Fin 2) :
    0 ≤ z j - start g (Y j) - g.L * (X j - Y j) ∧
      z j - start g (Y j) - g.L * (X j - Y j) < g.L := by
  have hm := liftAxis_mem gbar hbar ((z - shiftOf g Y) j)
  have he : gbar.liftAxis ((z - shiftOf g Y) j) = X j := congrFun h j
  obtain ⟨h₁, h₂⟩ := start_regular gbar hr (X j)
  rw [he, h₁, h₂, hL, Pi.sub_apply, shift_apply hg] at hm
  rw [mul_sub]
  omega

private theorem near_right (hg : g.Legal) (hbar : gbar.Legal) (hL : gbar.L = g.L)
    (hr : gbar.remainder = 0) (Y X z : Lattice) (h : gbar.liftIndex (z - shiftOf g Y) = X) :
    Near g Y X z := by
  intro j
  have hm := aligned_mem hg hbar hL hr Y X z h j
  have := abs_nonneg (X j - Y j)
  exact abs_le.2 ⟨by omega, by omega⟩

/-- The two distances which a near site controls. -/
private theorem near_bounds (hg : g.Legal) (hL : 2 ≤ g.L) (Y X z : Lattice)
    (h : Near g Y X z) :
    (stepNorm (z - blockStart g Y) : ℝ) ≤ 2 * g.L * (stepNorm (X - Y) + 2) ∧
      (stepNorm (X - Y) : ℝ) / 2 - 5 ≤
        stepNorm (fun j => (z j - blockStart g Y j) / (g.L : ℤ)) := by
  have hL0 : (0 : ℤ) < g.L := by omega
  have hl : (stepNorm (X - Y) : ℤ) = |X 0 - Y 0| + |X 1 - Y 1| := by
    simp [stepNorm]
  have hz : (stepNorm (z - blockStart g Y) : ℤ) =
      |z 0 - start g (Y 0)| + |z 1 - start g (Y 1)| := by
    simp [stepNorm, blockStart_apply g hg]
  have hq : (stepNorm (fun j => (z j - blockStart g Y j) / (g.L : ℤ)) : ℤ) =
      |(z 0 - start g (Y 0)) / (g.L : ℤ)| + |(z 1 - start g (Y 1)) / (g.L : ℤ)| := by
    simp [stepNorm, blockStart_apply g hg]
  have hmul (d : ℤ) : |(g.L : ℤ) * d| = g.L * |d| := by rw [abs_mul, abs_of_pos hL0]
  have hup (j : Fin 2) : |z j - start g (Y j)| ≤ (g.L + 1) * |X j - Y j| + g.L + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (z j - start g (Y j)) (g.L * (X j - Y j))
    rw [hmul] at h1
    have h2 := h j
    linarith
  have hlow (j : Fin 2) : (g.L - 1) * |X j - Y j| - g.L - 1 ≤ |z j - start g (Y j)| := by
    have h1 := abs_sub_abs_le_abs_sub (g.L * (X j - Y j)) (z j - start g (Y j))
    rw [hmul, abs_sub_comm (g.L * (X j - Y j))] at h1
    have h2 := h j
    linarith
  have hfloor (t : ℤ) : |t| ≤ g.L * |t / (g.L : ℤ)| + g.L := by
    have h1 := Int.emod_nonneg t hL0.ne'
    have h2 := Int.emod_lt_of_pos t hL0
    have h3 := Int.mul_ediv_add_emod t (g.L : ℤ)
    have h4 := abs_add_le ((g.L : ℤ) * (t / (g.L : ℤ))) (t % (g.L : ℤ))
    rw [h3, hmul, abs_of_nonneg h1] at h4
    omega
  constructor
  · have hh : (stepNorm (z - blockStart g Y) : ℤ) ≤
        2 * g.L * (stepNorm (X - Y) + 2) := by
      rw [hz, hl]
      have h0 := hup 0
      have h1 := hup 1
      have hp : 0 ≤ ((g.L : ℤ) - 1) * (|X 0 - Y 0| + |X 1 - Y 1|) :=
        mul_nonneg (by omega) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith
    exact_mod_cast hh
  · set l := stepNorm (X - Y)
    set q := stepNorm (fun j => (z j - blockStart g Y j) / (g.L : ℤ))
    have hh : (l : ℤ) ≤ 2 * q + 10 := by
      by_contra! hn
      have h0 := (hlow 0).trans (hfloor _)
      have h1 := (hlow 1).trans (hfloor _)
      have hs : ((g.L : ℤ) - 1) * l ≤ g.L * q + 4 * g.L + 2 := by
        rw [hl, hq]
        linarith
      have h2 := mul_le_mul_of_nonneg_left (show 2 * (q : ℤ) + 11 ≤ l by omega)
        (show (0 : ℤ) ≤ (g.L : ℤ) - 1 by omega)
      have h3 := mul_nonneg (show (0 : ℤ) ≤ (g.L : ℤ) - 2 by omega)
        (show (0 : ℤ) ≤ q by positivity)
      nlinarith
    have hh' : (l : ℝ) ≤ 2 * q + 10 := by exact_mod_cast hh
    linarith

/-- A rectangle of sites with lower-left corner `(s, t)`. -/
private def rect (s t : ℤ) (m n : ℕ) : Finset Lattice :=
  (Finset.range m ×ˢ Finset.range n).image fun k => ![s + k.1, t + k.2]

private theorem mem_rect (s t : ℤ) (m n : ℕ) (z : Lattice) (h₀ : s ≤ z 0)
    (h₀' : z 0 < s + m) (h₁ : t ≤ z 1) (h₁' : z 1 < t + n) : z ∈ rect s t m n := by
  refine Finset.mem_image.2 ⟨((z 0 - s).toNat, (z 1 - t).toNat), ?_, ?_⟩
  · exact Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  · have e₀ : s + ((z 0 - s).toNat : ℤ) = z 0 := by omega
    have e₁ : t + ((z 1 - t).toNat : ℤ) = z 1 := by omega
    change ![s + ((z 0 - s).toNat : ℤ), t + ((z 1 - t).toNat : ℤ)] = z
    rw [e₀, e₁]
    funext j
    fin_cases j <;> rfl

private theorem card_rect (s t : ℤ) (m n : ℕ) : (rect s t m n).card ≤ m * n := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- The finite set carrying both weights of the block `X`. -/
private theorem carrier (hg : g.Legal) (hbar : gbar.Legal) (hL : gbar.L = g.L)
    (hr : gbar.remainder = 0) (hL1 : 1 ≤ g.L) (Y X : Lattice) :
    ∃ U : Finset Lattice, (U.card : ℝ) ≤ 8 * (g.L : ℝ) ^ 2 ∧
      (∀ z ∉ U, g.liftQ φ X z = 0 ∧ alignedQ g gbar φ Y X z = 0) ∧
      ∀ z ∈ U, Near g Y X z := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Lattice,
      A = (rect (start g (X 0)) (start g (X 1)) (wid g (X 0)) (wid g (X 1))).filter
        fun z => g.liftIndex z = X := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset Lattice,
      B = (rect (start g (Y 0) + g.L * (X 0 - Y 0)) (start g (Y 1) + g.L * (X 1 - Y 1))
        g.L g.L).filter fun z => gbar.liftIndex (z - shiftOf g Y) = X := ⟨_, rfl⟩
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · have hAc : A.card ≤ (g.L + 1) * (g.L + 1) := by
      rw [hA]
      exact (Finset.card_filter_le _ _).trans
        ((card_rect _ _ _ _).trans (Nat.mul_le_mul (wid_le g _) (wid_le g _)))
    have hBc : B.card ≤ g.L * g.L := by
      rw [hB]
      exact (Finset.card_filter_le _ _).trans (card_rect _ _ _ _)
    have h : (A ∪ B).card ≤ 8 * g.L ^ 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      nlinarith
    exact_mod_cast h
  · intro z hz
    constructor
    · apply SigmaModel.Pred.Prediction.liftQ_eq_zero
      intro h
      apply hz
      apply Finset.mem_union_left
      rw [hA]
      refine Finset.mem_filter.2 ⟨?_, h⟩
      have hm (j : Fin 2) : start g (X j) ≤ z j ∧ z j < start g (X j) + wid g (X j) := by
        have hh := liftAxis_mem g hg (z j)
        rwa [show g.liftAxis (z j) = X j from congrFun h j] at hh
      exact mem_rect _ _ _ _ z (hm 0).1 (hm 0).2 (hm 1).1 (hm 1).2
    · apply SigmaModel.Pred.Prediction.liftQ_eq_zero
      intro h
      apply hz
      apply Finset.mem_union_right
      rw [hB]
      refine Finset.mem_filter.2 ⟨?_, h⟩
      have h0 := aligned_mem hg hbar hL hr Y X z h 0
      have h1 := aligned_mem hg hbar hL hr Y X z h 1
      exact mem_rect _ _ _ _ z (by omega) (by omega) (by omega) (by omega)
  · intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · rw [hA] at h
      exact near_left hg Y X z (Finset.mem_filter.1 h).2
    · rw [hB] at h
      exact near_right hg hbar hL hr Y X z (Finset.mem_filter.1 h).2

private theorem aligned_eq (hφ : IsBump φ) (hg : g.Legal) (hbar : gbar.Legal)
    (hL : gbar.L = g.L) (hr : gbar.remainder = 0) (Y X z : Lattice) :
    alignedQ g gbar φ Y X z =
      bw φ g.L (z 0 - start g (Y 0) - g.L * (X 0 - Y 0)) *
        bw φ g.L (z 1 - start g (Y 1) - g.L * (X 1 - Y 1)) := by
  have he (j : Fin 2) : (z - shiftOf g Y) j - start gbar (X j) =
      z j - start g (Y j) - g.L * (X j - Y j) := by
    rw [Pi.sub_apply, shift_apply hg, (start_regular gbar hr (X j)).1, hL]
    ring
  unfold alignedQ
  rw [liftQ_eq gbar hbar hφ, (start_regular gbar hr (X 0)).2,
    (start_regular gbar hr (X 1)).2, he, he, hL]

/-- The change of the weights of one block, P2:L2920. -/
private theorem weight_change (hφ : IsBump φ) {K : ℝ} (hK : 0 < K)
    (hbw : ∀ L w : ℕ, 80 ≤ L → L ≤ w → w ≤ L + 1 →
      (∀ k, 0 ≤ bw φ w k ∧ bw φ w k ≤ K / L) ∧
      ∀ (k k' : ℤ) (l : ℕ), |k - k'| ≤ l →
        |bw φ w k - bw φ L k'| ≤ K * (1 + l) / (L : ℝ) ^ 2)
    (hg : g.Legal) (hbar : gbar.Legal) (hL : gbar.L = g.L) (hr : gbar.remainder = 0)
    (hL80 : 80 ≤ g.L) (Y X z : Lattice) :
    g.liftQ φ X z ≤ K ^ 2 / (g.L : ℝ) ^ 2 ∧
      |g.liftQ φ X z - alignedQ g gbar φ Y X z| ≤
        2 * K ^ 2 * (1 + stepNorm (X - Y)) / (g.L : ℝ) ^ 3 := by
  set l := stepNorm (X - Y) with hl
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hW (j : Fin 2) := hbw g.L (wid g (X j)) hL80 (le_wid g _) (wid_le g _)
  have hS := hbw g.L g.L hL80 le_rfl (by omega)
  have hdist (j : Fin 2) : |(z j - start g (X j)) -
      (z j - start g (Y j) - g.L * (X j - Y j))| ≤ (l : ℤ) := by
    have e : (z j - start g (X j)) - (z j - start g (Y j) - g.L * (X j - Y j)) =
        longCount g (Y j) - longCount g (X j) := by
      unfold start; ring
    rw [e]
    refine (longCount_dist g hg _ _).trans ?_
    rw [hl, abs_sub_comm]
    fin_cases j <;> simp [stepNorm]
  rw [liftQ_eq g hg hφ, aligned_eq hφ hg hbar hL hr]
  constructor
  · rw [pow_two, pow_two, ← div_mul_div_comm]
    exact mul_le_mul ((hW 0).1 _).2 ((hW 1).1 _).2 ((hW 1).1 _).1 (by positivity)
  · have d₀ := (hW 0).2 _ _ l (hdist 0)
    have d₁ := (hW 1).2 _ _ l (hdist 1)
    have b₁ := (hW 1).1 (z 1 - start g (X 1))
    have b₀ := hS.1 (z 0 - start g (Y 0) - g.L * (X 0 - Y 0))
    set p₀ := bw φ (wid g (X 0)) (z 0 - start g (X 0))
    set p₁ := bw φ (wid g (X 1)) (z 1 - start g (X 1))
    set r₀ := bw φ g.L (z 0 - start g (Y 0) - g.L * (X 0 - Y 0))
    set r₁ := bw φ g.L (z 1 - start g (Y 1) - g.L * (X 1 - Y 1))
    have e : p₀ * p₁ - r₀ * r₁ = (p₀ - r₀) * p₁ + r₀ * (p₁ - r₁) := by ring
    have h₀ : |(p₀ - r₀) * p₁| ≤ K * (1 + l) / (g.L : ℝ) ^ 2 * (K / g.L) := by
      rw [abs_mul, abs_of_nonneg b₁.1]
      exact mul_le_mul d₀ b₁.2 b₁.1 (by positivity)
    have h₁ : |r₀ * (p₁ - r₁)| ≤ K / g.L * (K * (1 + l) / (g.L : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg b₀.1]
      exact mul_le_mul b₀.2 d₁ (abs_nonneg _) (by positivity)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans (le_of_eq ?_))
    field_simp
    ring

/-- A block with different weights is separated from `Y` by a long interval. -/
private theorem unaffected (hφ : IsBump φ) (hg : g.Legal) (hbar : gbar.Legal)
    (hL : gbar.L = g.L) (hr : gbar.remainder = 0) (Y X : Lattice)
    (h : ∀ j n, min (X j) (Y j) ≤ n → n ≤ max (X j) (Y j) →
      ¬ n % (g.coarse : ℤ) < g.remainder) (z : Lattice) :
    g.liftQ φ X z = alignedQ g gbar φ Y X z := by
  have he (j : Fin 2) : wid g (X j) = g.L ∧
      z j - start g (X j) = z j - start g (Y j) - g.L * (X j - Y j) := by
    obtain ⟨h₁, h₂⟩ := no_long g hg (X j) (Y j) (h j)
    refine ⟨h₂, ?_⟩
    unfold start
    rw [h₁]
    ring
  rw [liftQ_eq g hg hφ, aligned_eq hφ hg hbar hL hr, (he 0).1, (he 1).1, (he 0).2, (he 1).2]

/-- Exponential in the block distance, converted to the distance from the cuts and to the
distance from the lower-left corner. -/
private theorem decay {a α l u h L : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hαa : α ≤ a / 8)
    (hα1 : α ≤ 1) (hL : 1 ≤ L) (hl : 0 ≤ l) (hu : u ≤ l + L) (hh : h ≤ 2 * L * (l + 2)) :
    (1 + l) * Real.exp (-a * l / 2) ≤
      (1 + 4 / a) * Real.exp (1 + a / 4) * Real.exp (-α * u / L) *
        Real.exp (-(a / 16) * h / L) := by
  have hL0 : 0 < L := by linarith
  have hpoly : (1 + l) * Real.exp (-a * l / 4) ≤ 1 + 4 / a := by
    have h1 := Real.add_one_le_exp (a * l / 4)
    have h2 : 1 + l ≤ (1 + 4 / a) * Real.exp (a * l / 4) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
      have e : (1 + 4 / a) * (a * l / 4 + 1) = 1 + l + (a * l / 4 + 4 / a) := by
        field_simp
        ring
      rw [e]
      exact le_add_of_nonneg_right (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a * l / 4)).le
    rwa [mul_assoc, ← Real.exp_add, show a * l / 4 + -a * l / 4 = 0 by ring, Real.exp_zero,
      mul_one] at h3
  have h₁ : -a * l / 8 ≤ 1 + -α * u / L := by
    have h1 : α * u ≤ α * (l + L) := mul_le_mul_of_nonneg_left hu hα
    have h2 : α * l ≤ a / 8 * l * L := by
      refine (mul_le_mul_of_nonneg_right hαa hl).trans ?_
      exact le_mul_of_one_le_right (by positivity) hL
    have h3 : α * u / L ≤ a * l / 8 + 1 := by
      rw [div_le_iff₀ hL0]
      nlinarith [mul_le_mul_of_nonneg_right hα1 hL0.le]
    have e : -α * u / L = -(α * u / L) := by ring
    rw [e]
    linarith
  have h₂ : -a * l / 8 ≤ a / 4 + -(a / 16) * h / L := by
    have h3 : (a / 16) * h / L ≤ a * l / 8 + a / 4 := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hh (show 0 ≤ a / 16 by positivity)
      nlinarith
    have e : -(a / 16) * h / L = -((a / 16) * h / L) := by ring
    rw [e]
    linarith
  have he : Real.exp (-a * l / 2) =
      Real.exp (-a * l / 4) * (Real.exp (-a * l / 8) * Real.exp (-a * l / 8)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  calc
    _ ≤ (1 + 4 / a) * (Real.exp (1 + -α * u / L) * Real.exp (a / 4 + -(a / 16) * h / L)) :=
      mul_le_mul hpoly (mul_le_mul (Real.exp_le_exp.2 h₁) (Real.exp_le_exp.2 h₂)
        (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity) (by positivity)
    _ = _ := by
      simp only [Real.exp_add]
      ring

/-- The contribution of one block to the source, P2:L2920–2925. -/
private theorem block_bound (hφ : IsBump φ) {K a B : ℝ} (hK : 0 < K)
    (hbw : ∀ L w : ℕ, 80 ≤ L → L ≤ w → w ≤ L + 1 →
      (∀ k, 0 ≤ bw φ w k ∧ bw φ w k ≤ K / L) ∧
      ∀ (k k' : ℤ) (l : ℕ), |k - k'| ≤ l →
        |bw φ w k - bw φ L k'| ≤ K * (1 + l) / (L : ℝ) ^ 2)
    (ha : 0 < a) (hB : 0 < B) (hg : g.Legal) (hbar : gbar.Legal) (hL : gbar.L = g.L)
    (hr : gbar.remainder = 0) (hL80 : 80 ≤ g.L) (Y : Lattice) (v : Lattice → ℝ)
    (hv : ∀ z, |v z| ≤ B * Real.exp (-a * stepNorm
      (fun j => (z j - blockStart g Y j) / (g.L : ℤ))))
    (X x : Lattice) :
    |(g.liftQ φ X x - alignedQ g gbar φ Y X x) *
          ((if X = Y then 1 else 0) - ∑' z, alignedQ g gbar φ Y X z * v z) -
        g.liftQ φ X x *
          ((∑' z, g.liftQ φ X z * v z) - ∑' z, alignedQ g gbar φ Y X z * v z)| ≤
      2 * K ^ 2 * (1 + B * Real.exp (5 * a) + 8 * K ^ 2 * (B * Real.exp (5 * a))) *
        ((1 + stepNorm (X - Y)) * Real.exp (-a * stepNorm (X - Y) / 2)) / (g.L : ℝ) ^ 3 := by
  classical
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  set M := B * Real.exp (5 * a) with hMdef
  have hM : 0 < M := mul_pos hB (Real.exp_pos _)
  set l := stepNorm (X - Y) with hl
  set e := Real.exp (-a * l / 2) with he
  set q := g.liftQ φ with hqdef
  set q' := alignedQ g gbar φ Y with hq'def
  obtain ⟨U, hcard, hout, hin⟩ :=
    carrier (φ := φ) hg hbar hL hr (by omega : 1 ≤ g.L) Y X
  obtain ⟨_, hlift, hq0⟩ := CompactLiftGrid.proof φ hφ g hg (by omega)
  obtain ⟨_, hlift', hq0'⟩ := CompactLiftGrid.proof φ hφ gbar hbar (by omega)
  have hqm : ∑ z ∈ U, q X z = 1 :=
    (hasSum_sum_of_ne_finset_zero (f := q X) fun z hz => (hout z hz).1).unique (hlift X).2
  have hqm' : ∑ z ∈ U, q' X z = 1 :=
    (hasSum_sum_of_ne_finset_zero (f := q' X) fun z hz => (hout z hz).2).unique
      ((Equiv.subRight (shiftOf g Y)).hasSum_iff.2 (hlift' X).2)
  have hPs : ∑' z, q X z * v z = ∑ z ∈ U, q X z * v z :=
    tsum_eq_sum fun z hz => by rw [show q X z = 0 from (hout z hz).1, zero_mul]
  have hPs' : ∑' z, q' X z * v z = ∑ z ∈ U, q' X z * v z :=
    tsum_eq_sum fun z hz => by rw [show q' X z = 0 from (hout z hz).2, zero_mul]
  have hvU (z : Lattice) (hz : z ∈ U) : |v z| ≤ M * e := by
    have h := (near_bounds hg (by omega) Y X z (hin z hz)).2
    refine (hv z).trans ?_
    rw [hMdef, he, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have hP : |∑' z, q' X z * v z| ≤ M * e := by
    rw [hPs']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ U, q' X z * (M * e) := Finset.sum_le_sum fun z hz => by
        have h0 : 0 ≤ q' X z := hq0' _ _
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hvU z hz) h0
      _ = M * e := by rw [← Finset.sum_mul, hqm', one_mul]
  have hc (z : Lattice) := weight_change hφ hK hbw hg hbar hL hr hL80 Y X z
  set D := 2 * K ^ 2 * (1 + l) / (g.L : ℝ) ^ 3 with hD
  have hD0 : 0 ≤ D := by positivity
  have hPP : |(∑' z, q X z * v z) - ∑' z, q' X z * v z| ≤
      8 * (g.L : ℝ) ^ 2 * (D * (M * e)) := by
    rw [hPs, hPs', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ U, D * (M * e) := Finset.sum_le_sum fun z hz => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hc z).2 (hvU z hz) (abs_nonneg _) hD0
      _ = U.card * (D * (M * e)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hδ : |(if X = Y then (1 : ℝ) else 0) - ∑' z, q' X z * v z| ≤ (1 + M) * e := by
    by_cases h : X = Y
    · have hl0 : l = 0 := by rw [hl, h, sub_self]; rfl
      have he1 : e = 1 := by rw [he, hl0]; simp
      rw [ite_eq_left h, he1, mul_one]
      rw [he1, mul_one] at hP
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    · rw [ite_eq_right h, zero_sub, abs_neg]
      exact hP.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hqx : |q X x| ≤ K ^ 2 / (g.L : ℝ) ^ 2 := by
    rw [abs_of_nonneg (show 0 ≤ q X x from hq0 _ _)]
    exact (hc x).1
  have h₁ : |(q X x - q' X x) * ((if X = Y then 1 else 0) - ∑' z, q' X z * v z)| ≤
      D * ((1 + M) * e) := by
    rw [abs_mul]
    exact mul_le_mul (hc x).2 hδ (abs_nonneg _) hD0
  have h₂ : |q X x * ((∑' z, q X z * v z) - ∑' z, q' X z * v z)| ≤
      K ^ 2 / (g.L : ℝ) ^ 2 * (8 * (g.L : ℝ) ^ 2 * (D * (M * e))) := by
    rw [abs_mul]
    exact mul_le_mul hqx hPP (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
  rw [hD]
  field_simp

/-- The source is of size `L⁻³`, decays from the cuts and from the block, P2:L2926. -/
theorem source_bound (hφ : IsBump φ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ F : ℝ, 0 < F ∧ ∀ g gbar : Grid, g.Legal → gbar.Legal → gbar.L = g.L →
      gbar.remainder = 0 → 80 ≤ g.L → ∀ α : ℝ, 0 ≤ α → α ≤ a / 8 → α ≤ 1 →
      ∀ (Y : Lattice) (v : Lattice → ℝ),
      (∀ z, |v z| ≤ B * Real.exp (-a * stepNorm
        (fun j => (z j - blockStart g Y j) / (g.L : ℤ)))) →
      ∀ x, |source g gbar φ Y v x| ≤ F / (g.L : ℝ) ^ 3 *
        Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
        Real.exp (-(a / 16) * stepNorm (x - blockStart g Y) / g.L) := by
  classical
  obtain ⟨K, hK, hbw⟩ := bw_estimates hφ
  let M := B * Real.exp (5 * a)
  let C := 2 * K ^ 2 * (1 + M + 8 * K ^ 2 * M)
  have hM : 0 < M := mul_pos hB (Real.exp_pos _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * (C * ((1 + 4 / a) * Real.exp (1 + a / 4))), by positivity, ?_⟩
  intro g gbar hg hbar hL hr hL80 α hα hαa hα1 Y v hv x
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
  let u := cutDistance ((Periods.square g.coarse g.coarse).proj Y)
  let s := blockStart g Y
  set E := C * ((1 + 4 / a) * Real.exp (1 + a / 4)) / (g.L : ℝ) ^ 3 *
    Real.exp (-α * u / g.L) * Real.exp (-(a / 16) * stepNorm (x - s) / g.L) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  let q := g.liftQ φ
  let q' := alignedQ g gbar φ Y
  let P (X : Lattice) := ∑' z, q X z * v z
  let P' (X : Lattice) := ∑' z, q' X z * v z
  let X₁ := g.liftIndex x
  let X₂ := gbar.liftIndex (x - shiftOf g Y)
  let T (X : Lattice) := (q X x - q' X x) * ((if X = Y then 1 else 0) - P' X) -
    q X x * (P X - P' X)
  have hsum : source g gbar φ Y v x = ∑ X ∈ {X₁, X₂}, T X := by
    have hY₁ : Y ∉ ({X₁, X₂} : Finset Lattice) → q Y x = 0 := fun h =>
      SigmaModel.Pred.Prediction.liftQ_eq_zero g φ fun hh =>
        h (by rw [← hh]; exact Finset.mem_insert_self _ _)
    have hY₂ : Y ∉ ({X₁, X₂} : Finset Lattice) → q' Y x = 0 := fun h =>
      SigmaModel.Pred.Prediction.liftQ_eq_zero gbar φ fun hh =>
        h (by rw [← hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h₁ : ∑ X ∈ {X₁, X₂}, q X x * P X = q X₁ x * P X₁ := by
      refine Finset.sum_eq_single X₁ (fun X _ h => ?_) (fun h => ?_)
      · rw [show q X x = 0 from
          SigmaModel.Pred.Prediction.liftQ_eq_zero g φ (Ne.symm h), zero_mul]
      · exact (h (Finset.mem_insert_self _ _)).elim
    have h₂ : ∑ X ∈ {X₁, X₂}, q' X x * P' X = q' X₂ x * P' X₂ := by
      refine Finset.sum_eq_single X₂ (fun X _ h => ?_) (fun h => ?_)
      · rw [show q' X x = 0 from
          SigmaModel.Pred.Prediction.liftQ_eq_zero gbar φ (Ne.symm h), zero_mul]
      · exact (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
    have hδ (w : Lattice → ℝ) (hw : Y ∉ ({X₁, X₂} : Finset Lattice) → w Y = 0) :
        ∑ X ∈ {X₁, X₂}, w X * (if X = Y then (1 : ℝ) else 0) = w Y := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split
      · rfl
      · rename_i h
        exact (hw h).symm
    have he : ∀ X, T X = q X x * (if X = Y then 1 else 0) -
        q' X x * (if X = Y then 1 else 0) - (q X x * P X - q' X x * P' X) := by
      intro X
      dsimp [T]
      ring
    simp only [he, Finset.sum_sub_distrib]
    rw [h₁, h₂, hδ (fun X => q X x) hY₁, hδ (fun X => q' X x) hY₂]
    rfl
  have hT (X : Lattice) (hX : X ∈ ({X₁, X₂} : Finset Lattice)) : |T X| ≤ E := by
    have hnear : Near g Y X x := by
      rcases Finset.mem_insert.1 hX with h | h
      · exact near_left hg Y X x h.symm
      · exact near_right hg hbar hL hr Y X x (Finset.mem_singleton.1 h).symm
    by_cases haff : ∀ j n, min (X j) (Y j) ≤ n → n ≤ max (X j) (Y j) →
        ¬ n % (g.coarse : ℤ) < g.remainder
    · have hq : q X = q' X := funext (unaffected hφ hg hbar hL hr Y X haff)
      have hP : P X = P' X := by dsimp only [P, P']; rw [hq]
      have : T X = 0 := by
        dsimp only [T]
        rw [hP, hq]
        ring
      rwa [this, abs_zero]
    set l := stepNorm (X - Y) with hl
    have hu : (u : ℝ) ≤ l + g.L := by
      push Not at haff
      obtain ⟨j, n, h₁, h₂, hn⟩ := haff
      have h := cut_of_long g hg X Y j n h₁ h₂ hn
      have hj : |X j - Y j| ≤ (l : ℤ) := by
        rw [hl]
        fin_cases j <;> simp [stepNorm]
      exact_mod_cast h.trans (by omega : |X j - Y j| + (g.L : ℤ) ≤ l + g.L)
    have hbound : |T X| ≤ C * ((1 + l) * Real.exp (-a * l / 2)) / (g.L : ℝ) ^ 3 :=
      block_bound hφ hK hbw ha hB hg hbar hL hr hL80 Y v hv X x
    refine hbound.trans ?_
    have hdec := decay (a := a) (α := α) (l := l) (u := u)
      (h := stepNorm (x - s)) (L := g.L) ha hα hαa hα1 hL1 (Nat.cast_nonneg _) hu
      (near_bounds hg (by omega) Y X x hnear).1
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hC.le)
      (by positivity)).trans (le_of_eq ?_)
    rw [hE]
    ring
  have h2 : ({X₁, X₂} : Finset Lattice).card ≤ 2 := Finset.card_le_two
  have h2' : (({X₁, X₂} : Finset Lattice).card : ℝ) ≤ 2 := by exact_mod_cast h2
  have hfinal : |source g gbar φ Y v x| ≤ 2 * E := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hT).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2' hE0
  refine hfinal.trans (le_of_eq ?_)
  rw [hE]
  ring

end SigmaModel.GridPredictionComparison
