module

public import KPZ.Defs.Sec09a.Level
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KPZ.Proofs.Common.TorusNorm

/-!
# Meshes and cut times for Lemma 9.15

The dyadic meshes and the shifts of the level run in
Definition 9.12 and Steps 2 and 3 of the proof of Lemma 9.15.
-/

namespace KPZ.Room

open Filter MeasureTheory
open scoped ENNReal

/-- The dyadic side is positive, and its square is within a factor of four
of the quantity used to choose the mesh. -/
public theorem meshSide_bounds {q : ℝ} (hq : 0 < q) :
    0 < (2 : ℝ) ^ Int.log 4 q ∧
    q / 4 < ((2 : ℝ) ^ Int.log 4 q) ^ (2 : ℕ) ∧
    ((2 : ℝ) ^ Int.log 4 q) ^ (2 : ℕ) ≤ q := by
  let i := Int.log 4 q
  have he : ((2 : ℝ) ^ i) ^ (2 : ℕ) = (4 : ℝ) ^ i := by
    rw [sq, ← mul_zpow]
    norm_num
  have hup := Int.zpow_log_le_self (by decide : 1 < (4 : ℕ)) hq
  have hlo := Int.lt_zpow_succ_log_self (by decide : 1 < (4 : ℕ)) q
  change (4 : ℝ) ^ i ≤ q at hup
  change q < (4 : ℝ) ^ (i + 1) at hlo
  rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at hlo
  exact ⟨zpow_pos (by norm_num) _, he ▸ (by linarith), he ▸ hup⟩

/-- The first integer of the level run is the ceiling of `N/3`. -/
public theorem levelRun_eq_Ico_room (N : ℕ) :
    levelRun N = Finset.Ico ((N + 2) / 3) (N / 2 + 1) := by
  ext k
  simp only [levelRun, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- All four pieces outside the central interval have duration at least two. -/
public theorem levelCut_lengths {N k s t : ℕ} (hk : k ∈ levelRun N)
    (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N) :
    2 ≤ k - t ∧ (k - t) + t = k ∧ 2 ≤ N - (k + s + t) := by
  rw [levelRun_eq_Ico_room, Finset.mem_Ico] at hk
  omega

/-- The original run and both shifts needed to apply the displacement estimate. -/
public theorem levelCut_runs {N s t : ℕ} (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N) :
    let a := (N + 2) / 3
    let n := N / 2 + 1 - a
    IsCutRun N a n ∧ IsCutRun N (a - t) n ∧ IsCutRun N (a + s) n := by
  dsimp only
  have hN : 64 ≤ N := by omega
  have hn : N ≤ 16 * (N / 2 + 1 - (N + 2) / 3) := by omega
  refine ⟨⟨hN, hn, ?_, ?_⟩, ⟨hN, hn, ?_, ?_⟩, ⟨hN, hn, ?_, ?_⟩⟩ <;> omega

/-- Floor bounds for the neighbour duration. The lower bound keeps the
exponential gain needed for packing the fine squares. -/
public theorem neighbour_duration {s : ℕ} (hs : 4 ≤ s) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    s ≤ levelSbar s ℓ ∧
    (s : ℝ) * Real.exp (0.9 * ℓ) / 2 ≤ levelSbar s ℓ ∧
    (levelSbar s ℓ : ℝ) ≤ s * Real.exp (0.9 * ℓ) := by
  have he : 1 ≤ Real.exp (0.9 * ℓ) := Real.one_le_exp (by positivity)
  have hsc : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hle : (s : ℝ) ≤ s * Real.exp (0.9 * ℓ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) he
  unfold levelSbar
  exact ⟨Nat.le_floor hle, by linarith [Nat.lt_floor_add_one (a := (s : ℝ) *
    Real.exp (0.9 * ℓ))], Nat.floor_le (by positivity)⟩

/-- At sufficiently large `ℓ`, the coarse mesh can absorb the fine mesh
loss in the shear estimate, and the lattice grid has at least twice as many
sites as the number of attempts. -/
public theorem room_scale_threshold :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ℓ : ℝ, L ≤ ℓ →
      ℓ ^ 2 ≤ Real.exp (0.9 * ℓ) ∧
      65536 * ℓ ^ 4 ≤ Real.exp (0.01 * ℓ) := by
  have h₁ := (isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0 : ℝ) < 0.9)).bound
    (by norm_num : (0 : ℝ) < 1)
  have h₂ := (isLittleO_pow_exp_pos_mul_atTop 4 (by norm_num : (0 : ℝ) < 0.01)).bound
    (by norm_num : (0 : ℝ) < 1 / 65536)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨max 1 L, le_max_left _ _, fun ℓ hℓ => ?_⟩
  have h₀ : 0 ≤ ℓ := le_trans (by norm_num) ((le_max_left 1 L).trans hℓ)
  obtain ⟨h₁, h₂⟩ := hL ℓ ((le_max_right 1 L).trans hℓ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- Centre of the closed dyadic square with the given lower-corner index. -/
public noncomputable def dyadicCenter (i : ℤ) (u : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun j => (2 : ℝ) ^ i * ((u j : ℝ) + 1 / 2)

/-- A point belongs to the closed square picked by its floor indices. -/
public theorem mem_square_of_index (i : ℤ) (x : Plane) :
    x ∈ closedSquare (dyadicCenter i (squareIndex i x)) ((2 : ℝ) ^ i) := by
  intro j
  let r : ℝ := (2 : ℝ) ^ i
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hx : (2 : ℝ) ^ (-i) * x j = x j / r := by
    rw [zpow_neg, div_eq_inv_mul]
  change |x j - r * ((⌊(2 : ℝ) ^ (-i) * x j⌋ : ℤ) + (1 / 2 : ℝ))| ≤ r / 2
  rw [hx, abs_le]
  have h₁ := Int.floor_le (x j / r)
  have h₂ := Int.lt_floor_add_one (x j / r)
  have h₁' := (le_div_iff₀ hr).mp h₁
  have h₂' := (div_lt_iff₀ hr).mp h₂
  constructor <;> linarith

/-- Points in squares whose centres are separated by the grid spacing
satisfy the strict separation required for independent attempts. -/
public theorem room_points_separated {ℓ S r : ℝ} (hℓ : 1 ≤ ℓ) (hS : 2 ≤ S)
    (hr : 0 ≤ r) (hrS : r ≤ S / 16) {c c' x x' : Plane}
    (hc : 8 * ℓ * S ≤ ‖c - c'‖) (hx : x ∈ closedSquare c r)
    (hx' : x' ∈ closedSquare c' r) :
    4 * ℓ * S + 1 < ‖x - x'‖ := by
  have h₁ : ‖c - x‖ ≤ r := by
    convert KPZ.norm_le_two_mul (a := r / 2) (by positivity) (x := c - x) (fun i => ?_) using 1
    · ring
    · change |c i - x i| ≤ r / 2
      rw [abs_sub_comm]
      exact hx i
  have h₂ : ‖x' - c'‖ ≤ r := by
    convert KPZ.norm_le_two_mul (a := r / 2) (by positivity) (x := x' - c')
      (fun i => hx' i) using 1
    ring
  have he : c - c' = ((c - x) + (x - x')) + (x' - c') := by abel
  have h := (norm_add_le ((c - x) + (x - x')) (x' - c')).trans
    (add_le_add (norm_add_le (c - x) (x - x')) le_rfl)
  rw [← he] at h
  nlinarith

/-- The grid in the coarse disk contains `2n` offsets with the prescribed
separation. Its spacing is rounded up to a multiple of the fine mesh. -/
public theorem room_offsets {ℓ S r R : ℝ} (hℓ : 1 ≤ ℓ) (hS : 0 < S)
    (hr : 0 < r) (hrS : r ≤ S / 16) (hR : 0 < R)
    (hscale : S ^ 2 * Real.exp (0.9 * ℓ) ≤ 8 * R ^ 2)
    (hcapacity : 65536 * ℓ ^ 4 ≤ Real.exp (0.01 * ℓ)) :
    ∃ e : Fin (2 * levelAttempts ℓ) → Plane,
      (∀ j, ‖e j‖ ≤ R / ℓ) ∧
      ∀ j j', j ≠ j' → 8 * ℓ * S ≤ ‖e j - e j'‖ := by
  let w : ℝ := r * (⌈8 * ℓ * S / r⌉₊ : ℝ)
  have hℓ₀ : 0 < ℓ := by linarith
  have hw₁ : 8 * ℓ * S ≤ w := by
    have hc := (div_le_iff₀ hr).mp (Nat.le_ceil (8 * ℓ * S / r))
    simpa only [w, mul_comm r] using hc
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw₁
  have hw₂ : w ≤ 9 * ℓ * S := by
    have hc := Nat.ceil_lt_add_one (a := 8 * ℓ * S / r) (by positivity)
    have hc' := mul_lt_mul_of_pos_right hc hr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne'] at hc'
    have hr' : r ≤ ℓ * S := hrS.trans
      ((by linarith only [hS] : S / 16 ≤ S).trans (le_mul_of_one_le_left hS.le hℓ))
    dsimp only [w]
    rw [mul_comm r]
    linarith only [hc', hr']
  let m := ⌊R / (2 * ℓ * w)⌋₊ + 1
  have hden : 0 < 2 * ℓ * w := by positivity
  have hm : R < (m : ℝ) * (2 * ℓ * w) := by
    apply (div_lt_iff₀ hden).mp
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (R / (2 * ℓ * w))
  have hm' : R ≤ (m : ℝ) * (18 * ℓ ^ 2 * S) := hm.le.trans (by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      2 * ℓ * w ≤ 2 * ℓ * (9 * ℓ * S) :=
        mul_le_mul_of_nonneg_left hw₂ (by positivity)
      _ = _ := by ring)
  have hexp : Real.exp (0.9 * ℓ) = Real.exp (0.01 * ℓ) * Real.exp (0.89 * ℓ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcard : 2 * levelAttempts ℓ ≤ m * m := by
    have h₂ := mul_le_mul_of_nonneg_right hcapacity (Real.exp_pos (0.89 * ℓ)).le
    rw [← hexp] at h₂
    have h₃ : 65536 * ℓ ^ 4 * Real.exp (0.89 * ℓ) * S ^ 2 ≤ 8 * R ^ 2 := by
      exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg S)).trans (by
        rw [mul_comm]
        exact hscale)
    have h₄ : 8 * R ^ 2 ≤ 2592 * ℓ ^ 4 * S ^ 2 * (m : ℝ) ^ 2 := by
      calc
        _ ≤ 8 * ((m : ℝ) * (18 * ℓ ^ 2 * S)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hm' 2) (by norm_num)
        _ = _ := by ring
    have h₅ : 65536 * Real.exp (0.89 * ℓ) ≤ 2592 * (m : ℝ) ^ 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < ℓ ^ 4 * S ^ 2 by positivity)
      calc
        _ = 65536 * ℓ ^ 4 * Real.exp (0.89 * ℓ) * S ^ 2 := by ring
        _ ≤ 2592 * ℓ ^ 4 * S ^ 2 * (m : ℝ) ^ 2 := h₃.trans h₄
        _ = _ := by ring
    have hfloor : (levelAttempts ℓ : ℝ) ≤ Real.exp (0.89 * ℓ) :=
      Nat.floor_le (Real.exp_pos _).le
    exact_mod_cast (show 2 * (levelAttempts ℓ : ℝ) ≤ (m : ℝ) * m by
      linarith only [hfloor, h₅, Real.exp_pos (0.89 * ℓ)])
  obtain ⟨f⟩ : Nonempty (Fin (2 * levelAttempts ℓ) ↪ Fin 2 → Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_fun,
      pow_two] using hcard)
  let e (j : Fin (2 * levelAttempts ℓ)) : Plane := WithLp.toLp 2 fun i => w * ((f j i : ℕ) : ℝ)
  refine ⟨e, fun j => ?_, fun j j' hj => ?_⟩
  · have hcoord (i : Fin 2) : ((f j i : ℕ) : ℝ) ≤ R / (2 * ℓ * w) := by
      have hi : (f j i : ℕ) ≤ ⌊R / (2 * ℓ * w)⌋₊ := Nat.lt_succ_iff.mp (f j i).isLt
      exact (by exact_mod_cast hi : ((f j i : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hb (i : Fin 2) : |e j i| ≤ R / (2 * ℓ) := by
      change |w * ((f j i : ℕ) : ℝ)| ≤ _
      rw [abs_of_nonneg (by positivity)]
      have h := (le_div_iff₀ hden).mp (hcoord i)
      apply (le_div_iff₀ (by positivity : 0 < 2 * ℓ)).mpr
      rw [mul_comm w, mul_assoc, mul_comm w (2 * ℓ)]
      exact h
    exact (KPZ.norm_le_two_mul (by positivity) hb).trans (by ring_nf; rfl)
  · obtain ⟨i, hi⟩ : ∃ i, f j i ≠ f j' i := Function.ne_iff.mp (f.injective.ne hj)
    have hdiff : 1 ≤ |((f j i : ℕ) : ℝ) - ((f j' i : ℕ) : ℝ)| := by
      have hnat : (f j i : ℕ) ≠ (f j' i : ℕ) := fun h => hi (Fin.ext h)
      rcases lt_or_gt_of_ne hnat with h | h
      · have hh : ((f j i : ℕ) : ℝ) + 1 ≤ ((f j' i : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonpos (by linarith only [hh])]
        linarith only [hh]
      · have hh : ((f j' i : ℕ) : ℝ) + 1 ≤ ((f j i : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonneg (by linarith only [hh])]
        linarith only [hh]
    have h := PiLp.norm_apply_le (e j - e j') i
    change ‖w * ((f j i : ℕ) : ℝ) - w * ((f j' i : ℕ) : ℝ)‖ ≤ _ at h
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hw₀] at h
    exact hw₁.trans ((le_mul_of_one_le_right hw₀.le hdiff).trans h)

end KPZ.Room
