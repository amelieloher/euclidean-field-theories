module

public import SigmaModel.Defs.Obs.Grid
import Mathlib.Tactic.IntervalCases

/-!
# Inclined-grid arithmetic for GridInstances (L6644–L6656)

Adapted from an earlier test of the grid arithmetic in this repository.
At even scales a single fine step cannot cross two faces.
-/

public section

namespace SigmaModel

namespace GridInstances.Inclined

/-- `10 O_+ᵀ (x - x_*)` -/
private def uv (x : Lattice) (μ : Fin 2) : ℤ :=
  if μ = 0 then 3 * (2 * x 0 - 1) + 4 * (2 * x 1 - 1)
  else -4 * (2 * x 0 - 1) + 3 * (2 * x 1 - 1)

private theorem slope_eq (φ : ℝ → ℝ) (L : ℕ) (x : Lattice) (μ : Fin 2) :
    (inclinedGrid φ L).slope x μ = L * uv x μ := by
  obtain ⟨a0, a1⟩ := StepGrid.slope_apply (inclinedGrid φ L) x
  fin_cases μ
  · refine a0.trans ?_; simp [inclinedGrid, uv]; ring
  · refine a1.trans ?_; simp [inclinedGrid, uv]; ring

private theorem index_eq (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (μ : Fin 2) :
    (inclinedGrid φ L).index x μ = (uv x μ + 25 * L) / (2 * (25 * L)) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 : ((inclinedGrid φ L).side : ℤ) ^ 2 = L * (25 * L) := by simp [inclinedGrid]; ring
  simp only [StepGrid.index, slope_eq, h1]
  rw [show (L : ℤ) * uv x μ + L * (25 * L) = L * (uv x μ + 25 * L) by ring,
    show 2 * ((L : ℤ) * (25 * L)) = L * (2 * (25 * L)) by ring, Int.mul_ediv_mul_of_pos _ _ hL']

private theorem exists_face {m a b : ℤ} (hm : 0 < m) (h : (a + m) / (2 * m) < (b + m) / (2 * m)) :
    ∃ t : ℤ, a < m * (2 * t - 1) ∧ m * (2 * t - 1) ≤ b := by
  refine ⟨(b + m) / (2 * m), ?_, ?_⟩
  · have h1 := Int.lt_ediv_add_one_mul_self (a + m) (by omega : 0 < 2 * m)
    have h2 : ((a + m) / (2 * m) + 1) * (2 * m) ≤ (b + m) / (2 * m) * (2 * m) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    nlinarith
  · have := Int.ediv_mul_le (b + m) (by omega : 2 * m ≠ 0)
    nlinarith

private theorem step_le {m a b : ℤ} (hm : 0 < m) (h : |b - a| ≤ 2 * m) :
    ((b + m) / (2 * m) - (a + m) / (2 * m)).natAbs ≤ 1 := by
  have h1 := abs_le.mp h
  have e1 : (b + m) / (2 * m) ≤ (a + m) / (2 * m) + 1 := by
    rw [← Int.add_mul_ediv_left _ 1 (by omega)]; exact Int.ediv_le_ediv (by omega) (by omega)
  have e2 : (a + m) / (2 * m) ≤ (b + m) / (2 * m) + 1 := by
    rw [← Int.add_mul_ediv_left _ 1 (by omega)]; exact Int.ediv_le_ediv (by omega) (by omega)
  omega

/-- two faces are not crossed by one lattice step -/
private theorem no_corner {j : ℤ} (_ : 0 < j) (x1 x2 : ℤ) (s t : ℤ) :
    let u := 3 * (2 * x1 - 1) + 4 * (2 * x2 - 1)
    let v := -4 * (2 * x1 - 1) + 3 * (2 * x2 - 1)
    ¬ (u < 50 * j * (2 * s - 1) ∧ 50 * j * (2 * s - 1) ≤ u + 6 ∧
      v - 8 < 50 * j * (2 * t - 1) ∧ 50 * j * (2 * t - 1) ≤ v) ∧
    ¬ (u < 50 * j * (2 * s - 1) ∧ 50 * j * (2 * s - 1) ≤ u + 8 ∧
      v < 50 * j * (2 * t - 1) ∧ 50 * j * (2 * t - 1) ≤ v + 6) := by
  have k1 : 50 * j * (2 * s - 1) = 50 * (j * (2 * s - 1)) := by ring
  have k2 : 50 * j * (2 * t - 1) = 50 * (j * (2 * t - 1)) := by ring
  simp only [k1, k2]
  generalize j * (2 * s - 1) = S
  generalize j * (2 * t - 1) = R
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨U, hU⟩ : ∃ U, U = 3 * x1 + 4 * x2 - 25 * S := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = 4 * x1 - 3 * x2 + 25 * R := ⟨_, rfl⟩
    have hW : 4 * U - 3 * V = 25 * (x2 - 4 * S - 3 * R) := by rw [hU, hV]; ring
    have b1 : 0 ≤ U := by omega
    have b2 : U ≤ 3 := by omega
    have b3 : -3 ≤ V := by omega
    have b4 : V ≤ 3 := by omega
    interval_cases U <;> interval_cases V <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨U, hU⟩ : ∃ U, U = 3 * x1 + 4 * x2 - 25 * S := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = 4 * x1 - 3 * x2 + 25 * R := ⟨_, rfl⟩
    have hW : 4 * U - 3 * V = 25 * (x2 - 4 * S - 3 * R) := by rw [hU, hV]; ring
    have b1 : 0 ≤ U := by omega
    have b2 : U ≤ 3 := by omega
    have b3 : -3 ≤ V := by omega
    have b4 : V ≤ 3 := by omega
    interval_cases U <;> interval_cases V <;> omega

theorem lawful (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (hev : Even L) :
    (inclinedGrid φ L).IsLawful := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  obtain ⟨i, hi⟩ := hev
  have hi0 : (0 : ℤ) < i := by omega
  have hLi : (L : ℤ) = 2 * i := by omega
  refine ⟨by simp [inclinedGrid, hL], by simp [inclinedGrid]; ring,
    fun x μ => ?_, ?_, fun x μ => ?_⟩
  · have h1 : ((inclinedGrid φ L).side : ℤ) ^ 2 = L * (25 * L) := by simp [inclinedGrid]; ring
    rw [slope_eq, h1, show (L : ℤ) * uv x μ + L * (25 * L) = L * (uv x μ + 25 * L) by ring,
      show 2 * ((L : ℤ) * (25 * L)) = L * (2 * (25 * L)) by ring]
    intro h
    have hEven : (2 : ℤ) ∣ 2 * (25 * L) := ⟨_, rfl⟩
    have h2 := hEven.trans (Int.dvd_of_mul_dvd_mul_left hL'.ne' h)
    fin_cases μ <;> simp [uv] at h2 <;> omega
  · funext μ
    rw [index_eq φ hL]
    have hm : (0 : ℤ) < 2 * (25 * L) := by omega
    fin_cases μ <;> simp only [uv] <;> refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp <;> omega
  · have hm : (0 : ℤ) < 25 * L := by omega
    have hm2 : (25 : ℤ) * L = 50 * i := by omega
    have e0 : ∀ ν, ((inclinedGrid φ L).index (x + unitStep μ) - (inclinedGrid φ L).index x) ν =
        (uv (x + unitStep μ) ν + 25 * L) / (2 * (25 * L)) - (uv x ν + 25 * L) / (2 * (25 * L)) := by
      intro ν; rw [Pi.sub_apply, index_eq φ hL, index_eq φ hL]
    simp only [stepNorm, e0]
    have c := no_corner hi0 (x 0) (x 1)
    -- each coordinate changes by at most one, and not both
    have key : ∀ a b a' b' : ℤ, |a' - a| ≤ 2 * (25 * L) → |b' - b| ≤ 2 * (25 * L) →
        ((a' + 25 * L) / (2 * (25 * L)) = (a + 25 * L) / (2 * (25 * L)) ∨
          (b' + 25 * L) / (2 * (25 * L)) = (b + 25 * L) / (2 * (25 * L))) →
        ((a' + 25 * L) / (2 * (25 * L)) - (a + 25 * L) / (2 * (25 * L))).natAbs +
          ((b' + 25 * L) / (2 * (25 * L)) - (b + 25 * L) / (2 * (25 * L))).natAbs ≤ 1 := by
      intro a b a' b' h1 h2 h3
      have g1 := step_le hm h1
      have g2 := step_le hm h2
      rcases h3 with h3 | h3 <;> rw [h3] at * <;> omega
    have mono : ∀ a b : ℤ, a ≤ b →
        (a + 25 * (L : ℤ)) / (2 * (25 * L)) ≤ (b + 25 * L) / (2 * (25 * L)) := fun a b h =>
      Int.ediv_le_ediv (by omega) (by omega)
    have hu : (unitStep (0 : Fin 2)) 0 = 1 ∧ (unitStep (0 : Fin 2)) 1 = 0 ∧
        (unitStep (1 : Fin 2)) 0 = 0 ∧
        (unitStep (1 : Fin 2)) 1 = 1 := by simp [unitStep]
    obtain rfl | rfl : μ = 0 ∨ μ = 1 := by fin_cases μ <;> simp
    · have s0 : uv (x + unitStep 0) 0 = uv x 0 + 6 := by simp [uv, hu]; ring
      have s1 : uv (x + unitStep 0) 1 = uv x 1 - 8 := by simp [uv, hu]; ring
      refine key _ _ _ _ (by simp only [s0]; rw [abs_le]; omega)
        (by simp only [s1]; rw [abs_le]; omega) ?_
      by_contra h
      push Not at h
      obtain ⟨s, hs1, hs2⟩ :=
        exists_face hm (lt_of_le_of_ne (mono _ _ (by simp only [s0]; omega)) (Ne.symm h.1))
      obtain ⟨t, ht1, ht2⟩ :=
        exists_face hm (lt_of_le_of_ne (mono _ _ (by simp only [s1]; omega)) h.2)
      rw [hm2] at hs1 hs2 ht1 ht2
      simp only [s0, s1] at hs1 hs2 ht1 ht2
      exact (c s t).1 ⟨by simpa [uv] using hs1, by simpa [uv] using hs2,
        by simpa [uv] using ht1, by simpa [uv] using ht2⟩
    · have s0 : uv (x + unitStep 1) 0 = uv x 0 + 8 := by simp [uv, hu]; ring
      have s1 : uv (x + unitStep 1) 1 = uv x 1 + 6 := by simp [uv, hu]; ring
      refine key _ _ _ _ (by simp only [s0]; rw [abs_le]; omega)
        (by simp only [s1]; rw [abs_le]; omega) ?_
      by_contra h
      push Not at h
      obtain ⟨s, hs1, hs2⟩ :=
        exists_face hm (lt_of_le_of_ne (mono _ _ (by simp only [s0]; omega)) (Ne.symm h.1))
      obtain ⟨t, ht1, ht2⟩ :=
        exists_face hm (lt_of_le_of_ne (mono _ _ (by simp only [s1]; omega)) (Ne.symm h.2))
      rw [hm2] at hs1 hs2 ht1 ht2
      simp only [s0, s1] at hs1 hs2 ht1 ht2
      exact (c s t).2 ⟨by simpa [uv] using hs1, by simpa [uv] using hs2,
        by simpa [uv] using ht1, by simpa [uv] using ht2⟩

private theorem descent_arith (a b m : ℤ) (hm : 25 ≤ m)
    (hu : -m ≤ 6 * a + 8 * b - 7 ∧ 6 * a + 8 * b - 7 < m)
    (hv : -m ≤ -8 * a + 6 * b + 1 ∧ -8 * a + 6 * b + 1 < m)
    (hx : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ℤ, |c| + |d| = 1 ∧
      (a + c).natAbs + (b + d).natAbs < a.natAbs + b.natAbs ∧
      (-m ≤ 6 * (a + c) + 8 * (b + d) - 7 ∧ 6 * (a + c) + 8 * (b + d) - 7 < m) ∧
      (-m ≤ -8 * (a + c) + 6 * (b + d) + 1 ∧ -8 * (a + c) + 6 * (b + d) + 1 < m) := by
  have h (c d : ℤ) (hc : |c| + |d| = 1) (ha : (a + c).natAbs ≤ a.natAbs)
      (hb : (b + d).natAbs ≤ b.natAbs)
      (hlt : (a + c).natAbs < a.natAbs ∨ (b + d).natAbs < b.natAbs)
      (hu' : -m ≤ 6 * (a + c) + 8 * (b + d) - 7 ∧ 6 * (a + c) + 8 * (b + d) - 7 < m)
      (hv' : -m ≤ -8 * (a + c) + 6 * (b + d) + 1 ∧ -8 * (a + c) + 6 * (b + d) + 1 < m) :
      ∃ c d : ℤ, |c| + |d| = 1 ∧
        (a + c).natAbs + (b + d).natAbs < a.natAbs + b.natAbs ∧
        (-m ≤ 6 * (a + c) + 8 * (b + d) - 7 ∧ 6 * (a + c) + 8 * (b + d) - 7 < m) ∧
        (-m ≤ -8 * (a + c) + 6 * (b + d) + 1 ∧ -8 * (a + c) + 6 * (b + d) + 1 < m) :=
    ⟨c, d, hc, by omega, hu', hv'⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · by_cases hv' : -8 * a + 6 * b + 1 ≥ 0
    · exact h 1 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h 0 1 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact h 1 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hu' : 6 * a + 8 * b - 7 ≥ 0
    · exact h 0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h 1 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact h 0 1 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (hx.elim (fun h => h rfl) (fun h => h rfl)).elim
  · exact h 0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hu' : 6 * a + 8 * b - 7 ≥ 0
    · exact h (-1) 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h 0 1 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact h (-1) 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hv' : -8 * a + 6 * b + 1 ≥ 0
    · exact h 0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h (-1) 0 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem index_zero_iff (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) :
    (inclinedGrid φ L).index x = 0 ↔ ∀ i, -(25 * (L : ℤ)) ≤ uv x i ∧ uv x i < 25 * L := by
  have hl : (0 : ℤ) < L := by exact_mod_cast hL
  have hm : 0 < 2 * (25 * (L : ℤ)) := by omega
  constructor
  · intro hx i
    have he := congrFun hx i
    rw [index_eq φ hL, Pi.zero_apply] at he
    have h₀ := (Int.ediv_nonneg_iff_of_pos hm).mp he.ge
    have h₁ := Int.lt_mul_of_ediv_lt hm
      (show (uv x i + 25 * (L : ℤ)) / (2 * (25 * L)) < 1 by omega)
    omega
  · intro hx
    funext i
    rw [index_eq φ hL, Pi.zero_apply]
    exact Int.ediv_eq_zero_of_lt (by have := (hx i).1; omega) (by have := (hx i).2; omega)

theorem descent (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (hx : (inclinedGrid φ L).index x = 0) (hn : x ≠ 0) :
    ∃ y : Lattice, (inclinedGrid φ L).index y = 0 ∧
      stepNorm (x - y) = 1 ∧ stepNorm y < stepNorm x := by
  have hl : (0 : ℤ) < L := by exact_mod_cast hL
  have hw := (index_zero_iff φ hL x).mp hx
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! hh
    apply hn
    funext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  have hu := hw 0
  have hv := hw 1
  simp only [uv, ↓reduceIte, Fin.reduceEq] at hu hv
  obtain ⟨c, d, hcd, hlt, hc, hd⟩ := descent_arith (x 0) (x 1) (25 * L) (by omega)
    (by omega) (by omega) hne
  let y : Lattice := ![x 0 + c, x 1 + d]
  refine ⟨y, (index_zero_iff φ hL y).mpr ?_, ?_, hlt⟩
  · intro i
    fin_cases i
    · change -(25 * (L : ℤ)) ≤ uv y 0 ∧ uv y 0 < 25 * L
      simp [uv, y]
      omega
    · change -(25 * (L : ℤ)) ≤ uv y 1 ∧ uv y 1 < 25 * L
      simp [uv, y]
      omega
  · simp only [stepNorm, Pi.sub_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h₀ : x 0 - (x 0 + c) = -c := by omega
    have h₁ : x 1 - (x 1 + d) = -d := by omega
    rw [h₀, h₁, Int.natAbs_neg, Int.natAbs_neg]
    have he : ((c.natAbs + d.natAbs : ℕ) : ℤ) = 1 := by
      simpa only [Nat.cast_add, Int.natCast_natAbs] using hcd
    exact_mod_cast he

end GridInstances.Inclined

end SigmaModel

