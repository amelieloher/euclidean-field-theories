module

public import KPZ.Defs.Sec09a.Level
public import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Common.TorusNorm

/-!
# Deterministic estimates for comparing translated squares

These are the scale and free-cost inequalities in
Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory Set

namespace KPZ.Room

/-- The fine and coarse scales as bounded in the proof, with the
exponential capacity and the shear estimates expressed in the same units. -/
public theorem room_mesh_scales {s : ℕ} (hs : 4 ≤ s) {b ℓ : ℝ} (hb : 1 ≤ b) (hℓ : 1 ≤ ℓ)
    (hexp : ℓ ^ 2 ≤ Real.exp (0.9 * ℓ)) :
    let S := Real.sqrt ((s : ℝ) * b)
    let r := (2 : ℝ) ^ levelMeshFine s b
    let R := (2 : ℝ) ^ levelMeshCoarse s b ℓ
    let t := (levelSbar s ℓ : ℝ)
    2 ≤ S ∧ 0 < r ∧ 0 < R ∧ r ≤ S / 16 ∧ r ≤ R / ℓ ∧ R ^ 2 ≤ t * b ∧
      S ^ 2 * Real.exp (0.9 * ℓ) ≤ 8 * R ^ 2 ∧
      (s : ℝ) * ℓ ^ 2 ≤ 2 * t := by
  intro S r R t
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have ht := neighbour_duration hs hℓ₀.le
  have ht₀ : (0 : ℝ) < t := by
    have hh : 4 ≤ levelSbar s ℓ := hs.trans ht.1
    change 0 < (levelSbar s ℓ : ℝ)
    exact_mod_cast (show 0 < levelSbar s ℓ by omega)
  have hS : S ^ 2 = (s : ℝ) * b := Real.sq_sqrt (by positivity)
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have ⟨hr, _, hrb⟩ := meshSide_bounds (q := (s : ℝ) * b / 256) (by positivity)
  have ⟨hR, hR₁, hR₂⟩ := meshSide_bounds (q := t * b) (by positivity)
  change 0 < r at hr
  change r ^ 2 ≤ (s : ℝ) * b / 256 at hrb
  change 0 < R at hR
  change t * b / 4 < R ^ 2 at hR₁
  change R ^ 2 ≤ t * b at hR₂
  have ht' : (s : ℝ) * Real.exp (0.9 * ℓ) / 2 ≤ t := ht.2.1
  have hsc : S ^ 2 * Real.exp (0.9 * ℓ) ≤ 8 * R ^ 2 := by
    have h := mul_le_mul_of_nonneg_right ht' hb₀.le
    rw [hS]
    nlinarith only [h, hR₁]
  have hrS : r ≤ S / 16 := by nlinarith only [hrb, hS, hr, hS₀]
  have hrR : r ≤ R / ℓ := by
    apply (le_div_iff₀ hℓ₀).mpr
    have hh := mul_le_mul_of_nonneg_right hexp (sq_nonneg S)
    rw [hS] at hh hsc
    have hh' := mul_le_mul_of_nonneg_left hrb (sq_nonneg ℓ)
    have hSq : (r * ℓ) ^ 2 ≤ R ^ 2 := by
      nlinarith only [hh, hh', hS, hsc, sq_nonneg R]
    nlinarith only [hSq, hR, mul_pos hr hℓ₀]
  refine ⟨?_, hr, hR, hrS, hrR, hR₂, hsc, ?_⟩
  · have hh : 4 ≤ (s : ℝ) * b :=
      hs'.trans (le_mul_of_one_le_right (by positivity) hb)
    nlinarith only [hh, hS, hS₀]
  · have hh := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg s)
    linarith only [hh, ht']

/-- The centre of a dyadic square is at most its side length from the point
which determined its index. -/
public theorem dist_dyadicCenter_le (i : ℤ) (x : Plane) :
    ‖dyadicCenter i (squareIndex i x) - x‖ ≤ (2 : ℝ) ^ i := by
  have hh := mem_square_of_index i x
  have hcoord (j : Fin 2) :
      |(dyadicCenter i (squareIndex i x) - x) j| ≤ (2 : ℝ) ^ i / 2 := by
    change |dyadicCenter i (squareIndex i x) j - x j| ≤ _
    rw [abs_sub_comm]
    exact hh j
  have h := KPZ.norm_le_two_mul (by positivity) hcoord
  linarith

/-- The free shear cost is bounded in terms of two squared path
displacements. Young's inequality gives the same mean estimate as
Cauchy–Schwarz after averaging. -/
public theorem room_shear_cost_bound {t R ℓ A D e M : ℝ}
    (ht : 0 < t) (hℓ : 1 ≤ ℓ)
    (he₀ : 0 ≤ e) (hM₀ : 0 ≤ M) (he : e ≤ D + 3 * R / ℓ) (hM : M ≤ A + 4 * R) :
    e * M / t + e ^ 2 / (2 * t) ≤
      (2 * ℓ * D ^ 2 + A ^ 2 / ℓ + 34 * R ^ 2 / ℓ) / t := by
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hE : e ^ 2 ≤ 2 * D ^ 2 + 18 * (R / ℓ) ^ 2 := by
    have hh := pow_le_pow_left₀ he₀ he 2
    rw [show D + 3 * R / ℓ = D + 3 * (R / ℓ) by ring] at hh
    nlinarith only [hh, sq_nonneg (D - 3 * (R / ℓ))]
  have hQ : M ^ 2 ≤ 2 * A ^ 2 + 32 * R ^ 2 := by
    have hh := pow_le_pow_left₀ hM₀ hM 2
    nlinarith only [hh, sq_nonneg (A - 4 * R)]
  have hy : e * M ≤ (ℓ * e ^ 2 + M ^ 2 / ℓ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hh : 0 ≤ (ℓ * e - M) ^ 2 / ℓ := by positivity
    field_simp [hℓ₀.ne'] at hh ⊢
    nlinarith only [hh]
  rw [← div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ ht.le
  have hQ' := div_le_div_of_nonneg_right hQ hℓ₀.le
  have hE' := mul_le_mul_of_nonneg_left hE hℓ₀.le
  have hh : ℓ * (R / ℓ) ^ 2 = R ^ 2 / ℓ := by field_simp
  have he' : e ^ 2 ≤ ℓ * e ^ 2 := le_mul_of_one_le_left (sq_nonneg e) hℓ
  rw [mul_add, show ℓ * (18 * (R / ℓ) ^ 2) = 18 * (ℓ * (R / ℓ) ^ 2) by ring, hh] at hE'
  rw [add_div, show 2 * A ^ 2 / ℓ = 2 * (A ^ 2 / ℓ) by ring,
    show 32 * R ^ 2 / ℓ = 32 * (R ^ 2 / ℓ) by ring] at hQ'
  rw [show 34 * R ^ 2 / ℓ = 34 * (R ^ 2 / ℓ) by ring]
  nlinarith only [hy, hE', hQ', he']

end KPZ.Room
