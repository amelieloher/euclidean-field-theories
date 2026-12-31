module

public import SigmaModel.Defs.Mass.Angles
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Loc.Difference.RatioBounds

/-! Bounds on the logarithmic rotation profile, L6300–L6301 and L6320–L6324. -/

public section

namespace SigmaModel.MassTestResidual

open CostTuples

noncomputable section

private def clamp (ℓ M r : ℝ) : ℝ := max (2 * ℓ) (min (M / 4) r)

private theorem clamp_bounds {ℓ M : ℝ} (hM : 64 * ℓ ≤ M) (hℓ : 0 < ℓ) (r : ℝ) :
    2 * ℓ ≤ clamp ℓ M r ∧ clamp ℓ M r ≤ M / 4 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem log_denom {ℓ M : ℝ} (hM : 64 * ℓ ≤ M) (hℓ : 0 < ℓ) :
    0 < Real.log 8 ∧ Real.log 8 ≤ Real.log (M / (8 * ℓ)) := by
  refine ⟨Real.log_pos (by norm_num), Real.log_le_log (by norm_num) ?_⟩
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem logProfile_clamp {ℓ M : ℝ} (hM : 64 * ℓ ≤ M) (hℓ : 0 < ℓ) (r : ℝ) :
    massLogProfile ℓ M r =
      (Real.log (M / 4) - Real.log (clamp ℓ M r)) / Real.log (M / (8 * ℓ)) := by
  have hd := log_denom hM hℓ
  have hp : 0 < M / 4 := by linarith
  have he : Real.log (M / (8 * ℓ)) = Real.log (M / 4) - Real.log (2 * ℓ) := by
    rw [← Real.log_div hp.ne' (by positivity : 2 * ℓ ≠ 0)]
    congr 1
    ring
  unfold massLogProfile clamp
  split_ifs with hr hs
  · rw [max_eq_left ((min_le_right _ _).trans hr), ← he, div_self (hd.1.trans_le hd.2).ne']
  · rw [min_eq_left hs, max_eq_right (by linarith), sub_self, zero_div]
  · rw [min_eq_right (le_of_not_ge hs), max_eq_right (le_of_not_ge hr),
      ← Real.log_div hp.ne' (by linarith : r ≠ 0)]
    congr 2
    ring

private theorem logProfile_bounds {ℓ M : ℝ} (hM : 64 * ℓ ≤ M) (hℓ : 0 < ℓ) (r : ℝ) :
    0 ≤ massLogProfile ℓ M r ∧ massLogProfile ℓ M r ≤ 1 := by
  rw [logProfile_clamp hM hℓ]
  have hd := log_denom hM hℓ
  have hc := clamp_bounds hM hℓ r
  have hp : 0 < clamp ℓ M r := by linarith [hc.1]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hp hc.2)) (hd.1.trans_le hd.2).le
  · apply (div_le_one (hd.1.trans_le hd.2)).mpr
    have h := Real.log_le_log (show 0 < 2 * ℓ by positivity) hc.1
    rw [show M / (8 * ℓ) = (M / 4) / (2 * ℓ) by ring,
      Real.log_div (by linarith : M / 4 ≠ 0) (by positivity : 2 * ℓ ≠ 0)]
    linarith

/-- The log ramp on its full real domain has a uniform Lipschitz bound. -/
theorem logProfile_diff {ℓ M : ℝ} (hM : 64 * ℓ ≤ M) (hℓ : 0 < ℓ) (r s : ℝ) :
    |massLogProfile ℓ M r - massLogProfile ℓ M s| ≤
      (Real.log 8)⁻¹ / ℓ * |r - s| := by
  have hd := log_denom hM hℓ
  have hc := clamp_bounds hM hℓ r
  have hc' := clamp_bounds hM hℓ s
  have hclamp : |clamp ℓ M r - clamp ℓ M s| ≤ |r - s| := by
    unfold clamp
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le ?_ ?_
    · simp
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  rw [logProfile_clamp hM hℓ, logProfile_clamp hM hℓ, ← sub_div, abs_div,
    abs_of_pos (hd.1.trans_le hd.2)]
  rw [show (Real.log (M / 4) - Real.log (clamp ℓ M r)) -
      (Real.log (M / 4) - Real.log (clamp ℓ M s)) =
      Real.log (clamp ℓ M s) - Real.log (clamp ℓ M r) by ring, abs_sub_comm]
  have h := LocRegionDifference.abs_log_sub_le_ratio
    (show 0 < clamp ℓ M r by linarith [hc.1])
    (show 0 < clamp ℓ M s by linarith [hc'.1])
  calc
    _ ≤ (|clamp ℓ M r - clamp ℓ M s| / min (clamp ℓ M r) (clamp ℓ M s)) /
        Real.log (M / (8 * ℓ)) := div_le_div_of_nonneg_right h (hd.1.trans_le hd.2).le
    _ ≤ (|r - s| / ℓ) / Real.log 8 := by
      apply div_le_div₀ (by positivity) _ hd.1 hd.2
      exact div_le_div₀ (abs_nonneg _) hclamp hℓ
        (le_min (by linarith [hc.1]) (by linarith [hc'.1]))
    _ = _ := by ring

private theorem valMinAbs_offset {R M d : ℕ} [NeZero R] (hR : 4 * (M + 2) ≤ R)
    (hd : d ≤ M) {u : ℕ} (hu : u < 2 * M) :
    (((u : ZMod R) - (d : ZMod R)).valMinAbs : ℤ) = (u : ℤ) - d := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · push_cast
    rfl
  · simp only [Set.mem_Ioc]
    omega

/-- The profile is bounded by one at every site. -/
theorem profile_abs_le_one {R ℓ M : ℕ} [NeZero R] (hℓ : 0 < ℓ) (hM : 64 * ℓ ≤ M)
    (o x : Site R R) : |massRotationProfile o ℓ M x| ≤ 1 := by
  unfold massRotationProfile
  split_ifs
  · have h := logProfile_bounds (ℓ := (ℓ : ℝ)) (M := (M : ℝ))
      (by exact_mod_cast hM) (by exact_mod_cast hℓ)
        (max (|((x.1 - o.1).valMinAbs : ℝ) - ((ℓ : ℝ) - 1) / 2|)
          (|((x.2 - o.2).valMinAbs : ℝ) - ((ℓ : ℝ) - 1) / 2|))
    exact (abs_of_nonneg h.1).symm ▸ h.2
  · norm_num

/-- Profile differences along offsets of an embedded square. -/
theorem profile_offset_diff {R ℓ M : ℕ} [NeZero R] (hℓ : 0 < ℓ) (hM : 64 * ℓ ≤ M)
    (hR : 4 * (M + 2) ≤ R) (o x : Site R R) {u v : ℕ} (hu : u < M) (hv : v < M)
    (hx : x ∈ massRotationBox o ℓ M)
    (hy : squareCorner x u v ∈ massRotationBox o ℓ M) :
    |massRotationProfile o ℓ M (squareCorner x u v) - massRotationProfile o ℓ M x| ≤
      (Real.log 8)⁻¹ / ℓ * (max u v : ℕ) := by
  let d := (M - ℓ) / 2
  let z := o - ((d : ZMod R), (d : ZMod R))
  change x ∈ square z M at hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  have hd : d ≤ M := by dsimp [d]; omega
  have hval (p q : ℕ) (hp : p < 2 * M) (hq : q < 2 * M) :
      ((squareCorner z p q).1 - o.1).valMinAbs = (p : ℤ) - d ∧
        ((squareCorner z p q).2 - o.2).valMinAbs = (q : ℤ) - d := by
    constructor
    · rw [show (squareCorner z p q).1 - o.1 = (p : ZMod R) - d by
          simp [squareCorner, z]; abel]
      exact valMinAbs_offset hR hd hp
    · rw [show (squareCorner z p q).2 - o.2 = (q : ZMod R) - d by
          simp [squareCorner, z]; abel]
      exact valMinAbs_offset hR hd hq
  have h₁ := hval i j (by omega) (by omega)
  have h₂ := hval (i + u) (j + v) (by omega) (by omega)
  rw [squareCorner_add] at hy ⊢
  change squareCorner z i j ∈ massRotationBox o ℓ M at hx
  unfold massRotationProfile
  rw [ite_eq_left hy, ite_eq_left hx, h₁.1, h₁.2, h₂.1, h₂.2]
  push_cast
  let c := ((ℓ : ℝ) - 1) / 2
  have hrad :
      |max (|(i : ℝ) + u - d - c|) (|(j : ℝ) + v - d - c|) -
        max (|(i : ℝ) - d - c|) (|(j : ℝ) - d - c|)| ≤ (max u v : ℕ) := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [show (i : ℝ) + u - d - c - (i - d - c) = u by ring, abs_of_nonneg (by positivity)]
      exact_mod_cast le_max_left u v
    · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [show (j : ℝ) + v - d - c - (j - d - c) = v by ring, abs_of_nonneg (by positivity)]
      exact_mod_cast le_max_right u v
  exact (logProfile_diff (ℓ := (ℓ : ℝ)) (M := (M : ℝ))
    (by exact_mod_cast hM) (by exact_mod_cast hℓ) _ _).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_max, c] using hrad) (by positivity))

end

end SigmaModel.MassTestResidual
