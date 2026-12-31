module

public import SigmaModel.Defs.Loc.Pressure

/-! LocPressureNodes, rectangular mesh geometry (L3207–L3211). -/

public section

namespace SigmaModel.LocPressureNodes

/-- A single aspect constant controls both coordinates. -/
theorem aspect_sides {r₀ r₁ K : ℝ} {t w : ℕ} (hw : 0 < (w : ℝ))
    (_hK : 1 ≤ K) (h₀ : 1 / K ≤ r₀) (h₁ : r₁ ≤ K)
    (hasp : LocAspect r₀ r₁ t w) :
    (w : ℝ) / K ≤ t ∧ (t : ℝ) ≤ K * w := by
  obtain ⟨hlo, hhi⟩ := hasp
  have h := (le_div_iff₀ hw).mp (h₀.trans hlo)
  refine ⟨?_, (div_le_iff₀ hw).1 (hhi.trans h₁)⟩
  convert h using 1; ring

/-- The aspect interval remains bounded for sides comparable to the reference current side. -/
theorem aspect_of_comparable {K u : ℝ} {t w : ℕ}
    (hK : 1 ≤ K) (hu : 0 < u)
    (ht : u / (2 * K) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * K * u)
    (hw : u / (2 * K) ≤ (w : ℝ) ∧ (w : ℝ) ≤ 2 * K * u) :
    LocAspect (1 / (4 * K ^ 2)) (4 * K ^ 2) t w := by
  have hKp : 0 < K := by linarith
  have hwp := (div_pos hu (by positivity : 0 < 2 * K)).trans_le hw.1
  constructor
  · apply (le_div_iff₀ hwp).2
    calc
      _ ≤ (1 / (4 * K ^ 2)) * (2 * K * u) :=
        mul_le_mul_of_nonneg_left hw.2 (by positivity)
      _ = u / (2 * K) := by field_simp; ring
      _ ≤ _ := ht.1
  · apply (div_le_iff₀ hwp).2
    calc
      _ ≤ 2 * K * u := ht.2
      _ = (4 * K ^ 2) * (u / (2 * K)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw.1 (by positivity)

private theorem mesh_floor {x h : ℕ} (hh : 0 < h) (hx : 3 + 2 * h ≤ x) :
    3 + h ≤ h * (x / h) := by
  have hmod := Nat.mod_lt x hh
  have hdiv := Nat.div_add_mod x h
  omega

/-- The mesh has enough predecessors for the two extrapolations in L3214. -/
theorem mesh_predecessors {ell t w : ℕ} (hell : 0 < ell) {K : ℝ}
    (hK : 1 ≤ K) (ht : (w : ℝ) / K ≤ t)
    (hu : 32 * K ≤ (w : ℝ) / ell) :
    3 + 4 * ell ≤ (4 * ell) * (t / (4 * ell)) ∧
      3 + 4 * ell ≤ (4 * ell) * (w / (4 * ell)) := by
  have he : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hKp : 0 < K := by linarith
  have hu' := (le_div_iff₀ he).1 hu
  have hwt : (32 : ℝ) * ell ≤ t := by
    apply le_trans _ ht
    apply (le_div_iff₀ hKp).2
    linarith
  have hww : (32 : ℝ) * ell ≤ w := by
    linarith only [hu', mul_le_mul_of_nonneg_right hK he.le]
  have ht' : 32 * ell ≤ t := by exact_mod_cast hwt
  have hw' : 32 * ell ≤ w := by exact_mod_cast hww
  exact ⟨mesh_floor (by omega) (by omega), mesh_floor (by omega) (by omega)⟩

/-- The nearby sampled sides, divided by the observation spacing, are comparable to u. -/
theorem sample_sides {ell t w T W : ℕ} (hell : 0 < ell) {K u : ℝ}
    (hK : 1 ≤ K) (hu : 32 * K ≤ u) (hue : (w : ℝ) = ell * u)
    (ht : (w : ℝ) / K ≤ t ∧ (t : ℝ) ≤ K * w)
    (hT : |(ell : ℝ) * T - t| ≤ 8 * ell)
    (hW : |(ell : ℝ) * W - w| ≤ 8 * ell) :
    (u / (2 * K) ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2 * K * u) ∧
    (u / (2 * K) ≤ (W : ℝ) ∧ (W : ℝ) ≤ 2 * K * u) := by
  have he : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hKp : 0 < K := by linarith
  have hu0 : 0 < u := by linarith
  have hTd := abs_le.mp hT
  have hWd := abs_le.mp hW
  have hlow : u / K - 8 ≤ T := by
    apply (le_of_mul_le_mul_left ?_ he)
    rw [mul_sub, ← mul_div_assoc, ← hue]
    linarith only [ht.1, hTd.1]
  have hhigh : (T : ℝ) ≤ K * u + 8 := by
    apply (le_of_mul_le_mul_left ?_ he)
    rw [mul_add, ← mul_assoc, mul_comm (ell : ℝ) K, mul_assoc, ← hue]
    linarith only [ht.2, hTd.2]
  have hWlow : u - 8 ≤ W := by
    apply (le_of_mul_le_mul_left ?_ he)
    rw [mul_sub, ← hue]
    linarith only [hWd.1]
  have hWhigh : (W : ℝ) ≤ u + 8 := by
    apply (le_of_mul_le_mul_left ?_ he)
    rw [mul_add, ← hue]
    linarith only [hWd.2]
  have h16 : 16 ≤ u / K := (le_div_iff₀ hKp).2 (by linarith)
  have hhalf : u / (2 * K) = u / K / 2 := by ring
  have hku : u ≤ K * u := by
    simpa using mul_le_mul_of_nonneg_right hK hu0.le
  have huk : u / K ≤ u := div_le_self hu0.le hK
  rw [hhalf]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end SigmaModel.LocPressureNodes
