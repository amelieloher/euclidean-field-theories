module

public import SigmaModel.Proofs.Loc.PressureNodes.Geometry
public import SigmaModel.Proofs.Loc.PressureNodes.Scalar
public import SigmaModel.Defs.Step.Prefix

/-! LocPressureNodes, passing the sampled estimates to the mesh statement (L3207–L3211). -/

public section

namespace SigmaModel.LocPressureNodes

open Real

/-- The estimate at a selected depth needs only comparable sides in the pinning window. -/
theorem mesh_of_estimate {n L i E t w bareMax : ℕ} [NeZero L] [NeZero t] [NeZero w]
    {β p B K C u : ℝ} (hL : 2 ≤ L) (ht : 3 ≤ t) (hw : 3 ≤ w)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hbare : 32 * K ^ 2 ≤ bareMax)
    (hasp : (w : ℝ) / K ≤ t ∧ (t : ℝ) ≤ K * w)
    (hu : 1 ≤ u) (hue : u = (w : ℝ) / (L : ℝ) ^ i)
    (hu1 : i ≠ 0 → B ^ (1 / 4 : ℝ) / L < u)
    (hlarge : 32 * K ≤ B ^ (1 / 4 : ℝ) / L)
    (estimate : ∀ (T W : ℕ) [NeZero T] [NeZero W], 3 ≤ T → 3 ≤ W →
      (4 ∣ T ∧ 4 ∣ W) ∨ (i = 0 ∧ T ≤ bareMax ∧ W ≤ bareMax) →
      (u / (2 * K) ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2 * K * u) →
      (u / (2 * K) ≤ (W : ℝ) ∧ (W : ℝ) ≤ 2 * K * u) →
      |excess n β p (towerSide L T i 0) (towerSide L W i 0) -
        locPressureRef n B (towerSide L T i 0) (towerSide L W i 0)| ≤
          C * locPressureErr E w B) :
    |excess n β p t w - locPressureRef n B t w| ≤
        (C + 16 * (L : ℝ) ^ 2) * locPressureErr E w B ∨
      ∃ h : ℕ, 1 ≤ h ∧ 3 + h ≤ h * (t / h) ∧ 3 + h ≤ h * (w / h) ∧
        ((h : ℝ) / w) ^ 2 ≤ (C + 16 * (L : ℝ) ^ 2) * locPressureErr E w B ∧
        ∀ (t' w' : ℕ) [NeZero t'] [NeZero w'], 3 ≤ t' → 3 ≤ w' → h ∣ t' → h ∣ w' →
          |(t' : ℝ) - t| ≤ 2 * h → |(w' : ℝ) - w| ≤ 2 * h →
          |excess n β p t' w' - locPressureRef n B t' w'| ≤
            (C + 16 * (L : ℝ) ^ 2) * locPressureErr E w B := by
  have hKp : 0 < K := by linarith
  have hw₀ : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hu₀ := zero_lt_one.trans_le hu
  have herr : 0 ≤ locPressureErr E w B := by
    unfold locPressureErr
    positivity [log_nonneg hB]
  have hc' : C * locPressureErr E w B ≤ (C + 16 * (L : ℝ) ^ 2) * locPressureErr E w B :=
    mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 16 * (L : ℝ) ^ 2 by positivity)) herr
  by_cases hsmall : u < 32 * K
  · have hi : i = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hlarge.trans (hu1 hn).le)) hsmall
    have huw : u = w := by simpa [hi] using hue
    have htw : (t : ℝ) ≤ bareMax := by
      have h := mul_le_mul_of_nonneg_left hsmall.le hKp.le
      rw [huw] at h
      nlinarith only [hasp.2, h, hbare]
    have hww : (w : ℝ) ≤ bareMax := by
      rw [huw] at hsmall
      nlinarith only [hsmall, hbare, mul_nonneg (show 0 ≤ K - 1 by linarith) hKp.le]
    have hlow : u / (2 * K) ≤ u / K := by
      exact div_le_div_of_nonneg_left hu₀.le hKp (by linarith)
    have hup : u ≤ K * u := by simpa using mul_le_mul_of_nonneg_right hK hu₀.le
    have hT : u / (2 * K) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * K * u := by
      rw [huw] at hlow hup ⊢
      exact ⟨hlow.trans hasp.1, hasp.2.trans (by linarith)⟩
    have hW : u / (2 * K) ≤ (w : ℝ) ∧ (w : ℝ) ≤ 2 * K * u := by
      rw [← huw]
      exact ⟨div_le_self hu₀.le (by linarith), by linarith⟩
    have h := estimate t w ht hw (Or.inr ⟨hi, by exact_mod_cast htw,
      by exact_mod_cast hww⟩) hT hW
    left
    simpa [towerSide, hi] using h.trans hc'
  · let ell := L ^ i
    have hell : 0 < ell := pow_pos (NeZero.pos L) _
    have he : 0 < (ell : ℝ) := by exact_mod_cast hell
    have hue' : u = (w : ℝ) / ell := by simpa [ell] using hue
    have hwue : (w : ℝ) = ell * u := by
      rw [hue']; field_simp
    have hbig : 32 * K ≤ (w : ℝ) / ell := by
      rw [← hue']
      exact le_of_not_gt hsmall
    obtain ⟨hpredT, hpredW⟩ := mesh_predecessors hell hK hasp.1 hbig
    have his := inverse_side (A := E) (L := L) (i := i) hB hL hw₀ hu₀
      (fun hi => by simpa [hi] using hue) hu1
    right
    refine ⟨4 * ell, by omega, hpredT, hpredW, ?_, ?_⟩
    · have heq : (((4 * ell : ℕ) : ℝ) / w) ^ 2 = 16 * u⁻¹ ^ 2 := by
        rw [hue', inv_div, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [heq]
      calc
        _ ≤ 16 * ((L : ℝ) ^ 2 * locPressureErr E w B) :=
          mul_le_mul_of_nonneg_left his (by norm_num)
        _ ≤ _ := by
          rw [add_mul]
          have := mul_nonneg hC herr
          linarith
    · intro t' w' _ _ ht' hw' htd hwd htdiff hwdiff
      obtain ⟨a, ha⟩ := htd
      obtain ⟨b, hb⟩ := hwd
      let T := 4 * a
      let W := 4 * b
      have htEq : t' = towerSide L T i 0 := by rw [ha]; simp [towerSide, T, ell]; ring
      have hwEq : w' = towerSide L W i 0 := by rw [hb]; simp [towerSide, W, ell]; ring
      have ha₀ : 0 < a := by
        by_contra! h
        rw [show a = 0 by omega, mul_zero] at ha
        omega
      have hb₀ : 0 < b := by
        by_contra! h
        rw [show b = 0 by omega, mul_zero] at hb
        omega
      have hT : 3 ≤ T := by dsimp [T]; omega
      have hW : 3 ≤ W := by dsimp [W]; omega
      let _ : NeZero T := ⟨by omega⟩
      let _ : NeZero W := ⟨by omega⟩
      have htdiff' : |(ell : ℝ) * T - t| ≤ 8 * ell := by
        rw [htEq] at htdiff
        norm_num [towerSide, ell, Nat.cast_mul, ← mul_assoc] at htdiff ⊢
        exact htdiff
      have hwdiff' : |(ell : ℝ) * W - w| ≤ 8 * ell := by
        rw [hwEq] at hwdiff
        norm_num [towerSide, ell, Nat.cast_mul, ← mul_assoc] at hwdiff ⊢
        exact hwdiff
      obtain ⟨hTb, hWb⟩ := sample_sides hell hK (le_of_not_gt hsmall) hwue hasp
        htdiff' hwdiff'
      have h := estimate T W hT hW (Or.inl ⟨dvd_mul_right 4 a, dvd_mul_right 4 b⟩) hTb hWb
      simpa only [← htEq, ← hwEq] using h.trans hc'

end SigmaModel.LocPressureNodes
