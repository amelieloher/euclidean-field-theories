module

public import SigmaModel.Proofs.Excess.Doubling.Spectral
public import SigmaModel.Proofs.Excess.Doubling.Width

/-! CountDoublingStep.Stmt, L7249–L7268. -/

public section

namespace SigmaModel

namespace CountDoublingTools

theorem ratio_eq {n : ℕ} (D : CountFamily n) {β : ℝ} (hβ : 0 < β)
    (p t : ℝ) (w : ℕ) (hw : 3 ≤ w) :
    D.ratio β t w = 2 * D.g (fun _ => p) β t w - D.g (fun _ => p) β (2 * t) w := by
  simp only [CountFamily.ratio, CountFamily.s, CountFamily.g, CountFamily.eval,
    dite_eq_left hβ, dite_eq_left hw, CountSpectrum.realExcess]
  ring

theorem ratio_bounds {n : ℕ} (D : CountFamily n) {β t : ℝ} (hβ : 0 < β)
    (ht : 2 ≤ t) (w : ℕ) (hw : 3 ≤ w) :
    0 ≤ D.ratio β t w ∧
    D.s β t w ≤ Real.exp (D.ratio β t w) - 1 ∧
    (D.ratio β t w ≤ 1 / 4 → D.ratio β (2 * t) w ≤ 4 * D.ratio β t w ^ 2) := by
  obtain ⟨hs, hu, hle, hsq⟩ := excited_bounds (D β hβ w hw) ht
  obtain ⟨hJ, he, hq⟩ := log_ratio_bounds hs hu hle hsq
  have hn := (excited_bounds (D β hβ w hw) (show 2 ≤ 2 * t by linarith)).2.1
  have hn' := Real.log_nonneg (show 1 ≤ 1 + (D β hβ w hw).excited (2 * (2 * t)) by linarith)
  simp only [CountFamily.ratio, CountFamily.s, CountFamily.eval, dite_eq_left hβ, dite_eq_left hw]
  refine ⟨hJ, he, fun h => ?_⟩
  linarith [hq h]

private theorem ratio_width {n : ℕ} (D : CountFamily n) {β : ℝ} (hβ : 0 < β)
    (p : ℝ) (hm : CountMesh (D.g (fun _ => p) β))
    (b v : ℕ) (hb : 8 ≤ b) (he : Even b) (hv : b ≤ v) (hv' : v ≤ 2 * b) :
    D.ratio β ((b : ℝ) / 2) v ≤ 3 * D.ratio β ((b : ℝ) / 2) b := by
  obtain ⟨k, rfl⟩ := he
  have hk : 3 ≤ k := by omega
  have hkt : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hJ := (ratio_bounds D hβ hkt (k + k) (by omega)).1
  rw [ratio_eq D hβ p _ _ (by omega)] at hJ
  have hh : (2 * k : ℕ) = k + k := by omega
  have h := mesh_ratio_width (D.g (fun _ => p) β) hm k v hk
    (by omega) (by omega) (by simpa only [hh, Nat.cast_add, two_mul] using hJ)
  have hhalf : ((k + k : ℕ) : ℝ) / 2 = k := by push_cast; ring
  rw [hhalf, ratio_eq D hβ p _ _ (by omega), ratio_eq D hβ p _ _ (by omega)]
  simpa only [hh, Nat.cast_add, two_mul] using h

end CountDoublingTools

open CountDoublingTools

theorem CountDoublingStep.proof : CountDoublingStep.Stmt := by
  intro n _ β p D hβ _ hm
  dsimp only
  intro b hb he hj
  have hbt : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hJ := (ratio_bounds D hβ (show 2 ≤ (b : ℝ) / 2 by linarith) b (by omega)).1
  have hwidth : ∀ v : ℕ, b ≤ v → v ≤ 2 * b →
      0 ≤ D.ratio β ((b : ℝ) / 2) v ∧
      D.ratio β ((b : ℝ) / 2) v ≤ 3 * D.ratio β ((b : ℝ) / 2) b ∧
      D.s β ((b : ℝ) / 2) v ≤ Real.exp (3 * D.ratio β ((b : ℝ) / 2) b) - 1 := by
    intro v hv hv'
    have h := ratio_bounds D hβ (show 2 ≤ (b : ℝ) / 2 by linarith) v (by omega)
    have hw := ratio_width D hβ p hm b v hb he hv hv'
    exact ⟨h.1, hw, h.2.1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hw) _)⟩
  have ht : ∀ v : ℕ, b ≤ v → v ≤ 2 * b →
      D.ratio β b v ≤ 4 * D.ratio β ((b : ℝ) / 2) v ^ 2 := by
    intro v hv hv'
    have h := (ratio_bounds D hβ (show 2 ≤ (b : ℝ) / 2 by linarith) v (by omega)).2.2
      (by linarith [(hwidth v hv hv').2.1])
    rwa [show 2 * ((b : ℝ) / 2) = b by ring] at h
  have h1 := ht b le_rfl (by omega)
  have h2 : D.ratio β b (2 * b) ≤ 36 * D.ratio β ((b : ℝ) / 2) b ^ 2 := by
    have h := hwidth (2 * b) (by omega) le_rfl
    have hsq := pow_le_pow_left₀ h.1 h.2.1 2
    linarith only [ht (2 * b) (by omega) le_rfl, show
      4 * D.ratio β ((b : ℝ) / 2) (2 * b) ^ 2 ≤
        36 * D.ratio β ((b : ℝ) / 2) b ^ 2 by nlinarith only [hsq]]
  refine ⟨hwidth, h2, ?_⟩
  rw [ratio_eq D hβ p _ _ (by omega)] at h1 h2
  have hsym := hm.2.1 (2 * b) b (by omega) (by omega)
  push_cast at hsym ⊢
  rw [hsym] at h1
  nlinarith only [h1, h2]

end SigmaModel
