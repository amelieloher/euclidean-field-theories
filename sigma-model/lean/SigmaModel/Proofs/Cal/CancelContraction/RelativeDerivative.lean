module

public import SigmaModel.Proofs.Cal.CancelContraction.ClippedPlateau
public import SigmaModel.Proofs.Cal.CancelContraction.Rotation
public import SigmaModel.Proofs.Stiff.ChainConditional

/-!
# Pointwise derivative of the clipped remainder, P2:L4944–4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg

variable {s : Schedule} {hs : s.Valid} {l m : ℕ} {i : Fin (s.J+1)}
  {x : s.LevelSite true i} {ε a C k : ℝ} {S : SmoothTests s l} {χ : PassProfile 1 2}

private theorem weighted_derivative (hder : S.derivativeLe hs i x m ε a)
    {q : Level s true i} (hq : cancelGood i x m ε q) (hk : 0 ≤ k)
    (v : s.LevelSite true i → Amb s.n)
    (hv : ∀ z, inner ℝ (q z : Amb s.n) (v z) = 0)
    (hsize : ∀ z, ‖v z‖ ≤ k * siteDist z x) :
    ‖fderiv ℝ (normalizedExtension (S.remainder i x)) (ambientConfig q) v‖ ≤ a*k := by
  rcases hk.eq_or_lt with he | hp
  · subst k
    have hn (z : s.LevelSite true i) : v z = 0 := by simpa using hsize z
    have hz : v = 0 := funext hn
    simp [hz]
  · have h := hder q hq (k⁻¹ • v) fun z => by
      simp only [Pi.smul_apply, real_inner_smul_right, hv z, mul_zero, true_and,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
      apply (inv_mul_le_iff₀ hp).2
      exact (hsize z).trans (by nlinarith)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at h
    simpa [mul_comm] using (inv_mul_le_iff₀ hp).1 h

/-- A bad bond is detected by the sum of deviations from the predicted spins. -/
private theorem threshold_le_errors
    (q : Level s true i) (T : s.LevelSite true i → Amb s.n)
    (hT : ∀ b ∈ internalBonds hs i x m, ‖T b.1 - T b.tip‖ ≤ ε/2)
    (hshort : ¬ ∀ b ∈ internalBonds hs i x m, chord q b < ε) :
    ε/2 ≤ 2 * ∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖ := by
  classical
  push Not at hshort
  obtain ⟨b, hb, hlong⟩ := hshort
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.1 hb).2
  let h := fun z => ‖(q z : Amb s.n) - T z‖
  have h₁ := Finset.single_le_sum (f := h) (fun z _ => norm_nonneg _) hb₁
  have h₂ := Finset.single_le_sum (f := h) (fun z _ => norm_nonneg _) hb₂
  have ht : chord q b ≤ h b.1 + ‖T b.1 - T b.tip‖ + h b.tip := by
    unfold chord h
    calc
      _ ≤ ‖(q b.1 : Amb s.n) - T b.1‖ + ‖T b.1 - (q b.tip : Amb s.n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by
        have h' := norm_sub_le_norm_sub_add_norm_sub (T b.1) (T b.tip) (q b.tip : Amb s.n)
        rw [norm_sub_rev (T b.tip) (q b.tip : Amb s.n)] at h'
        linarith
  linarith [hT b hb]

/-- Relative rotations gain the inverse block side. The global bound on the clipped
derivative charges any failure of the short-bond condition to the spin readout errors. -/
theorem relative_derivative_le
    (ha : 0 ≤ a) (hε : 0 < ε) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hder : S.derivativeLe hs i x m ε a)
    (q : Level s true i) (T : s.LevelSite true i → Amb s.n)
    (hT : ∀ b ∈ internalBonds hs i x m, ‖T b.1 - T b.tip‖ ≤ ε/2)
    (v : s.LevelSite true i → Amb s.n)
    (hv : ∀ z, inner ℝ (q z : Amb s.n) (v z) = 0)
    (hsize : ∀ z, ‖v z‖ ≤ k * siteDist z x)
    (hclip : ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball x m, ‖v z‖ ≤ M) →
      ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε))
        (ambientConfig q) v‖ ≤ C*a*M) :
    ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε)) (ambientConfig q) v‖ ≤
      a*k + (8*C*a*k*m/ε) * ∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖ := by
  have := s.levelNeZero hs true i
  by_cases h : ∀ b ∈ internalBonds hs i x m, chord q b < ε
  · rw [clippedRemainder_derivative_eq χ hε q h]
    refine (weighted_derivative hder (fun b h₁ h₂ => ?_) hk v hv hsize).trans
      (le_add_of_nonneg_right (by positivity))
    exact (h b (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩)).le.trans (by linarith)
  · have hh := threshold_le_errors q T hT h
    have hglob := hclip (k*(2*m)) (by positivity) fun z hz => by
      refine (hsize z).trans (mul_le_mul_of_nonneg_left ?_ hk)
      rw [Bg.PathGeometry.dist_comm]
      exact_mod_cast ChainConditional.siteDist_le_of_mem_ball hz
    refine hglob.trans (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg ha hk)))
    have hh' : 1 ≤ 4 / ε * ∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε, one_mul]
      linarith
    calc C*a*(k*(2*m))
      ≤ (C*a*(k*(2*m))) * (4 / ε * ∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖) :=
        le_mul_of_one_le_right (by positivity) hh'
      _ = _ := by ring

end SigmaModel.CalCancelContraction
