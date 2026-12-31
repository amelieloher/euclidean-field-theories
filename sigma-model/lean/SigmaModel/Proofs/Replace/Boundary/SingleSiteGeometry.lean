module

public import SigmaModel.Proofs.Replace.Boundary.Geometry

/-! Geometric support and chord bounds for CompactReplaceSingleSite (P2:L1400–1404). -/

public section

namespace SigmaModel.Replace
open Compact CompactPass Bg.PathGeometry

theorem touchingBonds_inside {R : ℕ} [NeZero R] (o : Site R R) (m : ℕ) :
    touchingBonds (ball o m) ⊆ insideBonds (ball o (m+1)) := by
  intro e he
  have hstep : siteDist e.1 e.tip ≤ 1 := dist_step_le e
  have h₁ := ScreenChains.maxDist_triangle o e.1 e.tip
  have h₂ := ScreenChains.maxDist_triangle o e.tip e.1
  have h₃ := maxDist_le_dist e.1 e.tip
  have h₄ := maxDist_le_dist e.tip e.1
  rw [dist_comm e.tip e.1] at h₄
  simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and, mem_ball_iff] at he
  rw [mem_insideBonds]
  simp only [mem_ball_iff]
  omega

theorem touching_singleton_le {R : ℕ} [NeZero R] {o y : Site R R} {m : ℕ}
    (hy : y ∈ ball o m) :
    touchingBonds ({y} : Finset (Site R R)) ⊆ touchingBonds (ball o m) := by
  intro e he
  simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at he
  simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases he with h | h
  · exact Or.inl (h ▸ hy)
  · exact Or.inr (h ▸ hy)

theorem chord_change_single {R : ℕ} {q v : Config (Site R R) 3} {y : Site R R}
    (h : ∀ z ≠ y, v z = q z) {a : ℝ} (ha : 0 ≤ a)
    (hy : ‖(v y : Amb 3) - q y‖ ≤ a) (e : Bond R) :
    chord v e ≤ chord q e + 2*a := by
  have hall (z : Site R R) : ‖(v z : Amb 3) - q z‖ ≤ a := by
    by_cases hz : z = y
    · simpa [hz] using hy
    · simp [h _ hz, ha]
  unfold chord
  have he : (v e.1 : Amb 3) - v e.tip =
      ((v e.1 : Amb 3) - q e.1) + ((q e.1 : Amb 3) - q e.tip) -
        ((v e.tip : Amb 3) - q e.tip) := by abel
  rw [he]
  have hh := norm_sub_le (((v e.1 : Amb 3) - q e.1) + ((q e.1 : Amb 3) - q e.tip))
    ((v e.tip : Amb 3) - q e.tip)
  have hh' := norm_add_le ((v e.1 : Amb 3) - q e.1) ((q e.1 : Amb 3) - q e.tip)
  linarith [hall e.1, hall e.tip]

theorem one_site_geometry {R : ℕ} [NeZero R] (P : Problem R) (hP : P.Local)
    {M τ : ℝ} (hM : 10 < M) (hτ : P.d.τ = τ)
    (hu : P.u ≤ 1/16) (hsmall : 4*P.u < τ/8)
    {y : Site R R} (hy : y ∈ ball P.x (radius (6/P.u)))
    (v : Config (Site R R) 3) (hv : ∀ z ≠ y, v z = P.q z)
    (hdisp : ‖(v y : Amb 3) - P.q y‖ ≤ P.u) :
    v ∈ chart (τ/8) ∧
    (∀ e ∈ touchingBonds ({y} : Finset (Site R R)), chord v e ≤ M*P.u) ∧
    (∀ z ∉ ball P.x (radius (4*P.u^(-5/4:ℝ))), v z = P.q z) ∧
    ∀ e ∈ touchingBonds (ball P.x (radius (4*P.u^(-5/4:ℝ)))), chord v e ≤ M*P.u := by
  have hδ : 0 < P.d.δ := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := hδ.trans_le hP.2.2.1
  have hpow : 2 ≤ P.u ^ (-1/4:ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos hp hu (by norm_num : (-1/4:ℝ) ≤ 0)
    have he : (1/16:ℝ)^(-1/4:ℝ) = 2 := by
      rw [show (1/16:ℝ) = (2:ℝ)^(-4:ℝ) by norm_num]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      norm_num
    rwa [he] at h
  have hscale : P.u^(-5/4:ℝ) = P.u⁻¹ * P.u^(-1/4:ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp]
    congr 1
    ring
  have hle : 6/P.u ≤ 4*P.u^(-5/4:ℝ) := by
    rw [hscale, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp.le),
      inv_nonneg.mpr hp.le]
  have hlarge : 1 ≤ P.u^(-5/4:ℝ) := by
    rw [hscale]
    have h := (one_le_inv₀ hp).mpr (by linarith : P.u ≤ 1)
    nlinarith
  let m := radius (4*P.u^(-5/4:ℝ))
  have hym : y ∈ ball P.x m := (mem_ball_iff _ _ _).mpr
    (((mem_ball_iff _ _ _).mp hy).trans (Nat.floor_mono hle))
  have hm : m+1 ≤ radius (50*P.u^(-5/4:ℝ)) := by
    have h := Nat.floor_le (show 0 ≤ 4*P.u^(-5/4:ℝ) by positivity)
    apply Nat.le_floor
    push_cast
    dsimp [m, radius]
    linarith
  have hch (e : Bond R) (he : e ∈ touchingBonds (ball P.x m)) : chord v e ≤ 4*P.u := by
    have he' := touchingBonds_inside P.x m he
    have hsub : ball P.x (m+1) ⊆ ball P.x (radius (50*P.u^(-5/4:ℝ))) := by
      intro z hz
      rw [mem_ball_iff] at hz ⊢
      exact hz.trans hm
    have hc := hP.2.2.2.2 e (insideBonds_mono hsub he')
    linarith [chord_change_single hv hp.le hdisp e]
  have hch' (e : Bond R) (he : e ∈ touchingBonds ({y} : Finset (Site R R))) :
      chord v e ≤ 4*P.u := hch e (touching_singleton_le hym he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ touchingBonds ({y} : Finset (Site R R))
    · exact (hch' e he).trans_lt hsmall
    · simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_or] at he
      rw [chord, hv _ he.1, hv _ he.2, ← chord]
      rw [← hτ]
      exact hP.2.1 e
  · intro e he
    exact (hch' e he).trans (by nlinarith)
  · intro z hz
    exact hv z (fun he => hz (he ▸ hym))
  · intro e he
    exact (hch e he).trans (by nlinarith)

end SigmaModel.Replace
