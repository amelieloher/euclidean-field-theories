module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.BandEstimate
public import SigmaModel.Proofs.Tilt.CumulantDiameter.CumulantBounds
public import SigmaModel.Proofs.Tilt.CumulantDiameter.FootprintLaws

/-! Proof of `TiltCumulantDiameter` (P2:L5247–5254). -/

public section

open Finset MeasureTheory SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltCumulantDiameter

private theorem exists_offset_bound (A : Finset (Site 0 0)) :
    ∃ H : ℕ, 0 < H ∧
      ∀ a ∈ A, a.1.valMinAbs.natAbs + 1 ≤ H ∧ a.2.valMinAbs.natAbs + 1 ≤ H := by
  let f (a : Site 0 0) := a.1.valMinAbs.natAbs + a.2.valMinAbs.natAbs
  refine ⟨1 + ∑ a ∈ A, f a, by positivity, ?_⟩
  intro a ha
  have hf : f a ≤ ∑ z ∈ A, f z := single_le_sum (fun _ _ => Nat.zero_le _) ha
  dsimp [f] at hf ⊢
  omega

private theorem balance_exponential (Q r d : ℝ) :
    Real.exp (r / 2 * d) * (Q * Real.exp (-r * d)) + 1 / Real.exp (r / 2 * d) =
      (Q + 1) * Real.exp (-(r / 2) * d) := by
  rw [one_div, ← Real.exp_neg]
  calc
    _ = Q * (Real.exp (r / 2 * d) * Real.exp (-r * d)) + Real.exp (-(r / 2 * d)) := by ring
    _ = _ := by
      rw [← Real.exp_add, show r / 2 * d + -r * d = -(r / 2) * d by ring, neg_mul]
      ring

private theorem absorb_bounded_diameter {K c d D : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hd : d ≤ D) :
    K ≤ (K * Real.exp (c * D)) * Real.exp (-c * d) := by
  rw [mul_assoc, ← Real.exp_add]
  have h : 0 ≤ c * D + -c * d := by linarith only [mul_le_mul_of_nonneg_left hd hc]
  exact le_mul_of_one_le_right hK (Real.one_le_exp_iff.mpr h)

/-- Uniform exponential decay of the mixed cumulant in the diameter of the anchors. -/
theorem proof : TiltCumulantDiameter.Stmt := by
  intro n hn
  obtain ⟨β₀, hβ₀, hband⟩ := exists_footprint_tv_bound n hn
  refine ⟨β₀, hβ₀, ?_⟩
  intro L hL a _b ha _hb M j A U p hU hp
  obtain ⟨H, hH, hA⟩ := exists_offset_bound A
  obtain ⟨D, Ctv, rate, hCtv, hrate, htv⟩ := hband p H hp hH a ha
  let k₀ := 2 * p - 1
  have hk₀ : k₀ + 1 = 2 * p := by dsimp [k₀]; omega
  let N := Fintype.card (A × Fin n)
  let T := U ^ (k₀ + 1) * (N : ℝ) ^ k₀ * (N * max 0 (M (k₀ + 1)))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨K₀, hK₀, hsmall⟩ := exists_cumulant_bound p hT
  obtain ⟨K₁, hK₁, hlarge⟩ := exists_cumulant_tv_bound p hp hT
  let c := rate / 2
  let C := K₀ * Real.exp (c * D) + K₁ * (Ctv + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, by dsimp [C]; positivity, hc, ?_⟩
  intro u hu β hβ J hJ hscale _hupper m hm _ _ _ X hX P hM x
  let Ω := Config (Site (m * L^J) (m * L^J)) n
  let Y := fun i => complexTest L j A X u (x i)
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : IsProbabilityMeasure P := isProbabilityMeasure_torusLaw (by omega) β _ _
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hXc := continuous_microscopicRead hX
  have hY (i : Fin p) : Continuous (Y i) := continuous_complexTest hXc L j A u (x i)
  have hTY (i : Fin p) : (∫ q, ‖Y i q‖ ^ (2 * p) ∂P) ≤ T := by
    rw [← hk₀]
    exact integral_complexTest_pow_le hXc L j A u hU hu (x i) k₀
      (fun z => (hM z (k₀ + 1)).2)
  obtain ⟨k, i, hd, he⟩ := exists_diameter_pair x
  rw [he]
  let d := siteDist (x k) (x i)
  change ‖Bg.jointCumulant P Y‖ ≤ C * Real.exp (-c * d)
  by_cases hD : D ≤ d
  · let F := fun i => footprint L J j A (x i)
    have hL' : 0 < L := by omega
    obtain ⟨I, hI, hIc, hTV⟩ := htv β hβ m (L^J) hm (pow_pos hL' _) hscale x i k F
      (fun l => hd l i) (fun l _ hy => mem_footprint_coords hL' hJ hA (x := x l) hy) hD
    obtain ⟨Z, μ, ν, htv', hZ, hEq, hzero, hMom⟩ :=
      exists_footprint_laws (by omega : 0 < n) hX u x I hI hIc
    let δ := Ctv * Real.exp (-rate * d)
    let B := Real.exp (c * d)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hB : 0 < B := Real.exp_pos _
    have hμ z := ((hMom z (2 * p)).1.le).trans (hTY z)
    have hν z := ((hMom z (2 * p)).2.le).trans (hTY z)
    rw [hEq]
    refine (hlarge _ μ ν Z hZ hμ hν hzero δ B hδ hB (htv'.trans_le hTV)).trans ?_
    change K₁ * (Real.exp (rate / 2 * d) * (Ctv * Real.exp (-rate * d)) +
      1 / Real.exp (rate / 2 * d)) ≤ _
    rw [balance_exponential, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le
  · refine (hsmall Ω P Y hY hTY).trans ?_
    refine (absorb_bounded_diameter (d := d) (D := D) hK₀.le hc.le
      (by exact_mod_cast (le_of_not_ge hD))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le

end SigmaModel.TiltCumulantDiameter
