module

public import SigmaModel.Statements.FormCalc.Score
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Label energy for ScreenBallEnergy (L5735–L5740 and L5804–L5808)

The square root of the restricted pair energy obeys the triangle inequality, both
on each fibre and after taking the exterior (L^2) norm.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open MeasureTheory FormCalc
open scoped ENNReal

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

/-- The energy of the two components of a minimal pair at the observed labels. -/
@[expose] noncomputable def restrictedCost (v : ι → ℝ) (S : Finset ι) (U : FormSp ℝ ν 1) : ℝ :=
  ∑ x ∈ S, labelCost v U x

theorem labelCost_nonneg (H : SitePairBounds.Stmt) (v : ι → ℝ)
    (U : FormSp ℝ ν 1) (x : ι) : 0 ≤ labelCost v U x := by
  let p := minPair (extGraph ℝ ν v 1) U
  exact add_nonneg ((H ℝ ι n 0 ν p.fst p.fst).2.1 x).1
    ((H ℝ ι n 1 ν p.snd p.snd).2.1 x).1

theorem restrictedCost_nonneg (H : SitePairBounds.Stmt) (v : ι → ℝ) (S : Finset ι)
    (U : FormSp ℝ ν 1) : 0 ≤ restrictedCost v S U :=
  Finset.sum_nonneg fun x _ => labelCost_nonneg H v U x

theorem restrictedCost_univ (H : SitePairBounds.Stmt) (v : ι → ℝ)
    (U : FormSp ℝ ν 1) : restrictedCost v Finset.univ U = minCost v U := by
  let p := minPair (extGraph ℝ ν v 1) U
  change ∑ x, (siteEnergy p.fst x + siteEnergy p.snd x) = ‖p‖ ^ 2
  rw [Finset.sum_add_distrib, (H ℝ ι n 0 ν p.fst p.fst).1, (H ℝ ι n 1 ν p.snd p.snd).1,
    WithLp.prod_norm_sq_eq_of_L2]

theorem restrictedCost_le_minCost (H : SitePairBounds.Stmt) (v : ι → ℝ) (S : Finset ι)
    (U : FormSp ℝ ν 1) : restrictedCost v S U ≤ minCost v U := by
  rw [← restrictedCost_univ H]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
    labelCost_nonneg H v U x

private theorem pair_norm (a b : ℝ) : ‖WithLp.toLp 2 (a, b)‖ = √(a ^ 2 + b ^ 2) := by
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (a, b)))]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem restrictedCost_add (H : SitePairBounds.Stmt) (v : ι → ℝ) (S : Finset ι)
    (U U' : FormSp ℝ ν 1) :
    √(restrictedCost v S (U + U')) ≤ √(restrictedCost v S U) + √(restrictedCost v S U') := by
  let G := extGraph ℝ ν v 1
  let p := minPair G U
  let q := minPair G U'
  have hadd : minPair G (U + U') = p + q := by
    unfold p q minPair
    rw [← map_add]
    apply congrArg G.starProjection
    apply WithLp.ofLp_injective
    simp
  let e₁ (Z : FormSp ℝ ν 1) := ∑ x ∈ S, siteEnergy Z x
  let e₂ (Z : FormSp ℝ ν 2) := ∑ x ∈ S, siteEnergy Z x
  have hn₁ (Z : FormSp ℝ ν 1) : 0 ≤ e₁ Z :=
    Finset.sum_nonneg fun x _ => ((H ℝ ι n 0 ν Z Z).2.1 x).1
  have hn₂ (Z : FormSp ℝ ν 2) : 0 ≤ e₂ Z :=
    Finset.sum_nonneg fun x _ => ((H ℝ ι n 1 ν Z Z).2.1 x).1
  have h₁ : √(e₁ (p + q).fst) ≤ √(e₁ p.fst) + √(e₁ q.fst) := by
    simpa only [e₁, WithLp.add_fst, one_mul] using
      (H ℝ ι n 0 ν p.fst q.fst).2.2.2 S (fun _ => 1) (by simp)
  have h₂ : √(e₂ (p + q).snd) ≤ √(e₂ p.snd) + √(e₂ q.snd) := by
    simpa only [e₂, WithLp.add_snd, one_mul] using
      (H ℝ ι n 1 ν p.snd q.snd).2.2.2 S (fun _ => 1) (by simp)
  simp only [restrictedCost, labelCost, Finset.sum_add_distrib]
  change √(e₁ (minPair G (U + U')).fst + e₂ (minPair G (U + U')).snd) ≤
    √(e₁ p.fst + e₂ p.snd) + √(e₁ q.fst + e₂ q.snd)
  rw [hadd]
  calc
    _ ≤ √((√(e₁ p.fst) + √(e₁ q.fst)) ^ 2 + (√(e₂ p.snd) + √(e₂ q.snd)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [← Real.sq_sqrt (hn₁ (p + q).fst), ← Real.sq_sqrt (hn₂ (p + q).snd)]
      gcongr
    _ ≤ _ := by
      have h := norm_add_le (WithLp.toLp 2 (√(e₁ p.fst), √(e₂ p.snd)))
        (WithLp.toLp 2 (√(e₁ q.fst), √(e₂ q.snd)))
      change ‖WithLp.toLp 2 (√(e₁ p.fst) + √(e₁ q.fst), √(e₂ p.snd) + √(e₂ q.snd))‖ ≤
        _ at h
      simpa only [pair_norm, Real.sq_sqrt (hn₁ p.fst), Real.sq_sqrt (hn₁ q.fst),
        Real.sq_sqrt (hn₂ p.snd), Real.sq_sqrt (hn₂ q.snd)] using h

theorem restrictedCost_sum_sqrt (H : SitePairBounds.Stmt) (v : ι → ℝ) (S : Finset ι)
    {κ : Type} (B : Finset κ) (U : κ → FormSp ℝ ν 1) :
    √(restrictedCost v S (∑ k ∈ B, U k)) ≤ ∑ k ∈ B, √(restrictedCost v S (U k)) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have htot : minCost v (0 : FormSp ℝ ν 1) = 0 := by
      change ‖(extGraph ℝ ν v 1).starProjection 0‖ ^ 2 = 0
      simp
    have h0 := le_antisymm ((restrictedCost_le_minCost H v S 0).trans_eq htot)
      (restrictedCost_nonneg H v S (0 : FormSp ℝ ν 1))
    simp [h0]
  | insert k B hk ih =>
    simp only [Finset.sum_insert hk]
    calc
      _ ≤ √(restrictedCost v S (U k)) + √(restrictedCost v S (∑ l ∈ B, U l)) :=
        restrictedCost_add H v S (U k) (∑ l ∈ B, U l)
      _ ≤ _ := add_le_add (le_refl (√(restrictedCost v S (U k)))) ih

private theorem lpNorm_sqrt_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hF : Integrable F μ) (hF₀ : ∀ η, 0 ≤ F η) :
    MemLp (fun η => √(F η)) 2 μ ∧ lpNorm (fun η => √(F η)) 2 μ = √(∫ η, F η ∂μ) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have he (η : Ω) : ‖√(F η)‖ ^ (2 : ℝ≥0∞).toReal = F η := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (hF₀ η)
  refine ⟨(integrable_norm_rpow_iff hm (by simp) (by simp)).mp ?_, ?_⟩
  · simpa only [he] using hF
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hm, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat] at he
    simp only [ENNReal.toReal_ofNat, one_div, he]

/-- The triangle inequality for the square roots of the integrated fibre energies. -/
theorem integral_sqrt_le_sum {Ω κ : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset κ) (F : κ → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ k ∈ B, Integrable (F k) μ) (hF₀ : ∀ k ∈ B, ∀ η, 0 ≤ F k η)
    (hG : Integrable G μ) (hG₀ : ∀ η, 0 ≤ G η)
    (h : ∀ η, √(G η) ≤ ∑ k ∈ B, √(F k η)) :
    √(∫ η, G η ∂μ) ≤ ∑ k ∈ B, √(∫ η, F k η ∂μ) := by
  let f (k : κ) (η : Ω) := √(F k η)
  have hf (k) (hk : k ∈ B) := lpNorm_sqrt_integral (hF k hk) (hF₀ k hk)
  rw [← (lpNorm_sqrt_integral hG hG₀).2]
  calc
    _ ≤ lpNorm (∑ k ∈ B, f k) 2 μ := by
      apply lpNorm_mono_real (memLp_finsetSum' _ fun k hk => (hf k hk).1)
      intro η
      simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Finset.sum_apply] using h η
    _ ≤ ∑ k ∈ B, lpNorm (f k) 2 μ := lpNorm_sum_le (fun k hk => (hf k hk).1) (by norm_num)
    _ = _ := Finset.sum_congr rfl fun k hk => (hf k hk).2

end SigmaModel.ScreenBallEnergy
