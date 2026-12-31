module

public import SigmaModel.Proofs.Euclid.Pair.Average
public import SigmaModel.Proofs.Euclid.Pair.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taking stationary moments in the pathwise estimate
P2:L2570–2573. The transient term goes to zero; the forcing integrates to 2/γ.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidPair

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ι : Type} [Fintype ι] [PseudoMetricSpace ι] {d : ℕ}

theorem integral_decay_le {γ T : ℝ} (hγ : 0 < γ) :
    (∫ s in (0 : ℝ)..T, Real.exp (-γ * (T-s) / 2)) ≤ 2 / γ := by
  let f : ℝ → ℝ := fun s => 2 / γ * Real.exp (-γ * (T-s) / 2)
  have hd (s : ℝ) : HasDerivAt f (Real.exp (-γ * (T-s) / 2)) s := by
    have hh := ((((hasDerivAt_id s).const_sub T).const_mul (-γ)).div_const 2).exp
    convert hh.const_mul (2 / γ) using 1
    · rfl
    · simp only [id_eq]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-γ * (T-s) / 2))).intervalIntegrable 0 T)]
  -- The primitive at T is 2/γ, and the primitive at 0 is nonnegative.
  simp only [f, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
  exact sub_le_self _ (by positivity)

omit [IsFiniteMeasure μ] [PseudoMetricSpace ι] in
theorem weighted_sum_lp {p : ℝ≥0} (hp : 1 ≤ p)
    (F : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ y, MemLp (F y) (p : ℝ≥0∞) μ) (L : ι → ℝ) (hL : ∀ y, 0 ≤ L y) :
    MemLp (fun ω => ∑ y, L y * ‖F y ω‖) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ω => ∑ y, L y * ‖F y ω‖) (p : ℝ≥0∞) μ ≤
        ∑ y, L y * lpNorm (F y) (p : ℝ≥0∞) μ := by
  let G : ι → Ω → ℝ := fun y => L y • fun ω => ‖F y ω‖
  have hG (y : ι) : MemLp (G y) (p : ℝ≥0∞) μ := (hF y).norm.const_smul _
  have he : (fun ω => ∑ y, L y * ‖F y ω‖) = ∑ y, G y := by
    funext ω
    simp [G, smul_eq_mul]
  rw [he]
  refine ⟨memLp_finsetSum' univ fun y _ => hG y, ?_⟩
  refine (lpNorm_sum_le (fun y _ => hG y) (by exact_mod_cast hp)).trans_eq ?_
  apply sum_congr rfl
  intro y _
  dsimp [G]
  rw [lpNorm_const_smul, lpNorm_norm (hF y).aestronglyMeasurable]
  simp [Real.nnnorm_of_nonneg (hL y)]

/-- The moment estimate uses only stationarity of the block norms and the
pointwise forced equation estimate. -/
theorem stationary_distance_bound {γ r : ℝ} (hγ : 0 < γ)
    (p : ℝ≥0) (hp : 2 ≤ p)
    (U F : Ω → ℝ → EuclidCoords ι d)
    (hF : Measurable (Function.uncurry F))
    (A B : ι → ℝ) (hB : ∀ y, 0 ≤ B y)
    (hUm : ∀ t ≥ 0, ∀ y, MemLp (fun ω => euclidSite (U ω t) y) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ω => euclidSite (U ω t) y) (p : ℝ≥0∞) μ = A y)
    (hFm : ∀ t ≥ 0, ∀ y, MemLp (fun ω => euclidSite (F ω t) y) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ω => euclidSite (F ω t) y) (p : ℝ≥0∞) μ = B y)
    (hpath : ∀ ω T, 0 ≤ T → ∀ x,
      ‖euclidSite (U ω T) x‖ ≤
        (∑ y, Real.exp (-γ * T / 2 - r * dist x y) * ‖euclidSite (U ω 0) y‖) +
        ∫ s in (0 : ℝ)..T, ∑ y, Real.exp (-γ * (T-s) / 2 - r * dist x y) *
          ‖euclidSite (F ω s) y‖)
    (x : ι) :
    A x ≤ ∑ y, (2 / γ * Real.exp (-r * dist x y)) * B y := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  have hp' : 1 < p := (by norm_num : (1 : ℝ≥0) < 2).trans_le hp
  let S := ∑ y, Real.exp (-r * dist x y) * A y
  let R := ∑ y, Real.exp (-r * dist x y) * B y
  have hR : 0 ≤ R := sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (hB y)
  have ht (T : ℝ) (hT : 0 ≤ T) : A x ≤ Real.exp (-γ*T/2) * S + (2/γ)*R := by
    let G (ω : Ω) := ∑ y, Real.exp (-γ*T/2-r*dist x y)*‖euclidSite (U ω 0) y‖
    let H (z : Ω × ℝ) := ∑ y, Real.exp (-γ*(T-z.2)/2-r*dist x y) *
      ‖euclidSite (F z.1 z.2) y‖
    let g (s : ℝ) := Real.exp (-γ*(T-s)/2) * R
    have hG := weighted_sum_lp hp1 (fun y ω => euclidSite (U ω 0) y)
      (fun y => (hUm 0 le_rfl y).1) (fun y => Real.exp (-γ*T/2-r*dist x y))
      (fun _ => Real.exp_nonneg _)
    have hG' : lpNorm G (p : ℝ≥0∞) μ ≤ Real.exp (-γ*T/2)*S := by
      refine hG.2.trans_eq ?_
      simp_rw [(hUm 0 le_rfl _).2, Real.exp_sub]
      dsimp [S]
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [show -r * dist x y = -(r * dist x y) by ring, Real.exp_neg]
      ring
    have hHm : StronglyMeasurable H := by
      apply Measurable.stronglyMeasurable
      exact Finset.measurable_sum _ fun y _ =>
        (Real.continuous_exp.measurable.comp (by fun_prop)).mul
          (((site_continuous y).measurable.comp hF).norm)
    have hgc : Continuous g := (Real.continuous_exp.comp (by fun_prop)).mul continuous_const
    let ν := volume.restrict (Set.Ioc (0 : ℝ) T)
    have hsec : ∀ᵐ s ∂ν, MemLp (fun ω => H (ω,s)) (p : ℝ≥0∞) μ ∧
        lpNorm (fun ω => H (ω,s)) (p : ℝ≥0∞) μ ≤ g s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hh := weighted_sum_lp hp1 (fun y ω => euclidSite (F ω s) y)
        (fun y => (hFm s hs.1.le y).1) (fun y => Real.exp (-γ*(T-s)/2-r*dist x y))
        (fun _ => Real.exp_nonneg _)
      refine ⟨hh.1, hh.2.trans_eq ?_⟩
      simp_rw [(hFm s hs.1.le _).2, Real.exp_sub]
      dsimp [g,R]
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [show -r * dist x y = -(r * dist x y) by ring, Real.exp_neg]
      ring
    have hI := integral_lpNorm_le hp' hHm hgc.integrableOn_Ioc
      (.of_forall fun s => mul_nonneg (Real.exp_nonneg _) hR) hsec
    have hI' : lpNorm (fun ω => ∫ s, H (ω,s) ∂ν) (p : ℝ≥0∞) μ ≤ (2/γ)*R := by
      refine hI.2.trans ?_
      rw [← intervalIntegral.integral_of_le hT, show g = fun s =>
        Real.exp (-γ*(T-s)/2) * R from rfl, intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_decay_le (T := T) hγ) hR
    have hmajor : ∀ ω, ‖euclidSite (U ω T) x‖ ≤ G ω + ∫ s, H (ω,s) ∂ν := by
      intro ω
      rw [← intervalIntegral.integral_of_le hT]
      exact hpath ω T hT x
    have hsum := hG.1.add hI.1
    have hle := lpNorm_mono_real hsum hmajor
    rw [(hUm T hT x).2] at hle
    exact hle.trans ((lpNorm_add_le hG.1 (by exact_mod_cast hp1)).trans (add_le_add hG' hI'))
  have hlim : Tendsto (fun T : ℝ => Real.exp (-γ*T/2)*S+(2/γ)*R) atTop
      (𝓝 ((2/γ)*R)) := by
    have hneg : -γ/2 < 0 := by linarith
    have hlin : Tendsto (fun T : ℝ => (-γ/2)*T) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_id
    have he := Real.tendsto_exp_atBot.comp hlin
    simpa only [Function.comp_def, zero_mul, zero_add, show (fun T : ℝ => (-γ/2)*T) =
      (fun T => -γ*T/2) by ext T; ring] using
      (he.mul_const S).add_const ((2/γ)*R)
  have hh := ge_of_tendsto hlim (eventually_atTop.mpr ⟨0, ht⟩)
  simpa [R, mul_sum, mul_assoc] using hh

end

end SigmaModel.EuclidPair

