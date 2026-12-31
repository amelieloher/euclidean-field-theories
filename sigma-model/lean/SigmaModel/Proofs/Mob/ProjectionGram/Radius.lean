module

public import SigmaModel.Proofs.Mob.ProjectionGram.LocalMoment
public import SigmaModel.Proofs.Mob.ProjectionGram.Denom

/-! Child mean lengths and the normalization radius, L5291–L5294 and L5313–L5317. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype ι] [Nonempty ι]

omit [IsProbabilityMeasure μ] in
theorem radius_moment {n : ℕ} {p : ℝ≥0} (hp : 1 ≤ p) {ε C a : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (e : Ω → Amb n) (v : ι → Ω → Amb n) (u : Ω → Sph n)
    (X : Ω → Amb n) (Y : ι → Ω → Amb n)
    (he : ∀ q, e q = 0 ∨ ‖e q‖ = 1)
    (hv : ∀ i, Measurable (v i)) (hX : Measurable X)
    (hmean : ∀ q, (Fintype.card ι : ℝ)⁻¹ • ∑ i, Y i q = a • X q)
    (hXerr : SpinLpLe μ p (fun q => X q - e q) (C * ε^3))
    (hYerr : ∀ i, SpinLpLe μ p (fun q => Y i q - v i q) (C * ε^3))
    (heerr : SpinLpLe μ (2*p) (fun q => e q - (u q : Amb n)) (C * ε * Real.sqrt ε)) :
    SpinLpLe μ p (fun q => ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i q‖ - a)
      ((2*C+C^2) * ε^2) := by
  let f (q : Ω) := (Fintype.card ι : ℝ)⁻¹ • ∑ i, v i q
  have hf : Measurable f := (measurable_const (a := (Fintype.card ι : ℝ)⁻¹)).smul
    (Finset.measurable_sum Finset.univ fun i _ => hv i)
  have hdiff : SpinLpLe μ p (fun q => f q - a • X q) (C * ε^3) := by
    have h := average_lp hp (show 0 ≤ C*ε^3 by positivity) (fun i => (hYerr i).neg)
    convert h using 1
    funext q
    dsimp [f]
    rw [← hmean, ← smul_sub, ← Finset.sum_sub_distrib]
    simp
  have he2 := heerr.norm_sq (by positivity)
  have he2' : SpinLpLe μ p (fun q => ‖e q - (u q : Amb n)‖ ^ 2) (C^2 * ε^3) := by
    rwa [show (C * ε * Real.sqrt ε)^2 = C^2 * ε^3 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring] at he2
  have hlen : SpinLpLe μ p (fun q => ‖X q‖ - 1) ((C+C^2)*ε^3) := by
    have hsum := hXerr.norm.add hp he2' (by positivity) (by positivity)
    refine hsum.of_pointwise (hX.norm.sub measurable_const).stronglyMeasurable ?_ |>.mono ?_
    · intro q
      change |‖X q‖ - 1| ≤ ‖‖X q - e q‖ + ‖e q - (u q : Amb n)‖ ^ 2‖
      have hnorm : |‖e q‖ - 1| ≤ ‖e q - (u q : Amb n)‖ ^ 2 := by
        rcases he q with hh | hh
        · simp [hh]
        · simp [hh]
      have h := abs_norm_sub_norm_le (X q) (e q)
      have heq : ‖X q‖ - 1 = (‖X q‖ - ‖e q‖) + (‖e q‖ - 1) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ((add_le_add h hnorm).trans_eq ?_)
      rw [Real.norm_of_nonneg (by positivity)]
    · ring_nf
      exact le_rfl
  have hsum := hdiff.norm.add hp (hlen.norm.smul a) (by positivity) (by positivity)
  have hf' : SpinLpLe μ p (fun q => ‖f q‖ - a) (C * ε^3 + |a| * ((C+C^2)*ε^3)) := by
    refine hsum.of_pointwise (hf.norm.sub measurable_const).stronglyMeasurable ?_
    intro q
    have h := abs_norm_sub_norm_le (f q) (a • X q)
    rw [show ‖a • X q‖ = a * ‖X q‖ by rw [norm_smul, Real.norm_of_nonneg ha]] at h
    change |‖f q‖ - a| ≤ ‖‖f q - a • X q‖ + a * |‖X q‖-1|‖
    rw [show ‖f q‖ - a =
      (‖f q‖ - a * ‖X q‖) + a * (‖X q‖ - 1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h (le_of_eq (abs_mul _ _))).trans_eq ?_)
    rw [abs_of_nonneg ha, Real.norm_of_nonneg (by positivity)]
  refine hf'.mono ?_
  rw [abs_of_nonneg ha]
  have hh := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (C+C^2)*ε^3)
  have hε3 : ε^3 ≤ ε^2 := by nlinarith only [mul_le_mul_of_nonneg_right hε' (sq_nonneg ε)]
  nlinarith only [hh, mul_le_mul_of_nonneg_left hε3 (by positivity : 0 ≤ 2*C+C^2)]

omit [IsProbabilityMeasure μ] in
theorem denom_radius_moment {p : ℝ≥0} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b a K : ℝ} (hc : 0 ≤ c * mobEpsilon b) (ha : 1 - 2 * c * mobEpsilon b ≤ a)
    {f : Ω → ℝ} (hf : Measurable f)
    (h : SpinLpLe μ p (fun q => f q - a) K) :
    SpinLpLe μ p (fun q => mobDenom ρ c b (f q) - a) K := by
  have hc' : Continuous (mobDenom ρ c b) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using denom_lipschitz hρ c b x y
  refine h.of_pointwise ((hc'.measurable.comp hf).sub measurable_const).stronglyMeasurable ?_
  intro q
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [denom_eq_radius hρ hc ha] using denom_lipschitz hρ c b (f q) a

end

end SigmaModel.MobProjectionGramAux
