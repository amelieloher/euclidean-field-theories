module

public import SigmaModel.Proofs.Euclid.Gibbs.Minimum
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Radius.Moment

/-!
# The minimiser and the site moments of a Euclidean potential (P2:L3122–3133)
General consequences of `EuclidPotential` and `EuclidRange`: a cubic force at the origin gives
a cubic minimiser, and every moment of one site about a critical point is of order `b⁻¹ᐟ²`.
-/

public section

namespace SigmaModel.GradTaylorMinimum

open MeasureTheory Finset
open scoped NNReal ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] {d : ℕ}

/-- The displacement of the minimiser is cubic when the force at the origin is cubic in a
weight which grows slower than the kernel decays. -/
theorem minimum_bound {W : EuclidCoords ι d → ℝ} {γ a M K S α : ℝ} {H : ι → ι → ℝ}
    (hW : EuclidPotential W γ) (hR : EuclidRange W H a M) (hK : 0 ≤ K)
    (hα : 3 * α ≤ euclidRate γ a M / 2) (E : ι → ℝ) (hE : ∀ x, 0 ≤ E x)
    (hshift : ∀ x y, E y ≤ Real.exp (α * dist x y) * E x)
    (hsum : ∀ x : ι, ∑ y, Real.exp (-(euclidRate γ a M / 2) * dist x y) ≤ S)
    (hforce : ∀ x, ‖euclidSite (euclidGrad W 0) x‖ ≤ K * E x ^ 3) :
    ∃ zstar : EuclidCoords ι d, (∀ z, W zstar ≤ W z) ∧ (∀ z, W z ≤ W zstar → z = zstar) ∧
      euclidGrad W zstar = 0 ∧ ∀ x, ‖euclidSite zstar x‖ ≤ 2 / γ * K * S * E x ^ 3 := by
  obtain ⟨zstar, hmin, huniq, hgrad, hdisp⟩ := EuclidMinimum.proof d γ a M W H hW hR
  refine ⟨zstar, hmin, huniq, hgrad, fun x => ?_⟩
  have hγ : 0 < γ := hW.1
  have h := hdisp 0 x
  rw [sub_zero] at h
  refine h.trans ?_
  set ρ := euclidRate γ a M with hρ
  have hterm (y : ι) : euclidKernel γ a M x y * ‖euclidSite (euclidGrad W 0) y‖ ≤
      2 / γ * K * E x ^ 3 * Real.exp (-(ρ / 2) * dist x y) := by
    have h3 : E y ^ 3 ≤ Real.exp (3 * α * dist x y) * E x ^ 3 := by
      refine (pow_le_pow_left₀ (hE y) (hshift x y) 3).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have he : Real.exp (-ρ * dist x y) * Real.exp (3 * α * dist x y) ≤
        Real.exp (-(ρ / 2) * dist x y) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hα (dist_nonneg (x := x) (y := y))]
    unfold euclidKernel
    rw [← hρ]
    calc 2 / γ * Real.exp (-ρ * dist x y) * ‖euclidSite (euclidGrad W 0) y‖
        ≤ 2 / γ * Real.exp (-ρ * dist x y) *
            (K * (Real.exp (3 * α * dist x y) * E x ^ 3)) := by
          exact mul_le_mul_of_nonneg_left ((hforce y).trans
            (mul_le_mul_of_nonneg_left h3 hK)) (by positivity)
      _ = 2 / γ * K * E x ^ 3 *
            (Real.exp (-ρ * dist x y) * Real.exp (3 * α * dist x y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by
          have := hE x
          positivity)
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum x) (by
    have := hE x
    positivity)).trans_eq (by ring)

/-- Every moment of one site about a critical point is of the size of the inverse strength. -/
theorem site_moment {W : EuclidCoords ι d → ℝ} {γ a M b S : ℝ} {H : ι → ι → ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ) (hR : EuclidRange W H a M)
    (zstar : EuclidCoords ι d) (hgrad : euclidGrad W zstar = 0) (y : ι)
    (hS : ∑ x, Real.exp (-euclidRate γ a M * dist x y) ≤ S) (k : ℕ) (hk : 0 < k) :
    MemLp (fun z => euclidSite (z - zstar) y) ((2 * k : ℕ) : ℝ≥0∞) (euclidLaw b W) ∧
      (eLpNorm (fun z => euclidSite (z - zstar) y) ((2 * k : ℕ) : ℝ≥0∞)
        (euclidLaw b W)).toReal ≤ Real.sqrt (4 * (d * S + 2 * k) / γ) * b ^ (-(1/2 : ℝ)) := by
  have hγ : 0 < γ := hW.1
  obtain ⟨-, -, hprob, -⟩ := EuclidNormalize.proof d γ b W hb hW
  set μ := euclidLaw b W with hμ
  set m : ι → ℝ := fun x => Real.exp (-euclidRate γ a M * dist x y) with hm
  set R := fun z => euclidRadiusSq m z zstar with hRdef
  have hS0 : 0 ≤ S := (sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hS
  have hg0 (x : ι) : ‖euclidSite (euclidGrad W zstar) x‖ ≤ 0 := by
    have : euclidSite (euclidGrad W zstar) x = 0 := by
      rw [hgrad]
      rfl
    rw [this, norm_zero]
  have hmom := EuclidRadiusMoment.proof d γ a M b W H hb hW hR y zstar 0 S le_rfl hg0 hS
  set Q := 4 * (d * S + 2 * k) / γ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hRnn (z : EuclidCoords ι d) : 0 ≤ R z :=
    sum_nonneg fun x _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hind (j : ℕ) (hj : j ≤ k) : ∫ z, R z ^ j ∂μ ≤ (Q / b) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hmom (j + 1) (Nat.succ_pos _)).2
      rw [Nat.add_sub_cancel] at h
      refine h.trans ?_
      rw [pow_succ' (Q / b)]
      refine mul_le_mul ?_ (ih (by omega)) (integral_nonneg fun z => pow_nonneg (hRnn z) _)
        (div_nonneg hQ0 hb.le)
      have hjk : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj
      have e : 4 / γ * (S * 0 ^ 2 / γ + ((d : ℝ) * S + 2 * ((j + 1 : ℕ) : ℝ)) / b) =
          4 * (d * S + 2 * ((j + 1 : ℕ) : ℝ)) / γ / b := by ring
      rw [e, hQ]
      gcongr
  have hRk : Integrable (fun z => R z ^ k) μ := (hmom k hk).1
  set w := fun z => euclidSite (z - zstar) y with hw
  have hwc : Continuous w := by
    unfold w euclidSite
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun c => (continuous_apply (y, c)).sub continuous_const)
  have hle (z : EuclidCoords ι d) : ‖w z‖ ^ (2 * k) ≤ R z ^ k := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
    have h := single_le_sum (f := fun x => m x * ‖euclidSite (z - zstar) x‖ ^ 2)
      (fun x _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (mem_univ y)
    have hy : m y = 1 := by simp [hm]
    rwa [hy, one_mul] at h
  have hint : Integrable (fun z => ‖w z‖ ^ (2 * k)) μ := by
    refine hRk.mono' (hwc.norm.pow _).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hle z
  have hp0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : 2 * k ≠ 0)
  have hp : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmem : MemLp w ((2 * k : ℕ) : ℝ≥0∞) μ := by
    refine (integrable_norm_rpow_iff hwc.aestronglyMeasurable hp0 hp).mp ?_
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hint
  refine ⟨hmem, ?_⟩
  have hI : ∫ z, ‖w z‖ ^ (2 * k) ∂μ ≤ (Q / b) ^ k :=
    (integral_mono hint hRk hle).trans (hind k le_rfl)
  have hI0 : 0 ≤ ∫ z, ‖w z‖ ^ (2 * k) ∂μ :=
    integral_nonneg fun z => pow_nonneg (norm_nonneg _) _
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hp, ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  refine (Real.rpow_le_rpow hI0 hI (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  have hQb : 0 ≤ Q / b := div_nonneg hQ0 hb.le
  rw [← Real.rpow_natCast (Q / b) k, ← Real.rpow_mul hQb]
  have e : (k : ℝ) * ((2 * k : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  rw [e, ← Real.sqrt_eq_rpow, Real.sqrt_div hQ0, Real.rpow_neg hb.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- The moments of one site are those about the critical point, shifted by its value. -/
theorem site_lp {W : EuclidCoords ι d → ℝ} {γ a M b S : ℝ} {H : ι → ι → ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ) (hR : EuclidRange W H a M)
    (zstar : EuclidCoords ι d) (hgrad : euclidGrad W zstar = 0) (y : ι)
    (hS : ∑ x, Real.exp (-euclidRate γ a M * dist x y) ≤ S) (k : ℕ) (hk : 0 < k)
    (r : ℝ≥0) (hr1 : 1 ≤ r) (hrk : (r : ℝ) ≤ 2 * k) :
    MemLp (fun z => euclidSite z y) (r : ℝ≥0∞) (euclidLaw b W) ∧
      euclidLp (euclidLaw b W) r (fun z => euclidSite z y) ≤
        ‖euclidSite zstar y‖ +
          Real.sqrt (4 * (d * S + 2 * k) / γ) * b ^ (-(1/2 : ℝ)) := by
  obtain ⟨-, -, hprob, -⟩ := EuclidNormalize.proof d γ b W hb hW
  obtain ⟨hmem, hbound⟩ := site_moment hb hW hR zstar hgrad y hS k hk
  set μ := euclidLaw b W with hμ
  set w := fun z => euclidSite (z - zstar) y with hw
  have hle : (r : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by
    have : r ≤ ((2 * k : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      simpa using hrk
    exact_mod_cast this
  have hmr : MemLp w (r : ℝ≥0∞) μ := hmem.mono_exponent hle
  have heq : (fun z => euclidSite z y) = w + fun _ => euclidSite zstar y := by
    funext z
    ext c
    simp [hw, euclidSite]
  have hc : MemLp (fun _ : EuclidCoords ι d => euclidSite zstar y) (r : ℝ≥0∞) μ :=
    memLp_const _
  refine ⟨heq ▸ hmr.add hc, ?_⟩
  have hr1' : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr1
  have hr0 : (r : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1').ne'
  have htri := eLpNorm_add_le (μ := μ) (f := w)
    (g := fun _ : EuclidCoords ι d => euclidSite zstar y) hr1'
  have hconst : eLpNorm (fun _ : EuclidCoords ι d => euclidSite zstar y) (r : ℝ≥0∞) μ =
      ‖euclidSite zstar y‖ₑ := by
    rw [eLpNorm_const _ hr0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one]
  rw [hconst] at htri
  have hmono : eLpNorm w (r : ℝ≥0∞) μ ≤ eLpNorm w ((2 * k : ℕ) : ℝ≥0∞) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le hle
  unfold euclidLp
  rw [heq, add_comm ‖euclidSite zstar y‖]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmr.eLpNorm_ne_top, enorm_ne_top⟩)
    htri).trans ?_
  rw [ENNReal.toReal_add hmr.eLpNorm_ne_top enorm_ne_top, toReal_enorm]
  exact add_le_add ((ENNReal.toReal_mono hmem.eLpNorm_ne_top hmono).trans hbound) le_rfl

end SigmaModel.GradTaylorMinimum
