module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Statements.Spin.Means
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General lemmas for `CalDeepNorm`, P2:L5089–5096
Comparison of the `Lp` norm with a unit field, the trivial bound on the bond norm, and the
decay of a halving sequence against the spin noise at logarithmic depth.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalDeepNorm

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- A field close in `Lp` to a field of unit length has `Lp` norm close to one. -/
theorem abs_euclidLp_sub_one_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → F}
    (hg : AEStronglyMeasurable g μ) (hg1 : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    (h : MemLp (fun x => f x - g x) (p : ℝ≥0∞) μ) :
    |euclidLp μ p f - 1| ≤ euclidLp μ p (fun x => f x - g x) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hgL : MemLp g (p : ℝ≥0∞) μ := MemLp.of_bound hg 1 (hg1.mono fun x hx => hx.le)
  have hfL : MemLp f (p : ℝ≥0∞) μ := by
    have hfg : (fun x => f x - g x) + g = f := by
      funext x
      simp
    exact hfg ▸ h.add hgL
  have hgn : eLpNorm g (p : ℝ≥0∞) μ = 1 := by
    have hc : eLpNorm g (p : ℝ≥0∞) μ = eLpNorm (fun _ : Ω => (1 : ℝ)) (p : ℝ≥0∞) μ :=
      eLpNorm_congr_norm_ae hg aestronglyMeasurable_const (hg1.mono fun x hx => by simp [hx])
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rw [hc, eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ)]
    simp
  have h1 : eLpNorm f (p : ℝ≥0∞) μ ≤ eLpNorm (fun x => f x - g x) (p : ℝ≥0∞) μ + 1 := by
    have hfg : (fun x => f x - g x) + g = f := by
      funext x
      simp
    have := eLpNorm_add_le (μ := μ) (p := (p : ℝ≥0∞)) (f := fun x => f x - g x) (g := g) hp1
    rwa [hfg, hgn] at this
  have h2 : 1 ≤ eLpNorm f (p : ℝ≥0∞) μ + eLpNorm (fun x => f x - g x) (p : ℝ≥0∞) μ := by
    have hfg : f - (fun x => f x - g x) = g := by
      funext x
      simp
    have := eLpNorm_sub_le (μ := μ) (p := (p : ℝ≥0∞)) (f := f) (g := fun x => f x - g x) hp1
    rwa [hfg, hgn] at this
  have hf' := hfL.eLpNorm_ne_top
  have hd' := h.eLpNorm_ne_top
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd', ENNReal.one_ne_top⟩) h1
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf', hd'⟩) h2
  rw [ENNReal.toReal_add hd' ENNReal.one_ne_top] at h3
  rw [ENNReal.toReal_add hf' hd'] at h4
  rw [ENNReal.toReal_one] at h3 h4
  unfold euclidLp
  rw [abs_le]
  constructor <;> linarith

/-- Unit spins differ by at most two, so every bond norm under a probability is at most two. -/
theorem bondLp_le_two {s : Schedule} {hs : s.Valid} {ref : Bool} (i : Fin (s.J+1))
    (μ : Measure (Run s ref)) [IsProbabilityMeasure μ] (p : ℝ≥0) :
    bondLp ref i hs μ p ≤ 2 := by
  unfold bondLp
  refine Real.iSup_le (fun e => ?_) (by norm_num)
  unfold euclidLp
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  refine (eLpNorm_le_of_ae_bound (C := 2)
    (by unfold chord Run.v; fun_prop) (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · unfold chord
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ∀ x : Sph s.n, ‖(x : Amb s.n)‖ = 1 := fun x => by simp
    rw [h1, h1]
    norm_num
  · simp

/-- At a depth of at least `logScale b` a halving factor is below the spin noise. -/
theorem half_pow_le_spinNoise {b : ℝ} (hb : 0 < b) {d : ℕ} (hd : logScale b ≤ d) :
    (1/2 : ℝ)^d ≤ spinNoise b := by
  have h1 : 2 + b ≤ Real.exp d := (Real.log_le_iff_le_exp (by linarith)).mp hd
  have h2 : Real.exp (d : ℝ) ≤ (4 : ℝ)^d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
  have h3 : Real.sqrt b ≤ 2^d := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm d 2, pow_mul]
    norm_num
    linarith
  unfold spinNoise
  rw [one_div, inv_pow]
  exact inv_anti₀ (Real.sqrt_pos.mpr hb) h3

end SigmaModel.CalDeepNorm
