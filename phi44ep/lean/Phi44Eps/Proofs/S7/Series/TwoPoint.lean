module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Statements.S5.FreeStateStatements
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exponential decay of the two-point function under an insertion

Paper `paper/phi44eps.tex`, lines 1734–1738: `|V₁|_c(s) ≤ |V₁|_c(0)(1 + s|Q|_c|V₁|_c(s))`, from (e.ferro.compare2), and `|V₁|_c(0)|Q|_c` tends to `χ_{R₁} ∑ Q` as `c → 0`. The paper absorbs the last term in a
finite box. Here the inequality is used on `ℤ³`, where the susceptibility is finite, with the weight `e^{c min(|x|,L)}`; this weight is submultiplicative too, and the sums with it are finite. Then `L → ∞`.

* `tsum_weight_le`: the bound of the sum with the weight `e^{c|x|}`.
* `exists_small_rate`: the choice of `c`, by dominated convergence as `c → 0`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FlowSeries

/-- The weight `e^{c|x|}` in `[0,∞]`. -/
@[expose] noncomputable def expWeight (c : ℝ) (x : Site) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * siteNorm x))

theorem expWeight_eq (c : ℝ) (x : Site) : expWeight c x = ENNReal.ofReal (Real.exp (c * siteNorm x)) := rfl

/-- The weight `e^{c min(|x|,L)}`. -/
private noncomputable def cutWeight (c L : ℝ) (x : Site) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * min (siteNorm x) L))

private theorem cutWeight_add {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (x y : Site) : cutWeight c L (x + y) ≤ cutWeight c L x * cutWeight c L y := by
  rw [cutWeight, cutWeight, cutWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))
  have h1 := Sources.siteNorm_add_le x y
  have hx := FiniteSet.siteNorm_nonneg x
  have hy := FiniteSet.siteNorm_nonneg y
  rcases le_total (siteNorm x) L with h2 | h2 <;> rcases le_total (siteNorm y) L with h3 | h3
  · rw [min_eq_left h2, min_eq_left h3]
    exact (min_le_left _ _).trans h1
  · rw [min_eq_right h3]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min hx hL))
  · rw [min_eq_right h2]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hy hL))
  · rw [min_eq_right h2]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hy hL))

private theorem cutWeight_le {c L : ℝ} (hc : 0 ≤ c) (x : Site) : cutWeight c L x ≤ expWeight c x :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_left _ _) hc))

private theorem cutWeight_le_const {c L : ℝ} (hc : 0 ≤ c) (x : Site) : cutWeight c L x ≤ ENNReal.ofReal (Real.exp (c * L)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hc))

private theorem cutWeight_neg (c L : ℝ) (x : Site) : cutWeight c L (-x) = cutWeight c L x := by
  have h := Sources.siteNorm_sub_comm 0 x
  rw [zero_sub, sub_zero] at h
  rw [cutWeight, cutWeight, h]

/-- **The two-point function under an insertion, with an exponential weight** (line 1736). -/
theorem tsum_weight_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J J' : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J')
    (hle : ∀ z, J' z ≤ J z) {c : ℝ} (hc : 0 ≤ c) (hfin : ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) ≠ ⊤)
    (hθ : (∑' z, ENNReal.ofReal (twoPoint (freeState g b J' 0) z) * expWeight c z) * ∑' z, ENNReal.ofReal (J z - J' z) * expWeight c z < 1) :
    ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) * expWeight c z ≤
      (1 - (∑' z, ENNReal.ofReal (twoPoint (freeState g b J' 0) z) * expWeight c z) * ∑' z, ENNReal.ofReal (J z - J' z) * expWeight c z)⁻¹ *
        ∑' z, ENNReal.ofReal (twoPoint (freeState g b J' 0) z) * expWeight c z := by
  set G : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (twoPoint (freeState g b J 0) z) with hG
  set G' : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (twoPoint (freeState g b J' 0) z) with hG'
  set D : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (J z - J' z) with hD
  set X := ∑' z, G' z * expWeight c z
  set Y := ∑' z, D z * expWeight c z
  obtain ⟨-, -, hcomp⟩ := freeStateComparison g b J J' hgb hJ hJ' hle
  have hcomp' (y : Site) : G y ≤ G' y + ∑' u : Site, ∑' v : Site, G' u * D (u - v) * G (y - v) := by
    have h := (hcomp 0 y).2
    simp only [Sources.pairMoment_freeState_eq hgb hJ, Sources.pairMoment_freeState_eq hgb hJ', sub_zero] at h
    calc G y = ENNReal.ofReal (twoPoint (freeState g b J' 0) y + (twoPoint (freeState g b J 0) y - twoPoint (freeState g b J' 0) y)) := by
          rw [add_sub_cancel]
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add le_rfl h)
  -- the inequality with the bounded weight
  have key (L : ℝ) (hL : 0 ≤ L) : ∑' z, G z * cutWeight c L z ≤ (1 - X * Y)⁻¹ * X := by
    set w := cutWeight c L
    have hA : ∑' z, G z * w z ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.ofReal_ne_top (r := Real.exp (c * L)))) ?_
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun z => mul_le_mul_right (cutWeight_le_const hc z) _
    refine FlowEquations.le_of_absorb hA hθ ?_
    have hw (u v y : Site) : w y ≤ w u * w (u - v) * w (y - v) := by
      have h1 : y = u + (v - u) + (y - v) := by abel
      have h2 : w (u - v) = w (v - u) := by rw [← neg_sub v u]; exact cutWeight_neg c L _
      calc w y = w (u + (v - u) + (y - v)) := by rw [← h1]
        _ ≤ w (u + (v - u)) * w (y - v) := cutWeight_add hc hL _ _
        _ ≤ _ := by
            rw [h2]
            exact mul_le_mul_left (cutWeight_add hc hL _ _) _
    calc ∑' y, G y * w y ≤ ∑' y, (G' y * w y + ∑' u : Site, ∑' v : Site, G' u * w u * (D (u - v) * w (u - v)) * (G (y - v) * w (y - v))) := by
          refine ENNReal.tsum_le_tsum fun y => (mul_le_mul_left (hcomp' y) _).trans ?_
          rw [add_mul, ← ENNReal.tsum_mul_right]
          refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun u => ?_)
          rw [← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun v => (mul_le_mul_right (hw u v y) _).trans_eq ?_
          ring
      _ = ∑' y, G' y * w y + (∑' u, G' u * w u) * (∑' z, D z * w z) * ∑' y, G y * w y := by
          rw [ENNReal.tsum_add]
          congr 1
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun u => ?_
          rw [ENNReal.tsum_comm]
          calc ∑' v : Site, ∑' y : Site, G' u * w u * (D (u - v) * w (u - v)) * (G (y - v) * w (y - v))
              = ∑' v : Site, G' u * w u * (D (u - v) * w (u - v)) * ∑' y, G y * w y := by
                refine tsum_congr fun v => ?_
                rw [ENNReal.tsum_mul_left]
                exact congrArg _ ((Equiv.subRight v).tsum_eq fun y => G y * w y)
            _ = _ := by
                rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
                exact congrArg (fun r => G' u * w u * r * _) ((Equiv.subLeft u).tsum_eq fun z => D z * w z)
      _ ≤ X + X * Y * ∑' y, G y * w y := by
          have h1 : ∑' y, G' y * w y ≤ X := ENNReal.tsum_le_tsum fun z => mul_le_mul_right (cutWeight_le hc z) _
          have h2 : ∑' y, D y * w y ≤ Y := ENNReal.tsum_le_tsum fun z => mul_le_mul_right (cutWeight_le hc z) _
          exact add_le_add h1 (mul_le_mul_left (mul_le_mul' h1 h2) _)
  -- `L → ∞`
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set L := ∑ z ∈ F, siteNorm z
  have hL (z : Site) (hz : z ∈ F) : siteNorm z ≤ L := single_le_sum (fun z _ => FiniteSet.siteNorm_nonneg z) hz
  refine le_trans (le_of_eq (sum_congr rfl fun z hz => ?_)) ((ENNReal.sum_le_tsum F).trans (key (max L 0) (le_max_right _ _)))
  rw [expWeight, cutWeight, min_eq_left ((hL z hz).trans (le_max_left _ _))]

theorem ofReal_mul_expWeight (a c : ℝ) (x : Site) : ENNReal.ofReal a * expWeight c x = ENNReal.ofReal (a * Real.exp (c * siteNorm x)) :=
  (ENNReal.ofReal_mul' (Real.exp_pos _).le).symm

theorem expWeight_mono {c c' : ℝ} (h : c ≤ c') (x : Site) : expWeight c x ≤ expWeight c' x :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (FiniteSet.siteNorm_nonneg x)))

theorem expWeight_zero (x : Site) : expWeight 0 x = 1 := by simp [expWeight]

private theorem tendsto_weight {f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) {c₀ : ℝ} (hs : ∑' z, ENNReal.ofReal (f z) * expWeight c₀ z ≠ ⊤) (hc₀ : 0 < c₀) :
    Tendsto (fun c : ℝ => ∑' z, ENNReal.ofReal (f z) * expWeight c z) (𝓝[>] 0) (𝓝 (∑' z, ENNReal.ofReal (f z))) := by
  simp only [ofReal_mul_expWeight] at hs ⊢
  have h0 (c : ℝ) (z : Site) : 0 ≤ f z * Real.exp (c * siteNorm z) := mul_nonneg (hf z) (Real.exp_pos _).le
  have hsum : Summable fun z => f z * Real.exp (c₀ * siteNorm z) := (ENNReal.summable_toReal hs).congr fun z => ENNReal.toReal_ofReal (h0 c₀ z)
  have hle {c : ℝ} (hc : c ≤ c₀) (z : Site) : f z * Real.exp (c * siteNorm z) ≤ f z * Real.exp (c₀ * siteNorm z) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (FiniteSet.siteNorm_nonneg z))) (hf z)
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ≤ c₀ := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc₀)
  have h1 : Tendsto (fun c : ℝ => ∑' z, f z * Real.exp (c * siteNorm z)) (𝓝[>] 0) (𝓝 (∑' z, f z)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun z => ?_) (hev.mono fun c hc z => ?_)
    · have h2 : Continuous fun c : ℝ => f z * Real.exp (c * siteNorm z) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · rw [Real.norm_of_nonneg (h0 c z)]
      exact hle hc z
  have hf' : Summable f := Summable.of_nonneg_of_le hf (fun z => by simpa using hle hc₀.le z) hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hf']
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h1).congr' (hev.mono fun c hc => ?_)
  exact ENNReal.ofReal_tsum_of_nonneg (h0 c) (Summable.of_nonneg_of_le (h0 c) (hle hc) hsum)

/-- **The choice of the rate** (line 1738). -/
theorem exists_small_rate {f h : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (hh : ∀ z, 0 ≤ h z) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfs : ∑' z, ENNReal.ofReal (f z) * expWeight c₀ z ≠ ⊤) (hhs : ∑' z, ENNReal.ofReal (h z) * expWeight c₀ z ≠ ⊤)
    (hlt : (∑' z, ENNReal.ofReal (f z)) * ∑' z, ENNReal.ofReal (h z) < 1) :
    ∃ c > 0, c ≤ c₀ ∧ (∑' z, ENNReal.ofReal (f z) * expWeight c z) * ∑' z, ENNReal.ofReal (h z) * expWeight c z < 1 := by
  have hne {f : Site → ℝ} (hfs : ∑' z, ENNReal.ofReal (f z) * expWeight c₀ z ≠ ⊤) : ∑' z, ENNReal.ofReal (f z) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfs (ENNReal.tsum_le_tsum fun z => ?_)
    calc _ = ENNReal.ofReal (f z) * expWeight 0 z := by rw [expWeight_zero, mul_one]
      _ ≤ _ := mul_le_mul_right (expWeight_mono hc₀.le z) _
  have h1 := ENNReal.Tendsto.mul (tendsto_weight hf hfs hc₀) (Or.inr (hne hhs)) (tendsto_weight hh hhs hc₀) (Or.inr (hne hfs))
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ≤ c₀ := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc₀)
  obtain ⟨c, hc, hc1, hc2⟩ := ((h1.eventually (Iio_mem_nhds hlt)).and (hev.and self_mem_nhdsWithin)).exists
  exact ⟨c, hc2, hc1, hc⟩

end Phi44Eps.Proofs.FlowSeries
