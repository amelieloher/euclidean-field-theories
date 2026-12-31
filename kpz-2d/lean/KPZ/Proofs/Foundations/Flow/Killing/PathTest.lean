module

public import KPZ.Defs.PathFunctionals
public import KPZ.Defs.Sec08
import KPZ.Proofs.Foundations.Flow.Killing.Kernel
import KPZ.Proofs.Foundations.FeynmanKac.Pathwise
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Attracted tests on path space

Use the exponential of the remaining pair interaction on each tuple of paths.
Its backward derivative cancels the pair insertion in interpolation, as in
the proof of Lemma 5.8.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {n : ℕ}

@[expose] public noncomputable def tailTest (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (T : ℝ) (f : (Fin n → Plane) → ℝ) (t : ℝ) (X : Fin n → Path) : ℝ :=
  f (fun i => X i T) * Real.exp (∫ r in t..T, pairSumPotential η d v l (fun i => X i r))

@[expose] public noncomputable def tailSource (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (T : ℝ) (f : (Fin n → Plane) → ℝ) (t : ℝ) (X : Fin n → Path) : ℝ :=
  pairSumPotential η d v l (fun i => X i t) * tailTest η d v l T f t X

public theorem tail_admissible (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) {T : ℝ}
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    let F := tailTest η d v l T f
    let B := tailSource η d v l T f
    Measurable (Function.uncurry F) ∧ Measurable (Function.uncurry B) ∧
      (∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ X, |F t X| ≤ C ∧ |B t X| ≤ C) ∧
      ∀ t ∈ Icc 0 T, ∀ X, F t X = F T X + ∫ r in t..T, B r X := by
  let V := pairSumPotential η d v l (n := n)
  let K : ℝ := n * (n - 1) / 2 * pairPotential η d v 0
  have hb (Y : Fin n → Plane) : 0 ≤ V Y ∧ V Y ≤ K := potential_bounds η hd hv hl hdl Y
  have hK : 0 ≤ K := (hb 0).1.trans (hb 0).2
  have hmV : Measurable V := (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  have hm := FeynmanKac.measurable_potential_path hmV
  let A (p : (ℝ × (Fin n → Path)) × ℝ) := (p.1.2, p.2)
  have hA : Measurable A := measurable_fst.snd.prodMk measurable_snd
  have hI : Measurable (fun p : ℝ × (Fin n → Path) => ∫ r in p.1..T, V (fun i => p.2 i r)) :=
    FeynmanKac.measurable_intervalIntegral (hm.comp hA) measurable_fst measurable_const
  have hef : Measurable (fun p : ℝ × (Fin n → Path) => f (fun i => p.2 i T)) :=
    hf.comp (Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp
      ((measurable_pi_apply i).comp measurable_snd))
  have hF : Measurable (Function.uncurry (tailTest η d v l T f)) := hef.mul hI.exp
  have hB : Measurable (Function.uncurry (tailSource η d v l T f)) :=
    (hm.comp measurable_swap).mul hF
  refine ⟨hF, hB, ⟨max 1 K * (M * Real.exp (K*T)), ?_⟩, ?_⟩
  · intro t ht X
    let g (r : ℝ) := V (fun i => X i r)
    let ev (p : (Fin n → Path) × ℝ) := V (fun i => p.1 i p.2)
    have hev : Measurable ev := hm
    have hgm : Measurable g := by
      change Measurable (ev ∘ fun r => (X, r))
      exact hev.comp (measurable_const.prodMk measurable_id)
    have hgb (r : ℝ) : |g r| ≤ K := by
      rw [abs_of_nonneg (hb _).1]
      exact (hb _).2
    have hi := FeynmanKac.intervalIntegrable_of_bound hgm hgb
    have he : (∫ r in t..T, g r) ≤ K * T := calc
      _ ≤ ∫ _ in t..T, K :=
        intervalIntegral.integral_mono_on ht.2 (hi t T) intervalIntegrable_const
          (fun r _ => (hb (fun i => X i r)).2)
      _ = K * (T-t) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hK
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hFt : |tailTest η d v l T f t X| ≤ M * Real.exp (K*T) := by
      rw [tailTest, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hM _) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hM₀
    constructor
    · exact hFt.trans (le_mul_of_one_le_left (mul_nonneg hM₀ (Real.exp_pos _).le)
        (le_max_left _ _))
    · rw [tailSource, abs_mul, abs_of_nonneg (hb _).1]
      exact mul_le_mul ((hb _).2.trans (le_max_right _ _)) hFt (abs_nonneg _)
        (hK.trans (le_max_right _ _))
  · intro t ht X
    let g (r : ℝ) := V (fun i => X i (r + t))
    let ev (p : (Fin n → Path) × ℝ) := V (fun i => p.1 i p.2)
    have hev : Measurable ev := hm
    have hg : Measurable g := by
      change Measurable (ev ∘ fun r => (X, r+t))
      exact hev.comp (measurable_const.prodMk (measurable_id.add_const _))
    have hgb (r : ℝ) : |g r| ≤ K := by
      rw [abs_of_nonneg (hb _).1]
      exact (hb _).2
    have he := FeynmanKac.exp_integral_eq hg hgb (sub_nonneg.mpr ht.2)
    have hs (r : ℝ) : (∫ q in r..T-t, g q) = ∫ q in r+t..T, V (fun i => X i q) := by
      have hh := intervalIntegral.integral_comp_add_right (f := fun q => V (fun i => X i q))
        (a := r) (b := T-t) t
      simpa only [g, sub_add_cancel] using hh
    simp_rw [hs, zero_add] at he
    let a (r : ℝ) := V (fun i => X i r) * Real.exp (∫ q in r..T, V (fun i => X i q))
    change _ = 1 + ∫ r in (0 : ℝ)..(T-t), a (r+t) at he
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel] at he
    simp only [tailTest, tailSource, intervalIntegral.integral_same, Real.exp_zero, mul_one]
    rw [he, mul_add, mul_one, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [a, V]
    ring

end KPZ.Foundations.Killing
