module

public import Phi44Eps.Proofs.Foundations.LatticeLangevin.Picard
public import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Data that depend on finitely many values of the noise

For a finite set `Q` of sites, a time `t` and `k ≥ 1`, `sampledNoise` is the path in the sites of `Q` whose values on `[0,t]` are the Bernstein polynomials of the values at the
times `j t/k`. It is continuous for all values, so it makes sense for paths that are not continuous. For a continuous path that starts at zero it converges uniformly
on `[0,t]`. This makes the solution a limit of continuous functions of finitely many real numbers, and replaces the theorem of Yamada and Watanabe
(`paper/phi44eps.tex`, lines 5710–5711).
-/

public section

open Set Filter
open scoped NNReal Topology unitInterval

namespace Phi44Eps.Proofs.LatticeLangevin

variable {X : Type*} {ϱ : X → ℝ}

/-- The time `s t` for `s ∈ [0,1]`. -/
@[expose] noncomputable def unitTime (t : ℝ≥0) (s : I) : ℝ≥0 := ((s : ℝ) * t).toNNReal

/-- The point `r/t` of `[0,1]`. -/
@[expose] noncomputable def timeUnit (t r : ℝ≥0) : I := projIcc 0 1 zero_le_one ((r : ℝ) / t)

private theorem continuous_unitTime (t : ℝ≥0) : Continuous (unitTime t) :=
  continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)

private theorem continuous_timeUnit (t : ℝ≥0) : Continuous (timeUnit t) :=
  continuous_projIcc.comp (NNReal.continuous_coe.div_const _)

private theorem unitTime_le (t : ℝ≥0) (s : I) : unitTime t s ≤ t :=
  Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_left t.2 s.2.2)

private theorem unitTime_timeUnit {t r : ℝ≥0} (h : r ≤ t) : unitTime t (timeUnit t r) = r := by
  have h' : (r : ℝ) ≤ t := NNReal.coe_le_coe.2 h
  have hmem : (r : ℝ) / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ h' t.2⟩
  rw [unitTime, timeUnit, projIcc_of_mem _ hmem]
  change ((r : ℝ) / t * t).toNNReal = r
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · have hr0 : (r : ℝ) = 0 := le_antisymm (h'.trans_eq h0) r.2
    rw [h0, mul_zero, Real.toNNReal_zero]
    exact (NNReal.coe_eq_zero.1 hr0).symm
  · rw [div_mul_cancel₀ _ h0, Real.toNNReal_coe]

variable [DecidableEq X]

/-- The noise built from the values `v x j` at the times `j t/k`. -/
@[expose] noncomputable def sampledNoise (Q : Finset X) (k : ℕ) (t : ℝ≥0) (v : X → Fin (k + 1) → ℝ) (x : X) (r : ℝ≥0) : ℝ :=
  if x ∈ Q then ∑ j : Fin (k + 1), (bernstein k j (timeUnit t r) - bernstein k j (timeUnit t 0)) * v x j else 0

/-- The initial field in `Q`. -/
@[expose] noncomputable def cutField (Q : Finset X) (φ : X → ℝ) (x : X) : ℝ := if x ∈ Q then φ x else 0

/-- The values of a path at the times `j t/k`. -/
@[expose] noncomputable def samples (k : ℕ) (t : ℝ≥0) (w : X → ℝ≥0 → ℝ) (x : X) (j : Fin (k + 1)) : ℝ := w x (unitTime t (bernstein.z j))

omit [DecidableEq X] in
private theorem isMajorant_of_finset {B : X → ℝ} (h0 : ∀ x, 0 ≤ B x) (Q : Finset X) (h : ∀ x ∉ Q, B x = 0) : IsMajorant ϱ B :=
  ⟨h0, summable_of_ne_finset_zero (s := Q) fun x hx => by rw [h x hx, mul_zero]⟩

private theorem bernstein_mem (k : ℕ) (j : Fin (k + 1)) (s : I) : bernstein k j s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨bernstein_nonneg, ?_⟩
  rw [← bernstein.probability k s]
  exact Finset.single_le_sum (f := fun i : Fin (k + 1) => bernstein k i s) (fun i _ => bernstein_nonneg) (Finset.mem_univ j)

private theorem abs_sampled_sum_le (k : ℕ) (t r : ℝ≥0) (v : Fin (k + 1) → ℝ) :
    |∑ j : Fin (k + 1), (bernstein k j (timeUnit t r) - bernstein k j (timeUnit t 0)) * v j| ≤ ∑ j, |v j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ?_)
  have h1 := bernstein_mem k j (timeUnit t r)
  have h2 := bernstein_mem k j (timeUnit t 0)
  exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩

theorem isData_sampled (Q : Finset X) (k : ℕ) (t : ℝ≥0) (φ : X → ℝ) (v : X → Fin (k + 1) → ℝ) : IsData ϱ (cutField Q φ) (sampledNoise Q k t v) := by
  refine ⟨isMajorant_of_finset (fun _ => abs_nonneg _) Q fun x hx => by simp [cutField, hx], fun x => by simp [sampledNoise], fun x => ?_, fun T => ?_⟩
  · change Continuous fun r => sampledNoise Q k t v x r
    by_cases hx : x ∈ Q
    · simp only [sampledNoise, hx, ite_true]
      exact continuous_finsetSum _ fun j _ => (((bernstein k j).continuous.comp (continuous_timeUnit t)).sub continuous_const).mul continuous_const
    · simp only [sampledNoise, hx, ite_false]
      exact continuous_const
  · refine ⟨fun x => if x ∈ Q then ∑ j, |v x j| else 0, isMajorant_of_finset (fun x => ?_) Q fun x hx => by simp [hx], fun r _ x => ?_⟩
    · split_ifs
      · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact le_rfl
    · by_cases hx : x ∈ Q
      · simpa only [sampledNoise, hx, ite_true] using abs_sampled_sum_le k t r (v x)
      · simp [sampledNoise, hx]

/-- The sampled data are Lipschitz in the finitely many values. -/
theorem dataBound_sampled (Q : Finset X) (k : ℕ) (t T : ℝ≥0) (φ φ' : X → ℝ) (v v' : X → Fin (k + 1) → ℝ) :
    DataBound T (cutField Q φ) (cutField Q φ') (sampledNoise Q k t v) (sampledNoise Q k t v')
      (fun x => if x ∈ Q then |φ x - φ' x| + 2 * (√2 * ∑ j, |v x j - v' x j|) else 0) := by
  intro x
  by_cases hx : x ∈ Q
  · refine ⟨√2 * ∑ j, |v x j - v' x j|, fun r _ => mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2), by simp [cutField, hx]⟩
    simp only [sampledNoise, hx, ite_true, ← Finset.sum_sub_distrib, ← mul_sub]
    exact abs_sampled_sum_le k t r _
  · exact ⟨0, by simp [sampledNoise, hx], by simp [cutField, hx]⟩

theorem isMajorant_sampled (Q : Finset X) (k : ℕ) (φ φ' : X → ℝ) (v v' : X → Fin (k + 1) → ℝ) :
    IsMajorant ϱ (fun x => if x ∈ Q then |φ x - φ' x| + 2 * (√2 * ∑ j, |v x j - v' x j|) else 0) := by
  refine isMajorant_of_finset (fun x => ?_) Q fun x hx => by simp [hx]
  split_ifs
  · have := Finset.sum_nonneg fun (j : Fin (k + 1)) (_ : j ∈ Finset.univ) => abs_nonneg (v x j - v' x j)
    positivity
  · exact le_rfl

/-- **The sampled data converge**, in the weighted norm of `stability`. -/
theorem exists_sampled_bound (hϱ : ∀ x, 0 < ϱ x) {u₀ : X → ℝ} {w : X → ℝ≥0 → ℝ} (hd : IsData ϱ u₀ w) (t : ℝ≥0) {Q : ℕ → Finset X}
    (hQ : ∀ x, ∀ᶠ k in atTop, x ∈ Q k) :
    ∃ e : ℕ → X → ℝ, (∀ k, IsMajorant ϱ (e k)) ∧ (∀ k, DataBound t (cutField (Q k) u₀) u₀ (sampledNoise (Q k) k t (samples k t w)) w (e k)) ∧
      Tendsto (fun k => ∑' x, ϱ x * e k x) atTop (𝓝 0) := by
  obtain ⟨B, hB, hle⟩ := hd.bound t
  set f : X → C(I, ℝ) := fun x => ⟨fun s => w x (unitTime t s), (hd.continuous x).comp (continuous_unitTime t)⟩ with hf
  set d : ℕ → X → ℝ := fun k x => ‖bernsteinApproximation k (f x) - f x‖ with hdd
  have hd0 : ∀ x, Tendsto (fun k => d k x) atTop (𝓝 0) := fun x => tendsto_iff_norm_sub_tendsto_zero.1 (bernsteinApproximation_uniform (f x))
  have hfB : ∀ x s, |f x s| ≤ B x := fun x s => hle _ (unitTime_le t s) x
  have hdB : ∀ k x, d k x ≤ 2 * B x := fun k x => by
    refine (ContinuousMap.norm_le _ (mul_nonneg zero_le_two (hB.nonneg x))).2 fun s => ?_
    rw [ContinuousMap.sub_apply, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hfB x s))
    rw [bernsteinApproximation.apply]
    have hsum : ∑ j : Fin (k + 1), bernstein k j s * B x = B x := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq hsum)
    rw [norm_smul, Real.norm_of_nonneg bernstein_nonneg]
    exact mul_le_mul_of_nonneg_left (hfB x _) bernstein_nonneg
  have hs2 := Real.sqrt_nonneg 2
  set D : X → ℝ := fun x => |u₀ x| + B x * (4 * √2) with hD
  have hDm : IsMajorant ϱ D := hd.initial.add (hB.mul_const (by positivity))
  set e : ℕ → X → ℝ := fun k x => if x ∈ Q k then 2 * (√2 * (2 * d k x)) else |u₀ x| + 2 * (√2 * B x) with he
  have he0 : ∀ k x, 0 ≤ e k x := fun k x => by
    have h1 := hB.nonneg x
    have h2 : 0 ≤ d k x := norm_nonneg _
    simp only [he]
    split_ifs <;> positivity
  have heD : ∀ k x, e k x ≤ 2 * D x := fun k x => by
    have h1 := mul_nonneg hs2 (hB.nonneg x)
    have h2 := mul_le_mul_of_nonneg_left (hdB k x) hs2
    have h3 := abs_nonneg (u₀ x)
    simp only [he, hD]
    split_ifs
    · linarith only [h1, h2, h3]
    · linarith only [h1, h3]
  have heM : ∀ k, IsMajorant ϱ (e k) := fun k => (hDm.mul_const zero_le_two).of_le hϱ (he0 k) fun x => (heD k x).trans_eq (mul_comm _ _)
  refine ⟨e, heM, fun k x => ?_, ?_⟩
  · by_cases hx : x ∈ Q k
    · refine ⟨√2 * (2 * d k x), fun r hr => mul_le_mul_of_nonneg_left ?_ hs2, by simp [cutField, he, hx]⟩
      have h1 : sampledNoise (Q k) k t (samples k t w) x r = bernsteinApproximation k (f x) (timeUnit t r) - bernsteinApproximation k (f x) (timeUnit t 0) := by
        simp only [sampledNoise, hx, ite_true, bernsteinApproximation.apply, sub_mul, Finset.sum_sub_distrib, smul_eq_mul]
        rfl
      have h2 : ∀ s, |bernsteinApproximation k (f x) s - f x s| ≤ d k x := fun s => (bernsteinApproximation k (f x) - f x).norm_coe_le_norm s
      have h3 : f x (timeUnit t r) = w x r := congrArg (w x) (unitTime_timeUnit hr)
      have h4 : f x (timeUnit t 0) = 0 := (congrArg (w x) (unitTime_timeUnit zero_le)).trans (hd.zero x)
      have h5 := h2 (timeUnit t r)
      have h6 := h2 (timeUnit t 0)
      rw [h3] at h5
      rw [h4, sub_zero] at h6
      rw [h1, sub_right_comm, two_mul]
      exact (abs_sub _ _).trans (add_le_add h5 h6)
    · refine ⟨√2 * B x, fun r hr => mul_le_mul_of_nonneg_left ?_ hs2, by simp [cutField, he, hx]⟩
      simpa [sampledNoise, hx] using hle r hr x
  · have hlim : ∀ x, Tendsto (fun k => ϱ x * e k x) atTop (𝓝 0) := fun x => by
      have h1 : Tendsto (fun k => ϱ x * (2 * (√2 * (2 * d k x)))) atTop (𝓝 (ϱ x * (2 * (√2 * (2 * 0))))) :=
        ((((hd0 x).const_mul 2).const_mul √2).const_mul 2).const_mul _
      simp only [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hQ x] with k hk
      simp only [he, hk, ite_true]
    have h := tendsto_tsum_of_dominated_convergence (hDm.mul_const zero_le_two).summable hlim (.of_forall fun k x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hϱ x).le (he0 k x))]
      exact mul_le_mul_of_nonneg_left ((heD k x).trans_eq (mul_comm _ _)) (hϱ x).le)
    simpa only [tsum_zero] using h

end Phi44Eps.Proofs.LatticeLangevin
