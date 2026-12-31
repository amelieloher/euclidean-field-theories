module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YMFlow.Lib.Taylor.Taylor02

/-!
# x.gaussequation, helper: polynomial growth (`PG`)

`PG g`: `‖g x‖ ≤ C (1 + ‖x‖)^k` for some `C`, `k`. Closed under sums, products, continuous linear maps, affine
substitutions and contractive projections; a.e. strongly measurable functions of polynomial growth are in every
`L^p` of a Gaussian measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussEquation

/-- Polynomial growth. -/
def PG {E V : Type} [Norm E] [Norm V] (g : E → V) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k

variable {E V U : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup V]
  [SeminormedAddCommGroup U]

theorem PG.nonneg {g : E → V} {C : ℝ} {k : ℕ} (h : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) : 0 ≤ C := by
  have := h 0
  simp only [norm_zero, add_zero, one_pow, mul_one] at this
  exact (norm_nonneg _).trans this

theorem pow_le_pow_add (x : E) (k l : ℕ) : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (k + l) :=
  pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)

theorem PG.of_le {g : E → V} {g' : E → U} (hg : PG g) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, ‖g' x‖ ≤ c * ‖g x‖) : PG g' := by
  obtain ⟨C, k, hb⟩ := hg
  exact ⟨c * C, k, fun x => (h x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) hc)⟩

theorem PG.const (v : V) : PG (fun _ : E => v) :=
  ⟨‖v‖, 0, fun _ => by simp⟩

theorem PG.id' : PG (fun x : E => x) :=
  ⟨1, 1, fun x => by simp⟩

theorem PG.add {g g' : E → V} (hg : PG g) (hg' : PG g') : PG (fun x => g x + g' x) := by
  obtain ⟨C, k, hb⟩ := hg
  obtain ⟨C', k', hb'⟩ := hg'
  have hC := PG.nonneg hb
  have hC' := PG.nonneg hb'
  refine ⟨C + C', k + k', fun x => (norm_add_le _ _).trans ?_⟩
  have h1 : C * (1 + ‖x‖) ^ k ≤ C * (1 + ‖x‖) ^ (k + k') :=
    mul_le_mul_of_nonneg_left (pow_le_pow_add x k k') hC
  have h2 : C' * (1 + ‖x‖) ^ k' ≤ C' * (1 + ‖x‖) ^ (k + k') :=
    mul_le_mul_of_nonneg_left (by rw [add_comm k]; exact pow_le_pow_add x k' k) hC'
  linarith [hb x, hb' x]

theorem PG.neg {g : E → V} (hg : PG g) : PG (fun x => -g x) :=
  hg.of_le 1 zero_le_one fun x => by simp

theorem PG.sub {g g' : E → V} (hg : PG g) (hg' : PG g') : PG (fun x => g x - g' x) := by
  simpa [sub_eq_add_neg] using hg.add hg'.neg

theorem PG.sum {ι : Type} (s : Finset ι) {g : ι → E → V} (hg : ∀ i ∈ s, PG (g i)) :
    PG (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PG.const (E := E) (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem PG.smul {V' : Type} [SeminormedAddCommGroup V'] [NormedSpace ℝ V'] {c : E → ℝ}
    {g : E → V'} (hc : PG c) (hg : PG g) : PG (fun x => c x • g x) := by
  obtain ⟨C, k, hb⟩ := hc
  obtain ⟨C', k', hb'⟩ := hg
  have hC := PG.nonneg hb
  have hC' := PG.nonneg hb'
  refine ⟨C * C', k + k', fun x => ?_⟩
  rw [norm_smul, pow_add]
  calc ‖c x‖ * ‖g x‖ ≤ (C * (1 + ‖x‖) ^ k) * (C' * (1 + ‖x‖) ^ k') :=
        mul_le_mul (hb x) (hb' x) (norm_nonneg _) (by positivity)
    _ = C * C' * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ k') := by ring

theorem PG.mul {c d : E → ℝ} (hc : PG c) (hd : PG d) : PG (fun x => c x * d x) :=
  hc.smul hd

theorem PG.clm {V' U' : Type} [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U'] {g : E → V'} (hg : PG g) (Lm : V' →L[ℝ] U') :
    PG (fun x => Lm (g x)) :=
  hg.of_le ‖Lm‖ (norm_nonneg _) fun _ => Lm.le_opNorm _

theorem PG.apply_pi {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, SeminormedAddCommGroup (W i)]
    {g : E → (∀ i, W i)} (hg : PG g) (i : ι) : PG (fun x => g x i) :=
  hg.of_le 1 zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm (g x) i

theorem PG.clm_apply {V' U' : Type} [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U'] {g : E → V' →L[ℝ] U'} (hg : PG g) (v : V') :
    PG (fun x => g x v) :=
  hg.of_le ‖v‖ (norm_nonneg _) fun x => by
    rw [mul_comm]; exact (g x).le_opNorm v

theorem PG.inner_left {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {g : E → V'}
    {g' : E → V'} (hg : PG g) (hg' : PG g') : PG (fun x => inner ℝ (g x) (g' x)) := by
  obtain ⟨C, k, hb⟩ := hg
  obtain ⟨C', k', hb'⟩ := hg'
  have hC := PG.nonneg hb
  refine ⟨C * C', k + k', fun x => ?_⟩
  rw [pow_add]
  calc ‖inner ℝ (g x) (g' x)‖ ≤ ‖g x‖ * ‖g' x‖ := norm_inner_le_norm _ _
    _ ≤ (C * (1 + ‖x‖) ^ k) * (C' * (1 + ‖x‖) ^ k') :=
        mul_le_mul (hb x) (hb' x) (norm_nonneg _) (by positivity)
    _ = C * C' * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ k') := by ring

/-- Substitution of an affine map `x ↦ J0 + T x`. -/
theorem PG.comp_affine {W : Type} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℝ E] {g : W → V} (hg : PG g) (J0 : W) (T : E →L[ℝ] W) :
    PG (fun x => g (J0 + T x)) := by
  obtain ⟨C, k, hb⟩ := hg
  have hC := PG.nonneg hb
  refine ⟨C * (1 + ‖J0‖ + ‖T‖) ^ k, k, fun x => (hb _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
  have h1 : ‖J0 + T x‖ ≤ ‖J0‖ + ‖T‖ * ‖x‖ :=
    (norm_add_le _ _).trans (by gcongr; exact T.le_opNorm x)
  have := norm_nonneg J0; have := norm_nonneg T; have := norm_nonneg x
  nlinarith [mul_nonneg ‹0 ≤ ‖J0‖› ‹0 ≤ ‖x‖›]

variable {ι : Type} [Fintype ι]

theorem integrable_of_PG {V : Type} [NormedAddCommGroup V] (μ : Measure (EuclideanSpace ℝ ι))
    [IsGaussian μ] {g : EuclideanSpace ℝ ι → V} (hm : AEStronglyMeasurable g μ) (hg : PG g) : Integrable g μ := by
  obtain ⟨C, k, hb⟩ := hg
  exact Lib.Taylor.integrable_of_poly μ hm C k hb

theorem memLp_two_of_PG {V : Type} [NormedAddCommGroup V] (μ : Measure (EuclideanSpace ℝ ι))
    [IsGaussian μ] {g : EuclideanSpace ℝ ι → V} (hm : AEStronglyMeasurable g μ) (hg : PG g) : MemLp g 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine integrable_of_PG μ (hm.norm.pow 2) ?_
  have hn : PG (fun x => ‖g x‖) := hg.of_le 1 zero_le_one fun x => by simp
  exact (hn.mul hn).of_le 1 zero_le_one fun x => by simp [sq]

end YMFlow.M2.Proofs.GaussEquation
