module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Uniform finite moments

Algebra of uniform finite Lp bounds, for EuclidParamUniformMoments and
EuclidParamMeanLimit (P2:L2635).
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.ParamMoments

variable {I Ω E : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}
variable [NormedAddCommGroup E]

/-- A family with a common finite bound in each finite Lp space, p ≥ 1. -/
structure UniformLp (μ : Measure Ω) (f : I → Ω → E) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (f i) μ
  bound : ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ i, eLpNorm (f i) p μ ≤ C

namespace UniformLp

variable {f g : I → Ω → E}

theorem memLp (h : UniformLp μ f) (p : ℝ≥0) (hp : 1 ≤ p) (i : I) :
    MemLp (f i) p μ := by
  obtain ⟨C, hC, hb⟩ := h.bound p hp
  exact memLp_iff.mpr ((hb i).trans_lt hC)

theorem reindex {J : Type*} (h : UniformLp μ f) (a : J → I) :
    UniformLp μ (fun j => f (a j)) :=
  ⟨fun j => h.measurable (a j), fun p hp => by
    obtain ⟨C, hC, hb⟩ := h.bound p hp
    exact ⟨C, hC, fun j => hb (a j)⟩⟩

theorem mono {F : Type*} [NormedAddCommGroup F] {g : I → Ω → F}
    (h : UniformLp μ f) (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖g i x‖ ≤ ‖f i x‖) : UniformLp μ g := by
  refine ⟨hm, fun p hp => ?_⟩
  obtain ⟨C, hC, hb⟩ := h.bound p hp
  exact ⟨C, hC, fun i => (eLpNorm_mono_ae (hm i) (hle i)).trans (hb i)⟩

theorem add (hf : UniformLp μ f) (hg : UniformLp μ g) :
    UniformLp μ (fun i x => f i x + g i x) := by
  refine ⟨fun i => (hf.measurable i).add (hg.measurable i), fun p hp => ?_⟩
  obtain ⟨C, hC, hfb⟩ := hf.bound p hp
  obtain ⟨D, hD, hgb⟩ := hg.bound p hp
  exact ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC,hD⟩, fun i =>
    (eLpNorm_add_le (by exact_mod_cast hp)).trans (add_le_add (hfb i) (hgb i))⟩

variable [IsFiniteMeasure μ]

theorem const (c : E) : UniformLp μ (fun (_ : I) (_ : Ω) => c) := by
  refine ⟨fun _ => aestronglyMeasurable_const, fun p _ => ?_⟩
  exact ⟨eLpNorm (fun _ : Ω => c) p μ, (memLp_const c).eLpNorm_lt_top, fun _ => le_rfl⟩

theorem sum {K : Type*} (s : Finset K) {f : K → I → Ω → E}
    (h : ∀ k ∈ s, UniformLp μ (f k)) :
    UniformLp μ (fun i x => ∑ k ∈ s, f k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) (μ := μ) (0 : E))
  | insert a s ha ih =>
    simpa only [sum_insert ha] using
      (h a (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

omit [IsFiniteMeasure μ] in
theorem mul {f g : I → Ω → ℝ} (hf : UniformLp μ f) (hg : UniformLp μ g) :
    UniformLp μ (fun i x => f i x * g i x) := by
  refine ⟨fun i => (hf.measurable i).mul (hg.measurable i), fun p hp => ?_⟩
  have hp2 : 1 ≤ p + p := hp.trans le_self_add
  obtain ⟨C, hC, hfb⟩ := hf.bound (p + p) hp2
  obtain ⟨D, hD, hgb⟩ := hg.bound (p + p) hp2
  have : ENNReal.HolderTriple ((p + p : ℝ≥0) : ℝ≥0∞)
      ((p + p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor
    rw [ENNReal.coe_add, ← two_mul, ← two_mul (↑p : ℝ≥0∞), ENNReal.mul_inv,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] <;> simp
  refine ⟨C * D, ENNReal.mul_lt_top hC hD, fun i => ?_⟩
  exact (eLpNorm_smul_le_mul_eLpNorm (hf.measurable i) (hg.measurable i)).trans
    (mul_le_mul' (hfb i) (hgb i))

theorem prod {K : Type*} (s : Finset K) {f : K → I → Ω → ℝ}
    (h : ∀ k ∈ s, UniformLp μ (f k)) :
    UniformLp μ (fun i x => ∏ k ∈ s, f k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) (μ := μ) (1 : ℝ))
  | insert a s ha ih =>
    simpa only [prod_insert ha] using
      (h a (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

theorem pow {f : I → Ω → ℝ} (hf : UniformLp μ f) (k : ℕ) :
    UniformLp μ (fun i x => f i x ^ k) := by
  induction k with
  | zero => simpa using (const (I := I) (μ := μ) (1 : ℝ))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

omit [IsFiniteMeasure μ] in
theorem norm (hf : UniformLp μ f) : UniformLp μ (fun i x => ‖f i x‖) :=
  hf.mono (fun i => (hf.measurable i).norm) (fun _ => .of_forall fun _ => by simp)

end UniformLp
end SigmaModel.ParamMoments


