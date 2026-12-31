module

public import YMFlow.M456.Statements.Common
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L2Space
public import YMFlow.Lib.Misc.XR1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: a calculus of `L^p` bounds on a probability space

`LpLe μ p f b` (`‖f‖_{L^p(μ)} ≤ b`, defined in `Statements/Common`) is stable under the operations used by the
estimates of 13:360-375: lower exponents, Hölder products, sums, multiplication by constants, domination;
an `L¹` bound bounds the expectation.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.M456

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

instance holder221 : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp), inv_one]⟩

theorem LpLe.mono_exp [IsProbabilityMeasure μ] {p q : ℝ≥0∞} {f : Ω → ℝ} {b : ℝ} (h : LpLe μ p f b)
    (hqp : q ≤ p) : LpLe μ q f b :=
  ⟨h.1, (eLpNorm_le_eLpNorm_of_exponent_le hqp h.1).trans h.2⟩

theorem LpLe.mono_bound {p : ℝ≥0∞} {f : Ω → ℝ} {b b' : ℝ} (h : LpLe μ p f b) (hb : b ≤ b') :
    LpLe μ p f b' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hb)⟩

theorem LpLe.mul {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {f g : Ω → ℝ} {a b : ℝ}
    (hf : LpLe μ p f a) (hg : LpLe μ q g b) (ha : 0 ≤ a) : LpLe μ r (fun x => f x * g x) (a * b) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hg.1 hf.1
  calc eLpNorm (fun x => f x * g x) r μ = eLpNorm (f • g) r μ := rfl
    _ ≤ eLpNorm f p μ * eLpNorm g q μ := h
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal b := mul_le_mul' hf.2 hg.2
    _ = ENNReal.ofReal (a * b) := (ENNReal.ofReal_mul ha).symm

theorem LpLe.add {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → ℝ} {a b : ℝ} (hf : LpLe μ p f a) (hg : LpLe μ p g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : LpLe μ p (fun x => f x + g x) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  calc eLpNorm (fun x => f x + g x) p μ = eLpNorm (f + g) p μ := rfl
    _ ≤ eLpNorm f p μ + eLpNorm g p μ := eLpNorm_add_le hf.1 hg.1 hp
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hf.2 hg.2
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm

theorem LpLe.sum {p : ℝ≥0∞} (hp : 1 ≤ p) {β : Type} (s : Finset β) {f : β → Ω → ℝ} {b : β → ℝ}
    (hf : ∀ i ∈ s, LpLe μ p (f i) (b i)) (hb : ∀ i ∈ s, 0 ≤ b i) :
    LpLe μ p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aestronglyMeasurable_const, ?_⟩
    simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact LpLe.add hp (hf j (Finset.mem_insert_self j s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (hb j (Finset.mem_insert_self j s)) (Finset.sum_nonneg fun i hi => hb i (Finset.mem_insert_of_mem hi))

theorem LpLe.memLp {p : ℝ≥0∞} {f : Ω → ℝ} {b : ℝ} (h : LpLe μ p f b) : MemLp f p μ :=
  ⟨h.1, h.2.trans_lt ENNReal.ofReal_lt_top⟩

theorem LpLe.integrable {f : Ω → ℝ} {b : ℝ} (h : LpLe μ 1 f b) : Integrable f μ :=
  memLp_one_iff_integrable.1 (LpLe.memLp h)

theorem LpLe.integral_sq_le [IsProbabilityMeasure μ] {f : Ω → ℝ} {b : ℝ} (h : LpLe μ 2 f b) (hb : 0 ≤ b) :
    ∫ x, f x ^ 2 ∂μ ≤ b ^ 2 := by
  have h2 := Lib.Misc.lpLe_abs_integral_le (LpLe.mul (p := 2) (q := 2) (r := 1) h h hb) (mul_nonneg hb hb)
  simp only [← sq] at h2
  exact (le_abs_self _).trans (by simpa [sq] using h2)

end YMFlow.M456.Proofs.QuadTransfer
