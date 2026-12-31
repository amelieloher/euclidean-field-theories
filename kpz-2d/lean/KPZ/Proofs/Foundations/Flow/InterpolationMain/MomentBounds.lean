module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Uniform moment estimates with a deterministic rate

The rate carries powers of the step length. Hölder's inequality multiplies
rates while allowing the constants to depend on the moment exponent.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {f g : I → Ω → ℝ} {a b : I → ℝ≥0∞}

/-- Every finite moment of the family is bounded by a constant times the given rate. -/
@[expose] public def MomentBound (P : Measure Ω) (f : I → Ω → ℝ) (rate : I → ℝ≥0∞) : Prop :=
  (∀ i, AEStronglyMeasurable (f i) P) ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ≥0, ∀ i,
    eLpNorm (f i) (ENNReal.ofReal p) P ≤ (C : ℝ≥0∞) * rate i

namespace MomentBound

public theorem reindex (h : MomentBound P f a) (j : J → I) :
    MomentBound P (f ∘ j) (a ∘ j) :=
  ⟨fun i => h.1 (j i), fun p hp => let ⟨C, hC⟩ := h.2 p hp; ⟨C, fun i => hC (j i)⟩⟩

public theorem mono_rate (h : MomentBound P f a) (hab : ∀ i, a i ≤ b i) :
    MomentBound P f b := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := h.2 p hp
  exact ⟨C, fun i => (hC i).trans (mul_le_mul' le_rfl (hab i))⟩

public theorem scale_rate (h : MomentBound P f a) {D : ℝ≥0} (hab : ∀ i, a i ≤ ↑D * b i) :
    MomentBound P f b := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := h.2 p hp
  refine ⟨C * D, fun i => (hC i).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl (hab i)

public theorem mono (h : MomentBound P f a) (hg : ∀ i, AEStronglyMeasurable (g i) P)
    (hfg : ∀ i, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ ‖f i ω‖) : MomentBound P g a := by
  refine ⟨hg, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := h.2 p hp
  exact ⟨C, fun i => (eLpNorm_mono_ae (hg i) (hfg i)).trans (hC i)⟩

public theorem congr (h : MomentBound P f a) (hfg : ∀ i, f i =ᵐ[P] g i) :
    MomentBound P g a :=
  h.mono (fun i => (h.1 i).congr (hfg i)) (fun i => (hfg i).mono fun _ e => (congrArg norm e.symm).le)

public theorem add (hf : MomentBound P f a) (hg : MomentBound P g a) :
    MomentBound P (fun i ω => f i ω + g i ω) a := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 p hp
  obtain ⟨D, hD⟩ := hg.2 p hp
  refine ⟨C + D, fun i => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact (eLpNorm_add_le (f := f i) (g := g i) hp').trans (add_le_add (hC i) (hD i))

public theorem neg (hf : MomentBound P f a) :
    MomentBound P (fun i ω => -f i ω) a :=
  hf.mono (fun i => (hf.1 i).neg) (fun i => ae_of_all _ fun ω => (norm_neg (f i ω)).le)

public theorem sub (hf : MomentBound P f a) (hg : MomentBound P g a) :
    MomentBound P (fun i ω => f i ω - g i ω) a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem double_exponent {p : ℝ} (hp : 0 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  norm_num

public theorem mul (hf : MomentBound P f a) (hg : MomentBound P g b) :
    MomentBound P (fun i ω => f i ω * g i ω) (fun i => a i * b i) := by
  refine ⟨fun i => (hf.1 i).mul (hg.1 i), fun p hp => ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2 : 1 ≤ 2 * p := by linarith
  obtain ⟨C, hC⟩ := hf.2 (2 * p) hp2
  obtain ⟨D, hD⟩ := hg.2 (2 * p) hp2
  let := double_exponent hp0
  refine ⟨C * D, fun i => ?_⟩
  rw [ENNReal.coe_mul, mul_mul_mul_comm]
  exact (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (· * ·) 1 continuous_mul (hf.1 i) (hg.1 i)
    (ae_of_all _ fun ω => by rw [enorm_mul, one_mul])).trans
    (by simpa only [one_mul] using mul_le_mul' (hC i) (hD i))

public theorem bounded [IsProbabilityMeasure P] (hf : ∀ i, AEStronglyMeasurable (f i) P)
    {C : ℝ≥0} (hb : ∀ i, ∀ᵐ ω ∂P, ‖f i ω‖ₑ ≤ ↑C * a i) :
    MomentBound P f a :=
  ⟨hf, fun _ _ => ⟨C, fun i => by
    simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
      eLpNorm_le_of_ae_enorm_bound (hf i) (hb i)⟩⟩

public theorem constant [IsProbabilityMeasure P] (c : ℝ) :
    MomentBound P (fun (_ : I) (_ : Ω) => c) (fun _ => 1) :=
  bounded (fun _ => aestronglyMeasurable_const) (C := ‖c‖₊) fun _ =>
    ae_of_all _ fun _ => by simp

public theorem sum [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
    {F : ι → I → Ω → ℝ} (h : ∀ j ∈ s, MomentBound P (F j) a) :
    MomentBound P (fun i ω => ∑ j ∈ s, F j i ω) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bounded (fun _ => aestronglyMeasurable_const) (C := 0)
      (fun _ => ae_of_all _ fun _ => by simp)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

public theorem power [IsProbabilityMeasure P] (hf : MomentBound P f a) (n : ℕ) :
    MomentBound P (fun i ω => f i ω ^ n) (fun i => a i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (P := P) (I := I) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

public theorem integral_norm_bound (hf : MomentBound P f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, a i ≠ ⊤ →
      Integrable (f i) P ∧ ∫ ω, ‖f i ω‖ ∂P ≤ C * (a i).toReal := by
  obtain ⟨C, hC⟩ := hf.2 1 le_rfl
  refine ⟨C, C.coe_nonneg, fun i hi => ?_⟩
  specialize hC i
  rw [ENNReal.ofReal_one] at hC
  have hfin : (C : ℝ≥0∞) * a i < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hi.lt_top
  refine ⟨memLp_one_iff_integrable.mp (hC.trans_lt hfin), ?_⟩
  rw [integral_norm_eq_lintegral_enorm (hf.1 i), ← eLpNorm_one_eq_lintegral_enorm (hf.1 i)]
  exact (ENNReal.toReal_mono hfin.ne hC).trans_eq (by simp [ENNReal.toReal_mul])

end MomentBound

end KPZ.Foundations.InterpolationMain
