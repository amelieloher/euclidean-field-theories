module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# GradCompactLift: limits in L²

A small calculus of convergence in `L²` with real values, used for the uniqueness of the
weak Gibbs inverse behind the response of P2:L3184–3188.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace SigmaModel.GradCompactLift

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Convergence in `L²`, with membership of every term. -/
structure L2Tendsto (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop where
  mem : ∀ n, MemLp (f n) 2 μ
  memLim : MemLp g 2 μ
  tendsto : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)

theorem l2Tendsto_const {g : α → ℝ} (hg : MemLp g 2 μ) : L2Tendsto μ (fun _ => g) g :=
  ⟨fun _ => hg, hg, by simp⟩

theorem L2Tendsto.add {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Tendsto μ f g)
    (h' : L2Tendsto μ f' g') : L2Tendsto μ (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine ⟨fun n => (h.mem n).add (h'.mem n), h.memLim.add h'.memLim, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.tendsto.add h'.tendsto) (fun _ => zero_le) fun n => ?_
  have he : ((fun x => f n x + f' n x) - fun x => g x + g' x) = (f n - g) + (f' n - g') := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact eLpNorm_add_le (by norm_num)

/-- Multiplication by a bounded coefficient. -/
theorem L2Tendsto.coeff {f : ℕ → α → ℝ} {g c : α → ℝ} (h : L2Tendsto μ f g)
    (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM : ∀ x, |c x| ≤ M) :
    L2Tendsto μ (fun n x => c x * f n x) (fun x => c x * g x) := by
  have hmem (u : α → ℝ) (hu : MemLp u 2 μ) : MemLp (fun x => c x * u x) 2 μ := by
    refine MemLp.of_le_mul (c := M) hu (hc.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hM x) (norm_nonneg _)
  refine ⟨fun n => hmem _ (h.mem n), hmem _ h.memLim, ?_⟩
  have hbound (n : ℕ) : eLpNorm ((fun x => c x * f n x) - fun x => c x * g x) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (f n - g) 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hmem _ (h.mem n)).sub (hmem _ h.memLim)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_) 2
    simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hM x) (norm_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hbound
  simpa using ENNReal.Tendsto.const_mul h.tendsto (Or.inr ENNReal.ofReal_ne_top)

theorem L2Tendsto.const_mul {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Tendsto μ f g) (c : ℝ) :
    L2Tendsto μ (fun n x => c * f n x) (fun x => c * g x) :=
  h.coeff aestronglyMeasurable_const (M := |c|) fun _ => le_rfl

theorem L2Tendsto.sub {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Tendsto μ f g)
    (h' : L2Tendsto μ f' g') : L2Tendsto μ (fun n x => f n x - f' n x) (fun x => g x - g' x) := by
  simpa [sub_eq_add_neg] using h.add (h'.const_mul (-1))

theorem l2Tendsto_sum {β : Type*} (s : Finset β) {f : β → ℕ → α → ℝ} {g : β → α → ℝ}
    (h : ∀ i ∈ s, L2Tendsto μ (f i) (g i)) :
    L2Tendsto μ (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l2Tendsto_const (μ := μ) (g := fun _ => (0 : ℝ)) MemLp.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Products of two `L²` limits converge in `L¹`, hence their integrals converge. -/
theorem L2Tendsto.integral_mul {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Tendsto μ f g)
    (h' : L2Tendsto μ f' g') :
    Tendsto (fun n => ∫ x, f n x * f' n x ∂μ) atTop (𝓝 (∫ x, g x * g' x ∂μ)) := by
  have hlp {u : ℕ → α → ℝ} {v : α → ℝ} (k : L2Tendsto μ u v) :
      Tendsto (fun n => (k.mem n).toLp (u n)) atTop (𝓝 (k.memLim.toLp v)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact k.tendsto
  have hin {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [mul_comm]
  have ht := (hlp h).inner (𝕜 := ℝ) (hlp h')
  simpa only [hin] using ht

theorem L2Tendsto.integrable_mul {g g' : α → ℝ} (h : MemLp g 2 μ) (h' : MemLp g' 2 μ) :
    Integrable (fun x => g x * g' x) μ :=
  h.integrable_mul h'

end SigmaModel.GradCompactLift
