module

public import Phi44Eps.Proofs.S7.Norms.Family
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Phi44Eps.Proofs.S7.Bounds.Operations

/-!
# Families of sums that are continuous in the length

Paper `paper/phi44eps.tex`, lines 3561–3565 and 3656–3667. The coefficients and the forcing of the evolution of `E_{4,R}` are sums over the lattice, and they are continuous in `R`. A family of functions is `Dominated` at the length `R` if
every term is continuous at `R` and all functions near `R` have a common summable bound. Then the sum is continuous at `R`, and the property is stable under the operations of Section 7.
-/

public section

open Finset Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.LateFixed

variable {X Y : Type*} {R : ℝ}

/-- Every term is continuous at `R`, and near `R` there is a common summable bound. -/
@[expose] def Dominated (R : ℝ) (E : ℝ → X → ℝ) : Prop :=
  (∀ x, ContinuousAt (fun r => E r x) R) ∧ ∃ M : X → ℝ, Summable M ∧ ∀ᶠ r in 𝓝 R, ∀ x, |E r x| ≤ M x

theorem Dominated.continuousAt {E : ℝ → X → ℝ} (h : Dominated R E) : ContinuousAt (fun r => ∑' x, E r x) R := by
  obtain ⟨hc, M, hM, h⟩ := h
  exact tendsto_tsum_of_dominated_convergence hM hc h

theorem Dominated.summable {E : ℝ → X → ℝ} (h : Dominated R E) : Summable (E R) := by
  obtain ⟨-, M, hM, h⟩ := h
  exact Summable.of_norm_bounded hM h.self_of_nhds

theorem Dominated.congr {E E' : ℝ → X → ℝ} (h : Dominated R E) (he : ∀ r x, E' r x = E r x) : Dominated R E' := by
  obtain rfl : E' = E := funext fun r => funext fun x => he r x
  exact h

theorem Dominated.of_lip {X : Type} {E : ℝ → X → ℝ} {ω : X → ℝ} (h : NormFlow.LipFamily R ω E) (hω : ∀ x, 1 ≤ ω x) : Dominated R E := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨fun x => ?_, M, hM, h.mono fun r h x => (le_mul_of_one_le_right (abs_nonneg _) (hω x)).trans (h x).1⟩
  have h1 : Tendsto (fun r => |r - R| * M x) (𝓝 R) (𝓝 0) := by
    have h2 : Continuous fun r : ℝ => |r - R| * M x := by fun_prop
    simpa using h2.tendsto R
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ h1)
  exact h.mono fun r h => (le_mul_of_one_le_right (abs_nonneg _) (hω x)).trans (h x).2

theorem Dominated.add {E E' : ℝ → X → ℝ} (h : Dominated R E) (h' : Dominated R E') : Dominated R fun r x => E r x + E' r x := by
  obtain ⟨hc, M, hM, h⟩ := h
  obtain ⟨hc', M', hM', h'⟩ := h'
  refine ⟨fun x => (hc x).add (hc' x), fun x => M x + M' x, hM.add hM', ?_⟩
  filter_upwards [h, h'] with r h h' x
  exact (abs_add_le _ _).trans (add_le_add (h x) (h' x))

/-- A bounded factor. -/
theorem Dominated.mul_bounded {E F : ℝ → X → ℝ} (h : Dominated R E) (hF : ∀ x, ContinuousAt (fun r => F r x) R) {C : ℝ} (hb : ∀ᶠ r in 𝓝 R, ∀ x, |F r x| ≤ C) :
    Dominated R fun r x => E r x * F r x := by
  obtain ⟨hc, M, hM, h⟩ := h
  refine ⟨fun x => (hc x).mul (hF x), fun x => M x * C, hM.mul_right C, ?_⟩
  filter_upwards [h, hb] with r h hb x
  rw [abs_mul]
  exact mul_le_mul (h x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

/-- A factor that depends on the length only. -/
theorem Dominated.smul {E : ℝ → X → ℝ} (h : Dominated R E) {φ : ℝ → ℝ} (hφ : ContinuousAt φ R) : Dominated R fun r x => φ r * E r x := by
  have hb : ∀ᶠ r in 𝓝 R, |φ r| ≤ |φ R| + 1 := (hφ.abs.eventually (gt_mem_nhds (lt_add_one |φ R|))).mono fun _ h => h.le
  exact (h.mul_bounded (F := fun r _ => φ r) (fun _ => hφ) (hb.mono fun r h _ => h)).congr fun r x => mul_comm _ _

theorem Dominated.sum {κ : Type*} (s : Finset κ) {E : κ → ℝ → X → ℝ} (h : ∀ k ∈ s, Dominated R (E k)) : Dominated R fun r x => ∑ k ∈ s, E k r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun x => by simpa using continuousAt_const, fun _ => 0, summable_zero, Eventually.of_forall fun r x => by simp⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Dominated.comp {E : ℝ → X → ℝ} (h : Dominated R E) {e : Y → X} (he : Function.Injective e) : Dominated R fun r y => E r (e y) := by
  obtain ⟨hc, M, hM, h⟩ := h
  exact ⟨fun y => hc (e y), M ∘ e, hM.comp_injective he, h.mono fun r h y => h (e y)⟩

theorem Dominated.prod {E : ℝ → X → ℝ} {F : ℝ → Y → ℝ} (h : Dominated R E) (h' : Dominated R F) : Dominated R fun r (p : X × Y) => E r p.1 * F r p.2 := by
  obtain ⟨hc, M, hM, h⟩ := h
  obtain ⟨hc', M', hM', h'⟩ := h'
  have h0 (x : X) : 0 ≤ M x := (abs_nonneg _).trans (h.self_of_nhds x)
  have h0' (y : Y) : 0 ≤ M' y := (abs_nonneg _).trans (h'.self_of_nhds y)
  refine ⟨fun p => (hc p.1).mul (hc' p.2), fun p => M p.1 * M' p.2, hM.mul_of_nonneg hM' h0 h0', ?_⟩
  filter_upwards [h, h'] with r h h' p
  rw [abs_mul]
  exact mul_le_mul (h p.1) (h' p.2) (abs_nonneg _) (h0 p.1)

/-- The sums over the second variable. -/
theorem Dominated.fiber {E : ℝ → X × Y → ℝ} (h : Dominated R E) : Dominated R fun r x => ∑' y, E r (x, y) := by
  have h1 (x : X) : Dominated R fun r y => E r (x, y) := h.comp (Prod.mk_right_injective x)
  refine ⟨fun x => (h1 x).continuousAt, ?_⟩
  obtain ⟨-, M, hM, h⟩ := h
  refine ⟨fun x => ∑' y, M (x, y), hM.prod, h.mono fun r h x => ?_⟩
  exact tsum_of_norm_bounded (f := fun y => E r (x, y)) (hM.prod_factor x).hasSum fun y => h (x, y)

/-- Products over finitely many independent points. -/
theorem Dominated.pi {X : Type} {m : ℕ} {E : Fin m → ℝ → X → ℝ} (h : ∀ i, Dominated R (E i)) : Dominated R fun r (v : Fin m → X) => ∏ i, E i r (v i) := by
  choose hc M hM h using h
  have h0 (i : Fin m) (x : X) : 0 ≤ M i x := (abs_nonneg _).trans ((h i).self_of_nhds x)
  refine ⟨fun v => tendsto_finsetProd _ fun i _ => hc i (v i), fun v => ∏ i, M i (v i), ?_, ?_⟩
  · refine (Present.summable_of_ofReal (fun v => prod_nonneg fun i _ => h0 i (v i)) (A := ∏ i, ∑' x, ENNReal.ofReal (M i x)) ?_ ?_).1
    · exact ENNReal.prod_ne_top fun i _ => (hM i).tsum_ofReal_ne_top
    · rw [← Present.tsum_prod_maps]
      exact (tsum_congr fun v => ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i (v i)).le
  · filter_upwards [eventually_all.2 h] with r h v
    rw [abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h i (v i)

end Phi44Eps.Proofs.LateFixed
