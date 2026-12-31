module

public import SigmaModel.Statements.Compact.Centres
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normalized charts for CompactMinimum (P2:L997–1002, L1033, L1053)

The ambient chart is open, and radial normalization is smooth on it.
-/

public section

namespace SigmaModel.CompactMinimumTools

open Compact
open scoped ENat

noncomputable section

theorem norm_unitSpin {n : ℕ} (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  simp

theorem spin_ne_zero {n : ℕ} (q : Sph n) : (q : Amb n) ≠ 0 := by
  intro h
  have hn := norm_unitSpin q
  rw [h, norm_zero] at hn
  norm_num at hn

theorem hat_coe {n : ℕ} (q : Sph n) : hat (q : Amb n) = q := by
  simp [hat]

theorem normalizedExtension_coe {X E : Type*} {n : ℕ} [Zero E]
    (U : Config X n → E) (q : Config X n) :
    normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  classical
  unfold normalizedExtension
  rw [dite_eq_left (fun x => spin_ne_zero (q x))]
  congr 1
  funext x
  apply Subtype.ext
  exact hat_coe (q x)

theorem chart_ambient_coe {X : Type*} {n : ℕ} (D : Set (Config X n))
    {q : Config X n} (hq : q ∈ D) :
    (fun x => (q x : Amb n)) ∈ ambientChart D := by
  refine ⟨fun x => spin_ne_zero (q x), ?_⟩
  convert hq using 1
  funext x
  apply Subtype.ext
  exact hat_coe (q x)

theorem hat_contDiffAt {n : ℕ} {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) hat v := by
  unfold hat
  exact ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem isOpen_ambientChart {X : Type*} [Fintype X] {n : ℕ}
    {D : Set (Config X n)} (hD : IsOpen D) : IsOpen (ambientChart D) := by
  classical
  let A : Set (X → Amb n) := {v | ∀ x, v x ≠ 0}
  have hA : IsOpen A := by
    have heq : A = ⋂ x : X, (fun v : X → Amb n => v x) ⁻¹' {0}ᶜ := by
      ext v
      simp [A]
    rw [heq]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_compl_singleton.preimage (continuous_apply x)
  let f : A → Config X n := fun v x => unitSpin (v.val x) (v.property x)
  have hf : Continuous f := by
    apply continuous_pi
    intro x
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have hv : ContinuousAt (fun w : A => w.val x) v :=
      ((continuous_apply x).comp continuous_subtype_val).continuousAt
    change ContinuousAt (hat ∘ fun w : A => w.val x) v
    exact ContinuousAt.comp (f := fun w : A => w.val x) (g := hat)
      (hat_contDiffAt (v.property x)).continuousAt hv
  have he : ambientChart D = Subtype.val '' (f ⁻¹' D) := by
    ext v
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨⟨v, hv⟩, h, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, hv⟩
  rw [he]
  exact hA.isOpenMap_subtype_val _ (hD.preimage hf)

theorem isOpen_chart {R n : ℕ} (τ : ℝ) [NeZero R] : IsOpen (chart (n := n) (R := R) τ) := by
  classical
  have he : chart (n := n) (R := R) τ =
      ⋂ e : Bond R, {q : Config (Site R R) n | chord q e < τ} := by
    ext q
    simp [chart]
  rw [he]
  apply isOpen_iInter_of_finite
  intro e
  apply isOpen_lt _ continuous_const
  unfold chord
  exact (((continuous_subtype_val.comp (continuous_apply e.1)).sub
    (continuous_subtype_val.comp (continuous_apply e.tip))).norm)

theorem normalizedExtension_apply {X E : Type*} {n : ℕ} [Zero E]
    (U : Config X n → E) (v : X → Amb n) (hv : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (hv x)) := by
  classical
  simp [normalizedExtension, hv]

theorem hat_norm {n : ℕ} {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 :=
  norm_unitSpin (unitSpin v hv)

end

end SigmaModel.CompactMinimumTools

