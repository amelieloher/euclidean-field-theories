module

public import SigmaModel.Statements.Compact.Kernels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Normalized ambient calculus for CompactQuarticJets (P2:L1021–1027). -/

public section

namespace SigmaModel.CompactQuartic

open Compact Filter Set
open scoped Topology

noncomputable section

variable {X : Type*} {n : ℕ}

theorem spin_norm (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  simp

theorem spin_ne_zero (q : Sph n) : (q : Amb n) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [spin_norm]; norm_num)

theorem unitSpin_coe (q : Sph n) : unitSpin (q : Amb n) (spin_ne_zero q) = q := by
  apply Subtype.ext
  simp [unitSpin, hat]

theorem normalizedExtension_coe {E : Type*} [Zero E]
    (U : Config X n → E) (q : Config X n) :
    normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  unfold normalizedExtension
  rw [dite_eq_left (fun x => spin_ne_zero (q x))]
  congr 1
  funext x
  exact unitSpin_coe (q x)

theorem hat_smooth {v : Amb n} (hv : v ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) hat v :=
  ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem hat_pos_smul (v : Amb n) {a : ℝ} (ha : 0 < a) :
    hat (a • v) = hat v := by
  simp only [hat, norm_smul, Real.norm_of_nonneg ha.le, mul_inv, smul_smul]
  rw [mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

theorem normalizedExtension_pos_scale {E : Type*} [Zero E]
    (U : Config X n → E) (p : X → Amb n) (a : X → ℝ) (ha : ∀ x, 0 < a x) :
    normalizedExtension U (fun x => a x • p x) = normalizedExtension U p := by
  classical
  have he : (∀ x, a x • p x ≠ 0) ↔ ∀ x, p x ≠ 0 := by
    simp [smul_eq_zero, (ha _).ne']
  unfold normalizedExtension
  by_cases h : ∀ x, p x ≠ 0
  · rw [dite_eq_left (he.mpr h), dite_eq_left h]
    congr 1
    funext x
    apply Subtype.ext
    exact hat_pos_smul (p x) (ha x)
  · rw [dite_eq_right (not_congr he |>.mpr h), dite_eq_right h]

variable {R : ℕ} [NeZero R]

theorem chart_open (τ : ℝ) : IsOpen (ambientChart (chart (n := n) (R := R) τ)) := by
  let S : Set (Site R R → Amb n) :=
    {p | ∀ x, p x ≠ 0}
  have hS : IsOpen S := by
    rw [show S = ⋂ x : Site R R, {p : Site R R → Amb n | p x ≠ 0} by
      ext p; simp [S]]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_ne_fun (continuous_apply x) continuous_const
  have hhat (x : Site R R) :
      ContinuousOn (fun p : Site R R → Amb n => hat (p x)) S :=
    fun p hp => ((hat_smooth (hp x)).continuousAt.comp (f := fun p : Site R R → Amb n => p x)
      (continuous_apply x).continuousAt).continuousWithinAt
  have he : ambientChart (chart (n := n) (R := R) τ) =
      S ∩ ⋂ e : Bond R, {p | ‖hat (p e.1) - hat (p e.tip)‖ < τ} := by
    ext p
    simp only [ambientChart, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, S]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, h⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, h⟩
  rw [he, inter_iInter]
  exact isOpen_iInter_of_finite fun e =>
    ((hhat e.1).sub (hhat e.tip)).norm.isOpen_inter_preimage hS
      (isOpen_Iio : IsOpen (Iio τ))

omit [NeZero R] in
theorem coe_mem_ambient {τ : ℝ} {q : Config (Site R R) n}
    (hq : q ∈ chart τ) : (fun x => (q x : Amb n)) ∈ ambientChart (chart τ) := by
  refine ⟨fun x => spin_ne_zero (q x), ?_⟩
  simpa only [unitSpin_coe] using hq

theorem smooth_at_config {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension U) (fun x => (q x : Amb n)) :=
  h.contDiffAt ((chart_open τ).mem_nhds (coe_mem_ambient hq))

end

end SigmaModel.CompactQuartic


