module

public import YMFlow.Defs.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# LiftAll: a pointwise limit of gradients is a gradient

If `∇ψ_m → D` at every link, then `ψ_m(x) - ψ_m(0)` converges at every point (walk from `0` to `x`
along the coordinate directions), and `D = ∇ψ` for the limit `ψ`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow Filter Topology

private theorem conv_step {ψ : ℕ → Pt ℤ → ℝ} {D : Field ℤ ℝ}
    (h : ∀ e, Tendsto (fun m => grad (ψ m) e) atTop (𝓝 (D e))) (i : Dir) (x : Pt ℤ) :
    (∃ L, Tendsto (fun m => ψ m x - ψ m 0) atTop (𝓝 L)) ↔
      ∃ L, Tendsto (fun m => ψ m (x + unit i) - ψ m 0) atTop (𝓝 L) := by
  have hg : ∀ m, ψ m (x + unit i) - ψ m 0 = (ψ m x - ψ m 0) + grad (ψ m) (x, i) := by
    intro m; simp only [grad, Link.tgt]; ring
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L + D (x, i), by simp_rw [hg]; exact hL.add (h _)⟩
  · rintro ⟨L, hL⟩
    refine ⟨L - D (x, i), ?_⟩
    have := hL.sub (h (x, i))
    simp_rw [hg, add_sub_cancel_right] at this
    exact this

private theorem conv_line {ψ : ℕ → Pt ℤ → ℝ} {D : Field ℤ ℝ}
    (h : ∀ e, Tendsto (fun m => grad (ψ m) e) atTop (𝓝 (D e))) (i : Dir) (x : Pt ℤ)
    (hx : ∃ L, Tendsto (fun m => ψ m x - ψ m 0) atTop (𝓝 L)) (n : ℤ) :
    ∃ L, Tendsto (fun m => ψ m (x + n • unit i) - ψ m 0) atTop (𝓝 L) := by
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    have e : x + ((n : ℤ) + 1) • unit i = (x + (n : ℤ) • unit i) + unit i := by
      rw [add_smul, one_smul, add_assoc]
    rw [e]
    exact (conv_step h i _).1 ih
  | pred n ih =>
    have e : x + (-(n : ℤ)) • unit i = (x + (-(n : ℤ) - 1) • unit i) + unit i := by
      rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [e] at ih
    exact (conv_step h i _).2 ih

private theorem conv_all {ψ : ℕ → Pt ℤ → ℝ} {D : Field ℤ ℝ}
    (h : ∀ e, Tendsto (fun m => grad (ψ m) e) atTop (𝓝 (D e))) (x : Pt ℤ) :
    ∃ L, Tendsto (fun m => ψ m x - ψ m 0) atTop (𝓝 L) := by
  classical
  have key : ∀ s : Finset Dir,
      ∃ L, Tendsto (fun m => ψ m (∑ i ∈ s, x i • unit i) - ψ m 0) atTop (𝓝 L) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      exact conv_line h i _ ih (x i)
  have hx : ∑ i ∈ (Finset.univ : Finset Dir), x i • unit i = x := by
    funext a
    simp [unit, Finset.sum_apply, Pi.single_apply]
  have := key Finset.univ
  rwa [hx] at this

/-- **A pointwise limit of gradients is a gradient.** -/
theorem grad_of_tendsto {ψ : ℕ → Pt ℤ → ℝ} {D : Field ℤ ℝ}
    (h : ∀ e, Tendsto (fun m => grad (ψ m) e) atTop (𝓝 (D e))) : ∃ φ : Pt ℤ → ℝ, D = grad φ := by
  choose L hL using conv_all h
  refine ⟨L, funext fun e => ?_⟩
  have h2 := (hL e.tgt).sub (hL e.1)
  have e2 : ∀ m, ψ m e.tgt - ψ m 0 - (ψ m e.1 - ψ m 0) = grad (ψ m) e := fun m => by
    simp only [grad]; ring
  simp_rw [e2] at h2
  exact tendsto_nhds_unique (h e) h2

end YMFlow.M2.Proofs.LiftAll
