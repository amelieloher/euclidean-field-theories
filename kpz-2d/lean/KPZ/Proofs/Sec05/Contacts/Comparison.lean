module

public import KPZ.Proofs.Sec05.Contacts.HeatProduct
import KPZ.Proofs.Sec05.Contacts.Maximum
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Parabolic comparison on products of disks

The spatial operator is a sum of planar diffusions with arbitrary first-order
terms in the same slices. The first-order terms vanish at a spatial extremum.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Product of closed disks centered at the origin. -/
@[expose] public def contactPiClosed (r : ℝ) : Set (J → Plane) := univ.pi fun _ => closedBall 0 r

/-- Product of open disks centered at the origin. -/
@[expose] public def contactPiOpen (r : ℝ) : Set (J → Plane) := univ.pi fun _ => ball 0 r

omit [Fintype J] [DecidableEq J] in
public theorem contactPiClosed_mem {r : ℝ} {x : J → Plane} :
    x ∈ contactPiClosed r ↔ ∀ j, ‖x j‖ ≤ r := by
  simp only [contactPiClosed, mem_univ_pi, mem_closedBall, dist_zero_right]

omit [Fintype J] [DecidableEq J] in
public theorem contactPiOpen_mem {r : ℝ} {x : J → Plane} :
    x ∈ contactPiOpen r ↔ ∀ j, ‖x j‖ < r := by
  simp only [contactPiOpen, mem_univ_pi, mem_ball, dist_zero_right]

omit [DecidableEq J] in
private theorem contactPiClosed_interior (r : ℝ) :
    interior (contactPiClosed (J := J) r) = contactPiOpen r := by
  unfold contactPiClosed contactPiOpen
  rw [interior_pi_set finite_univ]
  simp only [interior_closedBall']

omit [Fintype J] [DecidableEq J] in
public theorem contactPiOpen_subset_closed {r : ℝ} :
    contactPiOpen (J := J) r ⊆ contactPiClosed r :=
  fun _ hx => contactPiClosed_mem.mpr fun j => (contactPiOpen_mem.mp hx j).le

omit [Fintype J] [DecidableEq J] in
public theorem contactPiClosed_compact (r : ℝ) :
    IsCompact (contactPiClosed (J := J) r) :=
  isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

omit [DecidableEq J] in
public theorem contactPiOpen_isOpen (r : ℝ) : IsOpen (contactPiOpen (J := J) r) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_ball

/-- Inserting a plane into a fixed configuration is a smooth affine map. -/
public theorem contact_update_smooth (x : J → Plane) (j : J) :
    ContDiff ℝ 2 (fun z : Plane => Function.update x j z) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = j
  · subst i
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne h]
    exact contDiff_const

/-- Summed planar first-order operator. -/
@[expose] public noncomputable def contactPiDrift (B : J → Plane)
    (F : (J → Plane) → ℝ) (x : J → Plane) : ℝ :=
  ∑ j, ⟪B j, gradient (fun z : Plane => F (Function.update x j z)) (x j)⟫

/-- The diagonal diffusion is linear on twice differentiable spatial slices. -/
public theorem contactPiDiffusion_sub (α : J → ℝ) {f g : (J → Plane) → ℝ} {x : J → Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    contactPiDiffusion α (fun y => f y - g y) x =
      contactPiDiffusion α f x - contactPiDiffusion α g x := by
  unfold contactPiDiffusion
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let Y : Plane → (J → Plane) := fun z => Function.update x j z
  have he : Y (x j) = x := Function.update_eq_self _ _
  have hY : ContDiffAt ℝ 2 Y (x j) := (contact_update_smooth x j).contDiffAt
  have hf' : ContDiffAt ℝ 2 (f ∘ Y) (x j) := (he.symm ▸ hf).comp _ hY
  have hg' : ContDiffAt ℝ 2 (g ∘ Y) (x j) := (he.symm ▸ hg).comp _ hY
  change α j * Δ ((f ∘ Y) - (g ∘ Y)) (x j) =
    α j * Δ (f ∘ Y) (x j) - α j * Δ (g ∘ Y) (x j)
  rw [hf'.laplacian_sub hg', mul_sub]

private theorem gradient_eq_zero_at_max {f : Plane → ℝ} {z : Plane} (hm : IsLocalMax f z) :
    gradient f z = 0 := by
  apply (toDual ℝ Plane).injective
  simp only [toDual_gradient, map_zero, hm.fderiv_eq_zero]

/-- Comparison with zero on the parabolic boundary for the product operator. -/
public theorem contact_pi_comparison {α : J → ℝ} (hα : ∀ j, 0 ≤ α j)
    (B : ℝ → (J → Plane) → J → Plane) {a b r : ℝ} {F : ℝ × (J → Plane) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ contactPiClosed r))
    (hbot : ∀ x ∈ contactPiClosed r, F (a, x) ≤ 0)
    (hside : ∀ t ∈ Icc a b, ∀ x ∈ contactPiClosed r, x ∉ contactPiOpen r → F (t, x) ≤ 0)
    (hsp : ∀ t ∈ Ioo a b, ContDiffOn ℝ 2 (fun x => F (t, x)) (contactPiOpen r))
    (ht : ∀ t ∈ Ioo a b, ∀ x ∈ contactPiOpen r, ∃ d : ℝ,
      HasDerivAt (fun s => F (s, x)) d t ∧
        d ≤ contactPiDiffusion α (fun y => F (t, y)) x +
          contactPiDrift (B t x) (fun y => F (t, y)) x) :
    ∀ q ∈ Icc a b ×ˢ contactPiClosed r, F q ≤ 0 := by
  apply contact_parabolic_maximum (contactPiClosed_compact r) hF hbot
  · simpa only [contactPiClosed_interior] using hside
  · intro t htime x hx
    rw [contactPiClosed_interior] at hx
    obtain ⟨d, hd, hdiff⟩ := ht t htime x hx
    refine ⟨d, hd, fun hm => hdiff.trans ?_⟩
    have H := (hsp t htime).contDiffAt ((contactPiOpen_isOpen r).mem_nhds hx)
    have hloc (j : J) : IsLocalMax (fun z => F (t, Function.update x j z)) (x j) := by
      have hh := (contact_update_smooth x j).continuous.continuousAt (x := x j)
      have htend : Tendsto (fun z => Function.update x j z) (𝓝 (x j)) (𝓝 x) := by
        change Tendsto (fun z => Function.update x j z) (𝓝 (x j))
          (𝓝 (Function.update x j (x j))) at hh
        simpa only [Function.update_eq_self] using hh
      filter_upwards [htend.eventually hm] with z hz
      simpa only [Function.update_eq_self] using hz
    have hcd (j : J) : ContDiffAt ℝ 2 (fun z => F (t, Function.update x j z)) (x j) := by
      have hh : ContDiffAt ℝ 2 (fun y => F (t, y)) (Function.update x j (x j)) := by
        rwa [Function.update_eq_self]
      exact hh.comp (x j) (contact_update_smooth x j).contDiffAt
    have hL : contactPiDiffusion α (fun y => F (t, y)) x ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hα j) (laplacian_nonpos_at_contact_max (hcd j) (hloc j))
    have hB : contactPiDrift (B t x) (fun y => F (t, y)) x = 0 := by
      unfold contactPiDrift
      simp only [gradient_eq_zero_at_max (hloc _), inner_zero_right, Finset.sum_const_zero]
    rwa [hB, add_zero]

end KPZ.Contacts
