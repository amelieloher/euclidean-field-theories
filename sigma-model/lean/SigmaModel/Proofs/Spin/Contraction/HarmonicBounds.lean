module

public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Harmonic comparison in SpinCentredContraction

L3451–L3454 and L3465–L3468. The harmonic has a Lipschitz bound on the
sphere and a bounded first derivative there.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- A fixed-degree harmonic has a bounded derivative on the sphere product,
and its difference at two spins is at most a constant times their chord. -/
theorem harmonic_bounds (n l : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      (∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ C * ‖(e : Amb n) - q‖) ∧
      ∀ e : Sph n, ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ C := by
  obtain ⟨P, c, hp⟩ := Harmonics.proof n l hn
  let H := spinHarmonic P c
  have hH : ContDiff ℝ 1 H := (Harmonics.harmonic_smooth P c).of_le (by simp)
  have hEq (e : Sph n) : H e = harmonic l e := (HarmonicDefs.proof n l P c hp).2 e
  have hK : IsCompact (Metric.closedBall (0 : Amb n) 1) := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hK.bddAbove_image (hH.continuous_fderiv (by simp)).norm.continuousOn
  have hA' (v : Amb n) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ H v‖ ≤ A :=
    hA ⟨v, by simpa [Metric.mem_closedBall] using hv, rfl⟩
  have hS : IsCompact (Metric.sphere (0 : Amb n) 1) := isCompact_sphere _ _
  have hU : IsOpen ({0}ᶜ : Set (Amb n)) := isClosed_singleton.isOpen_compl
  have hh : ContDiffOn ℝ 1 (harmonic l : Amb n → Tensor n l) {0}ᶜ := by
    intro v hv
    exact (harmonic_contDiffAt_nonzero hn hv).contDiffWithinAt
  have hSU : Metric.sphere (0 : Amb n) 1 ⊆ {0}ᶜ := by
    intro v hv
    have h : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  obtain ⟨B, hB⟩ := hS.bddAbove_image
    ((hh.continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono hSU)
  let C := max 1 (max A B)
  have hCA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun e q => ?_, fun e => ?_⟩
  · rw [← hEq e, ← hEq q]
    have he : (e : Amb n) ∈ Metric.closedBall 0 1 := by simp [Metric.mem_closedBall]
    have hq : (q : Amb n) ∈ Metric.closedBall 0 1 := by simp [Metric.mem_closedBall]
    have hd := (convex_closedBall (0 : Amb n) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => hH.differentiable (by simp) v)
      (fun v hv => (hA' v (by simpa [Metric.mem_closedBall] using hv)).trans hCA)
      hq he
    exact hd
  · exact (hB ⟨e, e.property, rfl⟩).trans hCB

/-- Differentiate the projection at a fixed reference pole using the moving-pole scalar. -/
theorem longitudinal_product_bound {S : Finset Lattice} {n l : ℕ}
    (hn : 2 ≤ n) (o : S) (q : Config S n) (e : Sph n)
    (f : (S → Amb n) → Tensor n l) (hf : DifferentiableAt ℝ f (ambientConfig q))
    (v : S → Amb n) :
    |inner ℝ (fderiv ℝ f (ambientConfig q) v) (harmonic l (e : Amb n))| ≤
      |fderiv ℝ (spinParallel o f) (ambientConfig q) v| +
      ‖fderiv ℝ f (ambientConfig q) v‖ *
        ‖harmonic l (e : Amb n) - harmonic l (q o : Amb n)‖ +
      ‖f (ambientConfig q)‖ * ‖fderiv ℝ (harmonic l) (q o : Amb n) (v o)‖ := by
  let p := ambientConfig q
  let H : (S → Amb n) → Tensor n l := fun t => harmonic l (t o)
  have hq : (q o : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hH := ((harmonic_contDiffAt_nonzero (l := l) hn hq).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt H ((fderiv ℝ (harmonic l) (q o : Amb n)).comp
      (ContinuousLinearMap.proj o)) p := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) o
    change HasFDerivAt (harmonic l ∘ L) _ p
    exact hH.comp p L.hasFDerivAt
  have hder := (hf.hasFDerivAt.inner ℝ hd).fderiv
  have hE := congrArg (fun A : (S → Amb n) →L[ℝ] ℝ => A v) hder
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.proj_apply] at hE
  rw [add_comm] at hE
  change fderiv ℝ (spinParallel o f) p v =
    inner ℝ (fderiv ℝ f p v) (harmonic l (q o : Amb n)) +
      inner ℝ (f p) (fderiv ℝ (harmonic l) (q o : Amb n) (v o)) at hE
  have he : inner ℝ (fderiv ℝ f p v) (harmonic l (e : Amb n)) =
      fderiv ℝ (spinParallel o f) p v +
      inner ℝ (fderiv ℝ f p v) (harmonic l (e : Amb n) - harmonic l (q o : Amb n)) -
      inner ℝ (f p) (fderiv ℝ (harmonic l) (q o : Amb n) (v o)) := by
    rw [hE, inner_sub_right]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm _ _)))
    (abs_real_inner_le_norm _ _))

/-- Projection at a fixed centre has no moving-harmonic derivative term. -/
theorem longitudinal_fixed_centre_deriv {S : Finset Lattice} {n l : ℕ}
    (hn : 2 ≤ n) (o : S) (q : Config S n) (f : (S → Amb n) → Tensor n l)
    (hf : DifferentiableAt ℝ f (ambientConfig q)) (v : S → Amb n) (hv : v o = 0) :
    fderiv ℝ (spinParallel o f) (ambientConfig q) v =
      inner ℝ (fderiv ℝ f (ambientConfig q) v) (harmonic l (q o : Amb n)) := by
  let p := ambientConfig q
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) o
  have hq : (q o : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hH := ((harmonic_contDiffAt_nonzero (l := l) hn hq).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (harmonic l ∘ L) ((fderiv ℝ (harmonic l) (q o : Amb n)).comp L) p :=
    hH.comp p L.hasFDerivAt
  have hder := (hf.hasFDerivAt.inner ℝ hd).fderiv
  have hE := congrArg (fun A : (S → Amb n) →L[ℝ] ℝ => A v) hder
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.proj_apply, L, hv, map_zero, inner_zero_right,
    zero_add] at hE
  exact hE

end SigmaModel.SpinContraction
