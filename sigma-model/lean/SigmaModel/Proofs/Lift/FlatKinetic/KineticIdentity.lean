module

public import SigmaModel.Proofs.Lift.FlatKinetic.Kernel
public import SigmaModel.Proofs.Lift.FlatKinetic.Quartic
public import SigmaModel.Proofs.Lift.FlatKinetic.ChartJets
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Exact cancellation for `LiftFlatKinetic`

L3870 and L3890–L3896. Zero mass removes the two linear normal terms. The
quartic polynomial is the product of the leading squared tangent lengths.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatProof

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev FineSites := (liftAux L D.strength).Grp 0

@[expose] def tangentSite (e : Sph n) (x : FineSites D) (p : D.CommonCoords) : Amb n :=
  spinProj (e : Amb n) (D.readSite e x p)

def heightDefect (e : Sph n) (x : FineSites D) (p : D.CommonCoords) : ℝ :=
  inner ℝ (e : Amb n) (D.readSite e x p) - 1

def normalError (e : Sph n) (x y : FineSites D) (p : D.CommonCoords) : ℝ :=
  heightDefect D e x p * heightDefect D e y p -
    ‖tangentSite D e x p‖ ^ 2 * ‖tangentSite D e y p‖ ^ 2 / 4

private theorem readSite_unit (e : Sph n) (x : FineSites D) (p : D.CommonCoords) :
    ‖D.readSite e x p‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ((D.commonRead e p).1 x).property

theorem height_chord (e : Sph n) (x : FineSites D) (p : D.CommonCoords) :
    heightDefect D e x p = -(‖D.readSite e x p - (e : Amb n)‖ ^ 2) / 2 := by
  rw [heightDefect, norm_sub_sq_real, real_inner_comm (D.readSite e x p), readSite_unit,
    norm_eq_of_mem_sphere]
  ring

theorem normalError_eq (e : Sph n) (x y : FineSites D) (p : D.CommonCoords) :
    normalError D e x y p =
      -(heightDefect D e x p ^ 2 * heightDefect D e y p) / 2 +
        ‖tangentSite D e x p‖ ^ 2 * heightDefect D e y p ^ 2 / 4 := by
  have h (z : FineSites D) := Bg.ZonalWeighted.norm_sq_proj e (D.readSite e z p)
  simp only [readSite_unit, one_pow, Bg.ZonalWeighted.height] at h
  unfold normalError heightDefect tangentSite
  rw [h x, h y]
  ring

private theorem spin_inner (e : Sph n) (x y : FineSites D) (p : D.CommonCoords) :
    inner ℝ (D.readSite e x p) (D.readSite e y p) =
      (heightDefect D e x p + 1) * (heightDefect D e y p + 1) +
        inner ℝ (tangentSite D e x p) (tangentSite D e y p) := by
  let u := D.readSite e x p
  let v := D.readSite e y p
  have hu := Bg.ZonalWeighted.axis_add_proj e u
  have hv := Bg.ZonalWeighted.axis_add_proj e v
  change inner ℝ u v = _
  conv_lhs => rw [← hu, ← hv]
  have h₁ := Bg.ZonalWeighted.height_proj e u
  have h₂ := Bg.ZonalWeighted.height_proj e v
  change inner ℝ (e : Amb n) (spinProj (e : Amb n) u) = 0 at h₁
  change inner ℝ (e : Amb n) (spinProj (e : Amb n) v) = 0 at h₂
  have h₁' : inner ℝ (spinProj (e : Amb n) u) (e : Amb n) = 0 := by
    rw [real_inner_comm]
    exact h₁
  simp only [tangentSite, heightDefect, sub_add_cancel, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h₁', h₂, mul_zero, add_zero, zero_add,
    Bg.ZonalWeighted.height, u, v]
  simp [mul_comm]

private theorem sum_shift (T : Periods (FineSites D)) (z : Lattice)
    (v : FineSites D → ℝ) : ∑ x, v (x + T.proj z) = ∑ x, v x :=
  Fintype.sum_equiv (Equiv.addRight (T.proj z)) _ _ fun _ => rfl

private theorem kinetic_split (e : Sph n) (p : D.CommonCoords) {σ : ℝ}
    (hσ : σ = 1 + Real.log D.strength) (hs : 1 ≤ σ)
    (hz : ∑ z ∈ spinActionSites σ, spinActionKernel σ D.form z = 0) :
    let T := (liftAux L D.strength).per 0
    LiftActionPart.value D .kinetic (D.commonRead e p).1 (D.commonRead e p).2 =
      D.strength / 2 * ((∑ x, ∑ z ∈ spinActionSites σ, spinActionKernel σ D.form z *
        (heightDefect D e x p * heightDefect D e (x + T.proj z) p)) +
        ∑ x, ∑ y, foldConv T (spinActionKernel σ D.form) x y *
          inner ℝ (tangentSite D e x p) (tangentSite D e y p)) := by
  classical
  intro T
  subst σ
  let σ := 1 + Real.log D.strength
  let S := spinActionSites σ
  let k := spinActionKernel σ D.form
  let d := fun x => heightDefect D e x p
  let a := fun x y => inner ℝ (tangentSite D e x p) (tangentSite D e y p)
  have hpoint (x : FineSites D) (z : Lattice) :
      k z * inner ℝ (D.readSite e x p) (D.readSite e (x + T.proj z) p) =
        k z * (d x * d (x + T.proj z)) + k z * a x (x + T.proj z) +
          k z * (d x + d (x + T.proj z) + 1) := by
    rw [spin_inner]
    dsimp [d, a]
    ring
  have hzero : ∑ x, ∑ z ∈ S, k z * (d x + d (x + T.proj z) + 1) = 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ z ∈ S, k z * (∑ x, (d x + d x + 1)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, sum_shift D T]
      _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]
  change (∑ x : FineSites D, D.strength / 2 * ∑ z ∈ S,
    k z * inner ℝ (D.readSite e (T.proj (T.lift x)) p)
      (D.readSite e (T.proj (T.lift x + z)) p)) =
    D.strength / 2 * ((∑ x, ∑ z ∈ S, k z * (d x * d (x + T.proj z))) +
      ∑ x, ∑ y, foldConv T k x y * a x y)
  rw [← Finset.mul_sum]
  simp only [map_add, T.proj_lift, hpoint, Finset.sum_add_distrib, hzero, add_zero]
  simp_rw [show ∀ x : FineSites D, (∑ y, foldConv T k x y * a x y) =
    ∑ z ∈ S, k z * a x (x + T.proj z) from fun x => kernel_fold_row T D.form hs x (a x)]

private theorem inv_noise_sq {b : ℝ} (hb : 0 < b) : (spinNoise b)⁻¹ ^ 2 = b := by
  rw [spinNoise, inv_inv, Real.sq_sqrt hb.le]

private theorem coordinate_quadratic {I : Type} [Fintype I]
    (K : I → I → ℝ) (v : I → Amb n) (g b : ℝ) (hg : g ^ 2 = b) :
    let ξ : LiftChart.Coord I n → ℝ := fun i => g * v i.1 i.2
    (∑ i, ξ i * (Matrix.of (spinCovCoords n K) *ᵥ ξ) i) / 2 =
      b / 2 * ∑ x, ∑ y, K x y * inner ℝ (v x) (v y) := by
  classical
  intro ξ
  have hentry (i j : I × Fin n) :
      Matrix.of (spinCovCoords n K) i j = if i.2 = j.2 then K i.1 j.1 else 0 := rfl
  have hm (i : I × Fin n) :
      (Matrix.of (spinCovCoords n K) *ᵥ ξ) i = ∑ y, K i.1 y * ξ (y, i.2) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hentry, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single i.2]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc
    _ = ∑ x : I, ∑ i : Fin n, ∑ y : I, ξ (x, i) * (K x y * ξ (y, i)) / 2 := by
      simp only [hm, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, Finset.sum_div]
    _ = ∑ x : I, ∑ y : I, ∑ i : Fin n, ξ (x, i) * (K x y * ξ (y, i)) / 2 :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = _ := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun i _ => ?_
      change (g * v x i) * (K x y * (g * v y i)) / 2 = b / 2 * (K x y * (v x i * v y i))
      linear_combination (K x y * v x i * v y i / 2) * hg

private theorem quadratic_eq (e : Sph n) (p : D.CommonCoords) (hb : 0 < D.strength) :
    LiftActionPart.quadratic D .kinetic p.1 (D.chart.flatCoords e p.1 p.2) =
      D.strength / 2 * ∑ x, ∑ y, D.fullKinetic x y *
        inner ℝ (tangentSite D e x p) (tangentSite D e y p) :=
  coordinate_quadratic D.fullKinetic (fun x => tangentSite D e x p) _ _ (inv_noise_sq hb)

private theorem quartic_eq (e : Sph n) (p : D.CommonCoords) (hb : 0 < D.strength) :
    let T := (liftAux L D.strength).per 0
    D.strength⁻¹ * ∑ x, D.evalCommon (kineticQuartic D x)
      (p.1, D.chart.flatCoords e p.1 p.2) =
      D.strength / 2 * ∑ x, ∑ z ∈ spinActionSites (1 + Real.log D.strength),
        spinActionKernel (1 + Real.log D.strength) D.form z *
          (‖tangentSite D e x p‖ ^ 2 * ‖tangentSite D e (x + T.proj z) p‖ ^ 2 / 4) := by
  intro T
  let ξ := D.chart.flatCoords e p.1 p.2
  let g := (spinNoise D.strength)⁻¹
  have hξ (x i) : ξ (x, i) = g * tangentSite D e x p i := rfl
  have hn (x : FineSites D) :
      ∑ i : Fin n, ξ (x, i) ^ 2 = D.strength * ‖tangentSite D e x p‖ ^ 2 := by
    simp only [hξ, mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, show g ^ 2 = D.strength from inv_noise_sq hb]
  change D.strength⁻¹ * ∑ x, D.evalCommon (kineticQuartic D x) (p.1, ξ) = _
  simp_rw [quartic_eval, hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  field_simp
  ring

theorem kinetic_delta_eq (e : Sph n) (p : D.CommonCoords) {F : FormClass}
    (hF : IsForm F D.form) (hs : 1 ≤ Real.log D.strength) (hb : 0 < D.strength) :
    let T := (liftAux L D.strength).per 0
    let σ := 1 + Real.log D.strength
    let ξ := D.chart.flatCoords e p.1 p.2
    LiftActionPart.value D .kinetic (D.commonRead e p).1 (D.commonRead e p).2 -
      LiftActionPart.quadratic D .kinetic p.1 ξ -
      D.strength⁻¹ * ∑ x, D.evalCommon (kineticQuartic D x) (p.1, ξ) =
      D.strength / 2 * ((∑ x, ∑ z ∈ spinActionSites σ, spinActionKernel σ D.form z *
        normalError D e x (x + T.proj z) p) +
        ∑ x, ∑ y, (foldConv T (spinActionKernel σ D.form) x y - D.fullKinetic x y) *
          inner ℝ (tangentSite D e x p) (tangentSite D e y p)) := by
  intro T σ ξ
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  rw [kinetic_split D e p rfl hσ (kernel_sum_zero hF hσ), quadratic_eq D e p hb,
    quartic_eq D e p hb]
  simp only [normalError, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

end
end SigmaModel.LiftFlatProof
