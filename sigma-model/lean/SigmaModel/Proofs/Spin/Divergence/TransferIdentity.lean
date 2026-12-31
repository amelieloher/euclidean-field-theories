module

public import SigmaModel.Proofs.Spin.Divergence.ChartScore
public import SigmaModel.Proofs.Spin.Divergence.RotationTrace
public import SigmaModel.Proofs.Spin.Divergence.InverseIdentity

/-!
# Exact divergence residual of the transferred chart field

L3358–L3364. The cutoff derivative, finite inverse residual and action score
difference enter the adjoint identity for the actual sphere law.
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory

namespace SigmaModel.SpinDivergence.ChartTransfer

open Bg LiftPushforward LiftFlatScore

noncomputable section

variable {X G : Type} [Fintype X] [Fintype G] {n : ℕ}
variable (D : ChartTransfer X G n)

open Classical in
@[expose] def returnedDivergence (A : (G → Amb n) → ℝ)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (q : Config G n) : ℝ :=
  fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) -
    ∑ y : G, ∑ a : RotPlane n, rotDeriv y (planeGenerator a)
      (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) (ambientConfig q)

omit [Fintype G] in
theorem coords_tangent (q : Config G n) (x : X) :
    inner ℝ (D.pole : Amb n) (siteVector x (D.coords (ambientConfig q))) = 0 := by
  rw [D.coords_site, real_inner_smul_right, ← ambientProj_apply, ambientProj_inner, mul_zero]

omit [Fintype G] in
theorem effective_coordinates (u : (X × Fin n → ℝ) → X × Fin n → ℝ) :
    (fun w (i : X × Fin n) => D.effective u w i.1 i.2) =
      fun w => D.cutoff w • projectedCoords D.pole (u w) := by
  funext w ⟨x,j⟩
  change D.effective u w x j = D.cutoff w * projectedCoords D.pole (u w) (x,j)
  rw [projected_coords_apply]
  simp [effective, ambientProj_apply, spinProj, siteVector_apply]

open Classical in
theorem returned_zero (A : (G → Amb n) → ℝ)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u) (q : Config G n)
    (h : D.gate (ambientConfig q) * D.cutoff (D.coords (ambientConfig q)) = 0) :
    D.returnedDivergence A u q = 0 := by
  obtain ⟨hv,hd⟩ := D.field_zero_jet u hu (ambientConfig q) h
  unfold returnedDivergence
  rw [hv, map_zero]
  have H (y : G) (a : RotPlane n) : rotDeriv y (planeGenerator a)
      (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) (ambientConfig q) =
      0 := by
    let R := planeGenerator a
    let p := ambientConfig q
    let L : (G → Amb n) →L[ℝ] Amb n := R.comp (ContinuousLinearMap.proj y)
    let F := fun w : G → Amb n => D.field u w y
    have hF := (ContinuousLinearMap.proj y : (G → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp
      p ((D.field_smooth u hu).differentiable one_ne_zero p).hasFDerivAt
    rw [show fderiv ℝ (D.field u) p = 0 from hd] at hF
    have hder := L.hasFDerivAt.inner ℝ hF
    have hd' := hder.fderiv
    change fderiv ℝ (fun w => inner ℝ (L w) (F w)) p = _ at hd'
    change fderiv ℝ (fun w => inner ℝ (L w) (F w)) p _ = _
    rw [hd']
    have hFp : F p = 0 := congrFun hv y
    simp [show D.field u p y = 0 from hFp]
  simp_rw [H, Finset.sum_const_zero, sub_zero]

open Classical in
/-- The pointwise adjoint identity, on the active portion of the chart. -/
theorem returned_active (A : (G → Amb n) → ℝ)
    (A₀ : (X × Fin n → ℝ) → ℝ) (hA₀ : ContDiff ℝ 1 A₀)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u)
    (hInv : ∀ x z (t : ℝ), u (z + t • siteEmbed x (D.pole : Amb n)) = u z)
    (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (s : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hs : ∀ i, coordDeriv i (fun w => A₀ w + D.chartArea w)
        (D.coords (ambientConfig q)) = s (D.coords (ambientConfig q)) i)
    (ht : ∀ x, inner ℝ (D.pole : Amb n)
      (siteVector x (s (D.coords (ambientConfig q)))) = 0) :
    let z := D.coords (ambientConfig q)
    let v := D.cutoff z • projectedCoords D.pole (u z)
    D.returnedDivergence A u q =
      D.cutoff z * coordDiv s u z - fderiv ℝ D.cutoff z (projectedCoords D.pole (u z)) +
        (fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) -
          fderiv ℝ A₀ z v) := by
  intro z v
  have h := D.density_transfer A A₀ hA₀ u hu q hχ hpos
  change D.returnedDivergence A u q = _ at h
  change D.returnedDivergence A u q =
    coordDiv (fun w i => coordDeriv i (fun w => A₀ w + D.chartArea w) w)
      (fun w i => D.effective u w i.1 i.2) z +
      (fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) -
        fderiv ℝ A₀ z ((fun w (i : X × Fin n) => D.effective u w i.1 i.2) z)) at h
  rw [D.effective_coordinates] at h
  have hscore : coordDiv (fun w i => coordDeriv i (fun w => A₀ w + D.chartArea w) w)
      (fun w => D.cutoff w • projectedCoords D.pole (u w)) z =
      coordDiv s (fun w => D.cutoff w • projectedCoords D.pole (u w)) z := by
    unfold coordDiv
    exact Finset.sum_congr rfl (fun i _ => by
      dsimp only
      rw [show coordDeriv i (fun w => A₀ w + D.chartArea w) z = s z i from hs i])
  rw [h, hscore, projected_cutoff_divergence D.pole u (hu.differentiable one_ne_zero)
    hInv s D.cutoff (D.cutoff_smooth.differentiable one_ne_zero) z ht]

open Classical in
theorem returned_inactive (A : (G → Amb n) → ℝ)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u) (q : Config G n)
    (h : D.cutoff (D.coords (ambientConfig q)) = 0 ∨
      ¬ ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) :
    D.returnedDivergence A u q = 0 := by
  apply D.returned_zero A u hu q
  rcases h with h | h
  · rw [h, mul_zero]
  · push Not at h
    obtain ⟨x, hx⟩ := h
    rw [D.gate_zero (p := ambientConfig q) x hx, zero_mul]

end

end SigmaModel.SpinDivergence.ChartTransfer
