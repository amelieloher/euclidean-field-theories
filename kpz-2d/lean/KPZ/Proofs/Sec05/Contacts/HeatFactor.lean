module

public import KPZ.Proofs.Sec05.Contacts.HeatCutoff
import KPZ.Proofs.Sec05.Contacts.GaussianBarrier
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An interior heat kernel subsolution on the disk

The cutoff makes the Gaussian vanish on the lateral boundary. Its gradient
cross term is nonnegative in the spatial Laplacian for the specified source
radii. Exponential damping pays for the cutoff Laplacian.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

/-- Kernel used to propagate from the interior of a planar coordinate disk. -/
@[expose] public noncomputable def contactHeatFactor (α C t : ℝ) (x y : Plane) : ℝ :=
  Real.exp (-(α * C) * t) * (contactHeatCutoff x * heatKernel (2 * α * t) (x - y))

private theorem contact_heat_laplacian_translate (t : ℝ) (x y : Plane) :
    Δ (fun z : Plane => heatKernel t (z - y)) x = Δ (heatKernel t) (x - y) := by
  have hh := contact_laplacian_affine (a := -y) (x := x) (1 : ℝ)
    ((contact_heat_contDiff t).contDiffAt (x := -y + 1 • x))
  simpa only [one_smul, one_pow, one_mul, sub_eq_add_neg, add_comm] using hh

private theorem contact_heat_gradient_translate {t : ℝ} (ht : 0 < t) (x y : Plane) :
    gradient (fun z : Plane => heatKernel t (z - y)) x =
      (-heatKernel t (x - y) / t) • (x - y) := by
  have hg (z : Plane) : gradient (fun w : Plane => heatKernel t (w - y)) z =
      gradient (heatKernel t) (z - y) := by
    apply (toDual ℝ Plane).injective
    simp only [toDual_gradient]
    have h := ((contact_heat_contDiff t).differentiable (by norm_num) (z - y)).hasFDerivAt
    have ha : HasFDerivAt (fun w : Plane => w - y) (ContinuousLinearMap.id ℝ Plane) z :=
      (hasFDerivAt_id z).sub_const y
    have hh := (h.comp z ha).fderiv
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh
  rw [hg, contact_heat_gradient ht]

/-- At each interior source and target the factor is a classical heat subsolution. -/
public theorem contactHeatFactor_derivative {α C t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hC : ∀ x : Plane, ‖x‖ < 3 / 4 → -C * contactHeatCutoff x ≤ Δ contactHeatCutoff x)
    {x y : Plane} (hx : ‖x‖ < 3 / 4) (hy : ‖y‖ ≤ 9 / 16) :
    ∃ D : ℝ, HasDerivAt (fun s => contactHeatFactor α C s x y) D t ∧
      D ≤ α * Δ (fun z => contactHeatFactor α C t z y) x := by
  let s := 2 * α * t
  let p := fun z : Plane => heatKernel s (z - y)
  let c := Real.exp (-(α * C) * t)
  let φ := contactHeatCutoff
  have hs : 0 < s := by unfold s; positivity
  have hp : ContDiff ℝ 2 p := (contact_heat_contDiff s).comp (by fun_prop)
  have hD₁ : HasDerivAt (fun u : ℝ => 2 * α * u) (2 * α) t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 * α)
  have hD₂ : HasDerivAt (fun u : ℝ => heatKernel (2 * α * u) (x - y))
      (α * Δ p x) t := by
    have h := (contact_heat_hasDerivAt hs (x - y)).comp t hD₁
    change HasDerivAt _ (α * Δ (fun z : Plane => heatKernel s (z - y)) x) t
    rw [contact_heat_laplacian_translate]
    have he : Δ (heatKernel s) (x - y) / 2 * (2 * α) =
        α * Δ (heatKernel s) (x - y) := by ring
    rw [← he]
    exact h
  have hE : HasDerivAt (fun u : ℝ => Real.exp (-(α * C) * u)) (c * (-(α * C))) t := by
    simpa only [mul_one, id_eq, c] using ((hasDerivAt_id t).const_mul (-(α * C))).exp
  have hD : HasDerivAt (fun u => contactHeatFactor α C u x y)
      (c * (α * (φ x * Δ p x - C * φ x * p x))) t := by
    have h := hE.mul (hD₂.const_mul (φ x))
    convert h using 1
    · rfl
    · change _ = c * (-(α * C)) * (φ x * p x) + c * (φ x * (α * Δ p x))
      ring
  refine ⟨_, hD, ?_⟩
  have hl : Δ (fun z => contactHeatFactor α C t z y) x =
      c * (Δ φ x * p x + 2 * ⟪gradient φ x, gradient p x⟫ + φ x * Δ p x) := by
    change Δ (c • fun z => φ z * p z) x = _
    rw [laplacian_smul c (contactHeatCutoff_smooth.contDiffAt.mul hp.contDiffAt),
      contact_laplacian_mul contactHeatCutoff_smooth.contDiffAt hp.contDiffAt, smul_eq_mul]
  have hpp : 0 ≤ p x := by unfold p heatKernel; positivity
  have hg : 0 ≤ ⟪gradient φ x, gradient p x⟫ := by
    rw [show gradient p x = (-p x / s) • (x - y) from contact_heat_gradient_translate hs x y,
      inner_smul_right]
    exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpp) hs.le)
      (contactHeatCutoff_inner_nonpos hx hy)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hdiff := mul_le_mul_of_nonneg_right (hC x hx) hpp
  rw [hl, ← mul_assoc c, ← mul_assoc α, mul_comm α c]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hα.le)
  change -C * φ x * p x ≤ Δ φ x * p x at hdiff
  linarith only [hdiff, hg]

end KPZ.Contacts
