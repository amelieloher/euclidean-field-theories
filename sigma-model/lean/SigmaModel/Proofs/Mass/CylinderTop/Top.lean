module

public import SigmaModel.Statements.Mass.Cylinder
public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountHS
public import SigmaModel.Proofs.Excess.RealTime.PowerSum
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! MassCylinderTop, positivity, rotation invariance and the excited tail (L6560, L6570–L6572). -/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace SigmaModel
namespace MassCylinderTop

open Bg ExcessHilbertSchmidt

/-- Decay of the excited spectrum at real times, using square summability. -/
theorem excited_tendsto {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) :
    Tendsto D.excited atTop (𝓝 0) := by
  have h : Summable (fun i => D.weight i ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two, CountSpectrum.weight, div_pow] using
      D.summable_sq.div_const (‖D.operator‖ ^ 2)
  exact RealTimePowerSum.tendsto_zero (a := 2) (by norm_num)
    (fun i : {i : D.Index // i ≠ D.top} =>
      div_nonneg (D.isEigenbasis i.val).1.1 D.norm_pos.le)
    (fun i => (div_lt_one D.norm_pos).mpr
      (lt_of_le_of_ne (D.isEigenbasis i.val).1.2
        (fun he => i.property (D.top_simple i.val he)))) (h.subtype _)

private theorem rotation_kernel {n w : ℕ} (β : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (x y : Row n w) :
    rowTransferKernel β (rotConfig g x, rotConfig g y) = rowTransferKernel β (x, y) := by
  simp only [rowTransferKernel, rotConfig, rotSpin, Subtype.coe_mk,
    ← map_sub g, LinearIsometryEquiv.norm_map]

private theorem rotated_eigenvector {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (ψ : C(Row n w, ℝ))
    (v : OperatorL2 (productUnif (Fin w) n))
    (hv : v =ᵐ[productUnif (Fin w) n] fun x => (ψ x : ℂ))
    (hev : D.operator v = (‖D.operator‖ : ℂ) • v) :
    let μ := productUnif (Fin w) n
    let hrot : MeasurePreserving (rotConfig g) μ μ :=
      ProductRotation.proof n (fun _ : Fin w => g)
    let u := Lp.compMeasurePreserving (rotConfig g) hrot v
    D.operator u = (‖D.operator‖ : ℂ) • u := by
  dsimp only
  let μ := productUnif (Fin w) n
  let r := rotConfig (ι := Fin w) g
  let hr : MeasurePreserving r μ μ := ProductRotation.proof n (fun _ : Fin w => g)
  let u := Lp.compMeasurePreserving r hr v
  change D.operator u = (‖D.operator‖ : ℂ) • u
  have hu : u =ᵐ[μ] fun x => (ψ (r x) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving v hr).trans
      (hr.quasiMeasurePreserving.ae_eq_comp hv)
  have he : ∀ᵐ x ∂μ, D.operator v x = (‖D.operator‖ : ℂ) * v x := by
    rw [hev]
    exact Lp.coeFn_smul _ _
  apply Lp.ext
  filter_upwards [D.represents u, hu, Lp.coeFn_smul (‖D.operator‖ : ℂ) u,
    hr.quasiMeasurePreserving.tendsto_ae.eventually (D.represents v),
    hr.quasiMeasurePreserving.tendsto_ae.eventually he,
    hr.quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hux hs hy he' hv'
  change D.operator u x = ((‖D.operator‖ : ℂ) • u) x
  rw [hx.2, show ((‖D.operator‖ : ℂ) • u) x = (‖D.operator‖ : ℂ) * u x from hs, hux]
  calc
    _ = ∫ y, rowTransferKernel β (r x, r y) * (ψ (r y) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      rw [hy, rotation_kernel β g]
    _ = ∫ y, rowTransferKernel β (r x, y) * (ψ y : ℂ) ∂μ := by
      have hc : Continuous (fun y => rowTransferKernel β (r x, y) * (ψ y : ℂ)) :=
        ((continuous_rowKernel β).comp (continuous_const.prodMk continuous_id)).mul
          (Complex.continuous_ofReal.comp ψ.continuous)
      rw [← integral_map hr.measurable.aemeasurable hc.aestronglyMeasurable, hr.map_eq]
    _ = ∫ y, rowTransferKernel β (r x, y) * v y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hy]
    _ = D.operator v (r x) := hy.2.symm
    _ = _ := by rw [he', hv']

private theorem ground_invariant {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (ψ : C(Row n w, ℝ)) (v : OperatorL2 (productUnif (Fin w) n))
    (hpos : ∀ x, 0 < ψ x)
    (hv : v =ᵐ[productUnif (Fin w) n] fun x => (ψ x : ℂ))
    (hvn : ‖v‖ = 1) (hev : D.operator v = (‖D.operator‖ : ℂ) • v)
    (hspan : ∀ f, D.operator f = (‖D.operator‖ : ℂ) • f → ∃ c : ℂ, f = c • v)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (fun q => ψ (rotConfig g q)) =ᵐ[productUnif (Fin w) n] ψ := by
  let μ := productUnif (Fin w) n
  let r := rotConfig (ι := Fin w) g
  let hr : MeasurePreserving r μ μ := ProductRotation.proof n (fun _ : Fin w => g)
  let u := Lp.compMeasurePreserving r hr v
  have hu : u =ᵐ[μ] fun x => (ψ (r x) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving v hr).trans (hr.quasiMeasurePreserving.ae_eq_comp hv)
  obtain ⟨c, hc⟩ := hspan u (rotated_eigenvector D g ψ v hv hev)
  have hun : ‖u‖ = 1 := (Lp.norm_compMeasurePreserving v hr).trans hvn
  have hcn : ‖c‖ = 1 := by simpa only [hc, norm_smul, hvn, mul_one] using hun
  filter_upwards [hu, hv, Lp.coeFn_smul c v] with x hx hy hs
  have he : (ψ (r x) : ℂ) = c * (ψ x : ℂ) := by
    rw [← hx, hc]
    exact hs.trans (by simp [hy])
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hpos _).le,
    norm_mul, hcn, one_mul] using congrArg norm he

end MassCylinderTop

open MassCylinderTop ExcessHilbertSchmidt Bg in
theorem MassCylinderTop.proof : MassCylinderTop.Stmt := by
  intro n hn β hβ w hw D
  let : NeZero w := ⟨by omega⟩
  let := isProbabilityMeasure_rows (by omega : 0 < n) w
  let μ := productUnif (Fin w) n
  obtain ⟨hp, hc, _⟩ := (RowTrace.proof n hn β hβ w hw).2 D.operator D.represents
  have hrep : RepresentsKernel μ μ (fun p => (↑(rowTransferKernel β p).re : ℂ)) D.operator := by
    simpa only [ofReal_rowKernel] using D.represents
  obtain ⟨_, ψ, v, hψ, hv, hvn, hev, hspan⟩ :=
    Jentzsch.proof (Row n w) μ (IsProbabilityMeasure.ne_zero μ) _
      (continuous_rowKernelReal β) (rowKernelReal_pos β) D.operator hc hp hrep
  refine ⟨⟨ψ, ⟨hψ, v, hv, hvn, hev⟩, ground_invariant D ψ v hψ hv hvn hev hspan⟩, ?_⟩
  exact (excited_tendsto D).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

end SigmaModel
