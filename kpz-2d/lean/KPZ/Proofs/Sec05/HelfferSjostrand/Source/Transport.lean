module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Transfer
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Heat
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Periodic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Gauss.Calculus

/-!
# Transport in the maximiser equation

The difference between the test and its free transfer (5.1), integrated against the maximiser
at smoothing time `s + u` and divided by `u`, gives the diffusion and transport terms in (2.6)
as `u ↓ 0`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Laplacian Topology RealInnerProductSpace

namespace KPZ.HelfferSjostrand.Source

open Foundations.HeightHeat

private theorem periodic_bounds {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) (hp : IsPeriodic l f) :
    (∃ B, ∀ x, ‖f x‖ ≤ B) ∧ (∃ M, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) ∧
      (∃ D, ∀ x, ‖Δ f x / 2‖ ≤ D) := by
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨f, hf.continuous⟩) hl hlt hp
  let b := stdOrthonormalBasis ℝ Plane
  have hLap := continuous_half_laplacian (hf.of_le (by norm_num))
  have hLapP : IsPeriodic l (fun y => Δ f y / 2) := fun v hv x => by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
      Foundations.SmoothStart.jet_periodic hp 2 x v hv]
  obtain ⟨D, hD⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨_, hLap⟩) hl hlt hLapP
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (by norm_num : (3 : WithTop ℕ∞) ≤ 3)).continuousOn
  refine ⟨⟨B, hB⟩, ⟨M, ?_⟩, ⟨D, hD⟩⟩
  intro x
  have he := Foundations.SmoothStart.jet_periodic hp 3 x (torusRep l x - x)
    (WeightAux.torusRep_sub_mem l x)
  rw [add_sub_cancel] at he
  rw [← he]
  exact hM _ (mem_closedBall_zero_iff.mpr (Foundations.Tools.norm_torusRep_le hl hlt x))

/-- The rescaled difference of the original and freely transferred tests converges to the
maximiser average of `Δa/2 + ∇h · ∇a` in (2.6). -/
public theorem transport_limit {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    {a : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hap : IsPeriodic l a)
    {h : Height} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhp : IsPeriodic l h) :
    Tendsto (fun u : ℝ => u⁻¹ * ((∫ y, a y ∂maximiser (s + u) h 0) -
      ∫ y, freeTransfer l s (s + u) (fun X : Fin 1 → Plane => a (X 0))
        (fun _ => y) ∂maximiser (s + u) h 0)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ y, (Δ a y / 2 + fderiv ℝ h y (gradient a y)) ∂maximiser s h 0)) := by
  let L : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let E (y : Plane) := Real.exp (h y)
  let A (y : Plane) := a y * E y
  let Z (r : ℝ) := heatAverage r E 0
  let F (y : Plane) := Δ a y / 2 + fderiv ℝ h y (gradient a y)
  let V (y : Plane) := Δ A y / 2
  let W (y : Plane) := a y * (Δ E y / 2)
  have hc : ContDiff ℝ 3 E := (hh.of_le (by simp)).exp
  have hAc : ContDiff ℝ 3 A := (ha.of_le (by simp)).mul hc
  have hEp : IsPeriodic l E := fun β hβ x => congrArg Real.exp (hhp β hβ x)
  have hAp : IsPeriodic l A := fun β hβ x => congrArg₂ (· * ·) (hap β hβ x) (hEp β hβ x)
  obtain ⟨⟨B, hB⟩, ⟨M, hM⟩, ⟨D, hD⟩⟩ := periodic_bounds hl hlt hc hEp
  obtain ⟨⟨B', hB'⟩, ⟨M', hM'⟩, ⟨D', hD'⟩⟩ := periodic_bounds hl hlt hAc hAp
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨a, ha.continuous⟩) hl hlt hap
  obtain ⟨C', hC'⟩ := Foundations.Tools.bounded_of_periodic hl hlt hhp
  have hZ (r : ℝ) (hr : 0 < r) : 0 < Z r :=
    average_pos hr h.continuous.measurable (fun y => (le_abs_self _).trans (hC' y)) 0
  have hd := heat_time_laplacian hs hAc hB' hM' hD' 0
  have h₁ : Tendsto (fun u : ℝ => u⁻¹ * (heatAverage (s + u) A 0 - heatAverage s A 0))
      L (𝓝 (heatAverage s V 0)) := by
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero_right
  have h₂ : Tendsto (fun u : ℝ => u⁻¹ *
      (heatAverage s (fun y => a y * heatAverage u E y) 0 - heatAverage s A 0))
      L (𝓝 (heatAverage s W 0)) :=
    weighted_heat_average_step hs hc hB hM ha.continuous.measurable hC hD 0
  have hZlim : Tendsto (fun u : ℝ => Z (s + u)) L (𝓝 (Z s)) := by
    have H := (heat_time_laplacian hs hc hB hM hD 0).continuousAt
    have hshift : Tendsto (fun u : ℝ => s + u) L (𝓝 s) := by
      simpa only [add_zero, id_eq] using tendsto_const_nhds.add
        (show Tendsto id L (𝓝 0) from nhdsWithin_le_nhds)
    exact H.tendsto.comp hshift
  have hlim := (h₁.sub h₂).div hZlim (hZ s hs).ne'
  have hV (y : Plane) : V y - W y = F y * E y := by
    have he : fderiv ℝ E y = Real.exp (h y) • fderiv ℝ h y :=
      (((hh.differentiable (by simp) y).hasFDerivAt).exp).fderiv
    have hi : inner ℝ (gradient a y) (gradient E y) =
        E y * fderiv ℝ h y (gradient a y) := by
      rw [real_inner_comm, inner_gradient_left, he, smul_apply, smul_eq_mul]
    unfold V W F A
    rw [gauss_laplacian_mul (ha.of_le (by simp)) (hc.of_le (by norm_num)), hi]
    ring
  have hread :
      (heatAverage s V 0 - heatAverage s W 0) / Z s =
        ∫ y, F y ∂maximiser s h 0 := by
    rw [maximiser_integral_eq hs h.continuous.measurable 0 (hZ s hs) F]
    congr 1
    have hv : Measurable V :=
      (continuous_half_laplacian (hAc.of_le (by norm_num))).measurable
    have hw : Measurable W :=
      ha.continuous.measurable.mul
        (continuous_half_laplacian (hc.of_le (by norm_num))).measurable
    have hiV := heatAverage_integrable hv (fun y => (Real.norm_eq_abs _).symm.trans_le (hD' y)) hs 0
    have hiW := heatAverage_integrable hw (B := C * D) (fun y => by
      rw [show W y = a y * (Δ E y / 2) from rfl, abs_mul]
      exact mul_le_mul (hC y) ((Real.norm_eq_abs _).symm.trans_le (hD y)) (abs_nonneg _)
        ((abs_nonneg _).trans (hC 0))) hs 0
    unfold heatAverage
    rw [← integral_sub hiV hiW]
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, hV])
  rw [hread] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
  change 0 < u at hu
  rw [transfer_integral_heat hl hlt hs hu ha.continuous hap hhp,
    maximiser_integral_eq (add_pos hs hu) h.continuous.measurable 0 (hZ _ (add_pos hs hu)) a]
  change _ / Z (s + u) = u⁻¹ * (heatAverage (s + u) A 0 / Z (s + u) -
    heatAverage s (fun y => a y * heatAverage u E y) 0 / Z (s + u))
  dsimp only
  ring

end KPZ.HelfferSjostrand.Source
