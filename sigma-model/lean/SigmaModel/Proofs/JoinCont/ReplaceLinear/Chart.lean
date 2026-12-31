module

public import SigmaModel.Defs.JoinCont.Cut
public import SigmaModel.Proofs.JoinCont.ReplaceLinear.General
import SigmaModel.Proofs.JoinCont.CutChart.Profile

/-!
The chart of `JoinContReplaceLinear` on one disk, P2:L4129, L4137–4141 (C4): the reflected
finite chart rescaled about a root, its distance to the reflected derivative at the root, and
the scaling of the rational profile which turns the linear chart into `insertionProfile`.
-/

public section

open Set

namespace SigmaModel
namespace JoinContReplaceLinear

/-- The reflection `joinConj` as a linear isometry. -/
@[expose] noncomputable def conjIso : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := joinConj
  invFun := joinConj
  map_add' u w := by
    ext i
    fin_cases i <;> simp [joinConj, add_comm]
  map_smul' a u := by
    ext i
    fin_cases i <;> simp [joinConj]
  left_inv u := by
    ext i
    fin_cases i <;> simp [joinConj]
  right_inv u := by
    ext i
    fin_cases i <;> simp [joinConj]
  norm_map' u := by
    change ‖joinConj u‖ = ‖u‖
    simp [joinConj, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem conjIso_apply (u : E2) : conjIso u = joinConj u := rfl

/-- The rational chart is homogeneous of degree zero in its two arguments. -/
theorem chartProfile_smul {c : ℝ} (hc : c ≠ 0) (a : ℝ) (u : E2) :
    joinChartProfile (c * a) (c • u) = joinChartProfile a u := by
  have hn : ‖c • u‖ ^ 2 + (c * a) ^ 2 = c ^ 2 * (‖u‖ ^ 2 + a ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h0 : 2 * (c * a) * (c • u) 0 = c ^ 2 * (2 * a * u 0) := by
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 : -2 * (c * a) * (c • u) 1 = c ^ 2 * (-2 * a * u 1) := by
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have h2 : ‖c • u‖ ^ 2 - (c * a) ^ 2 = c ^ 2 * (‖u‖ ^ 2 - a ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [joinChartProfile, hn, h0, h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The linear cut chart, in the scaled coordinate, is the profile of the scale `η`. -/
theorem chartProfile_eq_insertion (ψ : ℝ → ℝ) (Q : ℝ) {η : ℝ} (hη : 0 < η)
    (A : E2 ≃L[ℝ] E2) (x : E2) :
    joinChartProfile (ψ (‖η⁻¹ • x‖ / Q)) (A (η⁻¹ • x)) = insertionProfile ψ (Q * η) η A x := by
  have hn : ‖η⁻¹ • x‖ / Q = ‖x‖ / (Q * η) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_eq_div, div_div, mul_comm]
  have hA : η • A (η⁻¹ • x) = A x := by
    rw [map_smul, smul_inv_smul₀ hη.ne']
  rw [← chartProfile_smul hη.ne', hA, hn]
  rfl

/-- The reflected derivative of a finite chart with invertible derivative `D`, with the same
operator bounds. -/
theorem exists_linear_part {D : E2 →L[ℝ] E2} {C : ℝ} (hC : 0 < C)
    (hdet : LinearMap.det D.toLinearMap ≠ 0) (hb : ‖D‖ ≤ C) (hlow : ∀ h, ‖h‖ / C ≤ ‖D h‖) :
    ∃ A : E2 ≃L[ℝ] E2, (∀ h, A h = joinConj (D h)) ∧
      ‖A.toContinuousLinearMap‖ ≤ C ∧ ‖A.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨E, hE⟩ : ∃ E : E2 ≃L[ℝ] E2, ∀ h, E h = D h :=
    ⟨D.toContinuousLinearEquivOfDetNeZero hdet, fun _ => rfl⟩
  refine ⟨E.trans conjIso.toContinuousLinearEquiv, fun h => congrArg joinConj (hE h),
    ContinuousLinearMap.opNorm_le_bound _ hC.le fun h => ?_,
    ContinuousLinearMap.opNorm_le_bound _ hC.le fun k => ?_⟩
  · change ‖conjIso (E h)‖ ≤ C * ‖h‖
    rw [conjIso.norm_map, hE]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg h))
  · change ‖E.symm (conjIso.symm k)‖ ≤ C * ‖k‖
    have h := hlow (E.symm (conjIso.symm k))
    rwa [← hE, E.apply_symm_apply, conjIso.symm.norm_map, div_le_iff₀' hC] at h

/-- Where the interpolated chart is north on the outer circle of its disk, it stays north for
nearby times and points: the multiplier vanishes there and the chart argument does not. -/
theorem eventually_north {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {Q t : ℝ} (hQ : 0 < Q)
    {g : E2 → E2} (hg : ContDiffOn ℝ 2 g (Metric.ball 0 (4 * Q))) (A : E2 ≃L[ℝ] E2)
    {ξ : E2} (hξ : ‖ξ‖ = 3 * Q)
    (h : joinChartProfile (ψ (‖ξ‖ / Q)) ((1 - t) • g ξ + t • A ξ) = joinNorth) :
    ∀ᶠ w : ℝ × E2 in nhds (t, ξ),
      joinChartProfile (ψ (‖w.2‖ / Q)) ((1 - w.1) • g w.2 + w.1 • A w.2) = joinNorth := by
  have hψ0 (ζ : E2) (hζ : 2 * Q ≤ ‖ζ‖) : ψ (‖ζ‖ / Q) = 0 :=
    hψ.2.2.2 _ ((le_div_iff₀ hQ).2 hζ)
  have hu : (1 - t) • g ξ + t • A ξ ≠ 0 := by
    intro h0
    rw [h0, hψ0 ξ (by linarith)] at h
    have h2 := congrArg (fun w : Amb 3 => w 2) h
    simp [joinChartProfile, joinNorth] at h2
  have hgc : ContinuousAt (fun w : ℝ × E2 => g w.2) (t, ξ) := by
    refine ContinuousAt.comp (g := g) (f := Prod.snd)
      (hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ?_)) continuousAt_snd
    rw [mem_ball_zero_iff, hξ]
    linarith
  have hc : ContinuousAt (fun w : ℝ × E2 => (1 - w.1) • g w.2 + w.1 • A w.2) (t, ξ) :=
    ((continuousAt_const.sub continuousAt_fst).smul hgc).add
      (continuousAt_fst.smul (A.continuous.continuousAt.comp continuousAt_snd))
  have ho : IsOpen {w : ℝ × E2 | 2 * Q < ‖w.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  filter_upwards [hc.eventually_ne hu, ho.mem_nhds (show 2 * Q < ‖ξ‖ by linarith)] with w hw hw2
  rw [hψ0 w.2 (le_of_lt hw2)]
  exact JoinContNearLinear.chart_zero hw

/-- The reflected finite chart of a `C²` map `F`, rescaled about a point `z` with `F z = y`,
is `C²` and `C¹` close to the reflected derivative at `z` on the disk of radius `3 Q`. -/
theorem rescaled_chart {F : E2 → E2} {U : Set E2} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {z y : E2} (hFz : F z = y) {s C η Q δ : ℝ} (hη : 0 < η) (hQ : 0 < Q)
    (hsub : Metric.closedBall z s ⊆ U)
    (h2 : ∀ x ∈ Metric.closedBall z s, ‖iteratedFDeriv ℝ 2 F x‖ ≤ C)
    (A : E2 ≃L[ℝ] E2) (hA : ∀ h, A h = joinConj (fderiv ℝ F z h))
    (hs : 4 * Q * η ≤ s) (hδ : 3 * Q * C * η ≤ δ) :
    let g := fun ξ => joinConj (η⁻¹ • (F (z + η • ξ) - y))
    ContDiffOn ℝ 2 g (Metric.ball 0 (4 * Q)) ∧
      ∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖g ξ - A ξ‖ ≤ δ * ‖ξ‖ ∧
        ‖fderiv ℝ g ξ - A.toContinuousLinearMap‖ ≤ δ := by
  intro g
  have hdist (ξ : E2) : ‖z + η • ξ - z‖ = η * ‖ξ‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le]
  have hmem (ξ : E2) (hξ : ‖ξ‖ ≤ 4 * Q) : z + η • ξ ∈ Metric.closedBall z s := by
    rw [mem_closedBall_iff_norm, hdist]
    nlinarith [mul_le_mul_of_nonneg_left hξ hη.le]
  have hat (ξ : E2) (hξ : ‖ξ‖ ≤ 4 * Q) : ContDiffAt ℝ 2 F (z + η • ξ) :=
    hF.contDiffAt (hU.mem_nhds (hsub (hmem ξ hξ)))
  have hC : 0 ≤ C :=
    (norm_nonneg _).trans (h2 _ (hmem 0 (by rw [norm_zero]; positivity)))
  have hg : g = fun ξ => conjIso (η⁻¹ • (F (z + η • ξ) - y)) := rfl
  have haff (ξ : E2) : HasFDerivAt (fun ζ : E2 => z + η • ζ) (η • ContinuousLinearMap.id ℝ E2) ξ :=
    ((hasFDerivAt_id ξ).const_smul η).const_add z
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · rw [mem_ball_zero_iff] at hξ
    have h : ContDiffAt ℝ 2 (fun ζ => F (z + η • ζ)) ξ :=
      (hat ξ hξ.le).comp ξ (contDiffAt_const.add (contDiffAt_id.const_smul η))
    rw [hg]
    exact (conjIso.toContinuousLinearEquiv.contDiff.contDiffAt.comp ξ
      ((h.sub contDiffAt_const).const_smul η⁻¹)).contDiffWithinAt
  rw [mem_closedBall_zero_iff] at hξ
  have hξ4 : ‖ξ‖ ≤ 4 * Q := by linarith
  obtain ⟨hD, hT⟩ := taylor_of_second_le hU hF hsub h2 (hmem ξ hξ4)
  rw [hdist] at hD hT
  rw [add_sub_cancel_left] at hT
  have hsmall : C * (η * ‖ξ‖) ≤ δ := by
    refine le_trans ?_ hδ
    nlinarith [mul_le_mul_of_nonneg_left hξ (mul_nonneg hC hη.le)]
  refine ⟨?_, ?_⟩
  · have he : g ξ - A ξ = conjIso (η⁻¹ • (F (z + η • ξ) - F z - fderiv ℝ F z (η • ξ))) := by
      rw [hg, hA, ← conjIso_apply, ← map_sub, hFz, map_smul (fderiv ℝ F z), smul_sub η⁻¹ (_ - y),
        inv_smul_smul₀ hη.ne']
    rw [he, conjIso.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg hη.le,
      inv_mul_le_iff₀ hη]
    refine hT.trans ?_
    calc C * (η * ‖ξ‖) * (η * ‖ξ‖) ≤ δ * (η * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = η * (δ * ‖ξ‖) := by ring
  · have hFd : HasFDerivAt F (fderiv ℝ F (z + η • ξ)) (z + η • ξ) :=
      ((hat ξ hξ4).differentiableAt two_ne_zero).hasFDerivAt
    have hd := conjIso.toContinuousLinearEquiv.hasFDerivAt.comp ξ
      (((hFd.comp ξ (haff ξ)).sub_const y).const_smul η⁻¹)
    have hd' : fderiv ℝ g ξ = (conjIso.toContinuousLinearEquiv : E2 →L[ℝ] E2).comp
        (fderiv ℝ F (z + η • ξ)) := by
      refine hd.fderiv.trans (congrArg _ ?_)
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, inv_smul_smul₀ hη.ne']
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) hsmall) fun h => ?_
    have he : (fderiv ℝ g ξ - A.toContinuousLinearMap) h =
        conjIso ((fderiv ℝ F (z + η • ξ) - fderiv ℝ F z) h) := by
      rw [sub_apply, sub_apply, map_sub, hd']
      exact congrArg _ (hA h)
    rw [he, conjIso.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hD.trans hsmall) (norm_nonneg h))

end JoinContReplaceLinear
end SigmaModel
