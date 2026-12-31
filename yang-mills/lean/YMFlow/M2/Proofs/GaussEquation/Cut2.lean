module

public import YMFlow.M2.Proofs.GaussEquation.Cut
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: `𝓗_G𝖷^f = Γ∂f` tested with `𝖸 ∈ 𝔡` (09:133)

For `𝖸` with divergence `g` (`GaussDiv`): `E[g] = 0` (test function `1`) and `E[f g] = E[Σ_e ⟨∂_e f, 𝖸_e⟩]`:
test with the cut-offs `h_n` of `h = f ∘ zeroTree` and let `n → ∞` (dominated convergence, the bounds
`|h_n| ≤ |h|`, `‖Dh_n‖ ≤ ‖Dh‖ + K|h|`, and `h`, `Dh`, `g`, `𝖸` square integrable).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set Filter Topology

namespace YMFlow.M2.Proofs.GaussEquation

section Limits

variable {α : Type} [MeasurableSpace α] {μ : Measure α}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem lim_grad {h : W → ℝ} (hh : ContDiff ℝ 1 h) (a v : α → W)
    (hm : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (cutF h n) (a x) (v x)) μ)
    (hb : ∀ K, Integrable (fun x => (‖fderiv ℝ h (a x)‖ + K * |h (a x)|) * ‖v x‖) μ) :
    Tendsto (fun n => ∫ x, fderiv ℝ (cutF h n) (a x) (v x) ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ h (a x) (v x) ∂μ)) := by
  obtain ⟨_, K, hK⟩ := bumpW_facts (W := W)
  refine tendsto_integral_of_dominated_convergence _ hm (hb K) (fun n => ae_of_all _ fun x =>
    ((fderiv ℝ (cutF h n) (a x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (cut_fderiv_le hh hK n (a x)) (norm_nonneg _)))
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((cut_eventually h (a x)).mono fun n hn => ?_))
  show _ = fderiv ℝ (cutF h n) (a x) (v x)
  rw [hn.fderiv_eq]

theorem lim_val (h : W → ℝ) (a : α → W) (g : α → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (fun x => cutF h n (a x) * g x) μ)
    (hb : Integrable (fun x => |h (a x)| * |g x|) μ) :
    Tendsto (fun n => ∫ x, cutF h n (a x) * g x ∂μ) atTop (𝓝 (∫ x, h (a x) * g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ hm hb (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((cut_eventually h (a x)).mono fun n hn => ?_))
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (cut_le h n _) (abs_nonneg _)
  · show _ = cutF h n (a x) * g x
    rw [hn.eq_of_nhds]

end Limits

variable {N : ℕ} {L : ℕ+} {b : ℕ}

theorem sum_atLink_free (v : Field (Torus L) (Lie N)) :
    ∑ e : FreeT b L, atLink e.1 (v e.1) = zeroTree b v := by
  have h1 : ∑ e : FreeT b L, atLink e.1 (v e.1) = ∑ e : FreeT b L, atLink e.1 (zeroTree b v e.1) :=
    Finset.sum_congr rfl fun e _ => by rw [Lib.Taylor.zeroTree_apply_of_free v e.2]
  rw [h1, ← Lib.Series.sum_free b (fun e => atLink e (zeroTree b v e)) fun e he => by
    rw [Lib.Graphs.zeroTree_apply_of_tree v he]; exact Pi.single_zero e]
  exact Finset.univ_sum_single _

theorem sum_cg_eq {F : Field (Torus L) (Lie N) → ℝ} {A : Field (Torus L) (Lie N)}
    (hF : DifferentiableAt ℝ F A) (v : Field (Torus L) (Lie N)) :
    ∑ e : FreeT b L, inner ℝ (coordGrad F A e.1) (v e.1) = fderiv ℝ F A (zeroTree b v) := by
  rw [← sum_atLink_free v, map_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [real_inner_comm, Lib.Taylor.inner_coordGrad' hF]

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  {J0 : Field (Torus L) (Lie N)} (hJ0 : ∀ e, inTreeT b e → J0 e = 0)

include hS hΓt hJ0 in
/-- `E[f g] = E[Σ_e ⟨∂_e f, 𝖸_e⟩]` for `𝖸` with divergence `g`. -/
theorem byparts_f {f0 : Field (Torus L) (Lie N) → ℝ} (hh : ContDiff ℝ 1 (fun A => f0 (zeroTree b A)))
    (hP0 : PG (fun A => f0 (zeroTree b A))) (hP1 : PG (fderiv ℝ (fun A => f0 (zeroTree b A))))
    (Y : Field (Torus L) (Lie N) → Field (Torus L) (Lie N)) (g : Field (Torus L) (Lie N) → ℝ)
    (hYm : MemLp (fun x => Y (J0 + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ)))
    (hgm : MemLp (fun x => g (J0 + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ)))
    (hdiv : ∀ F : Field (Torus L) (Lie N) → ℝ, ContDiff ℝ 1 F →
      (∃ C : ℝ, ∀ A, |F A| ≤ C ∧ ‖fderiv ℝ F A‖ ≤ C) →
      ∫ x, ∑ e : FreeT b L, inner ℝ (coordGrad F (J0 + fieldOfCoord x) e.1) (Y (J0 + fieldOfCoord x) e.1)
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
        ∫ x, F (J0 + fieldOfCoord x) * g (J0 + fieldOfCoord x)
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) :
    ∫ x, f0 (J0 + fieldOfCoord x) * g (J0 + fieldOfCoord x)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
      ∫ x, ∑ e : FreeT b L, inner ℝ (coordGrad f0 (J0 + fieldOfCoord x) e.1) (Y (J0 + fieldOfCoord x) e.1)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set h := fun A => f0 (zeroTree b A) with hh_def
  set a : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → Field (Torus L) (Lie N) :=
    fun x => J0 + fieldOfCoord x with ha_def
  have ha : Continuous a := continuous_const.add (Lib.Graphs.Tcl N L).continuous
  have hd := hh.differentiable one_ne_zero
  have hZm : MemLp (fun x => zeroTree b (Y (a x))) 2 μ := by
    refine hYm.of_le ?_ (ae_of_all _ fun x => Lib.Taylor.norm_zeroTree_le _)
    have := (Lib.Taylor.ztCLM N b L).continuous.comp_aestronglyMeasurable hYm.1
    refine this.congr (ae_of_all _ fun x => ?_)
    exact Lib.Taylor.ztCLM_apply _
  have hcm : Continuous (fun p : (Field (Torus L) (Lie N) →L[ℝ] ℝ) × Field (Torus L) (Lie N) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (cutF h n) (a x) (zeroTree b (Y (a x)))) μ :=
    fun n => hcm.comp_aestronglyMeasurable
      ((((cut_contDiff hh n).continuous_fderiv one_ne_zero).comp ha).aestronglyMeasurable.prodMk hZm.1)
  have hP1n : PG (fun A => ‖fderiv ℝ h A‖) := by
    obtain ⟨C1, k1, hb1⟩ := hP1
    exact ⟨C1, k1, fun A => by
      rw [Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]; exact hb1 A⟩
  have hDm : MemLp (fun x => ‖fderiv ℝ h (a x)‖) 2 μ :=
    memLp_two_of_PG μ ((continuous_norm.comp ((hh.continuous_fderiv one_ne_zero).comp ha)).aestronglyMeasurable)
      (hP1n.comp_affine J0 (Lib.Graphs.Tcl N L))
  have hhm : MemLp (fun x => h (a x)) 2 μ :=
    memLp_two_of_PG μ ((hh.continuous.comp ha).aestronglyMeasurable) (hP0.comp_affine J0 (Lib.Graphs.Tcl N L))
  have hb : ∀ K, Integrable (fun x => (‖fderiv ℝ h (a x)‖ + K * |h (a x)|) *
      ‖zeroTree b (Y (a x))‖) μ := fun K =>
    (hDm.add (hhm.abs.const_mul K)).integrable_mul hZm.norm
  have L1 := lim_grad hh a (fun x => zeroTree b (Y (a x))) hm hb
  have L2 := lim_val h a (fun x => g (a x)) (fun n =>
    (((cut_contDiff hh n).continuous.comp ha).aestronglyMeasurable).mul hgm.1)
    (hhm.abs.integrable_mul hgm.abs)
  have hn : ∀ n, ∫ x, fderiv ℝ (cutF h n) (a x) (zeroTree b (Y (a x))) ∂μ =
      ∫ x, cutF h n (a x) * g (a x) ∂μ := fun n => by
    rw [← hdiv (cutF h n) (cut_contDiff hh n) (cut_bounded hh n)]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (sum_cg_eq (((cut_contDiff hh n).differentiable one_ne_zero) _) _).symm)
  have hlim := tendsto_nhds_unique (L1.congr hn) L2
  have hvan := ae_van hS hΓt hJ0
  calc ∫ x, f0 (a x) * g (a x) ∂μ = ∫ x, h (a x) * g (a x) ∂μ :=
        integral_congr_ae (hvan.mono fun x hx => by
          have hz : zeroTree b (a x) = a x := Lib.Graphs.zeroTree_eq_self hx
          show f0 (a x) * g (a x) = f0 (zeroTree b (a x)) * g (a x)
          rw [hz])
    _ = ∫ x, fderiv ℝ h (a x) (zeroTree b (Y (a x))) ∂μ := hlim.symm
    _ = _ := integral_congr_ae (hvan.mono fun x hx => by
        show fderiv ℝ h (a x) (zeroTree b (Y (a x))) = _
        rw [← sum_cg_eq (hd _)]
        exact Finset.sum_congr rfl fun e _ => by rw [Lib.Graphs.coordGrad_zeroTree b f0 hx e.2])

end YMFlow.M2.Proofs.GaussEquation
