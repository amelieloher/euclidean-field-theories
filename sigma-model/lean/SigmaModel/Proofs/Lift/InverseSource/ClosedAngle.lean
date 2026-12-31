module

public import SigmaModel.Proofs.Lift.InverseSource.ClosedIntegral
public import SigmaModel.Proofs.Lift.InverseSource.WindowJets
public import SigmaModel.Proofs.Tools.AngleGrowth.Parameters

/-!
# Finite-order within smoothness of the scalar angle integral

L3958–L3967. The first-order construction of
SigmaModel/Proofs/Lift/InverseError/ParamRegular.lean is used for general finite jets,
with the polynomial sample bound and integral_within_jets.
-/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology

noncomputable section

private def angleLaw (I : Type*) [Fintype I] : Measure (ℝ × EuclideanSpace ℝ I) :=
  (volume.restrict (Ioc 0 (Real.pi / 2))).prod (stdGaussian (EuclideanSpace ℝ I))

private theorem angleLaw_moment {I : Type*} [Fintype I] (a : ℕ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ I => (1 + ‖p.2‖) ^ a) (angleLaw I) := by
  classical
  obtain ⟨K, _, h⟩ := GaussianPolynomialMoment.proof a
  have hm := h (1 : Matrix I I ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hm
  exact hm.1.comp_snd _

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def sampledIntegrand (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ) (i : I)
    (p : E × (I → ℝ)) (q : ℝ × EuclideanSpace ℝ I) : ℝ :=
  (R p.1 q.2) i * f (p.1, gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1)

omit [DecidableEq I] [FiniteDimensional ℝ E] in
private theorem sampled_integrand_jet {r : ℕ} {m : E → I → ℝ}
    {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)} {f : E × (I → ℝ) → ℝ}
    (p : E × (I → ℝ)) (q : ℝ × EuclideanSpace ℝ I) (i : I) (a : ℕ)
    {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B) (hp : ‖p‖ ≤ T)
    (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    (hf : ∀ z, JetAt r f (p.1, z) (B * (1 + ‖z‖) ^ a)) :
    JetAt r (sampledIntegrand m R f i · q) p
      (2 ^ r * r.factorial * B * (16 * T) ^ (a + r + 1) * (1 + ‖q.2‖) ^ (a + r + 1)) := by
  let z := gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1
  have hm₀ : ‖m p.1‖ ≤ T := by simpa using hm.norm_le 0 (Nat.zero_le _)
  have hR₀ : ‖R p.1‖ ≤ T := by simpa using hR.norm_le 0 (Nat.zero_le _)
  have hz₀ : ‖p.2‖ ≤ T := (norm_snd_le p).trans hp
  have hnoise : ‖R p.1 q.2‖ ≤ T * ‖q.2‖ := ((R p.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hR₀ (norm_nonneg _))
  have hz : ‖z‖ ≤ 3 * T + T * ‖q.2‖ := by
    let v := Real.cos q.1 • (p.2 - m p.1)
    let u := Real.sin q.1 • R p.1 q.2
    have hv : ‖v‖ ≤ 2 * T := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        ((norm_sub_le _ _).trans (by linarith))
    have hu : ‖u‖ ≤ T * ‖q.2‖ := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans hnoise
    change ‖m p.1 + v + u‖ ≤ _
    linarith [norm_add_le (m p.1 + v) u, norm_add_le (m p.1) v]
  have h := sampled_local_jet r hT hp hm hR i q.1 q.2 (hf z)
  refine h.mono ?_
  have hs : 1 + ‖z‖ ≤ 16 * T * (1 + ‖q.2‖) := by
    nlinarith [mul_nonneg (show 0 ≤ T by linarith) (norm_nonneg q.2)]
  calc
    _ ≤ 2 ^ r * (r.factorial : ℝ) * (B * (16 * T * (1 + ‖q.2‖)) ^ a) *
        (16 * T * (1 + ‖q.2‖)) ^ (r + 1) := by gcongr; linarith
    _ = _ := by simp only [pow_add, mul_pow]; ring

/-- The angle operator preserves within smoothness on a closed parameter strip. -/
theorem angle_contDiffOn_closed (r : ℕ) (S : Set E) (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (Q T B : ℝ) (hT : 1 ≤ T) (hB : 0 ≤ B)
    (hQ : ∀ w ∈ S, ‖w‖ ≤ Q) (a : ℕ)
    (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ)
    (hLaw : ∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w))
    (hm : ContDiffOn ℝ r m S) (hR : ContDiffOn ℝ r R S)
    (hmj : ∀ w ∈ interior S, JetAt r m w T) (hRj : ∀ w ∈ interior S, JetAt r R w T)
    (hf : ContDiffOn ℝ r f (S ×ˢ Set.univ))
    (hfj : ∀ w ∈ interior S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ a))
    (i : I) :
    ContDiffOn ℝ r (fun p => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i)
      (S ×ˢ Set.univ) := by
  let g := sampledIntegrand m R f i
  let G := fun p => ∫ q, g p q ∂angleLaw I
  intro p hp
  let Z := ‖p.2‖ + 1
  let U := S ×ˢ closedBall (0 : I → ℝ) Z
  let T' := max T (max Q Z)
  have hT' : 1 ≤ T' := hT.trans (le_max_left _ _)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hU : IsClosed U := hS.prod isClosed_closedBall
  have hUc : Convex ℝ U := hc.prod (convex_closedBall _ _)
  have hUne : (interior U).Nonempty := by
    rw [interior_prod_eq]
    obtain ⟨w, hw⟩ := hne
    exact ⟨(w, 0), hw, interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hZ)⟩
  have hpU : p ∈ U := ⟨hp.1, by simp [Z, mem_closedBall, dist_zero_right]⟩
  have hsm (q : ℝ × EuclideanSpace ℝ I) : ContDiffOn ℝ r (g · q) U := by
    have hmap : MapsTo (Prod.fst : E × (I → ℝ) → E) U S := fun y hy => hy.1
    have hmf := hm.comp contDiff_fst.contDiffOn hmap
    have hRf := hR.comp contDiff_fst.contDiffOn hmap
    have hn : ContDiffOn ℝ r (fun y => R y.1 q.2) U :=
      hRf.clm_apply contDiffOn_const
    have ha : ContDiffOn ℝ r (fun y : E × (I → ℝ) =>
        (y.1, gaussianAngle (m y.1) y.2 (R y.1 q.2) q.1)) U := by
      have hsum := (hmf.add ((contDiff_snd.contDiffOn.sub hmf).const_smul
        (Real.cos q.1))).add (hn.const_smul (Real.sin q.1))
      exact contDiff_fst.contDiffOn.prodMk hsum
    have hcomp := hf.comp ha (fun y hy => ⟨hy.1, mem_univ _⟩)
    exact ((contDiff_apply ℝ ℝ i).contDiffOn.comp hn (mapsTo_univ _ _)).mul hcomp
  have hslice (w : E) (hw : w ∈ S) : Continuous (fun z => f (w, z)) :=
    continuousOn_univ.mp (hf.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z _ => ⟨hw, mem_univ z⟩))
  have hmeas (y : E × (I → ℝ)) (hy : y ∈ U) :
      AEStronglyMeasurable (g y) (angleLaw I) := by
    have hn : Continuous (fun q : ℝ × EuclideanSpace ℝ I => R y.1 q.2) :=
      (R y.1).continuous.comp continuous_snd
    have ha := (Bg.Homotopy.angle_joint_continuous (m y.1) y.2).comp
      (continuous_fst.prodMk hn)
    exact (((continuous_apply i).comp hn).mul
      ((hslice y.1 hy.1).comp ha)).aestronglyMeasurable
  let H := fun q : ℝ × EuclideanSpace ℝ I =>
    2 ^ r * r.factorial * B * (16 * T') ^ (a + r + 1) * (1 + ‖q.2‖) ^ (a + r + 1)
  have hHi : Integrable H (angleLaw I) := (angleLaw_moment (I := I) (a + r + 1)).const_mul _
  have hab (q : ℝ × EuclideanSpace ℝ I) (y : E × (I → ℝ)) (hy : y ∈ interior U) :
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (g · q) y‖ ≤ H q := by
    have hy' : y ∈ interior S ×ˢ interior (closedBall (0 : I → ℝ) Z) := by
      rwa [← interior_prod_eq]
    have hyn : ‖y‖ ≤ T' := by
      change max ‖y.1‖ ‖y.2‖ ≤ T'
      refine max_le ((hQ _ (interior_subset hy'.1)).trans ?_) ?_
      · exact (le_max_left Q Z).trans (le_max_right T (max Q Z))
      · have hz : y.2 ∈ closedBall (0 : I → ℝ) Z := interior_subset hy'.2
        have hz' : ‖y.2‖ ≤ Z := by simpa [mem_closedBall, dist_zero_right] using hz
        exact hz'.trans ((le_max_right Q Z).trans (le_max_right T (max Q Z)))
    exact (sampled_integrand_jet y q i a hT' hB hyn
      ((hmj _ hy'.1).mono (le_max_left _ _)) ((hRj _ hy'.1).mono (le_max_left _ _))
      (hfj _ hy'.1)).norm_le
  have hInt := integral_within_jets (angleLaw I) g H hU hUc hUne hHi hsm hmeas hab
  have hEq (y : E × (I → ℝ)) (hy : y ∈ U) :
      gaussianG0 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i = G y := by
    have hi := hHi.mono' (hmeas y hy) (ae_of_all _ fun q => by
      have hh := withinJet_of_interior hU hUc hUne (hsm q) (hab q) y hy 0 (Nat.zero_le _)
      simpa using hh)
    rw [show G y = ∫ q, g y q ∂angleLaw I from rfl, angleLaw, integral_prod _ hi]
    unfold gaussianG0
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      change (∫ ζ, ζ i * f (y.1, gaussianAngle (m y.1) y.2 ζ θ)
        ∂gaussianCoords 0 (P y.1)) =
        ∫ ξ, g y (θ, ξ) ∂stdGaussian (EuclideanSpace ℝ I)
      rw [← hLaw y.1 hy.1, integral_map (R y.1).continuous.measurable.aemeasurable]
      · rfl
      · exact ((continuous_apply i).mul ((hslice y.1 hy.1).comp
          ((Bg.Homotopy.angle_joint_continuous (m y.1) y.2).comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  have hdiff := (hInt.congr hEq) p hpU
  refine hdiff.mono_of_mem_nhdsWithin ?_
  have hball : (fun y : E × (I → ℝ) => y.2) ⁻¹' closedBall 0 Z ∈ 𝓝 p :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (mem_of_superset (ball_mem_nhds p.2 (by norm_num : (0 : ℝ) < 1))
        (fun y hy => by
          rw [mem_closedBall, dist_zero_right]
          have hn := norm_add_le (y - p.2) p.2
          rw [sub_add_cancel] at hn
          rw [mem_ball, dist_eq_norm] at hy
          dsimp [Z]
          linarith))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with y hy hy'
  exact ⟨hy.1, hy'⟩

end

end SigmaModel.LiftInverseSource
