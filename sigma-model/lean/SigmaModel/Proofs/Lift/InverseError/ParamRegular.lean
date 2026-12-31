module

public import SigmaModel.Proofs.Lift.InverseError.ClosedIntegral
public import SigmaModel.Proofs.Tools.AngleGrowth.Parameters

/-!
# Closed parameter regularity of the scalar angle integral
L3958–L3967. Successive integrals only require smoothness within the parameter box.
-/

public section

namespace SigmaModel.LiftInverseError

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
private theorem continuous_slice {S : Set E} {f : E × (I → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (S ×ˢ Set.univ)) {w : E} (hw : w ∈ S) :
    Continuous (fun z => f (w, z)) :=
  continuousOn_univ.mp (hf.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z _ => ⟨hw, mem_univ z⟩))

omit [DecidableEq I] [FiniteDimensional ℝ E] in
private theorem sampled_integrand_jet {m : E → I → ℝ}
    {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)} {f : E × (I → ℝ) → ℝ}
    (p : E × (I → ℝ)) (q : ℝ × EuclideanSpace ℝ I) (i : I) (a : ℕ)
    {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B) (hp : ‖p‖ ≤ T)
    (hm : JetAt 1 m p.1 T) (hR : JetAt 1 R p.1 T)
    (hf : ∀ z, JetAt 1 f (p.1, z) (B * (1 + ‖z‖) ^ a)) :
    JetAt 1 (sampledIntegrand m R f i · q) p
      (2 * B * 2 ^ a * (8 * T) ^ (a + 2) * (1 + ‖q.2‖) ^ (a + 2)) := by
  let L := ContinuousLinearMap.fst ℝ E (I → ℝ)
  let N := ContinuousLinearMap.snd ℝ E (I → ℝ)
  let A := ContinuousLinearMap.apply ℝ (I → ℝ) q.2
  have hA : ‖A‖ ≤ ‖q.2‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro l
    rw [mul_comm]
    exact l.le_opNorm _
  have hm' : JetAt 1 (fun y : E × (I → ℝ) => m y.1) p T := by
    have h := (JetAt.affine L 0 (by simpa [L] using hm :
      JetAt 1 m (0 + L p) T))
    simpa [L, max_eq_left (ContinuousLinearMap.norm_fst_le ..)] using h
  have hR' : JetAt 1 (fun y : E × (I → ℝ) => R y.1) p T := by
    have h := (JetAt.affine L 0 (by simpa [L] using hR :
      JetAt 1 R (0 + L p) T))
    simpa [L, max_eq_left (ContinuousLinearMap.norm_fst_le ..)] using h
  have hn : JetAt 1 (fun y : E × (I → ℝ) => R y.1 q.2) p (T * ‖q.2‖) := by
    refine (hR'.map A).mono ?_
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right hA (by linarith)
  have hfst : JetAt 1 L p T := (JetAt.linear L p).mono
    ((mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_fst_le ..)).trans
      (max_le hT hp))
  have hsnd : JetAt 1 N p T := (JetAt.linear N p).mono
    ((mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_snd_le ..)).trans
      (max_le hT hp))
  let V := 8 * T * (1 + ‖q.2‖)
  have hV : 1 ≤ V := by dsimp [V]; nlinarith [norm_nonneg q.2]
  have hangle : JetAt 1 (fun y : E × (I → ℝ) =>
      gaussianAngle (m y.1) y.2 (R y.1 q.2) q.1) p V := by
    have hcos := ((hsnd.sub hm').smul (Real.cos q.1)).mono
      (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one q.1))
    have hsin := (hn.smul (Real.sin q.1)).mono
      (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one q.1))
    have hh := (hm'.add hcos).add hsin
    have he : (fun y : E × (I → ℝ) => gaussianAngle (m y.1) y.2 (R y.1 q.2) q.1) =
        fun y => m y.1 + Real.cos q.1 • (N y - m y.1) + Real.sin q.1 • R y.1 q.2 := by
      rfl
    rw [he]
    refine hh.mono ?_
    dsimp [V]
    nlinarith [mul_nonneg (show 0 ≤ T by linarith) (norm_nonneg q.2)]
  let arg := fun y : E × (I → ℝ) =>
    (y.1, gaussianAngle (m y.1) y.2 (R y.1 q.2) q.1)
  have ha : JetAt 1 arg p V := (hfst.pair hangle).mono
    (max_le (by dsimp [V]; nlinarith [norm_nonneg q.2]) le_rfl)
  have ha₂ : ‖(arg p).2‖ ≤ V := by
    exact (by simpa [arg] using hangle.norm_le 0 (by decide))
  have hfc := ha.comp (hf (arg p).2)
  have hfc' : JetAt 1 (fun y => f (arg y)) p (B * (2 * V) ^ a * V) := by
    refine hfc.mono ?_
    rw [max_eq_right hV]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    gcongr
    linarith
  let L' : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL' : ‖L'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simpa [L'] using norm_le_pi_norm x i)
  have hx := (hn.map L').mono ((mul_le_of_le_one_left (by positivity) hL').trans
    (show T * ‖q.2‖ ≤ V by dsimp [V]; nlinarith [norm_nonneg q.2]))
  refine (hx.mul hfc').mono ?_
  dsimp [V]
  simp only [pow_add, mul_pow]
  ring_nf
  exact le_rfl

private theorem uniform_on_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hU : IsClosed U) (hc : Convex ℝ U) (hne : (interior U).Nonempty)
    {g : V → ℝ} (hg : ContinuousOn g U) {K : ℝ} (h : ∀ x ∈ interior U, g x ≤ K) :
    ∀ x ∈ U, g x ≤ K := by
  intro x hx
  have hcl : closure (interior U) = U :=
    (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hU.closure_eq
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hx)
  have hT : Tendsto (g ∘ v) atTop (𝓝 (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => interior_subset (hv n)⟩)
  exact le_of_tendsto' hT fun n => h _ (hv n)

/-- The angle integral is continuously differentiable within a closed parameter strip,
provided the input has polynomial jets on its interior and is C¹ up to its boundary. -/
theorem angle_contDiffOn_closed (S : Set E) (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (Q T B : ℝ) (hT : 1 ≤ T) (hB : 0 ≤ B)
    (hQ : ∀ w ∈ S, ‖w‖ ≤ Q) (a : ℕ)
    (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ)
    (hLaw : ∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w))
    (hm : ContDiffOn ℝ 1 m S) (hR : ContDiffOn ℝ 1 R S)
    (hmj : ∀ w ∈ interior S, JetAt 1 m w T) (hRj : ∀ w ∈ interior S, JetAt 1 R w T)
    (hf : ContDiffOn ℝ 1 f (S ×ˢ Set.univ))
    (hfj : ∀ w ∈ interior S, ∀ z, JetAt 1 f (w, z) (B * (1 + ‖z‖) ^ a))
    (i : I) :
    ContDiffOn ℝ 1 (fun p => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i)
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
  have hsm (q : ℝ × EuclideanSpace ℝ I) : ContDiffOn ℝ 1 (g · q) U := by
    have hmap : MapsTo (Prod.fst : E × (I → ℝ) → E) U S := fun y hy => hy.1
    have hmf := hm.comp contDiff_fst.contDiffOn hmap
    have hRf := hR.comp contDiff_fst.contDiffOn hmap
    have hn : ContDiffOn ℝ 1 (fun y => R y.1 q.2) U :=
      hRf.clm_apply contDiffOn_const
    have ha : ContDiffOn ℝ 1 (fun y : E × (I → ℝ) =>
        (y.1, gaussianAngle (m y.1) y.2 (R y.1 q.2) q.1)) U := by
      have hsum := (hmf.add ((contDiff_snd.contDiffOn.sub hmf).const_smul
        (Real.cos q.1))).add (hn.const_smul (Real.sin q.1))
      exact contDiff_fst.contDiffOn.prodMk hsum
    have hcomp := hf.comp ha (fun y hy => ⟨hy.1, mem_univ _⟩)
    exact ((contDiff_apply ℝ ℝ i).contDiffOn.comp hn (mapsTo_univ _ _)).mul hcomp
  have hmeas (y : E × (I → ℝ)) (hy : y ∈ U) :
      AEStronglyMeasurable (g y) (angleLaw I) := by
    have hn : Continuous (fun q : ℝ × EuclideanSpace ℝ I => R y.1 q.2) :=
      (R y.1).continuous.comp continuous_snd
    have ha := (Bg.Homotopy.angle_joint_continuous (m y.1) y.2).comp
      (continuous_fst.prodMk hn)
    exact (((continuous_apply i).comp hn).mul
      ((continuous_slice hf hy.1).comp ha)).aestronglyMeasurable
  let H := fun q : ℝ × EuclideanSpace ℝ I =>
    2 * B * 2 ^ a * (8 * T') ^ (a + 2) * (1 + ‖q.2‖) ^ (a + 2)
  have hHi : Integrable H (angleLaw I) := (angleLaw_moment (I := I) (a + 2)).const_mul _
  have hab (y : E × (I → ℝ)) (hy : y ∈ interior U) (q : ℝ × EuclideanSpace ℝ I) :
      ‖g y q‖ ≤ H q ∧ ‖fderivWithin ℝ (g · q) U y‖ ≤ H q := by
    have hy' : y ∈ interior S ×ˢ interior (closedBall (0 : I → ℝ) Z) := by
      rwa [← interior_prod_eq]
    have hyn : ‖y‖ ≤ T' := by
      change max ‖y.1‖ ‖y.2‖ ≤ T'
      refine max_le ((hQ _ (interior_subset hy'.1)).trans ?_) ?_
      · exact (le_max_left Q Z).trans (le_max_right T (max Q Z))
      · have hz : y.2 ∈ closedBall (0 : I → ℝ) Z := interior_subset hy'.2
        have hz' : ‖y.2‖ ≤ Z := by simpa [mem_closedBall, dist_zero_right] using hz
        exact hz'.trans ((le_max_right Q Z).trans (le_max_right T (max Q Z)))
    have hj := sampled_integrand_jet y q i a hT' hB hyn
      ((hmj _ hy'.1).mono (le_max_left _ _)) ((hRj _ hy'.1).mono (le_max_left _ _))
      (hfj _ hy'.1)
    refine ⟨by simpa [g, H] using hj.norm_le 0 (by decide), ?_⟩
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_convex hUc hUne y (interior_subset hy))
      (hj.smooth.differentiableAt one_ne_zero)]
    simpa [g, H] using hj.norm_le 1 le_rfl
  have hall (y : E × (I → ℝ)) (hy : y ∈ U) (q : ℝ × EuclideanSpace ℝ I) :
      ‖g y q‖ ≤ H q ∧ ‖fderivWithin ℝ (g · q) U y‖ ≤ H q :=
    ⟨uniform_on_closed hU hUc hUne (hsm q).continuousOn.norm (fun x hx => (hab x hx q).1) y hy,
      uniform_on_closed hU hUc hUne
        ((hsm q).continuousOn_fderivWithin (uniqueDiffOn_convex hUc hUne) le_rfl).norm
        (fun x hx => (hab x hx q).2) y hy⟩
  have hInt := integral_contDiffOn_one (angleLaw I) hU hUc hUne g H hHi hsm hmeas hall
  have hEq (y : E × (I → ℝ)) (hy : y ∈ U) :
      gaussianG0 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i = G y := by
    have hi := hHi.mono' (hmeas y hy) (ae_of_all _ fun q => (hall y hy q).1)
    rw [show G y = ∫ q, g y q ∂angleLaw I from rfl, angleLaw, integral_prod _ hi]
    unfold gaussianG0
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      change (∫ ζ, ζ i * f (y.1, gaussianAngle (m y.1) y.2 ζ θ)
        ∂gaussianCoords 0 (P y.1)) =
        ∫ ξ, g y (θ, ξ) ∂stdGaussian (EuclideanSpace ℝ I)
      rw [← hLaw y.1 hy.1, integral_map (R y.1).continuous.measurable.aemeasurable]
      · rfl
      · exact ((continuous_apply i).mul ((continuous_slice hf hy.1).comp
          ((Bg.Homotopy.angle_joint_continuous (m y.1) y.2).comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  have hdiff := (hInt.1.congr hEq) p hpU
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

end SigmaModel.LiftInverseError
