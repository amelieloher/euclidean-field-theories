module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Smooth
public import SigmaModel.Proofs.Bg.Forms.Pullback.Proof
public import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Sphere.Group.Haar
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Area averages for `FormSmoothing` (L228–L238, L4827–L4840 and L5735). -/

public section

open MeasureTheory Filter Set SigmaModel.FormCalc
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace SigmaModel.Bg.FormSmoothing

noncomputable section

open HaarAverage (Rotation rotate rotate_val)

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

/-- The product area presented as the exponential law of the zero potential. -/
abbrev area (ι : Type) [Fintype ι] (n : ℕ) : Measure (Config ι n) :=
  expLaw (fun _ : ι → Amb n => 0)

private theorem area_eq : area ι n = productUnif ι n := by
  simp [area, expLaw]

private def act (g : ι → Rotation n) (q : Config ι n) : Config ι n :=
  fun x => rotate (g x) (q x)

omit [Fintype ι] in
private theorem continuous_act :
    Continuous (fun z : (ι → Rotation n) × Config ι n => act z.1 z.2) := by
  apply continuous_pi
  intro x
  apply Continuous.subtype_mk
  let A : Mat n →L[ℝ] (Amb n →L[ℝ] Amb n) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  exact (A.continuous.comp
    (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst))).clm_apply
      (continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd))

private def arrayPull (g : ι → Rotation n) : Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p :=
  LinearMap.toContinuousLinearMap
    { toFun := pullArr (fun x => (g x).1)
      map_add' := fun v w => by
        ext I
        simp [pullArr, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext I
        simp [pullArr, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }

private theorem continuous_arrayPull :
    Continuous (fun g : ι → Rotation n => (arrayPull g : Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p)) := by
  let b := EuclideanSpace.basisFun (Idx ι n p) 𝕜
  let L : (Idx ι n p → Arr 𝕜 ι n p) ≃ₗ[𝕜] (Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p) :=
    (b.toBasis.constr 𝕜).trans LinearMap.toContinuousLinearMap
  have h (g : ι → Rotation n) : L (fun I => arrayPull g (b I)) = arrayPull g :=
    ContinuousLinearMap.ext fun v => by
      change b.toBasis.constr 𝕜 (fun I => arrayPull g (b I)) v = arrayPull g v
      exact DFunLike.congr_fun (b.toBasis.ext fun I => b.toBasis.constr_basis 𝕜 _ I) v
  suffices hc : Continuous (fun g : ι → Rotation n => L (fun I => arrayPull g (b I))) by
    exact hc.congr h
  apply L.toContinuousLinearEquiv.continuous.comp
  apply continuous_pi
  intro I
  change Continuous (fun g : ι → Rotation n => pullArr (fun x => (g x).1) (b I))
  unfold pullArr
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro J
  apply continuous_finsetSum _ fun K _ => Continuous.mul ?_ continuous_const
  apply RCLike.continuous_ofReal.comp
  exact continuous_finsetProd _ fun k _ =>
    show Continuous (fun g : ι → Rotation n => (g (J k).1).1 (K k) (J k).2) by
      have hg : Continuous (fun g : ι → Rotation n => (g (J k).1).1) :=
        continuous_subtype_val.comp (continuous_apply (J k).1)
      exact ((continuous_apply (J k).2).comp (continuous_apply (K k))).comp hg

private abbrev AreaForm (𝕜 ι : Type) [RCLike 𝕜] [Fintype ι] (n p : ℕ) :=
  FormSp 𝕜 (area ι n) p

private def pull (g : ι → Rotation n) (p : ℕ) :
    AreaForm 𝕜 ι n p ≃ₗᵢ[𝕜] AreaForm 𝕜 ι n p :=
  (FormPullback.proof 𝕜 ι n g (act g) (fun _ _ => rotate_val _ _)).choose p

private theorem pull_ae (g : ι → Rotation n) (v : AreaForm 𝕜 ι n p) :
    (pull g p v : Config ι n → Arr 𝕜 ι n p) =ᵐ[area ι n]
      fun q => arrayPull g ((v : Config ι n → Arr 𝕜 ι n p) (act g q)) :=
  (FormPullback.proof 𝕜 ι n g (act g) (fun _ _ => rotate_val _ _)).choose_spec.1 p v

private theorem continuous_arr {X : Type*} [TopologicalSpace X]
    {f : X → Idx ι n p → 𝕜} (hf : Continuous f) : Continuous (fun x => arr (f x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun I => continuous_const.mul ((continuous_apply I).comp hf)


private def spinIsometry (g : Rotation n) : Amb n ≃ₗᵢ[ℝ] Amb n := by
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  let L : Amb n →ₗᵢ[ℝ] Amb n :=
    ⟨Matrix.toEuclideanLin g.1, fun v => by
      apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
      intro x y
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      change inner ℝ x ((Matrix.toEuclideanLin g.1ᵀ ∘ₗ Matrix.toEuclideanLin g.1) y) = _
      rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]⟩
  exact LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.1 L.injective)

private theorem act_preserving (g : ι → Rotation n) :
    MeasurePreserving (act g) (area ι n) (area ι n) := by
  rw [area_eq]
  have hact : act g = siteRot (fun x => spinIsometry (g x)) := by
    funext q x
    exact Subtype.ext rfl
  rw [hact]
  exact ProductRotation.proof n (fun x => spinIsometry (g x))

private theorem continuous_pull_smooth [IsFiniteMeasure (area ι n)]
    (a : Smooth 𝕜 ι n p) :
    Continuous (fun g : ι → Rotation n => pull g p (cls (area ι n) a.val)) := by
  let H : C((ι → Rotation n) × Config ι n, Arr 𝕜 ι n p) :=
    ⟨fun z => arrayPull z.1 (arr (a.val (act z.1 z.2))),
      (continuous_arrayPull.comp continuous_fst).clm_apply
        ((continuous_arr (SmoothFormClass.proof 𝕜 ι n p a 0).2.1).comp continuous_act)⟩
  apply continuous_induced_rng.2
  suffices h : ∀ g, (pull g p (cls (area ι n) a.val)).val =
      ContinuousMap.toLp 2 (area ι n) 𝕜 (H.curry g) by
    change Continuous (fun g => (pull g p (cls (area ι n) a.val)).val)
    simp only [h]
    exact (ContinuousMap.toLp 2 (area ι n) 𝕜).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry (fun g => H.curry g) H.continuous)
  intro g
  apply Lp.ext
  have ha := ((SmoothFormClass.proof 𝕜 ι n p a 0).2.2 (area ι n)).1
  have hq : ∀ᵐ q ∂area ι n, (cls (area ι n) a.val : Config ι n → Arr 𝕜 ι n p)
      (act g q) = arr (a.val (act g q)) := by
    change (cls (area ι n) a.val : Config ι n → Arr 𝕜 ι n p) =ᵐ[area ι n]
      (fun q => arr (a.val q)) at ha
    exact ha.comp_tendsto (act_preserving g).quasiMeasurePreserving.tendsto_ae
  have hp := (pull_ae g (cls (area ι n) a.val)).trans
    (hq.mono fun q hq' => congrArg (arrayPull g) (show _ = _ from hq'))
  have hH := ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := 2) (area ι n) (H.curry g)
  exact hp.trans hH.symm

private theorem continuous_pull [IsFiniteMeasure (area ι n)]
    (v : AreaForm 𝕜 ι n p) : Continuous (fun g : ι → Rotation n => pull g p v) := by
  apply continuous_iff_continuousAt.2
  intro g
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨u, hu, a, he⟩ := Metric.dense_iff.1
    (SmoothFormDense.proof 𝕜 ι n p (area ι n)) v (ε / 3) (by linarith)
  have huv : dist u v < ε / 3 := hu
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (continuous_pull_smooth a).continuousAt
    (ε / 3) (by linarith)
  rw [← he] at hd
  refine ⟨δ, hδ, fun g' hg' => ?_⟩
  have h₁ := dist_triangle (pull g' p v) (pull g' p u) (pull g p v)
  have h₂ := dist_triangle (pull g' p u) (pull g p u) (pull g p v)
  rw [(pull g' p).dist_map, dist_comm v u] at h₁
  rw [(pull g p).dist_map] at h₂
  linarith [hd hg']

private abbrev Rotations (ι : Type) (n : ℕ) := ι → Rotation n

local instance (n : ℕ) : MeasurableSpace (Rotation n) := borel _
local instance (n : ℕ) : BorelSpace (Rotation n) := ⟨rfl⟩
local instance (n : ℕ) : CompactSpace (Rotation n) := RotationGroupCompact.proof n
local instance (n : ℕ) : SecondCountableTopology (Rotation n) := by
  let : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact TopologicalSpace.secondCountableTopology_induced _ (Mat n) Subtype.val

section Average

variable [IsFiniteMeasure (area ι n)]
private theorem integrable_pull (m : Measure (Rotations ι n)) [IsFiniteMeasure m]
    (r : C(Rotations ι n, ℝ)) (v : AreaForm 𝕜 ι n p) :
    Integrable (fun g : Rotations ι n => (r g : ℝ) • pull g p v) m := by
  have hc : Continuous (fun g : Rotations ι n => (r g : ℝ) • pull g p v) :=
    Continuous.smul (ContinuousMap.continuous r) (continuous_pull v)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def average (m : Measure (Rotations ι n)) [IsFiniteMeasure m]
    (r : C(Rotations ι n, ℝ)) : AreaForm 𝕜 ι n p →L[𝕜] AreaForm 𝕜 ι n p :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ g, r g • pull g p v ∂m
      map_add' := fun v w => by
        simp only [map_add, smul_add, integral_add (integrable_pull m r v) (integrable_pull m r w)]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, map_smul, smul_comm (r _) c, integral_smul] }
    (∫ g, |r g| ∂m) (fun v => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, integral_mul_const])

private theorem average_graph (m : Measure (Rotations ι n)) [IsProbabilityMeasure m]
    (r : C(Rotations ι n, ℝ)) (w : ι → ℝ) {v : AreaForm 𝕜 ι n p}
    {t : AreaForm 𝕜 ι n (p + 1)} (h : WithLp.toLp 2 (v, t) ∈ extGraph 𝕜 (area ι n) w p) :
    WithLp.toLp 2 (average m r v, average m r t) ∈ extGraph 𝕜 (area ι n) w p := by
  let G := extGraph 𝕜 (area ι n) w p
  let F := fun g : Rotations ι n => WithLp.toLp 2 (r g • pull g p v, r g • pull g (p + 1) t)
  have hI : Integrable F m :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.integrable_comp
      ((integrable_pull m r v).prodMk (integrable_pull m r t))
  have hmem : ∀ g, F g ∈ G := by
    intro g
    exact (G.restrictScalars ℝ).smul_mem (r g)
      (((FormPullback.proof 𝕜 ι n g (act g) (fun _ _ => rotate_val _ _)).choose_spec.2
        p w v t).1 h)
  have hin := (G.restrictScalars ℝ).convex.integral_mem
    (Submodule.isClosed_topologicalClosure _) (.of_forall hmem) hI
  have he : ∫ g, F g ∂m = WithLp.toLp 2 (average m r v, average m r t) := by
    apply (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).injective
    apply Prod.ext
    · exact ((WithLp.fstL 2 𝕜 _ _).integral_comp_comm hI).symm
    · exact ((WithLp.sndL 2 𝕜 _ _).integral_comp_comm hI).symm
  exact he ▸ hin


private theorem average_adjoint (m : Measure (Rotations ι n)) [IsFiniteMeasure m]
    (r : C(Rotations ι n, ℝ)) (w : ι → ℝ) {v : AreaForm 𝕜 ι n p}
    {t : AreaForm 𝕜 ι n (p + 1)} (h : GraphAdjoint (extGraph 𝕜 (area ι n) w p) t v) :
    GraphAdjoint (extGraph 𝕜 (area ι n) w p) (average m r t) (average m r v) := by
  intro Q hQ
  change ⟪average m r v, Q.fst⟫_𝕜 = ⟪average m r t, Q.snd⟫_𝕜
  apply (starRingEnd 𝕜).injective
  simp only [inner_conj_symm]
  change innerSL 𝕜 Q.fst (∫ g, r g • pull g p v ∂m) =
    innerSL 𝕜 Q.snd (∫ g, r g • pull g (p + 1) t ∂m)
  rw [← (innerSL 𝕜 Q.fst).integral_comp_comm (integrable_pull m r v),
    ← (innerSL 𝕜 Q.snd).integral_comp_comm (integrable_pull m r t)]
  apply integral_congr_ae
  refine .of_forall fun g => ?_
  have hg := (((FormPullback.proof 𝕜 ι n g (act g)
    (fun _ _ => rotate_val _ _)).choose_spec.2 p w v t).2 h) Q hQ
  change ⟪pull g p v, Q.fst⟫_𝕜 = ⟪pull g (p + 1) t, Q.snd⟫_𝕜 at hg
  let L := (innerSL 𝕜 Q.fst).restrictScalars ℝ
  let R := (innerSL 𝕜 Q.snd).restrictScalars ℝ
  change L (r g • pull g p v) = R (r g • pull g (p + 1) t)
  rw [map_smul, map_smul]
  apply congrArg (r g • ·)
  change ⟪Q.fst, pull g p v⟫_𝕜 = ⟪Q.snd, pull g (p + 1) t⟫_𝕜
  simpa only [inner_conj_symm] using congrArg (starRingEnd 𝕜) hg

end Average

section SmoothAverage

variable [IsFiniteMeasure (area ι n)]
variable (μ : Measure (Rotation n)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]

private def kernel (ρ : Mat n → ℝ) (hρ : Continuous ρ) : C(Rotations ι n, ℝ) :=
  ⟨fun g => ∏ x, ρ (g x).1, continuous_finsetProd _ fun x _ =>
    hρ.comp (continuous_subtype_val.comp (continuous_apply x))⟩

omit [IsFiniteMeasure (area ι n)] [μ.IsHaarMeasure] in
private theorem orbit_preserving (hn : 2 ≤ n) (q : Config ι n) :
    MeasurePreserving (fun g => act g q) (Measure.pi fun _ : ι => μ) (area ι n) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  rw [area_eq]
  exact measurePreserving_pi _ _ fun x => HaarAverage.orbit_measurePreserving hn μ (q x)

private theorem integrable_joint (hn : 2 ≤ n) (r : C(Rotations ι n, ℝ))
    (a : Smooth 𝕜 ι n p) (v : AreaForm 𝕜 ι n p) :
    Integrable (fun z : Config ι n × Rotations ι n =>
      ⟪arr (a.val z.1), r z.2 • arrayPull z.2 ((v : Config ι n → Arr 𝕜 ι n p)
        (act z.2 z.1))⟫_𝕜) ((area ι n).prod (Measure.pi fun _ : ι => μ)) := by
  let m := Measure.pi fun _ : ι => μ
  let V : Config ι n → Arr 𝕜 ι n p := v
  let F : Config ι n × Rotations ι n → 𝕜 := fun z =>
    ⟪arr (a.val z.1), r z.2 • arrayPull z.2 (V (act z.2 z.1))⟫_𝕜
  let A : C(Config ι n, Arr 𝕜 ι n p) :=
    ⟨_, continuous_arr (SmoothFormClass.proof 𝕜 ι n p a 0).2.1⟩
  let R : C(Rotations ι n, Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p) :=
    ⟨fun g => r g • arrayPull g, r.continuous.smul continuous_arrayPull⟩
  have hF : Measurable F := by
    have hV : Measurable V := (Lp.stronglyMeasurable v.val).measurable
    have hact := continuous_act.measurable.comp (measurable_swap :
      Measurable (Prod.swap : Config ι n × Rotations ι n → _))
    have he : Continuous (fun z : (Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p) × Arr 𝕜 ι n p =>
        z.1 z.2) := continuous_fst.clm_apply continuous_snd
    have h := he.measurable.comp
      ((R.continuous.measurable.comp measurable_snd).prodMk (hV.comp hact))
    have hinner : Continuous (fun z : Arr 𝕜 ι n p × Arr 𝕜 ι n p => ⟪z.1, z.2⟫_𝕜) :=
      continuous_fst.inner continuous_snd
    exact hinner.measurable.comp ((A.continuous.measurable.comp measurable_fst).prodMk h)
  let K := ‖A‖ * ‖R‖
  have hK : ∀ q g, ‖F (q, g)‖ ≤ K * ‖V (act g q)‖ := by
    intro q g
    calc
      ‖F (q, g)‖ ≤ ‖A q‖ * ‖R g (V (act g q))‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ * (‖R‖ * ‖V (act g q)‖) :=
        mul_le_mul (A.norm_coe_le_norm q)
          ((R g).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (R.norm_coe_le_norm g) (norm_nonneg _)))
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [mul_assoc]
  have hV : Integrable V (area ι n) := (Lp.memLp v.val).integrable (by norm_num)
  have hVq (q : Config ι n) : Integrable (fun g => V (act g q)) m :=
    ((orbit_preserving μ hn q).integrable_comp hV.aestronglyMeasurable).2 hV
  change Integrable F ((area ι n).prod m)
  refine (integrable_prod_iff hF.aestronglyMeasurable).2
    ⟨.of_forall fun q => ((hVq q).norm.const_mul K).mono'
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun g => hK q g), ?_⟩
  refine (integrable_const (K * ∫ q, ‖V q‖ ∂area ι n)).mono'
    hF.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ g, K * ‖V (act g q)‖ ∂m :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((hVq q).norm.const_mul K) (.of_forall fun g => hK q g)
    _ = _ := by
      rw [integral_const_mul, ← (orbit_preserving μ hn q).map_eq,
        integral_map (orbit_preserving μ hn q).measurable.aemeasurable]
      exact (Lp.stronglyMeasurable v.val).norm.aestronglyMeasurable

private theorem average_smooth (hn : 2 ≤ n) (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ)
    (v : AreaForm 𝕜 ι n p) :
    ∃ b : Smooth 𝕜 ι n p, average (Measure.pi fun _ : ι => μ) (kernel ρ hρ.continuous) v =
      cls (area ι n) b.val := by
  let m := Measure.pi fun _ : ι => μ
  let r := kernel (ι := ι) ρ hρ.continuous
  let V : Config ι n → Arr 𝕜 ι n p := v
  let F : Config ι n → Rotations ι n → Arr 𝕜 ι n p :=
    fun q g => r g • arrayPull g (V (act g q))
  obtain ⟨hi, b, hb⟩ := FormAverageSmooth.proof 𝕜 ι n p hn μ act
    (fun _ _ _ => rotate_val _ _) ρ hρ v
  have hF (q : Config ι n) (g : Rotations ι n) : F q g =
      ((∏ x, ρ (g x).1 : ℝ) : 𝕜) • pullArr (fun x => (g x).1) (V (act g q)) := by
    change (∏ x, ρ (g x).1 : ℝ) • pullArr (fun x => (g x).1) (V (act g q)) = _
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hI (q : Config ι n) : Integrable (F q) m :=
    (hi q).congr (.of_forall fun g => (hF q g).symm)
  have he (q : Config ι n) : arr (b.val q) = ∫ g, F q g ∂m := by
    simpa only [hF] using hb q
  refine ⟨b, ?_⟩
  apply (SmoothFormDense.proof 𝕜 ι n p (area ι n)).eq_of_inner_right 𝕜
  rintro u ⟨a, rfl⟩
  let A := fun q => arr (a.val q)
  have ha := ((SmoothFormClass.proof 𝕜 ι n p a 0).2.2 (area ι n)).1
  have hb' := ((SmoothFormClass.proof 𝕜 ι n p b 0).2.2 (area ι n)).1
  have hleft (g : Rotations ι n) :
      ⟪cls (area ι n) a.val, r g • pull g p v⟫_𝕜 = ∫ q, ⟪A q, F q g⟫_𝕜 ∂area ι n := by
    change ⟪(cls (area ι n) a.val).val, (r g • pull g p v).val⟫_𝕜 = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, pull_ae g v, Lp.coeFn_smul (r g) (pull g p v).val]
      with q h₁ h₂ h₃
    change ⟪(cls (area ι n) a.val).val q, (r g • pull g p v).val q⟫_𝕜 = _
    rw [h₁, show (r g • pull g p v).val q = r g • (pull g p v).val q from h₃, h₂]
  calc
    ⟪cls (area ι n) a.val, average m r v⟫_𝕜 =
        ∫ g, ⟪cls (area ι n) a.val, r g • pull g p v⟫_𝕜 ∂m :=
      ((innerSL 𝕜 (cls (area ι n) a.val)).integral_comp_comm (integrable_pull m r v)).symm
    _ = ∫ g, ∫ q, ⟪A q, F q g⟫_𝕜 ∂area ι n ∂m := integral_congr_ae (.of_forall hleft)
    _ = ∫ q, ∫ g, ⟪A q, F q g⟫_𝕜 ∂m ∂area ι n :=
      (integral_integral_swap (integrable_joint μ hn r a v)).symm
    _ = ⟪cls (area ι n) a.val, cls (area ι n) b.val⟫_𝕜 := by
      change _ = ⟪(cls (area ι n) a.val).val, (cls (area ι n) b.val).val⟫_𝕜
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha, hb'] with q h₁ h₂
      rw [h₁, h₂, he q]
      exact (innerSL 𝕜 (A q)).integral_comp_comm (hI q)

end SmoothAverage

private theorem pull_one (v : AreaForm 𝕜 ι n p) : pull (1 : Rotations ι n) p v = v := by
  classical
  have ha (q : Config ι n) : act (1 : Rotations ι n) q = q := by
    funext x
    apply Subtype.ext
    rw [act, rotate_val]
    change Matrix.toEuclideanLin (1 : Mat n) (q x) = _
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hp (a : Arr 𝕜 ι n p) : arrayPull (1 : Rotations ι n) a = a := by
    apply PiLp.ext
    intro I
    change (∑ J : Fin p → Fin n,
      ((∏ k, (1 : Mat n) (J k) (I k).2 : ℝ) : 𝕜) * a (fun k => ((I k).1, J k))) = a I
    rw [Finset.sum_eq_single (fun k => (I k).2)]
    · simp
    · intro J _ hJ
      have he : ¬ ∀ k, J k = (I k).2 := fun h => hJ (funext h)
      obtain ⟨k, hk⟩ := not_forall.mp he
      have hz : (∏ l : Fin p, (1 : Mat n) (J l) (I l).2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
      rw [hz]
      simp
    · simp
  apply Subtype.ext
  apply Lp.ext
  exact (pull_ae 1 v).mono fun q h => h.trans (by
    change arrayPull 1 ((v : Config ι n → Arr 𝕜 ι n p) (act 1 q)) = _
    rw [ha, hp])

section Limit

variable [IsFiniteMeasure (area ι n)]
variable (μ : Measure (Rotation n)) [IsProbabilityMeasure μ]

private theorem average_error (r : C(Rotations ι n, ℝ)) {ε : ℝ}
    (h₀ : ∀ g, 0 ≤ r g) (hr : (∫ g, r g ∂Measure.pi fun _ : ι => μ) = 1)
    (v : AreaForm 𝕜 ι n p) (hε : ∀ g, r g ≠ 0 → ‖pull g p v - v‖ ≤ ε) :
    ‖average (Measure.pi fun _ : ι => μ) r v - v‖ ≤ ε := by
  let m := Measure.pi fun _ : ι => μ
  have hri : Integrable r m :=
    r.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV : (∫ g, r g • v ∂m) = v := by
    rw [integral_smul_const, hr, one_smul]
  have he : average m r v - v = ∫ g, r g • (pull g p v - v) ∂m := by
    simp only [smul_sub, integral_sub (integrable_pull m r v) (hri.smul_const v), hV]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ g, r g * ε ∂m := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (hri.mul_const ε) (.of_forall fun g => ?_)
      change ‖r g • (pull g p v - v)‖ ≤ r g * ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h₀ g)]
      by_cases h : r g = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hε g h) (h₀ g)
    _ = ε := by rw [integral_mul_const, hr, one_mul]

private theorem average_tendsto (ρ : ℕ → Mat n → ℝ) (hρ : ∀ k, Continuous (ρ k))
    (h₀ : ∀ k (g : Rotation n), 0 ≤ ρ k g.1)
    (h₁ : ∀ k, (∫ g : Rotation n, ρ k g.1 ∂μ) = 1)
    (hs : ∀ (k : ℕ) (g : Rotation n), 1 / ((k : ℝ) + 1) ≤ ‖g.1 - 1‖ → ρ k g.1 = 0)
    (v : AreaForm 𝕜 ι n p) :
    Tendsto (fun k => average (Measure.pi fun _ : ι => μ) (kernel (ρ k) (hρ k)) v)
      atTop (𝓝 v) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hov : ContinuousAt (fun g : Rotations ι n => pull g p v) 1 :=
    (continuous_pull v).continuousAt
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousAt_iff.1 hov
    (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) δ hδ
  refine ⟨N, fun k hk => ?_⟩
  let r := kernel (ι := ι) (ρ k) (hρ k)
  have hr : (∫ g, r g ∂Measure.pi fun _ : ι => μ) = 1 := by
    change (∫ g, ∏ x : ι, ρ k (g x).1 ∂Measure.pi fun _ : ι => μ) = 1
    rw [integral_fintype_prod_eq_prod (fun (_ : ι) (g : Rotation n) => ρ k g.1)]
    simp only [h₁, Finset.prod_const_one]
  have hpos : ∀ g, 0 ≤ r g := fun g => Finset.prod_nonneg fun x _ => h₀ k (g x)
  have hnear (g : Rotations ι n) (hg : r g ≠ 0) : ‖pull g p v - v‖ ≤ ε / 2 := by
    have hl : dist g (1 : Rotations ι n) < δ := (dist_pi_lt_iff hδ).2 fun x => by
      have hlt : ‖(g x).1 - 1‖ < 1 / ((k : ℝ) + 1) := by
        by_contra! he
        exact hg (Finset.prod_eq_zero (Finset.mem_univ x) (hs k (g x) he))
      have hNk : 1 / ((k : ℝ) + 1) < δ := by
        have h := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      exact hlt.trans hNk
    have hv := hδv hl
    rw [pull_one, dist_eq_norm] at hv
    exact hv.le
  rw [dist_eq_norm]
  exact (average_error μ r hpos hr v hnear).trans_lt (by linarith)

end Limit

/-- With product area, the normalized rotation averages preserve both closed graphs. -/
theorem exists_area_averages (𝕜 ι : Type) [RCLike 𝕜] [Fintype ι] (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : ∀ p, ℕ → FormSp 𝕜 (area ι n) p →L[𝕜] FormSp 𝕜 (area ι n) p,
      (∀ p k v, ∃ a : Smooth 𝕜 ι n p, M p k v = cls (area ι n) a.val) ∧
      (∀ p v, Tendsto (fun k => M p k v) atTop (𝓝 v)) ∧
      ∀ (p : ℕ) (w : ι → ℝ) (v : FormSp 𝕜 (area ι n) p) (t : FormSp 𝕜 (area ι n) (p + 1)),
        (WithLp.toLp 2 (v, t) ∈ extGraph 𝕜 (area ι n) w p →
          ∀ k, WithLp.toLp 2 (M p k v, M (p + 1) k t) ∈ extGraph 𝕜 (area ι n) w p) ∧
        (GraphAdjoint (extGraph 𝕜 (area ι n) w p) t v →
          ∀ k, GraphAdjoint (extGraph 𝕜 (area ι n) w p) (M (p + 1) k t) (M p k v)) := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsFiniteMeasure (area ι n) := by rw [area_eq]; unfold productUnif; infer_instance
  obtain ⟨μ, hμ, hh, hright, hkernel⟩ := RotationGroup.proof n
  have hcut (k : ℕ) := hkernel (1 / ((k : ℝ) + 1)) (by positivity)
  choose ρ hs hpos hsupp hi hnorm using hcut
  let r k := kernel (ι := ι) (ρ k) (hs k).continuous
  let M (p k : ℕ) : AreaForm 𝕜 ι n p →L[𝕜] AreaForm 𝕜 ι n p :=
    average (Measure.pi fun _ : ι => μ) (r k)
  refine ⟨M, fun p k v => average_smooth μ hn (ρ k) (hs k) v,
    fun p v => average_tendsto μ ρ (fun k => (hs k).continuous) hpos hnorm hsupp v, ?_⟩
  intro p w v t
  exact ⟨fun h k => average_graph _ _ w h, fun h k => average_adjoint _ _ w h⟩

end
end SigmaModel.Bg.FormSmoothing
