module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Statements.Prob.Sphere

/-! u.cpt.triangular-maps (P2:L1722, L1787, L1839–1845). Radial Jacobian bridge. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

variable {X : Type*} [Fintype X] {n : ℕ}

omit [Fintype X] in
theorem ambient_mem_chart (q : Config X n) :
    Bg.ambientConfig q ∈ ambientChart (Set.univ : Set (Config X n)) :=
  ⟨fun x h => by
    have h1 := norm_eq_of_mem_sphere (q x)
    have h2 : (q x : Amb n) = 0 := h
    rw [h2] at h1
    simp at h1, trivial⟩

theorem isOpen_chart : IsOpen (ambientChart (Set.univ : Set (Config X n))) := by
  have : ambientChart (Set.univ : Set (Config X n)) = ⋂ x, {v | v x ≠ 0} := by
    ext v
    simp [ambientChart]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

omit [Fintype X] in
theorem radialMap_scale (F : Config X n → Config X n) (q : Config X n) (a : X → ℝ)
    (ha : ∀ x, 0 < a x) :
    radialMap F (fun x => a x • (q x : Amb n)) = fun x => a x • (F q x : Amb n) := by
  have hn : ∀ x, ‖(q x : Amb n)‖ = 1 := fun x => norm_eq_of_mem_sphere (q x)
  have hne : ∀ x, a x • (q x : Amb n) ≠ 0 := fun x h => by
    have := congrArg norm h
    rw [norm_smul, hn, norm_zero, mul_one, Real.norm_eq_abs, abs_of_pos (ha x)] at this
    exact (ha x).ne' this
  have hq : (fun x => unitSpin (a x • (q x : Amb n)) (hne x)) = q := by
    funext x
    apply Subtype.ext
    change ‖a x • (q x : Amb n)‖⁻¹ • (a x • (q x : Amb n)) = q x
    rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos (ha x), mul_one, smul_smul,
      inv_mul_cancel₀ (ha x).ne', one_smul]
  funext x
  unfold radialMap normalizedExtension
  rw [dite_eq_left hne, hq, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (ha x)]

omit [Fintype X] in
theorem radialMap_ambient (F : Config X n → Config X n) (q : Config X n) :
    radialMap F (Bg.ambientConfig q) = Bg.ambientConfig (F q) := by
  have := radialMap_scale F q (fun _ => 1) fun _ => one_pos
  simp only [one_smul] at this
  exact this

theorem contDiffAt_radial {F : Config X n → Config X n}
    (h : ContDiffOn ℝ 1 (radialMap F) (ambientChart Set.univ)) (q : Config X n) :
    ContDiffAt ℝ 1 (radialMap F) (Bg.ambientConfig q) :=
  h.contDiffAt (isOpen_chart.mem_nhds (ambient_mem_chart q))

/-- The two Jacobians are equal. -/
theorem areaJac_eq {F : Config X n → Config X n}
    (h : ContDiffOn ℝ 1 (radialMap F) (ambientChart Set.univ)) (q : Config X n) :
    areaJac F q = probSphereJacobian F (radialMap F) q := by
  have hd : DifferentiableAt ℝ (radialMap F) (Bg.ambientConfig q) :=
    (contDiffAt_radial h q).differentiableAt (by norm_num)
  have hnormal : ∀ c : X → ℝ, fderiv ℝ (radialMap F) (Bg.ambientConfig q)
      (fun x => c x • (q x : Amb n)) = fun x => c x • (F q x : Amb n) := by
    intro c
    have h1 : HasDerivAt (fun t : ℝ => fun x => (1 + t * c x) • (q x : Amb n))
        (fun x => c x • (q x : Amb n)) 0 := by
      rw [hasDerivAt_pi]
      intro x
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (c x)).const_add 1).smul_const (q x : Amb n)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => fun x => (1 + t * c x) • (F q x : Amb n))
        (fun x => c x • (F q x : Amb n)) 0 := by
      rw [hasDerivAt_pi]
      intro x
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (c x)).const_add 1).smul_const (F q x : Amb n)
      simpa using this
    have h0 : (fun x => (1 + (0 : ℝ) * c x) • (q x : Amb n)) = Bg.ambientConfig q := by
      funext x
      simp [Bg.ambientConfig]
    have h3 : HasDerivAt (fun t : ℝ => radialMap F (fun x => (1 + t * c x) • (q x : Amb n)))
        (fderiv ℝ (radialMap F) (Bg.ambientConfig q) (fun x => c x • (q x : Amb n))) 0 := by
      have hf : HasFDerivAt (radialMap F) (fderiv ℝ (radialMap F) (Bg.ambientConfig q))
          ((fun t : ℝ => fun x => (1 + t * c x) • (q x : Amb n)) 0) := by
        simpa only [h0] using hd.hasFDerivAt
      exact hf.comp_hasDerivAt 0 h1
    refine h3.unique (h2.congr_of_eventuallyEq ?_)
    have hpos : ∀ᶠ t : ℝ in nhds 0, ∀ x, 0 < 1 + t * c x := by
      rw [Filter.eventually_all]
      intro x
      have : ContinuousAt (fun t : ℝ => 1 + t * c x) 0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by simp))
    filter_upwards [hpos] with t ht
    exact radialMap_scale F q _ ht
  unfold areaJac probSphereJacobian probExtendedJacobian
  dsimp only
  congr 2
  refine LinearMap.ext fun v => ?_
  have hv : v = (fun i => Bg.spinProj (Bg.ambientConfig q i) (v i)) +
      fun i => inner ℝ (Bg.ambientConfig q i) (v i) • (q i : Amb n) := by
    funext i
    simp [Bg.spinProj, Bg.ambientConfig]
  have := hnormal fun i => inner ℝ (Bg.ambientConfig q i) (v i)
  change fderiv ℝ (radialMap F) (Bg.ambientConfig q) v = _
  conv_lhs => rw [hv, map_add, this]
  rfl

theorem measurable_radialMap {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Config X n → Config X n}
    (h : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun a => radialMap (F a)) := by
  classical
  rw [measurable_pi_iff]
  intro x
  have hs : MeasurableSet {z : Ω × (X → Amb n) | ∀ y, z.2 y ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      ((measurable_pi_apply y).comp measurable_snd) (measurableSet_singleton 0).compl
  refine Measurable.smul ((measurable_pi_apply x).comp measurable_snd).norm ?_
  have hu : Measurable fun z : {z : Ω × (X → Amb n) | ∀ y, z.2 y ≠ 0} =>
      (z.1.1, fun y => unitSpin (z.1.2 y) (z.2 y)) := by
    refine (measurable_fst.comp measurable_subtype_coe).prodMk ?_
    rw [measurable_pi_iff]
    intro y
    refine Measurable.subtype_mk ?_
    have hy : Measurable fun z : {z : Ω × (X → Amb n) | ∀ y, z.2 y ≠ 0} => z.1.2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp measurable_subtype_coe)
    exact hy.norm.inv.smul hy
  have hf : Measurable fun z : {z : Ω × (X → Amb n) | ∀ y, z.2 y ≠ 0} =>
      ((F z.1.1 fun y => unitSpin (z.1.2 y) (z.2 y)) x : Amb n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp (h.comp hu))
  have hite := Measurable.dite hf (g := fun _ => (0 : Amb n)) measurable_const hs
  convert hite using 1
  funext z
  unfold normalizedExtension
  split_ifs <;> first | rfl | contradiction

theorem CompactMarkJacobian.proof_of (h : ProbSphereJacobianMeasurable.Stmt.{0, 0}) :
    CompactMarkJacobian.Stmt := by
  intro X Ω _ _ n _ F hF hs
  have h1 := h X Ω n F (fun a => radialMap (F a)) hF (measurable_radialMap hF)
    fun a q => contDiffAt_radial (hs a) q
  have h2 : (fun z : Ω × Config X n => areaJac (F z.1) z.2) =
      fun z => probSphereJacobian (F z.1) (radialMap (F z.1)) z.2 :=
    funext fun z => areaJac_eq (hs z.1) z.2
  rw [h2]
  exact h1

omit [Fintype X] in
theorem radialMap_inverse (F : Config X n ≃ Config X n) {v : X → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config X n))) :
    radialMap F.symm (radialMap F v) = v := by
  obtain ⟨hne, -⟩ := hv
  let q : Config X n := fun x => unitSpin (v x) (hne x)
  have hpos : ∀ x, 0 < ‖v x‖ := fun x => norm_pos_iff.mpr (hne x)
  have hvq : v = fun x => ‖v x‖ • (q x : Amb n) := by
    funext x
    change v x = ‖v x‖ • (‖v x‖⁻¹ • v x)
    rw [smul_smul, mul_inv_cancel₀ (hpos x).ne', one_smul]
  rw [hvq, radialMap_scale F q (fun x => ‖v x‖) hpos,
    radialMap_scale F.symm (F q) (fun x => ‖v x‖) hpos, Equiv.symm_apply_apply]

theorem jacobian_id (q : Config X n) {T : Config X n → Config X n}
    {F : (X → Amb n) → X → Amb n} (hT : T q = q)
    (hF : F =ᶠ[nhds (Bg.ambientConfig q)] id) : probSphereJacobian T F q = 1 := by
  unfold probSphereJacobian probExtendedJacobian
  rw [hF.fderiv_eq, fderiv_id, hT]
  dsimp only
  rw [show (LinearMap.det _ : ℝ) =
    LinearMap.det (LinearMap.id : (X → Amb n) →ₗ[ℝ] X → Amb n) from ?_]
  · simp
  · congr 1
    refine LinearMap.ext fun v => ?_
    funext i
    simp [Bg.spinProj]

theorem CompactAreaChange.proof_of (hsub : ProbSphereSubstitution.Stmt.{0, 0})
    (hchain : ProbSphereJacobianChain.Stmt.{0}) : CompactAreaChange.Stmt := by
  intro X _ n hn F hF hF' h1 h2
  have h := hsub X Unit n (by omega) (fun _ => F) (fun _ => F.symm)
    (fun _ => radialMap F) (fun _ => radialMap F.symm)
    (hF.comp measurable_snd) (hF'.comp measurable_snd)
    (measurable_radialMap (hF.comp measurable_snd))
    (measurable_radialMap (hF'.comp measurable_snd))
    (fun _ q => ⟨contDiffAt_radial h1 q, contDiffAt_radial h2 q⟩)
    (fun _ q => ⟨radialMap_ambient _ _, radialMap_ambient _ _⟩)
    (fun _ => ⟨F.left_inv, F.right_inv⟩)
  have h' := hsub X Unit n (by omega) (fun _ => F.symm) (fun _ => F)
    (fun _ => radialMap F.symm) (fun _ => radialMap F)
    (hF'.comp measurable_snd) (hF.comp measurable_snd)
    (measurable_radialMap (hF'.comp measurable_snd))
    (measurable_radialMap (hF.comp measurable_snd))
    (fun _ q => ⟨contDiffAt_radial h2 q, contDiffAt_radial h1 q⟩)
    (fun _ q => ⟨radialMap_ambient _ _, radialMap_ambient _ _⟩)
    (fun _ => ⟨F.symm.left_inv, F.symm.right_inv⟩)
  obtain ⟨m1, p1, e1⟩ := h
  obtain ⟨m2, p2, -⟩ := h'
  have m1' : Measurable (areaJac F.symm) := by
    have := m1.comp (measurable_const.prodMk measurable_id :
      Measurable fun q : Config X n => ((), q))
    rw [show areaJac F.symm = fun q => probSphereJacobian F.symm (radialMap F.symm) q from
      funext (areaJac_eq h2)]
    exact this
  have m2' : Measurable (areaJac F) := by
    have := m2.comp (measurable_const.prodMk measurable_id :
      Measurable fun q : Config X n => ((), q))
    rw [show areaJac F = fun q => probSphereJacobian F (radialMap F) q from
      funext (areaJac_eq h1)]
    exact this
  refine ⟨fun q => ⟨?_, ?_⟩, m2', m1', ?_⟩
  · rw [areaJac_eq h1]
    exact p2 () q
  · rw [areaJac_eq h1, areaJac_eq h2]
    have := hchain X n (by omega) F.symm F (radialMap F.symm) (radialMap F)
      (fun q => ⟨contDiffAt_radial h2 q, contDiffAt_radial h1 q⟩)
      (fun q => ⟨radialMap_ambient _ _, radialMap_ambient _ _⟩) q
    rw [← this]
    refine jacobian_id q (F.symm_apply_apply q) ?_
    filter_upwards [isOpen_chart.mem_nhds (ambient_mem_chart q)] with v hv
    exact radialMap_inverse F hv
  · rw [e1 ()]
    congr 1
    funext q
    rw [areaJac_eq h2]


end SigmaModel

