module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Drift.JetDefects.Coordinates
import SigmaModel.Proofs.Stiff.RatioEstimate.Retraction

/-!
# Pole jets, for `ReferenceRatioEstimate`

P2:L2999. The second pole jet of an energy is its ambient jet at the aligned pole, so a scalar
Hessian is read exactly, without any smoothness assumption. Translations pass to the pole jets.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff Filter
open scoped Topology

namespace SigmaModel.ReferenceRatioEstimate

variable {d : ℕ} {X : Type}

/-- The tangent directions at the first coordinate pole. -/
private noncomputable def tangentEmbed (d : ℕ) : Amb d →L[ℝ] Amb (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Fin.cons 0 fun j => u j)
      map_add' := fun u v => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c u => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

/-- The first coordinate pole. -/
private noncomputable def poleSpin (d : ℕ) : Sph (d + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem embed_zero (u : Amb d) : tangentEmbed d u 0 = 0 := rfl

private theorem embed_succ (u : Amb d) (j : Fin d) : tangentEmbed d u j.succ = u j := by
  change (Fin.cons 0 (fun j => u j) : Fin (d + 1) → ℝ) j.succ = u j
  simp

private theorem inner_embed (u v : Amb d) :
    inner ℝ (tangentEmbed d u) (tangentEmbed d v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, embed_zero, embed_succ, inner_zero_left,
    zero_add]

private theorem inner_pole_embed (u : Amb d) :
    inner ℝ (poleSpin d : Amb (d + 1)) (tangentEmbed d u) = 0 := by
  change inner ℝ (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) (tangentEmbed d u) = 0
  rw [EuclideanSpace.inner_single_left, embed_zero, mul_zero]

private theorem norm_pole : ‖(poleSpin d : Amb (d + 1))‖ = 1 := by simp [poleSpin]

private theorem chart_eq (u : Amb d) :
    driftChart u = Real.sqrt (1 - ‖u‖ ^ 2) • (poleSpin d : Amb (d + 1)) + tangentEmbed d u := by
  ext i
  change (Fin.cons (Real.sqrt (1 - ‖u‖ ^ 2)) (fun j => u j) : Fin (d + 1) → ℝ) i =
    Real.sqrt (1 - ‖u‖ ^ 2) * (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) i +
      tangentEmbed d u i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embed_zero]
  · simp [embed_succ, Fin.succ_ne_zero]

private theorem norm_chart {u : Amb d} (hu : ‖u‖ ≤ 1) : ‖driftChart u‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h : ‖driftChart u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    change ‖Real.sqrt (1 - ‖u‖ ^ 2)‖ ^ 2 + ∑ j, ‖u j‖ ^ 2 = 1
    rw [← EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

private theorem continuous_chart : Continuous (driftChart (d := d)) := by
  have h : driftChart (d := d) = fun u =>
      Real.sqrt (1 - ‖u‖ ^ 2) • (poleSpin d : Amb (d + 1)) + tangentEmbed d u :=
    funext chart_eq
  rw [h]
  fun_prop

private theorem chart_zero : driftChart (0 : Amb d) = (poleSpin d : Amb (d + 1)) := by
  rw [chart_eq]
  simp

/-! ### The inverse of the graph chart -/

/-- The tangential part of an ambient vector. -/
private noncomputable def tangentPart (d : ℕ) : Amb (d + 1) →L[ℝ] Amb d :=
  (tangentEmbed d).adjoint

private theorem tangentPart_chart (u : Amb d) : tangentPart d (driftChart u) = u := by
  refine ext_inner_right ℝ fun v => ?_
  rw [tangentPart, ContinuousLinearMap.adjoint_inner_left, chart_eq, inner_add_left,
    real_inner_smul_left, inner_pole_embed, mul_zero, zero_add, inner_embed]

private theorem tangentPart_apply (v : Amb (d + 1)) (j : Fin d) :
    tangentPart d v j = v j.succ := by
  have h : inner ℝ (tangentPart d v) (EuclideanSpace.single j 1) = v j.succ := by
    rw [tangentPart, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
      Fin.sum_univ_succ, embed_zero, inner_zero_right, zero_add]
    simp only [embed_succ, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [← h, EuclideanSpace.inner_single_right]
  simp

private theorem pole_decomposition (v : Amb (d + 1)) :
    v = inner ℝ (poleSpin d : Amb (d + 1)) v • (poleSpin d : Amb (d + 1)) +
      tangentEmbed d (tangentPart d v) := by
  have he : inner ℝ (poleSpin d : Amb (d + 1)) v = v 0 := by
    change inner ℝ (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) v = v 0
    rw [EuclideanSpace.inner_single_left]
    simp
  ext i
  change v i = inner ℝ (poleSpin d : Amb (d + 1)) v *
    (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) i + tangentEmbed d (tangentPart d v) i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embed_zero, he]
  · simp [embed_succ, Fin.succ_ne_zero, tangentPart_apply]

/-- On the half space of the pole the chart inverts the normalized tangential part. -/
private theorem chart_normalize {v : Amb (d + 1)}
    (h0 : 0 < inner ℝ (poleSpin d : Amb (d + 1)) v) :
    driftChart (‖v‖⁻¹ • tangentPart d v) = ‖v‖⁻¹ • v ∧ ‖‖v‖⁻¹ • tangentPart d v‖ < 1 := by
  have hn : 0 < ‖v‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h, inner_zero_right] at h0
    exact lt_irrefl _ h0
  have hsq : ‖v‖ ^ 2 =
      inner ℝ (poleSpin d : Amb (d + 1)) v ^ 2 + ‖tangentPart d v‖ ^ 2 := by
    have h1 : inner ℝ (inner ℝ (poleSpin d : Amb (d + 1)) v • (poleSpin d : Amb (d + 1)))
        (tangentEmbed d (tangentPart d v)) = 0 := by
      rw [real_inner_smul_left, inner_pole_embed, mul_zero]
    have h2 : ‖tangentEmbed d (tangentPart d v)‖ = ‖tangentPart d v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_embed]
    conv_lhs => rw [pole_decomposition v]
    rw [norm_add_sq_real, h1, h2, norm_smul, norm_pole, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hπ : ‖‖v‖⁻¹ • tangentPart d v‖ = ‖tangentPart d v‖ / ‖v‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have hlt : ‖‖v‖⁻¹ • tangentPart d v‖ < 1 := by
    rw [hπ, div_lt_one hn]
    refine (sq_lt_sq₀ (norm_nonneg _) hn.le).1 ?_
    nlinarith
  refine ⟨?_, hlt⟩
  have hs : Real.sqrt (1 - ‖‖v‖⁻¹ • tangentPart d v‖ ^ 2) =
      ‖v‖⁻¹ * inner ℝ (poleSpin d : Amb (d + 1)) v := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith [norm_nonneg (‖v‖⁻¹ • tangentPart d v)])
      (mul_nonneg (inv_nonneg.2 hn.le) h0.le), hπ]
    field_simp
    linarith
  rw [chart_eq, hs, map_smul, ← smul_smul, ← smul_add, ← pole_decomposition v]

/-! ### The chart on fields -/

private noncomputable def chartField (u : X → Amb d) : X → Amb (d + 1) :=
  fun x => driftChart (u x)

private noncomputable def retractField (d : ℕ) (z : X → Amb (d + 1)) : X → Amb d :=
  fun x => ‖z x‖⁻¹ • tangentPart d (z x)

private theorem retract_chartField {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) :
    retractField d (chartField u) = u := by
  funext x
  change ‖driftChart (u x)‖⁻¹ • tangentPart d (driftChart (u x)) = u x
  rw [norm_chart (hu x).le, inv_one, one_smul, tangentPart_chart]

private theorem eventually_small [Finite X] :
    ∀ᶠ u in 𝓝 (0 : X → Amb d), ∀ x, ‖u x‖ < 1 := by
  refine eventually_all.2 fun x => ?_
  have h : Tendsto (fun u : X → Amb d => ‖u x‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_apply x).norm.tendsto (0 : X → Amb d))
  exact h.eventually_lt_const one_pos

private noncomputable def radialMap (d : ℕ) (X : Type) [Fintype X] :
    (X → ℝ) →L[ℝ] (X → Amb (d + 1)) :=
  ContinuousLinearMap.pi fun x =>
    (ContinuousLinearMap.proj x).smulRight (poleSpin d : Amb (d + 1))

private noncomputable def tangentField (d : ℕ) (X : Type) [Fintype X] :
    (X → Amb d) →L[ℝ] (X → Amb (d + 1)) :=
  ContinuousLinearMap.pi fun x => (tangentEmbed d).comp (ContinuousLinearMap.proj x)

private noncomputable def height (u : X → Amb d) : X → ℝ :=
  fun x => Real.sqrt (1 - ‖u x‖ ^ 2)

section Chain

variable [Fintype X]

private theorem chartField_eq (u : X → Amb d) :
    chartField u = radialMap d X (height u) + tangentField d X u :=
  funext fun x => chart_eq (u x)

private theorem contDiffAt_height {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) :
    ContDiffAt ℝ 2 (height (d := d)) u := by
  refine contDiffAt_pi.2 fun x => ?_
  have hx : (1 : ℝ) - ‖u x‖ ^ 2 ≠ 0 := by
    have := hu x
    nlinarith [norm_nonneg (u x)]
  exact (contDiffAt_const.sub ((contDiffAt_apply ℝ (Amb d) x u).norm_sq ℝ)).sqrt hx

private theorem contDiffAt_chartField {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) :
    ContDiffAt ℝ 2 (chartField (d := d)) u := by
  rw [show chartField (X := X) (d := d) =
    fun u => radialMap d X (height u) + tangentField d X u from funext chartField_eq]
  exact ((radialMap d X).contDiff.contDiffAt.comp u (contDiffAt_height hu)).add
    (tangentField d X).contDiff.contDiffAt

private theorem fderiv_chartField {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) :
    fderiv ℝ (chartField (d := d)) u =
      (radialMap d X).comp (fderiv ℝ height u) + tangentField d X := by
  rw [show chartField (X := X) (d := d) =
    fun u => radialMap d X (height u) + tangentField d X u from funext chartField_eq]
  exact (((radialMap d X).hasFDerivAt.comp u
    ((contDiffAt_height hu).differentiableAt two_ne_zero).hasFDerivAt).add
      (tangentField d X).hasFDerivAt).fderiv

private theorem fderiv_height_zero : fderiv ℝ (height (d := d) (X := X)) 0 = 0 := by
  have h0 := (contDiffAt_height (d := d) (X := X) (u := 0) (by simp)).differentiableAt
    two_ne_zero
  have h (x : X) : fderiv ℝ (fun u : X → Amb d => height u x) 0 = 0 := by
    refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun u => ?_)
    change Real.sqrt (1 - ‖u x‖ ^ 2) ≤ Real.sqrt (1 - ‖(0 : X → Amb d) x‖ ^ 2)
    refine Real.sqrt_le_sqrt ?_
    simp
  rw [show height (d := d) (X := X) = fun u x => height u x from rfl,
    fderiv_pi (differentiableAt_pi.1 h0)]
  refine ContinuousLinearMap.ext fun v => funext fun x => ?_
  change fderiv ℝ (fun u : X → Amb d => height u x) 0 v = 0
  rw [h x]
  rfl

private theorem fderiv_chartField_zero :
    fderiv ℝ (chartField (d := d) (X := X)) 0 = tangentField d X := by
  rw [fderiv_chartField (by simp), fderiv_height_zero, ContinuousLinearMap.comp_zero, zero_add]

/-- The second derivative of the chart at zero is radial. -/
private theorem fderiv_fderiv_chartField (u v : X → Amb d) :
    fderiv ℝ (fderiv ℝ (chartField (d := d))) 0 u v =
      radialMap d X (fderiv ℝ (fderiv ℝ height) 0 u v) := by
  have hσd : DifferentiableAt ℝ (fderiv ℝ (height (d := d) (X := X))) 0 :=
    ((contDiffAt_height (by simp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h : HasFDerivAt (fun u => (radialMap d X).comp (fderiv ℝ height u) + tangentField d X)
      ((ContinuousLinearMap.compL ℝ (X → Amb d) (X → ℝ) (X → Amb (d + 1))
        (radialMap d X)).comp (fderiv ℝ (fderiv ℝ height) 0)) 0 :=
    ((ContinuousLinearMap.compL ℝ (X → Amb d) (X → ℝ)
      (X → Amb (d + 1)) (radialMap d X)).hasFDerivAt.comp 0 hσd.hasFDerivAt).add_const _
  have hev : fderiv ℝ (chartField (d := d) (X := X)) =ᶠ[𝓝 0]
      fun u => (radialMap d X).comp (fderiv ℝ height u) + tangentField d X := by
    filter_upwards [eventually_small] with u hu using fderiv_chartField hu
  rw [hev.fderiv_eq, h.fderiv]
  rfl

/-- The second derivative in the graph chart at zero is the second derivative of a degree-zero
function at the aligned pole. No differentiability is needed. -/
private theorem second_chart (G : (X → Amb (d + 1)) → ℝ)
    (hG : ∀ (z : X → Amb (d + 1)) (c : X → ℝ), (∀ x, 0 < c x) → G (fun x => c x • z x) = G z)
    (a b : X → Amb d) :
    iteratedFDeriv ℝ 2 (fun u => G fun x => driftChart (u x)) 0 ![a, b] =
      iteratedFDeriv ℝ 2 G (fun _ => (poleSpin d : Amb (d + 1)))
        ![fun x => tangentEmbed d (a x), fun x => tangentEmbed d (b x)] := by
  obtain ⟨p, hp⟩ : ∃ p : X → Amb (d + 1), p = fun _ => (poleSpin d : Amb (d + 1)) := ⟨_, rfl⟩
  have hχ0 : chartField (d := d) (X := X) 0 = p := hp ▸ funext fun _ => chart_zero
  have hpos : ∀ᶠ y in 𝓝 p, ∀ x, 0 < inner ℝ (poleSpin d : Amb (d + 1)) (y x) := by
    refine eventually_all.2 fun x => ?_
    have h : Tendsto (fun y : X → Amb (d + 1) => inner ℝ (poleSpin d : Amb (d + 1)) (y x))
        (𝓝 p) (𝓝 (inner ℝ (poleSpin d : Amb (d + 1)) (p x))) :=
      ((continuous_const.inner (continuous_apply x)).tendsto p)
    refine h.eventually_const_lt ?_
    rw [hp]
    change 0 < inner ℝ (poleSpin d : Amb (d + 1)) (poleSpin d : Amb (d + 1))
    rw [real_inner_self_eq_norm_sq, norm_pole]
    norm_num
  have hne (y : X → Amb (d + 1))
      (hy : ∀ x, 0 < inner ℝ (poleSpin d : Amb (d + 1)) (y x)) (x : X) : y x ≠ 0 := by
    intro h
    have := hy x
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have hχπ (y : X → Amb (d + 1))
      (hy : ∀ x, 0 < inner ℝ (poleSpin d : Amb (d + 1)) (y x)) :
      chartField (retractField d y) = fun x => ‖y x‖⁻¹ • y x :=
    funext fun x => (chart_normalize (hy x)).1
  have hπ : ContDiffAt ℝ 2 (retractField d (X := X)) p := by
    refine contDiffAt_pi.2 fun x => ?_
    have h1 : ContDiffAt ℝ 2 (fun z : X → Amb (d + 1) => z x) p :=
      contDiffAt_apply ℝ (Amb (d + 1)) x p
    have hx := hne p hpos.self_of_nhds x
    exact ((h1.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul
      ((tangentPart d).contDiff.contDiffAt.comp p h1)
  have hGχ : ∀ᶠ y in 𝓝 p, G y = G (chartField (retractField d y)) := by
    filter_upwards [hpos] with y hy
    rw [hχπ y hy]
    exact (hG y _ fun x => inv_pos.2 (norm_pos_iff.2 (hne y hy x))).symm
  have hS : ∀ᶠ y in 𝓝 p, ∃ S : (X → Amb (d + 1)) →L[ℝ] (X → Amb (d + 1)),
      G ∘ S = G ∧ S (chartField (retractField d y)) = y := by
    filter_upwards [hpos] with y hy
    refine ⟨ContinuousLinearMap.pi fun x => ‖y x‖ • ContinuousLinearMap.proj x,
      funext fun z => ?_, funext fun x => ?_⟩
    · change G (fun x => ‖y x‖ • z x) = G z
      exact hG z (fun x => ‖y x‖) fun x => norm_pos_iff.2 (hne y hy x)
    change ‖y x‖ • chartField (retractField d y) x = y x
    rw [hχπ y hy]
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne y hy x)), one_smul]
  have hrad : fderiv ℝ G p (fderiv ℝ (fderiv ℝ (chartField (d := d))) 0 a b) = 0 := by
    rw [fderiv_fderiv_chartField]
    have e : radialMap d X (fderiv ℝ (fderiv ℝ height) 0 a b) =
        fun x => (fderiv ℝ (fderiv ℝ (height (d := d))) 0 a b) x • p x := by
      rw [hp]
      rfl
    rw [e]
    exact fderiv_radial_eq_zero G hG p _
  have key := fderiv_fderiv_retraction G chartField (retractField d) p hχ0
    (contDiffAt_chartField (by simp)) hπ
    (by filter_upwards [eventually_small] with u hu using retract_chartField hu) hGχ hS a b hrad
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, ← hp]
  rw [fderiv_chartField_zero] at key
  exact key

end Chain

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem extension_scale {n : ℕ} (U : Config X n → ℝ) (z : X → Amb n) (c : X → ℝ)
    (hc : ∀ x, 0 < c x) :
    normalizedExtension U (fun x => c x • z x) = normalizedExtension U z := by
  have h : (∀ x, c x • z x ≠ 0) ↔ ∀ x, z x ≠ 0 :=
    forall_congr' fun x => by simp [(hc x).ne']
  unfold normalizedExtension
  by_cases hz : ∀ x, z x ≠ 0
  · rw [dite_eq_left (h.2 hz), dite_eq_left hz]
    congr 1
    funext x
    refine Subtype.ext ?_
    change ‖c x • z x‖⁻¹ • c x • z x = ‖z x‖⁻¹ • z x
    rw [norm_smul, Real.norm_of_nonneg (hc x).le, smul_smul, mul_inv, mul_comm (c x)⁻¹,
      mul_assoc, inv_mul_cancel₀ (hc x).ne', mul_one]
  · rw [dite_eq_right (mt h.1 hz), dite_eq_right hz]

/-- A scalar Hessian is read exactly by the second pole jet. -/
theorem poleJet_hessian {U : Config X (d + 1) → ℝ} {K : Matrix X X ℝ}
    (hK : IsScalarHessian U K) (I : Fin 2 → X) (w : Fin 2 → Amb d) :
    poleJet U I w = K (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
  have hmem (v : Amb d) : tangentEmbed d v ∈ Bg.SpinTangent (poleSpin d) := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_pole_embed v
  have h := second_chart (normalizedExtension U) (extension_scale U)
    (Pi.single (I 0) (w 0)) (Pi.single (I 1) (w 1))
  have hsingle (x : X) (v : Amb d) :
      (fun y => tangentEmbed d ((Pi.single x v : X → Amb d) y)) =
        Pi.single x (tangentEmbed d v) :=
    funext fun y => Pi.apply_single (fun _ => tangentEmbed d) (fun _ => map_zero _) x v y
  have hw : (fun i => Pi.single (I i) (w i) : Fin 2 → X → Amb d) =
      ![Pi.single (I 0) (w 0), Pi.single (I 1) (w 1)] := by
    funext i
    fin_cases i <;> rfl
  unfold poleJet driftDerivative
  rw [hw, h, hsingle, hsingle]
  have hj := hK (poleSpin d) (I 0) (I 1) ⟨_, hmem (w 0)⟩ ⟨_, hmem (w 1)⟩
  unfold jet at hj
  have hv : (fun j : Fin 2 => Pi.single (![I 0, I 1] j)
      (![tangentEmbed d (w 0), tangentEmbed d (w 1)] j) : Fin 2 → X → Amb (d + 1)) =
      ![Pi.single (I 0) (tangentEmbed d (w 0)), Pi.single (I 1) (tangentEmbed d (w 1))] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at hj
  rw [← inner_embed (w 0) (w 1)]
  exact hj

/-- Pole jets are homogeneous in the energy. -/
theorem poleJet_const_mul (U : Config X (d + 1) → ℝ) {θ : ℝ} (hθ : θ ≠ 0) {m : ℕ}
    (I : Fin m → X) (w : Fin m → Amb d) :
    poleJet (fun V => θ * U V) I w = θ * poleJet U I w := by
  let g : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 θ hθ)
  have hg (t : ℝ) : g t = θ * t := by
    change t * θ = θ * t
    exact mul_comm _ _
  have h : (fun u : X → Amb d =>
      normalizedExtension (fun V => θ * U V) (fun x => driftChart (u x))) =
      g ∘ fun u => normalizedExtension U (fun x => driftChart (u x)) := by
    funext u
    rw [Function.comp_apply, hg]
    unfold normalizedExtension
    split_ifs
    · rfl
    · exact (mul_zero θ).symm
  unfold poleJet driftDerivative
  rw [h, g.iteratedFDeriv_comp_left]
  exact hg _

/-- Translations of an energy on the chart pass to its pole jets. -/
theorem poleJet_translate {R : ℕ} [NeZero R] {τ : ℝ} (hτ : 0 < τ)
    {U : Config (Site R R) (d + 1) → ℝ}
    (hU : ∀ a, ∀ q ∈ chart τ, U (fun x => q (x + a)) = U q) {m : ℕ} (a : Site R R)
    (I : Fin m → Site R R) (w : Fin m → Amb d) :
    poleJet U (fun k => a + I k) w = poleJet U I w := by
  let F : (Site R R → Amb d) → ℝ :=
    fun u => normalizedExtension U (fun x => driftChart (u x))
  let S : (Site R R → Amb d) ≃L[ℝ] (Site R R → Amb d) :=
    (LinearEquiv.funCongrLeft ℝ (Amb d) (Equiv.addRight a)).toContinuousLinearEquiv
  have hS (u : Site R R → Amb d) (x : Site R R) : S u x = u (x + a) := rfl
  have hbond : ∀ᶠ u in 𝓝 (0 : Site R R → Amb d), ∀ e : Bond R,
      ‖driftChart (u e.1) - driftChart (u e.tip)‖ < τ := by
    refine eventually_all.2 fun e => ?_
    have h : Continuous fun u : Site R R → Amb d =>
        ‖driftChart (u e.1) - driftChart (u e.tip)‖ :=
      ((continuous_chart.comp
        (continuous_apply e.1 : Continuous fun u : Site R R → Amb d => u e.1)).sub
      (continuous_chart.comp
        (continuous_apply e.tip : Continuous fun u : Site R R → Amb d => u e.tip))).norm
    have h0 := h.tendsto 0
    simp only [Pi.zero_apply, sub_self, norm_zero] at h0
    exact h0.eventually_lt_const hτ
  have hFS : F ∘ S =ᶠ[𝓝 0] F := by
    filter_upwards [eventually_small, hbond] with u hu hb
    have hn (x : Site R R) : ‖driftChart (u x)‖ = 1 := norm_chart (hu x).le
    let q : Config (Site R R) (d + 1) := fun x =>
      ⟨driftChart (u x), mem_sphere_zero_iff_norm.2 (hn x)⟩
    have hF (v : Site R R → Amb d) (r : Config (Site R R) (d + 1))
        (hr : ∀ x, (r x : Amb (d + 1)) = driftChart (v x)) : F v = U r := by
      have h0 (x : Site R R) : driftChart (v x) ≠ 0 := by
        rw [← hr, ← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 (r x).2]
        exact one_ne_zero
      change normalizedExtension U (fun x => driftChart (v x)) = U r
      unfold normalizedExtension
      rw [dite_eq_left h0]
      congr 1
      funext x
      refine Subtype.ext ?_
      change ‖driftChart (v x)‖⁻¹ • driftChart (v x) = (r x : Amb (d + 1))
      rw [← hr, mem_sphere_zero_iff_norm.1 (r x).2, inv_one, one_smul]
    rw [Function.comp_apply, hF (S u) (fun x => q (x + a)) (fun x => by rw [hS]),
      hF u q (fun _ => rfl)]
    exact hU a q hb
  have hsingle (k : Fin m) : S (Pi.single (a + I k) (w k)) = Pi.single (I k) (w k) := by
    funext x
    rw [hS]
    by_cases h : x = I k
    · subst h
      rw [add_comm, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      exact fun h' => h (add_right_cancel (h'.trans (add_comm _ _)))
  have h1 : iteratedFDeriv ℝ m (F ∘ S) 0 =
      (iteratedFDeriv ℝ m F 0).compContinuousLinearMap
        fun _ => (S : (Site R R → Amb d) →L[ℝ] (Site R R → Amb d)) := by
    have h := S.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ
      (x := 0) (Set.mem_univ _) m
    rwa [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
      map_zero] at h
  have h2 := (hFS.iteratedFDeriv ℝ m).self_of_nhds
  rw [h1] at h2
  have h3 := DFunLike.congr_fun h2 (fun k => Pi.single (a + I k) (w k))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
  unfold poleJet driftDerivative
  change iteratedFDeriv ℝ m F 0 (fun k => Pi.single (a + I k) (w k)) =
    iteratedFDeriv ℝ m F 0 (fun k => Pi.single (I k) (w k))
  rw [← h3]
  exact congrArg _ (funext fun k => hsingle k)

end SigmaModel.ReferenceRatioEstimate
