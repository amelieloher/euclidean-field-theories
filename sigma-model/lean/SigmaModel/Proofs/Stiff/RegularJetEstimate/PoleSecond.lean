module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# `RegularJetEstimate`: smoothness and the second derivative in the pole chart

P2:L2591, L2736. A normalized extension is smooth at the constant field as soon as it is smooth
in the pole chart, and its radial derivative vanishes, so the Hessian at alignment in the chart
is the ambient Hessian in tangent directions.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.RegularJetEstimate

variable {d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
/-- A normalized extension does not see positive rescalings of the single sites. -/
theorem normalizedExtension_smul {n : ℕ} {E : Type*} [Zero E] (Φ : Config Y n → E)
    (c : Y → ℝ) (hc : ∀ y, 0 < c y) (w : Y → Amb n) :
    normalizedExtension Φ (fun y => c y • w y) = normalizedExtension Φ w := by
  unfold normalizedExtension
  by_cases h : ∀ y, w y ≠ 0
  · have h' : ∀ y, c y • w y ≠ 0 := fun y => smul_ne_zero (hc y).ne' (h y)
    rw [dite_eq_left h, dite_eq_left h']
    congr 1
    funext y
    refine Subtype.ext ?_
    change hat (c y • w y) = hat (w y)
    rw [hat, hat, norm_smul, Real.norm_of_nonneg (hc y).le, smul_smul, mul_inv,
      mul_right_comm, inv_mul_cancel₀ (hc y).ne', one_mul]
  · have h' : ¬ ∀ y, c y • w y ≠ 0 := fun h' =>
      h fun y hy => h' y (by rw [hy, smul_zero])
    rw [dite_eq_right h, dite_eq_right h']

/-- The tangential part of a vector at the pole. -/
@[expose] noncomputable def polePart (d : ℕ) : Amb (d+1) →L[ℝ] Amb d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun k => u k.succ
      map_add' := fun u v => by ext; simp
      map_smul' := fun c u => by ext; simp }

@[simp] theorem polePart_apply (u : Amb (d+1)) (k : Fin d) : polePart d u k = u k.succ := rfl

theorem driftChart_polePart {v : Amb (d+1)} (hv : ‖v‖ = 1) (h0 : 0 < v 0) :
    driftChart (polePart d v) = v := by
  have hs : v 0 ^ 2 + ‖polePart d v‖^2 = 1 := by
    have h : ‖v‖^2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [polePart_apply, Real.norm_eq_abs, sq_abs] using h
  have hr : Real.sqrt (1 - ‖polePart d v‖^2) = v 0 := by
    rw [show 1 - ‖polePart d v‖^2 = v 0 ^ 2 by linarith, Real.sqrt_sq h0.le]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [driftChart] using hr
  · simp [driftChart]

omit [DecidableEq Y] in
/-- Smoothness in the pole chart gives smoothness at the constant field. -/
theorem contDiffAt_of_chart (Φ : Config Y (d+1) → ℝ)
    (h : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u : Y → Amb d => normalizedExtension Φ (chartField u)) 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ) (fun _ : Y => (poleSpin d : Amb (d+1))) := by
  set x0 : Y → Amb (d+1) := fun _ => (poleSpin d : Amb (d+1)) with hx0
  let u : (Y → Amb (d+1)) → Y → Amb d := fun w y => ‖w y‖⁻¹ • polePart d (w y)
  have he : ‖(poleSpin d : Amb (d+1))‖ = 1 := by simp [poleSpin]
  have hne : (poleSpin d : Amb (d+1)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) u x0 := by
    refine contDiffAt_pi.mpr fun y => ?_
    have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Y → Amb (d+1) => w y) x0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb (d+1)) y).contDiff.contDiffAt
    exact ((hy.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
      ((polePart d).contDiff.contDiffAt.comp x0 hy)
  have hu0 : u x0 = 0 := by
    funext y
    have hp : polePart d (poleSpin d : Amb (d+1)) = 0 := by
      ext k
      simp [poleSpin]
    simp [u, x0, hp]
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => normalizedExtension Φ (chartField (u w))) x0 := by
    rw [← hu0] at h
    exact h.comp x0 hu
  refine hcomp.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ w in 𝓝 x0, ∀ y, 0 < w y 0 := by
    refine Filter.eventually_all.mpr fun y => ?_
    have hc : Continuous fun w : Y → Amb (d+1) => w y 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_apply y)
    refine (isOpen_lt continuous_const hc).mem_nhds ?_
    simp [x0, poleSpin]
  filter_upwards [hpos] with w hw
  have hw0 : ∀ y, w y ≠ 0 := fun y h0 => by
    have h1 := hw y
    rw [h0] at h1
    simp at h1
  have hchart : chartField (u w) = fun y => ‖w y‖⁻¹ • w y := by
    funext y
    have hn : 0 < ‖w y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hw0 y))
    change driftChart (‖w y‖⁻¹ • polePart d (w y)) = _
    rw [← map_smul]
    refine driftChart_polePart ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hn.le,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 y))]
    · exact mul_pos hn (hw y)
  rw [hchart, normalizedExtension_smul Φ (fun y => ‖w y‖⁻¹)
    (fun y => inv_pos.mpr (norm_pos_iff.mpr (hw0 y)))]

/-- The radial derivative at one site vanishes. -/
theorem fderiv_radial (Φ : Config Y (d+1) → ℝ)
    (h : DifferentiableAt ℝ (normalizedExtension Φ) (fun _ : Y => (poleSpin d : Amb (d+1))))
    (y0 : Y) :
    fderiv ℝ (normalizedExtension Φ) (fun _ : Y => (poleSpin d : Amb (d+1)))
      (Pi.single y0 (poleSpin d : Amb (d+1))) = 0 := by
  set x0 : Y → Amb (d+1) := fun _ => (poleSpin d : Amb (d+1)) with hx0
  set δ : Y → Amb (d+1) := Pi.single y0 (poleSpin d : Amb (d+1)) with hδ
  have hline : HasDerivAt (fun t : ℝ => x0 + t • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x0
  have h1 : HasDerivAt (fun t : ℝ => normalizedExtension Φ (x0 + t • δ))
      (fderiv ℝ (normalizedExtension Φ) x0 δ) 0 := by
    have h0 : x0 + (0 : ℝ) • δ = x0 := by simp
    have hF : HasFDerivAt (normalizedExtension Φ) (fderiv ℝ (normalizedExtension Φ) x0)
        (x0 + (0 : ℝ) • δ) := by
      rw [h0]
      exact h.hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℝ) hline
  have h2 : (fun t : ℝ => normalizedExtension Φ (x0 + t • δ)) =ᶠ[𝓝 0]
      fun _ => normalizedExtension Φ x0 := by
    have ht : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := eventually_gt_nhds (by norm_num)
    filter_upwards [ht] with t ht
    have hx : x0 + t • δ = fun y => (if y = y0 then 1 + t else 1) • x0 y := by
      funext y
      by_cases hy : y = y0
      · subst hy
        simp [δ, x0, add_smul]
      · simp [δ, hy]
    rw [hx]
    refine normalizedExtension_smul Φ _ (fun y => ?_) x0
    split <;> linarith
  exact h1.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h2)

theorem fderiv_driftChart_zero (v : Amb d) :
    iteratedFDeriv ℝ 1 (driftChart (d := d)) 0 (fun _ => v) = poleEmbed d v := by
  have hs : HasFDerivAt (fun u : Amb d => Real.sqrt (1 - ‖u‖^2)) (0 : Amb d →L[ℝ] ℝ) 0 := by
    have h := (((hasStrictFDerivAt_norm_sq (0 : Amb d)).hasFDerivAt).const_sub 1).sqrt
      (by simp)
    simpa using h
  have h : HasFDerivAt (driftChart (d := d)) (poleEmbed d).toContinuousLinearMap 0 := by
    rw [show driftChart (d := d) = fun u => Real.sqrt (1 - ‖u‖^2) • (poleSpin d : Amb (d+1)) +
      poleEmbed d u from funext driftChart_eq]
    have h2 := (hs.smul_const (poleSpin d : Amb (d+1))).add
      (poleEmbed d).toContinuousLinearMap.hasFDerivAt
    refine h2.congr_fderiv ?_
    ext1 u
    simp
  rw [iteratedFDeriv_one_apply, h.fderiv]
  rfl

/-- The second derivative of the chart is radial. -/
theorem iteratedFDeriv_two_driftChart (m : Fin 2 → Amb d) :
    ∃ t : ℝ, iteratedFDeriv ℝ 2 (driftChart (d := d)) 0 m = t • (poleSpin d : Amb (d+1)) := by
  set e : Amb (d+1) := (poleSpin d : Amb (d+1)) with he
  let π : Amb (d+1) →L[ℝ] Amb (d+1) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ e).smulRight e
  have hπ : (π ∘ driftChart (d := d)) = (π.comp (poleEmbed d).toContinuousLinearMap) := by
    funext u
    have he1 : π e = 0 := by
      have h1 : ‖e‖ = 1 := by simp [e, poleSpin]
      simp [π, h1]
    change π (driftChart u) = π (poleEmbed d u)
    rw [driftChart_eq, ← he, map_add, map_smul, he1, smul_zero, zero_add]
  have hι : (π.comp (poleEmbed d).toContinuousLinearMap) =
      (poleEmbed d).toContinuousLinearMap := by
    ext1 u
    have h0 : inner ℝ e (poleEmbed d u) = 0 := by
      simp [e, poleSpin, EuclideanSpace.inner_single_left]
    simp [π, h0]
  have h1 := π.iteratedFDeriv_comp_left (i := 2) (n := (⊤ : ℕ∞))
    (contDiffAt_driftChart (d := d) (u := 0) (by simp)) (WithTop.coe_le_coe.mpr le_top)
  rw [hπ, hι] at h1
  have h2 : iteratedFDeriv ℝ 2 ((poleEmbed d).toContinuousLinearMap) (0 : Amb d) m = 0 := by
    rw [iteratedFDeriv_two_apply]
    have h3 : fderiv ℝ ((poleEmbed d).toContinuousLinearMap) =
        fun _ : Amb d => (poleEmbed d).toContinuousLinearMap :=
      funext fun _ => ContinuousLinearMap.fderiv _
    rw [h3, fderiv_const_apply]
    rfl
  rw [h1] at h2
  have h4 : π (iteratedFDeriv ℝ 2 (driftChart (d := d)) 0 m) = 0 := h2
  refine ⟨inner ℝ e (iteratedFDeriv ℝ 2 (driftChart (d := d)) 0 m), ?_⟩
  exact sub_eq_zero.mp h4

/-- At alignment the Hessian in the pole chart is the ambient Hessian in tangent directions. -/
theorem poleJet_two (Φ : Config Y (d+1) → ℝ)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ) (fun _ : Y => (poleSpin d : Amb (d+1))))
    (y z : Y) (v w : Amb d) :
    poleJet Φ ![y, z] ![v, w] =
      jet Φ (fun _ => poleSpin d) ![y, z] ![poleEmbed d v, poleEmbed d w] := by
  set x0 : Y → Amb (d+1) := fun _ => (poleSpin d : Amb (d+1)) with hx0
  set f := normalizedExtension Φ with hf
  set c := chartField (Y := Y) (d := d) with hc
  set a : Y → Amb d := Pi.single y v with ha
  set b : Y → Amb d := Pi.single z w with hb
  have hc0 : c 0 = x0 := chartField_zero
  have hcs : ContDiffAt ℝ (⊤ : ℕ∞) c 0 := contDiffAt_chartField
  have hfc : ContDiffAt ℝ (⊤ : ℕ∞) f (c 0) := by rw [hc0]; exact h
  have h2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) (c 0) := (hfc.of_le h2).fderiv_right (by norm_num)
  have hdc : ContDiffAt ℝ 1 (fderiv ℝ c) 0 := (hcs.of_le h2).fderiv_right (by norm_num)
  have h1 : HasFDerivAt (fun u => (fderiv ℝ f (c u)).comp (fderiv ℝ c u))
      ((ContinuousLinearMap.compL ℝ (Y → Amb d) (Y → Amb (d+1)) ℝ (fderiv ℝ f (c 0))).comp
          (fderiv ℝ (fderiv ℝ c) 0) +
        ((ContinuousLinearMap.compL ℝ (Y → Amb d) (Y → Amb (d+1)) ℝ).flip
            (fderiv ℝ c 0)).comp ((fderiv ℝ (fderiv ℝ f) (c 0)).comp (fderiv ℝ c 0))) 0 := by
    refine HasFDerivAt.clm_comp ?_ (hdc.differentiableAt one_ne_zero).hasFDerivAt
    exact HasFDerivAt.comp (0 : Y → Amb d) (hdf.differentiableAt one_ne_zero).hasFDerivAt
      (hcs.differentiableAt (by simp)).hasFDerivAt
  have hev : fderiv ℝ (f ∘ c) =ᶠ[𝓝 0] fun u => (fderiv ℝ f (c u)).comp (fderiv ℝ c u) := by
    have e1 : ∀ᶠ u in 𝓝 (0 : Y → Amb d), ContDiffAt ℝ 1 c u :=
      (hcs.of_le h1top).eventually (by simp)
    have e2 : ∀ᶠ u in 𝓝 (0 : Y → Amb d), ContDiffAt ℝ 1 f (c u) :=
      hcs.continuousAt.eventually ((hfc.of_le h1top).eventually (by simp))
    filter_upwards [e1, e2] with u hu hfu
    exact fderiv_comp u (hfu.differentiableAt one_ne_zero) (hu.differentiableAt one_ne_zero)
  have hD : poleJet Φ ![y, z] ![v, w] =
      fderiv ℝ f (c 0) (fderiv ℝ (fderiv ℝ c) 0 a b) +
        fderiv ℝ (fderiv ℝ f) (c 0) (fderiv ℝ c 0 a) (fderiv ℝ c 0 b) := by
    have hval : poleJet Φ ![y, z] ![v, w] =
        iteratedFDeriv ℝ 2 (f ∘ c) 0 (fun i => Pi.single (![y, z] i) (![v, w] i)) := rfl
    rw [hval, iteratedFDeriv_two_apply, hev.fderiv_eq, h1.fderiv]
    rfl
  have hDc : ∀ (y : Y) (v : Amb d),
      fderiv ℝ c 0 (Pi.single y v) = Pi.single y (poleEmbed d v) := by
    intro y v
    have hk := iteratedFDeriv_chartField_single (d := d) 1 y (fun _ => y) (fun _ => v)
      (fun _ => rfl) one_pos
    rw [iteratedFDeriv_one_apply, fderiv_driftChart_zero] at hk
    exact hk
  have hD2 : fderiv ℝ f (c 0) (fderiv ℝ (fderiv ℝ c) 0 a b) = 0 := by
    have he : fderiv ℝ (fderiv ℝ c) 0 a b =
        iteratedFDeriv ℝ 2 c 0 (fun i => Pi.single (![y, z] i) (![v, w] i)) := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [he]
    by_cases hyz : y = z
    · have hs : ∀ i, ![y, z] i = y := fun i => by
        fin_cases i <;> simp [hyz]
      obtain ⟨t, ht⟩ := iteratedFDeriv_two_driftChart (d := d) ![v, w]
      rw [iteratedFDeriv_chartField_single 2 y ![y, z] ![v, w] hs two_pos, ht,
        Pi.single_smul, map_smul, hc0, fderiv_radial Φ (h.differentiableAt (by simp)), smul_zero]
    · rw [iteratedFDeriv_chartField_mixed 2 ![y, z] ![v, w] 0 1 (by simpa using hyz), map_zero]
  rw [hD, hD2, zero_add, hDc, hDc, hc0]
  have hj : jet Φ (fun _ => poleSpin d) ![y, z] ![poleEmbed d v, poleEmbed d w] =
      iteratedFDeriv ℝ 2 f x0
        (fun i => Pi.single (![y, z] i) (![poleEmbed d v, poleEmbed d w] i)) := rfl
  rw [hj, iteratedFDeriv_two_apply]
  rfl

end SigmaModel.RegularJetEstimate
