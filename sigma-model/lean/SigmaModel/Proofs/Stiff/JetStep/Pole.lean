module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Stiff.JetStep.Ward
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The pole chart of a compact energy

For `ReferenceJetStep` (P2:L3009–3017). The jets at a pole of an energy which is smooth,
symmetric and rotation invariant on a neighbourhood of alignment: evenness, the
infinitesimal common rotation, translation and argument symmetries, and the Hessian.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open Filter SigmaModel.DriftWard CompactLocalCentres SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable {s d : ℕ}

/-- The first coordinate pole. -/
@[expose] def poleSpin (d : ℕ) : Sph (d + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The chart energy at the pole. -/
@[expose] def poleEnergy {X : Type} (U : Config X (d + 1) → ℝ) (u : X → Amb d) : ℝ :=
  normalizedExtension U (fun x => driftChart (u x))

theorem poleJet_eq {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : Config X (d + 1) → ℝ) :
    (poleJet U : DriftTensor d X m) = driftDerivative (poleEnergy U) := rfl

private def transverseLinear (d : ℕ) : Amb d →ₗ[ℝ] Amb (d + 1) where
  toFun u := WithLp.toLp 2 (Fin.cons 0 fun j => u j)
  map_add' u v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The inclusion of the tangent space at the pole. -/
def transverse (d : ℕ) : Amb d →L[ℝ] Amb (d + 1) :=
  LinearMap.toContinuousLinearMap (transverseLinear d)

theorem transverse_apply (u : Amb d) :
    transverse d u = WithLp.toLp 2 (Fin.cons 0 fun j => u j) := by
  rw [transverse, LinearMap.coe_toContinuousLinearMap']
  rfl

theorem driftChart_eq (u : Amb d) :
    driftChart u = chartHeight u • (poleSpin d : Amb (d + 1)) + transverse d u := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [driftChart, chartHeight, poleSpin, transverse_apply]

theorem driftChart_zero : driftChart (0 : Amb d) = (poleSpin d : Amb (d + 1)) := by
  simp [driftChart_eq, chartHeight]

theorem inner_pole_transverse (u : Amb d) :
    inner ℝ (poleSpin d : Amb (d + 1)) (transverse d u) = 0 := by
  simp [poleSpin, transverse_apply, EuclideanSpace.inner_single_left]

theorem inner_transverse (u v : Amb d) :
    inner ℝ (transverse d u) (transverse d v) = inner ℝ u v := by
  simp [transverse_apply, PiLp.inner_apply, Fin.sum_univ_succ]

theorem norm_transverse (u : Amb d) : ‖transverse d u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_transverse, ← norm_eq_sqrt_real_inner]

theorem contDiffAt_driftChart {n : WithTop ℕ∞} {u : Amb d} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ n driftChart u := by
  rw [show (driftChart : Amb d → Amb (d + 1)) =
    fun u => chartHeight u • (poleSpin d : Amb (d + 1)) + transverse d u from
      funext driftChart_eq]
  exact ((chartHeight_smooth hu).smul contDiffAt_const).add (transverse d).contDiff.contDiffAt

section Field

variable {X : Type} [Fintype X]

theorem contDiffAt_chartField {n : WithTop ℕ∞} {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) :
    ContDiffAt ℝ n (fun (u : X → Amb d) x => driftChart (u x)) u := by
  refine contDiffAt_pi.2 fun x => ?_
  exact ContDiffAt.comp (g := driftChart) (f := fun v : X → Amb d => v x) u
    (contDiffAt_driftChart (hu x)) (contDiffAt_pi.1 contDiffAt_id x)

end Field

variable [NeZero s]

omit [NeZero s] in
theorem pole_mem_chart {τ : ℝ} (hτ : 0 < τ) :
    (fun _ : Site s s => poleSpin d) ∈ chart (n := d + 1) (R := s) τ := by
  intro e
  simpa [chord] using hτ

omit [NeZero s] in
theorem chartField_zero_mem {τ : ℝ} (hτ : 0 < τ) :
    (fun _ : Site s s => driftChart (0 : Amb d)) ∈
      ambientChart (chart (n := d + 1) (R := s) τ) := by
  have h := ambientChart_coe _ (fun _ : Site s s => poleSpin d) (pole_mem_chart hτ)
  simpa only [driftChart_zero] using h

theorem eventually_chartField {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ u : Site s s → Amb d in 𝓝 0, (∀ x, ‖u x‖ < 1) ∧
      (fun x => driftChart (u x)) ∈ ambientChart (chart (n := d + 1) (R := s) τ) := by
  have hc : ContinuousAt (fun (u : Site s s → Amb d) x => driftChart (u x)) 0 :=
    (contDiffAt_chartField (n := 0) fun _ => by simp).continuousAt
  have ho := isOpen_ambientChart (chart (n := d + 1) (R := s) τ) (isOpen_chart τ)
  exact eventually_small_field.and
    (hc.preimage_mem_nhds (ho.mem_nhds (chartField_zero_mem hτ)))

variable {τ : ℝ} {U : Config (Site s s) (d + 1) → ℝ}

theorem contDiffAt_extension
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    {v : Site s s → Amb (d + 1)} (hv : v ∈ ambientChart (chart τ)) (n : ℕ) :
    ContDiffAt ℝ n (normalizedExtension U) v :=
  (hU.contDiffAt ((isOpen_ambientChart _ (isOpen_chart τ)).mem_nhds hv)).of_le
    (WithTop.coe_le_coe.2 le_top)

theorem contDiffAt_poleEnergy (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ))) (n : ℕ) :
    ContDiffAt ℝ n (poleEnergy U) 0 :=
  (contDiffAt_extension hU (chartField_zero_mem hτ) n).comp
    (f := fun (u : Site s s → Amb d) x => driftChart (u x)) 0
    (contDiffAt_chartField fun _ => by simp)

omit [NeZero s] in
/-- A rotation invariant energy has a rotation invariant normalized extension. -/
theorem extension_rot
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart τ, U (rotConfig a q) = U q)
    (a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1)) {v : Site s s → Amb (d + 1)}
    (hv : v ∈ ambientChart (chart τ)) :
    normalizedExtension U (fun x => a (v x)) = normalizedExtension U v := by
  obtain ⟨h0, hm⟩ := hv
  have h1 : ∀ x, a (v x) ≠ 0 := fun x => by simpa using h0 x
  have he : (fun x => unitSpin (a (v x)) (h1 x)) =
      rotConfig a (fun x => unitSpin (v x) (h0 x)) := by
    funext x
    apply Subtype.ext
    change hat (a (v x)) = a (hat (v x))
    simp [hat]
  unfold normalizedExtension
  rw [dite_eq_left h1, dite_eq_left h0, he]
  exact hrot a _ hm

theorem poleEnergy_even (hτ : 0 < τ)
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart τ, U (rotConfig a q) = U q) :
    (fun u => poleEnergy U (-u)) =ᶠ[𝓝 0] poleEnergy U := by
  filter_upwards [eventually_chartField (s := s) (d := d) hτ] with u hu
  let a := (ℝ ∙ (poleSpin d : Amb (d + 1))).reflection
  have hn : ‖(poleSpin d : Amb (d + 1))‖ = 1 := by simp [poleSpin]
  have ha (v : Amb d) : a (driftChart v) = driftChart (-v) := by
    have hh : chartHeight (-v) = chartHeight v := by simp [chartHeight]
    have hi : inner ℝ (poleSpin d : Amb (d + 1)) (driftChart v) = chartHeight v := by
      rw [driftChart_eq, inner_add_right, inner_pole_transverse, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn]
      ring
    simp only [a, Submodule.reflection_singleton_apply, hi, hn]
    rw [driftChart_eq (-v), driftChart_eq v, hh, map_neg]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have h := extension_rot hrot a hu.2
  simp only [ha] at h
  exact h

private def rotationCurve (e v z : Amb (d + 1)) (t : ℝ) : Amb (d + 1) :=
  (ℝ ∙ (e + t • v)).reflection ((ℝ ∙ e).reflection z)

private theorem rotationCurve_deriv {e v : Amb (d + 1)} (he : ‖e‖ = 1)
    (hev : inner ℝ e v = 0) (z : Amb (d + 1)) :
    HasDerivAt (rotationCurve e v z)
      ((2 : ℝ) • (inner ℝ e z • v - inner ℝ v z • e)) 0 := by
  set y := (ℝ ∙ e).reflection z with hy
  have hyz : y = (2 * inner ℝ e z) • e - z := by
    rw [hy, Submodule.reflection_singleton_apply, he]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h1 : inner ℝ e y = inner ℝ e z := by
    rw [hyz, inner_sub_right, real_inner_smul_right, hee]
    ring
  have h2 : inner ℝ v y = -inner ℝ v z := by
    rw [hyz, inner_sub_right, real_inner_smul_right, real_inner_comm e v, hev]
    ring
  have hform : rotationCurve e v z = fun t : ℝ =>
      (2 * ((inner ℝ e z - t * inner ℝ v z) / (1 + t ^ 2 * ‖v‖ ^ 2))) • (e + t • v) - y := by
    funext t
    have hn : ‖e + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hev, he, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hi : inner ℝ (e + t • v) y = inner ℝ e z - t * inner ℝ v z := by
      rw [inner_add_left, real_inner_smul_left, h1, h2]
      ring
    unfold rotationCurve
    rw [← hy, Submodule.reflection_singleton_apply, hi]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hn]
    module
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hnum : HasDerivAt (fun t : ℝ => inner ℝ e z - t * inner ℝ v z) (-inner ℝ v z) 0 := by
    simpa using (hid.mul_const (inner ℝ v z)).const_sub (inner ℝ e z)
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
    simpa using ((hid.pow 2).mul_const (‖v‖ ^ 2)).const_add 1
  have hq := (hnum.div hden (by simp)).const_mul 2
  have hl : HasDerivAt (fun t : ℝ => e + t • v) v 0 := by
    simpa using (hid.smul_const v).const_add e
  rw [hform]
  refine ((hq.smul hl).sub_const y).congr_deriv ?_
  simp only [Pi.div_apply, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, div_one, zero_smul, mul_one, mul_zero]
  module

theorem driftChart_deriv {u : Amb d} (hu : ‖u‖ < 1) (b : Amb d) :
    HasDerivAt (fun t : ℝ => driftChart (u + t • b))
      (transverse d b - (inner ℝ u b / chartHeight u) • (poleSpin d : Amb (d + 1))) 0 := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hl : HasDerivAt (fun t : ℝ => u + t • b) b 0 := by
    simpa using (hid.smul_const b).const_add u
  have hp : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hh : HasDerivAt (fun t : ℝ => chartHeight (u + t • b))
      (-(inner ℝ u b / chartHeight u)) 0 := by
    have h := (hl.norm_sq.const_sub 1).sqrt (by simpa using hp.ne')
    refine h.congr_deriv ?_
    have h0 : chartHeight u ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    simp only [zero_smul, add_zero]
    rw [show √(1 - ‖u‖ ^ 2) = chartHeight u from rfl]
    field_simp
  have ht : HasDerivAt (fun t : ℝ => transverse d (u + t • b)) (transverse d b) 0 :=
    (transverse d).hasFDerivAt.comp_hasDerivAt 0 hl
  have h := (hh.smul_const (poleSpin d : Amb (d + 1))).add ht
  rw [show (fun t : ℝ => driftChart (u + t • b)) = fun t : ℝ =>
    chartHeight (u + t • b) • (poleSpin d : Amb (d + 1)) + transverse d (u + t • b) from
      funext fun t => driftChart_eq _]
  refine h.congr_deriv ?_
  module

private theorem driftChart_line {u : Amb d} (hu : ‖u‖ < 1) (w : Amb d) :
    HasDerivAt (fun t : ℝ => driftChart (u + t • (chartHeight u • w)))
      (chartHeight u • transverse d w - inner ℝ u w • (poleSpin d : Amb (d + 1))) 0 := by
  have hp : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h0 : chartHeight u ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine (driftChart_deriv hu (chartHeight u • w)).congr_deriv ?_
  rw [map_smul, real_inner_smul_right, mul_div_cancel_left₀ _ h0]

/-- The infinitesimal common rotation annihilates the chart energy near the pole. -/
theorem poleEnergy_rotation (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart τ, U (rotConfig a q) = U q)
    (w : Amb d) :
    (fun q => fderiv ℝ (poleEnergy U) q (rotationVelocity q w)) =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_chartField (s := s) (d := d) hτ] with q hq
  let F := normalizedExtension U
  let Φ : Site s s → Amb (d + 1) := fun x => driftChart (q x)
  let e : Amb (d + 1) := poleSpin d
  let v : Amb (d + 1) := transverse d w
  let D : Site s s → Amb (d + 1) := fun x =>
    chartHeight (q x) • v - inner ℝ (q x) w • e
  have he : ‖e‖ = 1 := by simp [e, poleSpin]
  have hev : inner ℝ e v = 0 := inner_pole_transverse w
  have hF : DifferentiableAt ℝ F Φ := (contDiffAt_extension hU hq.2 1).differentiableAt
    (by simp)
  have h0 : (fun x => rotationCurve e v (Φ x) 0) = Φ := by
    funext x
    simp [rotationCurve, Submodule.reflection_reflection]
  have hγ : HasDerivAt (fun (t : ℝ) x => rotationCurve e v (Φ x) t) ((2 : ℝ) • D) 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    refine (rotationCurve_deriv he hev (Φ x)).congr_deriv ?_
    have h1 : inner ℝ e (Φ x) = chartHeight (q x) := by
      simp only [Φ, driftChart_eq]
      rw [inner_add_right, inner_pole_transverse, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he]
      ring
    have h2 : inner ℝ v (Φ x) = inner ℝ (q x) w := by
      simp only [Φ, driftChart_eq]
      rw [inner_add_right, real_inner_smul_right, real_inner_comm (poleSpin d : Amb (d + 1)) v,
        show inner ℝ (poleSpin d : Amb (d + 1)) v = 0 from hev, mul_zero, zero_add,
        inner_transverse, real_inner_comm]
    rw [h1, h2]
    rfl
  have hconst : (fun t : ℝ => F (fun x => rotationCurve e v (Φ x) t)) = fun _ => F Φ := by
    funext t
    exact extension_rot hrot
      (((ℝ ∙ e).reflection).trans ((ℝ ∙ (e + t • v)).reflection)) hq.2
  have hz : fderiv ℝ F Φ D = 0 := by
    have hF0 : HasFDerivAt F (fderiv ℝ F Φ) (fun x => rotationCurve e v (Φ x) 0) := by
      rw [h0]
      exact hF.hasFDerivAt
    have h := hF0.comp_hasDerivAt (0 : ℝ) hγ
    rw [show (F ∘ fun (t : ℝ) x => rotationCurve e v (Φ x) t) = fun _ => F Φ from hconst] at h
    have h' := h.unique (hasDerivAt_const (0 : ℝ) (F Φ))
    rw [map_smul] at h'
    exact (smul_eq_zero.mp h').resolve_left two_ne_zero
  have hline : HasDerivAt
      (fun (t : ℝ) x => driftChart ((q + t • rotationVelocity q w) x)) D 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    exact driftChart_line (hq.1 x) w
  have hq0 : (fun x => driftChart ((q + (0 : ℝ) • rotationVelocity q w) x)) = Φ := by
    simp [Φ]
  have hf : DifferentiableAt ℝ (poleEnergy U) q := by
    refine (show DifferentiableAt ℝ F Φ from hF).comp
      (f := fun (u : Site s s → Amb d) x => driftChart (u x)) q ?_
    exact (contDiffAt_chartField (n := 1) hq.1).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => poleEnergy U (q + t • rotationVelocity q w)) 0 0 := by
    have hF0 : HasFDerivAt F (fderiv ℝ F Φ)
        (fun x => driftChart ((q + (0 : ℝ) • rotationVelocity q w) x)) := by
      rw [hq0]
      exact hF.hasFDerivAt
    have h := hF0.comp_hasDerivAt (0 : ℝ) hline
    rw [hz] at h
    exact h
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hl : HasDerivAt (fun t : ℝ => q + t • rotationVelocity q w)
      (rotationVelocity q w) 0 := by
    simpa using (hid.smul_const (rotationVelocity q w)).const_add q
  have hq1 : q + (0 : ℝ) • rotationVelocity q w = q := by simp
  have hf0 : HasFDerivAt (poleEnergy U) (fderiv ℝ (poleEnergy U) q)
      (q + (0 : ℝ) • rotationVelocity q w) := by
    rw [hq1]
    exact hf.hasFDerivAt
  have h2 := hf0.comp_hasDerivAt (0 : ℝ) hl
  exact h2.unique h1

end

end SigmaModel.ReferenceJetStep
