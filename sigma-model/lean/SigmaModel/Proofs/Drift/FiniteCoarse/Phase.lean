module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Action
public import SigmaModel.Proofs.Drift.Finite.PartitionExpansion
import all SigmaModel.Proofs.Drift.FiniteCoarse.Radial
import all SigmaModel.Proofs.Drift.Finite.PartitionGaussian
import all SigmaModel.Proofs.Drift.TorusIntegrals.Phase
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-! # Pinned phase and chart areas, L2190–2192 and L2458–2470. -/

public section

open MeasureTheory Filter Finset
open scoped Matrix Topology Kronecker

namespace SigmaModel.DriftFiniteCoarseAux

open DriftFinite DriftTorus

noncomputable section

theorem unpin_inner {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (z : DriftFinitePin s d → ℝ) (x y : Site s s) :
    inner ℝ (extendTangent 0 e (frameEquiv e z) x : Amb (d+1))
      (extendTangent 0 e (frameEquiv e z) y : Amb (d+1)) =
      inner ℝ (driftFiniteUnpin z x) (driftFiniteUnpin z y) := by
  classical
  by_cases hx : x = 0
  · subst x
    rw [extendTangent_pin]
    simp only [Submodule.coe_zero, inner_zero_left, driftFiniteUnpin, dite_true]
  by_cases hy : y = 0
  · subst y
    rw [extendTangent_pin]
    simp only [Submodule.coe_zero, inner_zero_right, driftFiniteUnpin, dite_true]
  rw [show extendTangent 0 e (frameEquiv e z) x = frameEquiv e z ⟨x,hx⟩ by
    simp only [extendTangent, dite_eq_left hx],
    show extendTangent 0 e (frameEquiv e z) y = frameEquiv e z ⟨y,hy⟩ by
      simp only [extendTangent, dite_eq_left hy]]
  change inner ℝ (frameEquiv e z ⟨x,hx⟩) (frameEquiv e z ⟨y,hy⟩) = _
  rw [frame_inner]
  simp only [driftFiniteUnpin, dite_eq_right hx, dite_eq_right hy, PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem unpin_norm {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (z : DriftFinitePin s d → ℝ) (x : Site s s) :
    ‖driftFiniteUnpin z x‖ =
      ‖extendTangent 0 e (frameEquiv e z) x‖ := by
  have h := unpin_inner e z x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  change ‖extendTangent 0 e (frameEquiv e z) x‖ ^ 2 = _ at h
  nlinarith [norm_nonneg (driftFiniteUnpin z x),
    norm_nonneg (extendTangent 0 e (frameEquiv e z) x)]

def phaseRay {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (κ : Lattice → ℝ) (a : PolyCoef) (z : DriftFinitePin s d → ℝ) (t : ℝ) : ℝ :=
  scaledExponent (phase 0 e κ a) t (frameEquiv e z)

theorem phaseRay_smooth {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (κ : Lattice → ℝ) (a : PolyCoef) (z : DriftFinitePin s d → ℝ) :
    ContDiff ℝ 3 (phaseRay e κ a z) := by
  unfold phaseRay scaledExponent
  let u : PinnedField (0 : Site s s) e := frameEquiv e z
  change ContDiff ℝ 3 (fun t => laplaceScale u ^ 2 *
    phase 0 e κ a (laplaceBase u, t * laplaceScale u ^ 2))
  exact contDiff_const.mul ((phase_smooth 0 e κ a).comp (by fun_prop))

theorem phaseRay_coeff {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (κ : Lattice → ℝ) (a : PolyCoef) (z : DriftFinitePin s d → ℝ) :
    driftFiniteCoeff 1 (phaseRay e κ a z) = phaseFirst κ a (frameEquiv e z) ∧
    driftFiniteCoeff 2 (phaseRay e κ a z) = phaseSecond κ a (frameEquiv e z) := by
  let u : PinnedField (0 : Site s s) e := frameEquiv e z
  let L := laplaceScale u
  let f (w : ℝ) := phase 0 e κ a (laplaceBase u, w)
  have hf : ContDiff ℝ 3 f := (phase_smooth 0 e κ a).comp (by fun_prop)
  have he : phaseRay e κ a z = fun t => L ^ 2 * f (L ^ 2 * t) := by
    funext t
    unfold phaseRay scaledExponent
    dsimp [L, f, u]
    rw [mul_comm t]
  constructor
  · rw [driftFiniteCoeff, he, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3))
        (L^2)) 0]
    simp only [mul_zero]
    change _ = L^4 * iteratedDeriv 1 f 0
    norm_num
    ring
  · rw [driftFiniteCoeff, he, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul (hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
        (L^2)) 0]
    simp only [mul_zero]
    change _ = L^6 * (iteratedDeriv 2 f 0 / 2)
    norm_num
    ring

/-- The graph area in the full pinned chart, in its smooth radial variable. -/
def areaRay {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) (t : ℝ) : ℝ :=
  -(∑ x, DriftFinite.areaLog (t * ‖u x‖ ^ 2)) / 2

theorem areaRay_smooth {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (areaRay u) := by
  unfold areaRay
  exact (ContDiff.sum fun x _ => DriftFinite.areaLog_smooth.comp (by fun_prop)).neg.div_const 2

private theorem areaLog_jet (b : ℝ) :
    driftFiniteCoeff 0 (fun t => DriftFinite.areaLog (t*b)) = 0 ∧
    driftFiniteCoeff 1 (fun t => DriftFinite.areaLog (t*b)) = -b ∧
    driftFiniteCoeff 2 (fun t => DriftFinite.areaLog (t*b)) = -b^2/2 := by
  have he : (fun t => DriftFinite.areaLog (t*b)) =ᶠ[𝓝 0]
      fun t => Real.log (1 - t*b) := by
    have hc : Continuous (fun t : ℝ => t*b) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (by norm_num : (0:ℝ)*b < 1/4)] with t ht
    unfold DriftFinite.areaLog DriftFinite.clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hd : deriv (fun t : ℝ => Real.log (1-t*b)) =ᶠ[𝓝 0]
      fun t => -b / (1-t*b) := by
    have hc : Continuous (fun t : ℝ => 1-t*b) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by norm_num : 1-(0:ℝ)*b ≠ 0)] with t ht
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const b).const_sub 1 |>.log ht).deriv
  have hdd : HasDerivAt (fun t : ℝ => -b / (1-t*b)) (-b^2) 0 := by
    have h := (hasDerivAt_const (0:ℝ) (-b)).div
      (((hasDerivAt_id (0:ℝ)).mul_const b).const_sub 1) (by norm_num)
    have hh : (fun x : ℝ => -b) / (fun x => 1 - id x * b) =
        fun t => -b / (1-t*b) := rfl
    rw [hh] at h
    simpa only [id_eq, one_mul, zero_mul, sub_zero, one_pow, div_one, zero_sub,
      neg_mul, neg_neg, ← pow_two, neg_sq] using h
  constructor
  · rw [driftFiniteCoeff, he.iteratedDeriv_eq]
    norm_num
  constructor
  · rw [driftFiniteCoeff, he.iteratedDeriv_eq, iteratedDeriv_one, hd.eq_of_nhds]
    norm_num
  · rw [driftFiniteCoeff, he.iteratedDeriv_eq, iteratedDeriv_succ', iteratedDeriv_one,
      hd.deriv_eq, hdd.deriv]
    norm_num

theorem areaRay_coeff {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) (n : Fin 3) :
    driftFiniteCoeff n.val (areaRay u) =
      -driftFiniteCoeff n.val (fun t => driftFiniteAreaAction t u) := by
  unfold areaRay driftFiniteAreaAction
  have h (x : X) := areaLog_jet (‖u x‖^2)
  have he : driftFiniteCoeff n.val (fun t => -(∑ x, DriftFinite.areaLog (t*‖u x‖^2))/2) =
      -(∑ x, driftFiniteCoeff n.val (fun t => DriftFinite.areaLog (t*‖u x‖^2)))/2 := by
    unfold driftFiniteCoeff
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_neg, iteratedDeriv_fun_sum, ← sum_div]
    · ring
    · intro x _
      apply (DriftFinite.areaLog_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun t : ℝ => t*‖u x‖^2) by fun_prop)).contDiffAt.of_le
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
      exact le_top
  rw [he]
  have htc := DriftMapContraction.quadratic_jet 0 (-(∑ x, ‖u x‖^2)/2)
    (-(∑ x, ‖u x‖^4)/4) n
  have hfun : (fun t : ℝ => -t * (∑ x, ‖u x‖^2)/2 -
      t^2 * (∑ x, ‖u x‖^4)/4) =
      (fun t => 0 + t^1 * (-(∑ x, ‖u x‖^2)/2) +
        t^2 * (-(∑ x, ‖u x‖^4)/4)) := by funext t; ring
  rw [hfun, driftFiniteCoeff, htc]
  fin_cases n
  · simp [h]
  · simp [(h _).2.1]
    ring
  · simp [(h _).2.2, ← sum_div, ← pow_mul]
    ring

private theorem sum_free {s : ℕ} [NeZero s] (f : Site s s → ℝ) (hf : f 0 = 0) :
    (∑ x, f x) = ∑ x : FreeSites (0 : Site s s), f x := by
  rw [← sum_erase_add _ f (mem_univ (0 : Site s s)), hf, add_zero]
  exact sum_subtype (univ.erase 0) (by simp) f

private theorem phase_area {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (z : DriftFinitePin s d → ℝ) (t : ℝ) :
    chartLogDensity 0 e (laplaceBase (frameEquiv e z)).1
      (t * laplaceScale (frameEquiv e z)^2) = areaRay (driftFiniteUnpin z) t := by
  let u : PinnedField (0 : Site s s) e := frameEquiv e z
  let L := laplaceScale u
  have hL := laplaceScale_pos u
  unfold chartLogDensity areaRay
  rw [sum_free (fun x => DriftFinite.areaLog (t * ‖driftFiniteUnpin z x‖^2))]
  · congr 2
    apply sum_congr rfl
    intro x _
    have hn := unpin_norm e z x.val
    rw [show extendTangent 0 e (frameEquiv e z) x.val = u x by
      simp only [u, extendTangent, dite_eq_left x.property]] at hn
    have he : t * L^2 * ‖(laplaceBase u).1 x‖^2 = t * ‖u x‖^2 := by
      change t * L^2 * ‖L⁻¹ • u x‖^2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
      field_simp
      rfl
    change Real.log (1 - DriftTorus.clipped (t * L^2 * ‖(laplaceBase u).1 x‖^2)) =
      DriftFinite.areaLog (t * ‖driftFiniteUnpin z x‖^2)
    rw [he, hn]
    rfl
  · simp [driftFiniteUnpin, DriftFinite.areaLog, DriftFinite.clipped]

private theorem timeGram_spin {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (z : DriftFinitePin s d → ℝ) {t : ℝ} (ht : 0 < t)
    (hsmall : t * laplaceScale (frameEquiv e z)^2 ≤ 1/4)
    (hz : ‖Real.sqrt t • (frameEquiv e z : PinnedField (0 : Site s s) e)‖ ≤ 1) :
    spinGram (pinnedGraphSpin 0 e (Real.sqrt t • frameEquiv e z) hz) =
      timeGram (driftFiniteUnpin z) t := by
  let u : PinnedField (0 : Site s s) e := frameEquiv e z
  have hc (x : Site s s) : t * ‖driftFiniteUnpin z x‖^2 ≤ 1/4 := by
    rw [unpin_norm e]
    have hnorm := (extendTangent_norm 0 e u x).trans
      (show ‖u‖ ≤ laplaceScale u by unfold laplaceScale; linarith)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      ht.le).trans hsmall
  have hclip (x : Site s s) : DriftFinite.clipped (t * ‖driftFiniteUnpin z x‖^2) =
      t * ‖driftFiniteUnpin z x‖^2 := by
    unfold DriftFinite.clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith [hc x]), mul_one]
  funext x y
  change inner ℝ (pinnedGraph 0 e (Real.sqrt t • u) x)
    (pinnedGraph 0 e (Real.sqrt t • u) y) = _
  rw [pinnedGraph, pinnedGraph, graph_inner, extendTangent_smul, extendTangent_smul]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt ht.le, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
    timeGram, DriftFinite.height]
  rw [hclip, hclip, unpin_norm e z x, unpin_norm e z y]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt ht.le]
  rw [show u = frameEquiv e z from rfl, unpin_inner]

theorem phase_relation {d s : ℕ} [NeZero s] (e : Sph (d+1))
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (z : DriftFinitePin s d → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ,
      t * phaseRay e κ a z t = -(∑ j : Fin 3, t ^ j.val *
        gramTimeSlice (Periods.square s s) κ a j (driftFiniteUnpin z) t) +
        t * areaRay (driftFiniteUnpin z) t := by
  let u : PinnedField (0 : Site s s) e := frameEquiv e z
  let L := laplaceScale u
  have hL : 0 < L := laplaceScale_pos u
  refine ⟨1/(4*L^2), by positivity, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst t
    simp only [zero_mul, timeSlice_zero hκ, mul_zero, sum_const_zero, neg_zero, add_zero]
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hsmall : t * L^2 ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*L^2)).mp ht.2
    linarith only [hh]
  obtain ⟨hz, hv, _, _⟩ := scaled_phase_value 0 e κ hκ a ha u ht' hsmall
  have hU := DriftWard.formalEnergy_gram_coeffs (Periods.square s s) univ κ a ha
    (pinnedGraphSpin 0 e (Real.sqrt t • u) hz) t
  change driftFormalEnergy (Periods.square s s) univ κ a
      (pinnedGraphSpin 0 e (Real.sqrt t • u) hz) t =
    ∑ j : Fin 3, t ^ j.val * DriftWard.gramEnergyCoeff (Periods.square s s) univ κ a j
      (spinGram (pinnedGraphSpin 0 e (Real.sqrt t • u) hz)) at hU
  rw [timeGram_spin e z ht' hsmall hz] at hU
  change _ = ∑ j : Fin 3, t ^ j.val *
    gramTimeSlice (Periods.square s s) κ a j (driftFiniteUnpin z) t at hU
  unfold phaseRay
  change scaledExponent (phase 0 e κ a) t u = _ at hv
  rw [hv, hU, phase_area e z]
  field_simp

theorem phase_matches_action {d s : ℕ} [NeZero s] (e : Sph (d+1))
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet univ κ a T) (hs : 3 ≤ s)
    (z : DriftFinitePin s d → ℝ) (n : Fin 3) :
    driftFiniteCoeff n.val (phaseRay e κ a z) =
      -(driftFiniteCoeff n.val (fun t => driftFiniteEnergyAction
         ((T.eval t).fold (Periods.square s s)) t (driftFiniteUnpin z)) +
        driftFiniteCoeff n.val (fun t => driftFiniteAreaAction t (driftFiniteUnpin z))) := by
  let u := driftFiniteUnpin z
  let f := phaseRay e κ a z
  let g (t : ℝ) := ∑ j : Fin 3, t ^ j.val *
    gramTimeSlice (Periods.square s s) κ a j u t
  let A := areaRay u
  obtain ⟨δ, hδ, he⟩ := phase_relation e hκ ha z
  have hf : ContDiffAt ℝ (n.val+1 : ℕ) f 0 :=
    (phaseRay_smooth e κ a z).contDiffAt.of_le (by
      exact_mod_cast (show n.val+1 ≤ 3 by have := n.isLt; omega))
  have hg : ContDiffAt ℝ (n.val+1 : ℕ) g 0 := by
    apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_id.pow _).mul ((gramTimeSlice_smooth _ κ a j u).contDiffAt.of_le
      (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top))
  have hA : ContDiffAt ℝ (n.val+1 : ℕ) A 0 :=
    (areaRay_smooth u).contDiffAt.of_le (by
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top)
  have hEq : Set.EqOn (fun t => t*f t) (fun t => -g t+t*A t) (Set.Icc 0 δ) := he
  have h₀ : (0:ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl,hδ.le⟩
  have hD := iteratedDerivWithin_congr (n := n.val+1) hEq h₀
  have hf' : ContDiffAt ℝ (n.val+1 : ℕ) (fun t => t*f t) 0 :=
    (show ContDiffAt ℝ (n.val+1 : ℕ) (fun t : ℝ => t) 0 from contDiffAt_id).mul hf
  have hg' : ContDiffAt ℝ (n.val+1 : ℕ) (fun t => -g t+t*A t) 0 :=
    hg.neg.add ((show ContDiffAt ℝ (n.val+1 : ℕ) (fun t : ℝ => t) 0 from
      contDiffAt_id).mul hA)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ) hf' h₀,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ) hg' h₀] at hD
  have hC : driftFiniteCoeff (n.val+1) (fun t => t^1*f t) =
      driftFiniteCoeff (n.val+1) (fun t => -g t+t^1*A t) := by
    unfold driftFiniteCoeff
    simpa only [pow_one] using congrArg (· / ((n.val+1).factorial : ℝ)) hD
  rw [coeff_power_mul _ _ _ hf, ite_eq_left (by omega), Nat.add_sub_cancel,
    show driftFiniteCoeff (n.val+1) (fun t => -g t+t^1*A t) =
      -driftFiniteCoeff (n.val+1) g + driftFiniteCoeff (n.val+1) (fun t => t^1*A t) by
        unfold driftFiniteCoeff
        rw [iteratedDeriv_fun_add hg.neg ((show ContDiffAt ℝ (n.val+1 : ℕ)
          (fun t : ℝ => t^1) 0 by fun_prop).mul hA),
          iteratedDeriv_fun_neg, add_div, neg_div],
    coeff_power_mul _ _ _ hA, ite_eq_left (by omega), Nat.add_sub_cancel] at hC
  rw [show driftFiniteCoeff (n.val+1) g = _ from
    gramEnergy_coeff hh hT hκ ha hjet hs u n, areaRay_coeff u n] at hC
  change driftFiniteCoeff n.val f = _
  linarith only [hC]

end

end SigmaModel.DriftFiniteCoarseAux
