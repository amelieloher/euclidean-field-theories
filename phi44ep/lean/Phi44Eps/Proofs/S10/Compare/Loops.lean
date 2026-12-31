module

public import Phi44Eps.Proofs.S10.Compare.Near
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.Compare.Errors
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LocalLimit.HeatLimit
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Norms.Trees

/-!
# The coefficients `β_R` and `e_R` with the kernel of the continuum

Paper `paper/phi44eps.tex`, lines 2022–2033 and 3646–3657. The sums over the lattice in `β_R` and `e_R` change by `A R⁻²` if `k_R` is replaced by `k`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow KernelNorm

variable {C : ℝ≥0∞}

/-! ### The threefold convolution -/

private theorem tree_three (P : SignedMeasure Space) :
    treeMeasure (fun _ : Fin 3 => ({2} : Finset (Fin 3))) (fun _ => P) = (signedConv P (signedConv P P)).map (edgeShift {2}) := by
  have h (v w : Space) : edgeShift ({2} : Finset (Fin 3)) (v + w) = edgeShift {2} v + edgeShift {2} w := by
    funext i
    by_cases hi : i ∈ ({2} : Finset (Fin 3)) <;> simp [edgeShift, hi]
  have hm := measurable_edgeShift ({2} : Finset (Fin 3))
  have h0 : treeMeasure (fun _ : Fin 0 => ({2} : Finset (Fin 3))) (fun _ => P) = VectorMeasure.dirac 0 1 := by simp [treeMeasure]
  rw [treeMeasure_succ, treeMeasure_succ, treeMeasure_succ, h0, signedConv_dirac, map_signedConv hm h, map_signedConv hm h]

theorem mass_univ {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X) : ∫ᵛ _, (1 : ℝ) ∂•μ = μ Set.univ := by
  rw [← integral_indicator_set μ MeasurableSet.univ, Set.indicator_univ]
  rfl

theorem loop3_eq (P : SignedMeasure Space) : loop3 P = ∫ᵛ v, spaceHeatKernel 1 v ∂•(signedConv P (signedConv P P)) := by
  have hk := continuous_heatKernel.measurable
  have hb (v : Space) : |spaceHeatKernel 1 v| ≤ 1 := by rw [abs_of_pos (heatKernel_pos v)]; exact heatKernel_le_one v
  rw [loop3, ← mass_univ, contact, integral_trace (f := fun _ => 1) hk (fun z => (heatKernel_pos z).le) heatKernel_le_one _ measurable_const (B := 1) fun _ => by simp, tree_three]
  simp only [mul_one]
  refine (integral_map_bdd (Y := Fin (1 + 2) → Space) _ (measurable_edgeShift _) (f := fun z => spaceHeatKernel 1 (z (Fin.natAdd 1 0) - z (Fin.natAdd 1 1))) (hk.comp (by fun_prop)) fun z => hb _).trans ?_
  congr 1
  funext v
  have h1 : edgeShift ({2} : Finset (Fin 3)) v 1 = 0 := by simp [edgeShift]
  have h2 : edgeShift ({2} : Finset (Fin 3)) v 2 = v := by simp [edgeShift]
  change spaceHeatKernel 1 (edgeShift ({2} : Finset (Fin 3)) v 1 - edgeShift ({2} : Finset (Fin 3)) v 2) = _
  rw [h1, h2, zero_sub]
  simp only [spaceHeatKernel, norm_neg]

namespace LateIndex

private theorem abs_tsum_sub_le {X : Type*} {w k k' : X → ℝ} {δ M : ℝ} (hw : Summable fun x => |w x|) (hM : ∑' x, |w x| ≤ M) (hk : ∀ x, |k x - k' x| ≤ δ) (h' : Summable fun x => w x * k' x) (hδ : 0 ≤ δ) :
    |∑' x, w x * k x - ∑' x, w x * k' x| ≤ δ * M := by
  have h1 : Summable fun x => w x * (k x - k' x) := (summable_mul_bdd hw hk).of_abs
  have h2 : Summable fun x => w x * k x := (h1.add h').congr fun x => by ring
  rw [← h2.tsum_sub h', ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hw.hasSum.mul_left δ) fun x => ?_).trans (mul_le_mul_of_nonneg_left hM hδ)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hk x) (abs_nonneg _)

private theorem density_near : ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ D * R ^ (-2 : ℝ) := by
  obtain ⟨c, hc, D, h⟩ := latticeHeatKernelLimit
  refine ⟨|D|, abs_nonneg D, fun R hR x => ((h R hR).1 x).trans ?_⟩
  have h0 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hR) _
  have h1 : Real.exp (-(c * ‖scaledSite R x‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) h0) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (by positivity) h1)

theorem beta_near (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, ‖j.data.beta - 18 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * loop3 j.data.P‖ₑ ≤ A * j.err := by
  obtain ⟨D, hD, h⟩ := density_near
  obtain ⟨B, hB, hb⟩ := factor_bdd (C := C) hC 2 1
  refine ⟨ENNReal.ofReal 18 * B * ENNReal.ofReal D, by finiteness, fun j => ?_⟩
  set p := profileWeight j.ε j.g j.lam j.R with hp
  have p0 := j.converge.profile.1
  have p1 := j.converge.profile.2
  have q0 := Present.siteConv_nonneg p0 p0
  have q1 := Present.hasSum_siteConv p0 p0 p1 p1
  have w0 := Present.siteConv_nonneg q0 p0
  have w1 := Present.hasSum_siteConv q0 p0 q1 p1
  set w := siteConv (siteConv p p) p with hw
  have e1 : siteMeasure j.R w = signedConv j.data.P (signedConv j.data.P j.data.P) := by
    rw [hw, (siteMeasure_conv q1.summable.abs p1.summable.abs).2, (siteMeasure_conv p1.summable.abs p1.summable.abs).2, signedConv_assoc]
    rfl
  have e2 : loop3 j.data.P = ∑' x, w x * spaceHeatKernel 1 (scaledSite j.R x) := by
    rw [loop3_eq, ← e1]
    exact integral_atoms w1.summable.abs (scaledSite j.R) continuous_heatKernel.measurable (B := 1) fun v => by rw [abs_of_pos (heatKernel_pos v)]; exact heatKernel_le_one v
  have e3 : j.data.beta = 18 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * ∑' x, w x * (j.R ^ 3 * smoothingKernel j.R x) := by
    refine (couplingEquationIdentity _ _ _ _ j.param j.pos j.finite).2.2.1.trans ?_
    congr 1
    exact tsum_congr fun x => mul_comm _ _
  have hs : Summable fun x => w x * spaceHeatKernel 1 (scaledSite j.R x) :=
    (summable_mul_bdd w1.summable.abs (B := 1) fun x => by rw [abs_of_pos (heatKernel_pos _)]; exact heatKernel_le_one _).of_abs
  have h0 : 0 ≤ j.R ^ (-2 : ℝ) := Real.rpow_nonneg j.pos.le _
  have h1 := abs_tsum_sub_le w1.summable.abs (M := 1) (by simp only [abs_of_nonneg (w0 _), w1.tsum_eq, le_rfl]) (h j.R j.one_le) hs (by positivity)
  rw [mul_one] at h1
  have h2 : ‖∑' x, w x * (j.R ^ 3 * smoothingKernel j.R x) - ∑' x, w x * spaceHeatKernel 1 (scaledSite j.R x)‖ₑ ≤ ENNReal.ofReal D * j.err := by
    rw [Real.enorm_eq_ofReal_abs, err, ← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal h1
  have h3 : ‖18 * alphaExp j.ε * j.data.y * j.data.x ^ 2‖ₑ ≤ ENNReal.ofReal 18 * B := by
    have e4 : 18 * alphaExp j.ε * j.data.y * j.data.x ^ 2 = 18 * (alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R ^ 2 / 1) := by
      change 18 * alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R ^ 2 = _
      ring
    rw [e4, enorm_mul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 18)]
    exact mul_le_mul' le_rfl (hb j)
  rw [e2, e3, ← mul_sub, enorm_mul]
  exact (mul_le_mul' h3 h2).trans_eq (mul_assoc _ _ _).symm

/-! ### The error of the coupling -/

private theorem trace_mass {l : ℕ} {R : ℝ} (hR : 0 < R) {w : (Fin (l + 2) → Site) → ℝ} (hw : Summable fun x : PinnedFamily Site (l + 2) => |w x.1|) :
    signedConfigTrace (latticeHeatDensity R) (latticeMeasure R w) Set.univ =
      ∑' x : PinnedFamily Site (l + 2), R ^ 3 * smoothingKernel R (x.1 (Fin.natAdd l 0) - x.1 (Fin.natAdd l 1)) * w x.1 := by
  obtain ⟨h1, h2⟩ := trace_latticeMeasure hR hw
  rw [h2, ← mass_univ, integral_atoms h1 _ measurable_const (B := 1) fun _ => by simp]
  exact tsum_congr fun x => by rw [mul_one, mul_comm]

theorem quartic_weight (j : LateIndex C) : IsShapeWeight (quarticRemainder j.ε j.g j.lam j.R : (Fin 4 → Site) → ℝ) :=
  ⟨quarticRemainder_invariant j.param j.pos, (quarticRemainder_momentLip j.param j.pos j.finite).hasMoment.self_of_nhds.summable.abs⟩

theorem sextic_weight (j : LateIndex C) : IsShapeWeight (sexticRemainder j.ε j.g j.lam j.R) :=
  ⟨sexticRemainder_invariant j.param j.pos, (sexticRemainder_momentLip j.param j.pos j.finite).hasMoment.self_of_nhds.summable.abs⟩

theorem er_near (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C,
    ‖j.data.er - (2 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * j.data.g * contact j.data.E4 Set.univ - alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.E6 Set.univ)‖ₑ ≤ A * j.err := by
  obtain ⟨A, hA, h4⟩ := (Near.contact (C := C) (m := 2) (by norm_num) quartic_weight (A := C * C) (by finiteness)
    fun j => (j.quartic_one hC).trans (mul_le_of_le_one_right zero_le j.e_le)).mass (by norm_num)
  obtain ⟨A', hA', h6⟩ := (Near.contact (C := C) (m := 4) (by norm_num) sextic_weight (A := C * C ^ 2) (by finiteness)
    fun j => (j.sextic_one hC).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))).mass (by norm_num)
  obtain ⟨B, hB, hb⟩ := (factor_bdd (C := C) hC 2 1).mul ((Bdd.const 2).mul (coupling_bdd hC))
  obtain ⟨B', hB', hb'⟩ := factor_bdd (C := C) hC 1 12
  refine ⟨B * A + B' * A', by finiteness, fun j => ?_⟩
  have e1 : j.data.er = 2 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * j.data.g * signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.E4 Set.univ -
      alphaExp j.ε * j.data.y * j.data.x / 12 * signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.E6 Set.univ := by
    have t1 : signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.E4 Set.univ = _ := trace_mass (l := 2) j.pos j.quartic_weight.2
    have t2 : signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.E6 Set.univ = _ := trace_mass (l := 4) j.pos j.sextic_weight.2
    rw [t1, t2]
    rfl
  have e2 (u v u' v' : ℝ) : 2 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * j.data.g * u - alphaExp j.ε * j.data.y * j.data.x / 12 * v -
      (2 * alphaExp j.ε * j.data.y * j.data.x ^ 2 * j.data.g * u' - alphaExp j.ε * j.data.y * j.data.x / 12 * v') =
      alphaExp j.ε * j.data.y * j.data.x ^ 2 / 1 * (2 * j.data.g) * (u - u') - alphaExp j.ε * j.data.y * j.data.x ^ 1 / 12 * (v - v') := by ring
  rw [e1, e2]
  refine enorm_sub_le.trans ?_
  rw [enorm_mul, enorm_mul _ (signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.E6 Set.univ - _), add_mul]
  exact add_le_add ((mul_le_mul' (hb j) (h4 j)).trans_eq (mul_assoc _ _ _).symm) ((mul_le_mul' (hb' j) (h6 j)).trans_eq (mul_assoc _ _ _).symm)

end LateIndex

end Phi44Eps.Proofs.Compare
