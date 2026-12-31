module

public import Phi44Eps.Statements.S10.LatticeOperations
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.FirstEdge
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.S10.LocalLimit.HeatLimit
import Mathlib.MeasureTheory.VectorMeasure.Prod

/-!
# The errors of the lattice

Paper `paper/phi44eps.tex`, line 3654: the change of a contact, a join and a jump if the heat kernel `K_R` of the lattice is replaced by `K`. The contact is a sum over lattice configurations, and the
two densities differ by `CR⁻²` at each of them. In a join and a jump the difference `K_R - K` is the law of one independent displacement, of norm at most `CR⁻²`.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm LatticeOps

private theorem configNormOne_eq {m : ℕ} (μ : Measure (Fin m → Space)) : configNormOne μ = ∫⁻ z, weight z ∂μ := by simp only [configNormOne, weight_eq]

private theorem weight_mono {m n : ℕ} {a : Fin m → Space} {b : Fin n → Space} (h : configDiam a ≤ configDiam b) : weight a ≤ weight b := by
  rw [weight_eq, weight_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith only [configDiam_nonneg a]) (by linarith only [h]) _)

private theorem ofReal_const {D : ℝ≥0∞} (hD : D ≠ ⊤) (C r : ℝ) : ENNReal.ofReal (D.toReal * C * r) = D * ENNReal.ofReal (C * r) := by
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD]

/-! ### The contact -/

private theorem scaled_injective {R : ℝ} (hR : 0 < R) (m : ℕ) : Function.Injective fun (x : PinnedFamily Site m) i => scaledSite R (x.1 i) := fun _ _ h =>
  Subtype.ext (funext fun i => scaledSite_injective hR (congrFun h i))

private theorem contact_error {C c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 1 ≤ R)
    (hk : ∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ C * R ^ (-2 : ℝ) * Real.exp (-(c * ‖scaledSite R x‖)))
    {m : ℕ} {D : ℝ} (hD : ∀ μ : SignedMeasure (Fin m → Space), configNorm μ ≤ ENNReal.ofReal D * configNormOne μ.variation) {w : (Fin (m + 2) → Site) → ℝ} (hw : IsShapeWeight w) :
    configNorm (signedConfigTrace (latticeHeatDensity R) (latticeMeasure R w) - signedConfigTrace (spaceHeatKernel 1) (latticeMeasure R w)) ≤
      ENNReal.ofReal D * (ENNReal.ofReal (|C| * R ^ (-2 : ℝ)) * configNormOne (latticeMeasure R w).variation) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR0.le _
  have hk' (x : Site) : |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ |C| * R ^ (-2 : ℝ) := by
    refine (hk x).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hr) (Real.exp_pos _).le).trans ?_)
    refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg C) hr) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg _))
  let P : PinnedFamily Site (m + 2) → Fin m → Space := fun x j => scaledSite R (x.1 (Fin.castAdd 2 j))
  let a : PinnedFamily Site (m + 2) → ℝ := fun x => w x.1 * (R ^ 3 * smoothingKernel R (x.1 (Fin.natAdd m 0) - x.1 (Fin.natAdd m 1)))
  let b : PinnedFamily Site (m + 2) → ℝ := fun x => w x.1 * spaceHeatKernel 1 (scaledSite R (x.1 (Fin.natAdd m 0)) - scaledSite R (x.1 (Fin.natAdd m 1)))
  obtain ⟨sa, ha⟩ := trace_latticeMeasure hR0 hw.2
  have sb : Summable fun x => |b x| := summable_mul_bdd hw.2 fun x => (abs_of_pos (heatKernel_pos _)).trans_le (heatKernel_le_one _)
  have hb : signedConfigTrace (spaceHeatKernel 1) (latticeMeasure R w) = atoms b P :=
    atoms_trace continuous_heatKernel.measurable (fun z => (heatKernel_pos z).le) heatKernel_le_one hw.2 fun (x : PinnedFamily Site (m + 2)) j => scaledSite R (x.1 j)
  have hab (x : PinnedFamily Site (m + 2)) : |a x - b x| ≤ |C| * R ^ (-2 : ℝ) * |w x.1| := by
    simp only [a, b]
    rw [← mul_sub, abs_mul, ← scaledSite_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right (hk' _) (abs_nonneg _)
  have sab : Summable fun x => |a x - b x| := (sa.of_abs.sub sb.of_abs).abs
  have hd : atoms a P - atoms b P = atoms (fun x => a x - b x) P := by
    refine ext_integral fun f hf hB => ?_
    rw [integral_sub_bdd _ _ hf hB, integral_atoms sa P hf hB, integral_atoms sb P hf hB, integral_atoms sab P hf hB,
      ← (summable_mul_bdd sa fun x => hB (P x)).of_abs.tsum_sub (summable_mul_bdd sb fun x => hB (P x)).of_abs]
    exact tsum_congr fun x => (sub_mul _ _ _).symm
  rw [ha, hb]
  change configNorm (atoms a P - atoms b P) ≤ _
  rw [hd]
  refine (hD _).trans (mul_le_mul_right ?_ _)
  rw [configNormOne_eq, configNormOne_eq]
  refine (lintegral_variation_atoms_le sab P).trans ?_
  refine le_trans ?_ (mul_le_mul_right (le_lintegral_variation_atoms hw.2 (scaled_injective hR0 (m + 2)) weight) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg C) hr)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hab x)) (weight_mono ?_)
  exact configDiam_le (configDiam_nonneg _) fun i j => dist_le_configDiam (fun i => scaledSite R (x.1 i)) _ _

/-! ### The join -/

private theorem configDiam_joinBase {n : ℕ} (B : Finset (Fin n)) (z : Fin (#B + 1) → Space) (z' : Fin (#Bᶜ + 1) → Space) :
    configDiam (joinBase B (z, z')) ≤ configDiam z + configDiam z' := by
  have hz := configDiam_nonneg z
  have hz' := configDiam_nonneg z'
  have h {l k k' : ℕ} (y : Fin l → Space) (hk : k < l) (hk' : k' < l) : ‖pointAt y k - pointAt y k'‖ ≤ configDiam y := by
    simp only [pointAt, hk, hk', dite_true]
    exact dist_le_configDiam y _ _
  have hr {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : #{j ∈ S | j < i} < #S + 1 :=
    (Finset.card_lt_card (Finset.filter_ssubset (p := fun j => j < i).2 ⟨i, hi, lt_irrefl i⟩)).trans (Nat.lt_succ_self _)
  have hl (S : Finset (Fin n)) : #S + 1 - 1 < #S + 1 := Nat.lt_succ_self _
  refine configDiam_le (add_nonneg hz hz') fun i j => ?_
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · simp only [joinBase, joinPoints, hi, hj, ite_true, sub_sub_sub_cancel_right]
    linarith only [h z (hr hi) (hr hj), hz']
  · simp only [joinBase, joinPoints, hi, hj, ite_true, ite_false, zero_add]
    exact (norm_sub_le _ _).trans (add_le_add (h z (hr hi) (hl B)) (h z' (hr (Finset.mem_compl.2 hj)) (hl Bᶜ)))
  · simp only [joinBase, joinPoints, hi, hj, ite_true, ite_false, zero_add]
    rw [add_comm (configDiam z)]
    exact (norm_sub_le _ _).trans (add_le_add (h z' (hr (Finset.mem_compl.2 hi)) (hl Bᶜ)) (h z (hr hj) (hl B)))
  · simp only [joinBase, joinPoints, hi, hj, ite_false, zero_add, sub_sub_sub_cancel_right]
    linarith only [h z' (hr (Finset.mem_compl.2 hi)) (hr (Finset.mem_compl.2 hj)), hz]

/-- `1 + d ≤ (1 + d₁)(1 + d₂)` for diameters with `d ≤ d₁ + d₂`. -/
private theorem weight_le_mul {m : ℕ} {a : Fin m → Space} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : configDiam a ≤ s + t) :
    weight a ≤ ENNReal.ofReal ((1 + s) ^ 400) * ENNReal.ofReal ((1 + t) ^ 400) := by
  rw [weight_eq, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith only [configDiam_nonneg a]) ?_ _)
  linarith only [h, mul_nonneg hs ht]

private theorem enorm_mul_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

private theorem normOne_joinBase_le {n : ℕ} (B : Finset (Fin n)) (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)) :
    configNormOne ((μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).map (joinBase B)).variation ≤ configNormOne μ.variation * configNormOne μ'.variation := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  have hJ := measurable_joinBase (m := #B + 1) (m' := #Bᶜ + 1) B
  have h1 : (μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).variation ≤ μ.variation.prod μ'.variation := by
    refine VectorMeasure.variation_prod_le.trans fun s => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' enorm_mul_le_one
  rw [configNormOne_eq, configNormOne_eq, configNormOne_eq]
  calc _ ≤ ∫⁻ y, weight y ∂(μ.variation.prod μ'.variation).map (joinBase B) := lintegral_mono' (VectorMeasure.variation_map_le.trans (Measure.map_mono h1 hJ)) le_rfl
    _ = ∫⁻ p, weight (joinBase B p) ∂μ.variation.prod μ'.variation := lintegral_map measurable_weight hJ
    _ ≤ ∫⁻ p, weight p.1 * weight p.2 ∂μ.variation.prod μ'.variation := by
        refine lintegral_mono fun p => ?_
        rw [weight_eq p.1, weight_eq p.2]
        exact weight_le_mul (configDiam_nonneg _) (configDiam_nonneg _) (configDiam_joinBase B p.1 p.2)
    _ = _ := lintegral_prod_mul measurable_weight.aemeasurable measurable_weight.aemeasurable

/-! ### The jump -/

private theorem normOne_jump_le {m : ℕ} (i : Fin m) (μ : SignedMeasure (Fin m → Space)) (ν : SignedMeasure Space) :
    configNormOne (signedConv μ (ν.map (edgeShift {i}))).variation ≤ configNormOne μ.variation * displacementNormOne ν.variation := by
  have hE := measurable_edgeShift ({i} : Finset (Fin m))
  have hd (x : Fin m → Space) (v : Space) : configDiam (x + edgeShift {i} v) ≤ configDiam x + ‖v‖ := by
    refine configDiam_le (add_nonneg (configDiam_nonneg _) (norm_nonneg _)) fun j k => ?_
    have h1 : ‖edgeShift {i} v j - edgeShift {i} v k‖ ≤ ‖v‖ := by
      unfold edgeShift
      split_ifs <;> simp
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (dist_le_configDiam x j k) h1)
  rw [configNormOne_eq, configNormOne_eq]
  refine (lintegral_variation_conv_le μ _ measurable_weight).trans ?_
  rw [← lintegral_mul_const _ measurable_weight]
  refine lintegral_mono fun x => ?_
  have hm : Measurable fun y : Fin m → Space => weight (x + y) := measurable_weight.comp (measurable_const_add x)
  have hv : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖v‖) ^ 400) := ((continuous_const.add continuous_norm).pow 400).measurable.ennreal_ofReal
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hm hE, displacementNormOne, ← lintegral_const_mul _ hv]
  refine lintegral_mono fun v => ?_
  rw [weight_eq x]
  exact weight_le_mul (configDiam_nonneg _) (norm_nonneg _) (hd x v)

private theorem jump_eq_conv {m : ℕ} (i : Fin m) (μ : SignedMeasure (Fin m → Space)) (ν δ : SignedMeasure Space) :
    signedConv μ ((signedConv ν δ).map (edgeShift {i})) = signedConv (δ.map (edgeShift {i})) (signedConv μ (ν.map (edgeShift {i}))) := by
  have h (x y : Space) : edgeShift ({i} : Finset (Fin m)) (x + y) = edgeShift {i} x + edgeShift {i} y := by
    funext j
    by_cases hj : j ∈ ({i} : Finset (Fin m)) <;> simp only [edgeShift, hj, ite_true, ite_false, Pi.add_apply, add_zero]
  rw [map_signedConv (measurable_edgeShift _) h, ← signedConv_assoc, signedConv_comm]

/-! ### The statement -/

/-- The bound of a displacement by `K_R - K`. -/
private theorem edge_error (m : ℕ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ I : Finset (Fin m), I.Nonempty → ∀ ρ : SignedMeasure (Fin m → Space),
    configNorm (signedConv ((signedDiff (latticeHeatLaw R) heatLaw).map (edgeShift I)) ρ) ≤ ENNReal.ofReal (C * R ^ (-2 : ℝ)) * configNormOne ρ.variation := by
  obtain ⟨c, _, C, h⟩ := latticeHeatKernelLimit
  obtain ⟨D, hD, hn⟩ := exists_edge_norm_le m
  refine ⟨D.toReal * C, fun R hR I hI ρ => (hn I hI _ ρ).trans ?_⟩
  rw [ofReal_const hD, mul_assoc]
  gcongr
  exact (h R hR).2.2.2

/-- **The errors of the lattice** (line 3654). -/
public theorem latticeKernelErrors : Phi44Eps.LatticeKernelErrors.Stmt := by
  refine ⟨fun m hm => ?_, fun n => ?_, fun m _ => ?_⟩
  · obtain ⟨c, hc, C, h⟩ := latticeHeatKernelLimit
    obtain ⟨D, hD⟩ := kernelCalculusNorms m hm
    refine ⟨(ENNReal.ofReal D).toReal * |C|, fun R hR w hw => (contact_error hc hR (h R hR).1 (fun μ => (hD μ).2) hw).trans_eq ?_⟩
    rw [ofReal_const ENNReal.ofReal_ne_top, mul_assoc]
  · obtain ⟨C, hC⟩ := edge_error n
    refine ⟨C, fun R hR B _ hB' m m' hm hm' μ μ' => ?_⟩
    subst hm hm'
    have := LocalLimit.probability_latticeHeatLaw R
    have := LocalLimit.probability_heatLaw
    rw [signedJoin_sub]
    refine (hC R hR Bᶜ hB' _).trans ?_
    gcongr
    exact normOne_joinBase_le B μ μ'
  · obtain ⟨C, hC⟩ := edge_error m
    refine ⟨C, fun R hR i μ ν => ?_⟩
    rw [jump_eq_conv]
    refine (hC R hR {i} (Finset.singleton_nonempty i) _).trans ?_
    gcongr
    exact normOne_jump_le i μ ν

end Phi44Eps.Proofs
