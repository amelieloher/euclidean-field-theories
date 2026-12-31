module

public import Phi44Eps.Proofs.S10.Compare.Near
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Phi44Eps.Proofs.S10.Calculus.JoinForm
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S10.Compare.Along
import Phi44Eps.Proofs.S10.Compare.Errors
import Phi44Eps.Proofs.S10.Compare.Evolve
import Phi44Eps.Proofs.S10.Compare.Jumps
import Phi44Eps.Proofs.S10.Compare.Linear
import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The norms `‖·‖₁` of the derivatives

Paper `paper/phi44eps.tex`, lines 3656–3667. The norms `‖·‖₁` of `Ṗ`, `Ė₄` and `Ė₆` are bounded for all laws at late lengths. The only new term is `F₆`: the joins and the contacts are bounded in `‖·‖₁` as well.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow KernelNorm

variable {C : ℝ≥0∞} {R : ℝ}

/-! ### The join -/

private theorem configNormOne_eq {m : ℕ} (μ : Measure (Fin m → Space)) : configNormOne μ = ∫⁻ z, weight z ∂μ := by simp only [configNormOne, weight_eq]

private theorem configDiam_joinBase {n : ℕ} (B : Finset (Fin n)) (z : Fin (#B + 1) → Space) (z' : Fin (#Bᶜ + 1) → Space) : configDiam (joinBase B (z, z')) ≤ configDiam z + configDiam z' := by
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

private theorem weight_mono {m k : ℕ} {a : Fin m → Space} {b : Fin k → Space} (h : configDiam a ≤ configDiam b) : weight a ≤ weight b := by
  rw [weight_eq, weight_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (add_nonneg zero_le_one (configDiam_nonneg a)) (add_le_add le_rfl h) _)

private theorem weight_le_mul {m : ℕ} {a : Fin m → Space} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : configDiam a ≤ s + t) :
    weight a ≤ ENNReal.ofReal ((1 + s) ^ 400) * ENNReal.ofReal ((1 + t) ^ 400) := by
  rw [weight_eq, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith only [configDiam_nonneg a]) ?_ _)
  linarith only [h, mul_nonneg hs ht]

private theorem enorm_mul_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

private theorem cOne_joinBase_le {n : ℕ} (B : Finset (Fin n)) (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)) :
    cOne ((μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).map (joinBase B)) ≤ cOne μ * cOne μ' := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  have hJ := measurable_joinBase (m := #B + 1) (m' := #Bᶜ + 1) B
  have h1 : (μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).variation ≤ μ.variation.prod μ'.variation := by
    refine VectorMeasure.variation_prod_le.trans fun s => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' enorm_mul_le_one
  rw [cOne, cOne, cOne, configNormOne_eq, configNormOne_eq, configNormOne_eq]
  calc _ ≤ ∫⁻ y, weight y ∂(μ.variation.prod μ'.variation).map (joinBase B) := lintegral_mono' (VectorMeasure.variation_map_le.trans (Measure.map_mono h1 hJ)) le_rfl
    _ = ∫⁻ p, weight (joinBase B p) ∂μ.variation.prod μ'.variation := lintegral_map measurable_weight hJ
    _ ≤ ∫⁻ p, weight p.1 * weight p.2 ∂μ.variation.prod μ'.variation := by
        refine lintegral_mono fun p => ?_
        rw [weight_eq p.1, weight_eq p.2]
        exact weight_le_mul (configDiam_nonneg _) (configDiam_nonneg _) (configDiam_joinBase B p.1 p.2)
    _ = _ := lintegral_prod_mul measurable_weight.aemeasurable measurable_weight.aemeasurable

theorem cOne_join_le (κ : Measure Space) [IsFiniteMeasure κ] {n l l' : ℕ} (B : Finset (Fin n)) (h : #B + 1 = l) (h' : #Bᶜ + 1 = l') (μ : SignedMeasure (Fin l → Space)) (μ' : SignedMeasure (Fin l' → Space)) :
    cOne (signedJoin κ B μ μ') ≤ dOne (signedDiff κ 0) * (cOne μ * cOne μ') := by
  subst h h'
  rw [signedJoin_eq_conv]
  exact (cOne_edge_le _ _ _).trans (mul_le_mul' le_rfl (cOne_joinBase_le B μ μ'))

/-! ### The contact -/

private theorem exists_contact_one : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (l : ℕ) (w : (Fin (l + 2) → Site) → ℝ), (Summable fun x : PinnedFamily Site (l + 2) => |w x.1|) →
    cOne (signedConfigTrace (latticeHeatDensity R) (latticeMeasure R w)) ≤ D * shapeSum R w := by
  obtain ⟨D, hD, h⟩ := Present.exists_scaledKernel_bound
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, fun R hR l w hw => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨h1, h2⟩ := trace_latticeMeasure hR0 hw
  rw [h2, cOne, configNormOne_eq]
  refine (lintegral_variation_atoms_le h1 _).trans ?_
  rw [shapeSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hk : 0 ≤ R ^ 3 * smoothingKernel R (x.1 (Fin.natAdd l 0) - x.1 (Fin.natAdd l 1)) := mul_nonneg (pow_nonneg hR0.le _) (FlowRunning.smoothingKernel_nonneg R _)
  rw [abs_mul, abs_of_nonneg hk, mul_comm |w x.1|, ENNReal.ofReal_mul hk, mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (h R hR _)) (mul_le_mul' le_rfl ?_)
  rw [shapeSize]
  refine weight_mono (configDiam_le (configDiam_nonneg _) fun i j => ?_)
  exact dist_le_configDiam (fun i => scaledSite R (x.1 i)) (Fin.castAdd 2 i) (Fin.castAdd 2 j)

/-! ### The data -/

/-- A family of measures that is bounded in `‖·‖₁`. -/
@[expose] def BddOne {m : ℕ} (μ : LateIndex C → SignedMeasure (Fin m → Space)) : Prop := ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j, cOne (μ j) ≤ A

section BddOne

variable {m : ℕ} {μ ν : LateIndex C → SignedMeasure (Fin m → Space)}

theorem BddOne.add (h : BddOne μ) (h' : BddOne ν) : BddOne fun j => μ j + ν j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, by finiteness, fun j => (cOne_add_le _ _).trans (add_le_add (h j) (h' j))⟩

theorem BddOne.sub (h : BddOne μ) (h' : BddOne ν) : BddOne fun j => μ j - ν j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, by finiteness, fun j => (cOne_sub_le _ _).trans (add_le_add (h j) (h' j))⟩

theorem BddOne.smul (h : BddOne μ) {c : LateIndex C → ℝ} (hc : Bdd c) : BddOne fun j => c j • μ j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, hc⟩ := hc
  exact ⟨B * A, by finiteness, fun j => (cOne_smul_le _ _).trans (mul_le_mul' (hc j) (h j))⟩

theorem BddOne.sum {κ : Type*} (s : Finset κ) {μ : κ → LateIndex C → SignedMeasure (Fin m → Space)} (h : ∀ k ∈ s, BddOne (μ k)) : BddOne fun j => ∑ k ∈ s, μ k j := by
  choose! A hA h using h
  exact ⟨∑ k ∈ s, A k, ENNReal.sum_ne_top.2 hA, fun j => (cOne_sum_le _ _).trans (sum_le_sum fun k hk => h k hk j)⟩

theorem BddOne.pin [NeZero m] (h : BddOne μ) : BddOne fun j => (μ j).map pinConfig := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun j => (cOne_pin_le _).trans (h j)⟩

/-- Laws of displacements that are bounded in `‖·‖₁`. -/
@[expose] def BddLaw (η : LateIndex C → SignedMeasure Space) : Prop := ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j, dOne (η j) ≤ A

theorem BddOne.tree {n : ℕ} (I : Fin n → Finset (Fin m)) {η : Fin n → LateIndex C → SignedMeasure Space} (h : ∀ e, BddLaw (η e)) : BddOne fun j => treeMeasure I fun e => η e j := by
  choose A hA h using h
  exact ⟨∏ e, A e, ENNReal.prod_ne_top fun e _ => hA e, fun j => (cOne_tree_le _ _).trans (prod_le_prod fun e _ => h e j)⟩

theorem BddOne.jumps {Q : LateIndex C → SignedMeasure Space} (hQ : BddLaw Q) {c : LateIndex C → ℝ} (hc : Bdd c) (h : BddOne μ) : BddOne fun j => jumps (Q j) (c j) (μ j) := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, hQ⟩ := hQ
  obtain ⟨D, hD, hc⟩ := hc
  exact ⟨D * (m * (B * A + A)), by finiteness, fun j => (cOne_jumps_le _ _ _).trans (mul_le_mul' (hc j) (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hQ j) (h j)) (h j))))⟩

end BddOne

namespace LateIndex

private theorem triple {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) : #B + 1 = 4 ∧ #Bᶜ + 1 = 4 := by
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  exact ⟨by omega, by omega⟩


theorem P_bdd (hC : C ≠ ⊤) : BddLaw fun j : LateIndex C => j.data.P := ⟨C, hC, fun j => j.profile_one⟩

theorem K_bdd (hC : C ≠ ⊤) : BddLaw fun j : LateIndex C => j.data.K := ⟨C, hC, fun j => (dOne_siteMeasure_le (kernel_summable j.R)).trans j.kernel⟩

theorem law_bdd (hC : C ≠ ⊤) : BddLaw fun j : LateIndex C => signedConv j.data.P j.data.K :=
  ⟨C * C, by finiteness, fun j => (dOne_conv_le _ _).trans (mul_le_mul' j.profile_one ((dOne_siteMeasure_le (kernel_summable j.R)).trans j.kernel))⟩

theorem eta_bdd (hC : C ≠ ⊤) : BddLaw fun j : LateIndex C => j.data.eta := ⟨C * C, by finiteness, fun j => j.defect_one.trans (mul_le_of_le_one_right zero_le j.e_le)⟩

theorem E4_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.E4 := ⟨C * C, by finiteness, fun j => (j.quartic_one hC).trans (mul_le_of_le_one_right zero_le j.e_le)⟩

theorem E6_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.E6 := ⟨C * C ^ 2, by finiteness, fun j => (j.sextic_one hC).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))⟩

theorem F4_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.F4 := by
  refine ⟨C * C ^ 2, by finiteness, fun j => ?_⟩
  have h1 := j.sizes.forcing.trans (mul_le_mul' le_rfl ((j.coupling_pow 2).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))))
  exact (configNormOne_lattice_le (ne_top_of_le_ne_top (by finiteness) h1)).trans h1

theorem rho_bdd : Bdd fun j : LateIndex C => j.data.rho := by
  refine ⟨1, ENNReal.one_ne_top, fun j => ?_⟩
  have h0 := (runningEquations _ _ _ _ j.param j.pos j.finite).2.1
  change ‖massLoop j.ε j.g j.lam j.R‖ₑ ≤ 1
  rw [Real.enorm_of_nonneg h0]
  exact ENNReal.ofReal_le_one.2 (j.loop.trans (by norm_num))

theorem tau_bdd (hC : C ≠ ⊤) : Bdd fun j : LateIndex C => j.data.tau := by
  obtain ⟨A, hA, h⟩ := tau_near hC
  obtain ⟨B, hB, hb⟩ : Bdd fun j : LateIndex C => alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R / 12 := by simpa only [pow_one] using factor_bdd (C := C) hC 1 12
  obtain ⟨D, hD, hd⟩ := exists_contact_le 4 (by norm_num)
  obtain ⟨M, hM, hm⟩ := shape_bdd hC (n := 3) (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := kernelCalculusNorms 4 (by norm_num)
  obtain ⟨K', hK'⟩ := kernelCalculusNorms 6 (by norm_num)
  refine ⟨A + B * (ENNReal.ofReal K * (D * (ENNReal.ofReal K' * M))), by finiteness, fun j => ?_⟩
  have h1 : ‖j.data.tau‖ₑ ≤ ‖j.data.tau - alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.M3 Set.univ‖ₑ + ‖alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.M3 Set.univ‖ₑ := by
    simpa using enorm_add_le (j.data.tau - alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.M3 Set.univ) (alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.M3 Set.univ)
  refine h1.trans (add_le_add ((h j).trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos j.one_le (by norm_num))))) ?_)
  rw [enorm_mul]
  refine mul_le_mul' (hb j) ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact (hK _).1.trans (mul_le_mul' le_rfl ((hd _).trans (mul_le_mul' le_rfl ((hK' _).2.trans (mul_le_mul' le_rfl (hm j))))))

private theorem pair6_bdd (B : Finset (Fin 6)) {η₀ : LateIndex C → SignedMeasure Space} {η : Fin 6 → LateIndex C → SignedMeasure Space} (h₀ : BddLaw η₀) (h : ∀ i, BddLaw (η i)) :
    BddOne fun j => pair6 B (η₀ j) fun i => η i j := by
  obtain ⟨A, hA, h1⟩ := BddOne.tree (Fin.cons (α := fun _ => Finset (Fin 6)) Bᶜ fun i => {i}) (η := Fin.cons (α := fun _ => LateIndex C → SignedMeasure Space) η₀ η) fun e => by
    refine Fin.cases ?_ (fun i => ?_) e
    exacts [h₀, h i]
  refine ⟨A, hA, fun j => le_of_eq_of_le ?_ (h1 j)⟩
  change cOne (treeMeasure _ _) = _
  congr 2
  funext e
  refine Fin.cases ?_ (fun i => ?_) e <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem F6_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.F6 := by
  have hf : Bdd fun j : LateIndex C => alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R := by simpa only [pow_one, div_one] using factor_bdd (C := C) hC 1 1
  have hx : Bdd fun j : LateIndex C => 36 * j.data.x := (Bdd.const 36).mul (scaled_bdd (C := C) hC)
  have hg : Bdd fun j : LateIndex C => j.data.g := coupling_bdd (C := C) hC
  have hg2 : Bdd fun j : LateIndex C => j.data.g ^ 2 := by simpa only [sq] using hg.mul hg
  have hP := P_bdd hC
  have hη := eta_bdd hC
  have hM : BddOne fun j : LateIndex C => j.data.M2 := shape_bdd hC (n := 2) le_rfl (by norm_num)
  have hT : BddOne fun j : LateIndex C => (quarticT j.data.P).map pinConfig := (BddOne.tree (fun i : Fin 4 => {i}) (η := fun _ j => j.data.P) fun _ => hP).pin
  have hJ {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) {μ : LateIndex C → SignedMeasure (Fin 4 → Space)} (h : BddOne μ) : BddOne fun j : LateIndex C => (signedJoin (latticeHeatLaw j.R) B (μ j) (μ j)).map pinConfig := by
    obtain ⟨A, hA, h⟩ := h
    obtain ⟨K, hK, hk⟩ := K_bdd hC
    refine BddOne.pin ⟨K * (A * A), by finiteness, fun j => ?_⟩
    have := LocalLimit.probability_latticeHeatLaw j.R
    refine (cOne_join_le (latticeHeatLaw j.R) B (triple hB).1 (triple hB).2 _ _).trans (mul_le_mul' ?_ (mul_le_mul' (h j) (h j)))
    rw [atoms_heatLaw]
    exact hk j
  have hc : BddOne fun j : LateIndex C => latticeMeasure j.R (contactShape j.R (shapeWeight j.ε j.g j.lam j.R) : (Fin 6 → Site) → ℝ) := by
    obtain ⟨D, hD, h⟩ := exists_contact_one
    refine ⟨D * (C * C ^ 3), by finiteness, fun j => ?_⟩
    change cOne (latticeMeasure j.R (contactShape j.R (shapeWeight j.ε j.g j.lam j.R) : (Fin 6 → Site) → ℝ)) ≤ _
    rw [j.reads_contact4.2]
    refine (h j.R j.one_le 6 _ (j.shape_weight (n := 4) (by norm_num) rfl).2).trans (mul_le_mul' le_rfl ?_)
    exact (j.sizes.shape 4 (by norm_num) le_rfl).trans (mul_le_mul' le_rfl ((j.coupling_pow 3).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))))
  have hu (x i : Fin 6) : BddLaw fun j : LateIndex C => Function.update (fun _ => j.data.P) x j.data.eta i := by
    by_cases hi : i = x
    · subst hi; simpa only [Function.update_self] using hη
    · simpa only [Function.update_of_ne hi] using hP
  have hD (B : Finset (Fin 6)) : BddOne fun j : LateIndex C => sexticD j.data.P j.data.eta B :=
    (pair6_bdd B hη (η := fun _ j => j.data.P) fun _ => hP).add (BddOne.sum univ (μ := fun x j => pair6 B j.data.P (Function.update (fun _ => j.data.P) x j.data.eta))
      fun x _ => pair6_bdd B hP (η := fun i j => Function.update (fun _ => j.data.P) x j.data.eta i) (hu x))
  have hS (B : Finset (Fin 6)) : BddOne fun j : LateIndex C => sexticT j.data.P B := pair6_bdd B hP (η := fun _ j => j.data.P) fun _ => hP
  have hr : Bdd fun j : LateIndex C => j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau) := by
    have h1 := (hg2.mul (rho_bdd)).add ((Bdd.const (-2)).mul (hg.mul (tau_bdd hC)))
    obtain ⟨A, hA, h1⟩ := h1
    refine ⟨A, hA, fun j => ?_⟩
    beta_reduce
    rw [show j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau) = j.data.g ^ 2 * j.data.rho + -2 * (j.data.g * j.data.tau) by ring]
    exact h1 j
  have h36 : Bdd fun j : LateIndex C => 36 * j.data.g ^ 2 := (Bdd.const 36).mul hg2
  have key := (((BddOne.sum tripleSplits (μ := fun B (j : LateIndex C) => (signedJoin (latticeHeatLaw j.R) B j.data.M2 j.data.M2).map pinConfig -
      (36 * j.data.g ^ 2) • (signedJoin (latticeHeatLaw j.R) B ((quarticT j.data.P).map pinConfig) ((quarticT j.data.P).map pinConfig)).map pinConfig) fun B hB => (hJ hB hM).sub ((hJ hB hT).smul h36)).sub
      (hc.smul (Bdd.const (1 / 2)))).smul hf).sub ((BddOne.sum tripleSplits (μ := fun B (j : LateIndex C) => j.data.g ^ 2 • (sexticD j.data.P j.data.eta B).map pinConfig +
        (j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau)) • (sexticT j.data.P B).map pinConfig) fun B _ => ((hD B).pin.smul hg2).add ((hS B).pin.smul hr)).smul hx)
  obtain ⟨A, hA, h⟩ := key
  refine ⟨A, hA, fun j => ?_⟩
  have e : j.data.F6 = _ := (forcing_formula j.param j.pos j.finite j.data rfl).2
  change cOne j.data.F6 ≤ A
  rw [e]
  exact h j

theorem rate_bdd : Bdd fun j : LateIndex C => alphaExp j.ε * j.data.y := Bdd.mul alpha_bdd mass_bdd

private theorem eps_bdd : Bdd fun j : LateIndex C => j.ε := ⟨1, ENNReal.one_ne_top, fun j => by rw [Real.enorm_of_nonneg j.param.1]; exact j.e_le⟩

theorem E4dot_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.E4dot :=
  ((BddOne.jumps (law_bdd hC) (rate_bdd) (E4_bdd hC)).add ((E4_bdd hC).smul (eps_bdd.add ((Bdd.const 4).mul (rho_bdd))))).add (F4_bdd hC)

theorem E6dot_bdd (hC : C ≠ ⊤) : BddOne fun j : LateIndex C => j.data.E6dot := by
  have h : Bdd fun j : LateIndex C => -(6 - 3 * alphaExp j.ε - 6 * j.data.rho) := by
    obtain ⟨A, hA, h⟩ := ((Bdd.const (C := C) (-6)).add ((Bdd.const 3).mul alpha_bdd)).add ((Bdd.const 6).mul (rho_bdd))
    refine ⟨A, hA, fun j => ?_⟩
    beta_reduce
    rw [show -(6 - 3 * alphaExp j.ε - 6 * j.data.rho) = -6 + 3 * alphaExp j.ε + 6 * j.data.rho by ring]
    exact h j
  exact ((BddOne.jumps (law_bdd hC) (rate_bdd) (E6_bdd hC)).add ((E6_bdd hC).smul h)).add (F6_bdd hC)

theorem Pdot_bdd (hC : C ≠ ⊤) : BddLaw fun j : LateIndex C => j.data.Pdot := by
  obtain ⟨A, hA, h1⟩ := law_bdd hC
  obtain ⟨B, hB, h2⟩ := P_bdd hC
  obtain ⟨D, hD, h3⟩ := eta_bdd hC
  obtain ⟨E, hE, h4⟩ := rate_bdd
  exact ⟨E * (A * B + B) + D, by finiteness, fun j => (dOne_add_le _ _).trans (add_le_add ((dOne_smul_le _ _).trans (mul_le_mul' (h4 j)
    ((dOne_sub_le _ _).trans (add_le_add ((dOne_conv_le _ _).trans (mul_le_mul' (h1 j) (h2 j))) (h2 j))))) (h3 j))⟩

end LateIndex

end Phi44Eps.Proofs.Compare
