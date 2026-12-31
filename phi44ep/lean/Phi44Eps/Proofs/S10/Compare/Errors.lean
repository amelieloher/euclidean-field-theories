module

public import Phi44Eps.Proofs.S10.Compare.Near
import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# The equations of Section 7 with the kernel of the continuum

Paper `paper/phi44eps.tex`, lines 3646–3657. For the laws of a `LateIndex` the right sides of (e.flow.eta), (e.flow.E4), (e.flow.E6) and the loops change by `A R⁻²` if `K_R` is replaced by `K`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow

variable {C : ℝ≥0∞}

namespace LateIndex

/-! ### Sizes -/

theorem e_le (j : LateIndex C) : ENNReal.ofReal j.ε ≤ 1 := ENNReal.ofReal_le_one.2 (j.param.2.1.trans (by norm_num))

theorem coupling_pow (j : LateIndex C) (n : ℕ) : ENNReal.ofReal (runningCoupling j.ε j.g j.lam j.R) ^ n ≤ C ^ n * ENNReal.ofReal j.ε ^ n := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le j.coupling n

theorem shape_one (j : LateIndex C) (hC : C ≠ ⊤) {n : ℕ} (h2 : 2 ≤ n) (h4 : n ≤ 4) :
    cOne (latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin (2 * n) → Site) → ℝ)) ≤ C * C ^ (n - 1) * ENNReal.ofReal j.ε ^ (n - 1) := by
  have h1 := (j.sizes.shape n h2 h4).trans (mul_le_mul' le_rfl (j.coupling_pow (n - 1)))
  rw [← mul_assoc] at h1
  exact (configNormOne_lattice_le (ne_top_of_le_ne_top (by finiteness) h1)).trans h1

theorem quartic_one (j : LateIndex C) (hC : C ≠ ⊤) : cOne (latticeMeasure j.R (quarticRemainder j.ε j.g j.lam j.R : (Fin 4 → Site) → ℝ)) ≤ C * C * ENNReal.ofReal j.ε := by
  have h1 := j.sizes.quartic.trans (mul_le_mul' le_rfl j.coupling)
  rw [← mul_assoc] at h1
  exact (configNormOne_lattice_le (ne_top_of_le_ne_top (by finiteness) h1)).trans h1

theorem sextic_one (j : LateIndex C) (hC : C ≠ ⊤) : cOne (latticeMeasure j.R (sexticRemainder j.ε j.g j.lam j.R)) ≤ C * C ^ 2 * ENNReal.ofReal j.ε ^ 2 := by
  have h1 := j.sizes.sextic.trans (mul_le_mul' le_rfl (j.coupling_pow 2))
  rw [← mul_assoc] at h1
  exact (configNormOne_lattice_le (ne_top_of_le_ne_top (by finiteness) h1)).trans h1

theorem profile_one (j : LateIndex C) : dOne j.data.P ≤ C := (dOne_siteMeasure_le j.profile_summable).trans j.sizes.profile

theorem defect_one (j : LateIndex C) : dOne j.data.eta ≤ C * C * ENNReal.ofReal j.ε := by
  refine (dOne_siteMeasure_le j.defect_summable).trans (j.sizes.defect.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul' le_rfl j.coupling

theorem shape_bdd (hC : C ≠ ⊤) {n : ℕ} (h2 : 2 ≤ n) (h4 : n ≤ 4) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, cOne (latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin (2 * n) → Site) → ℝ)) ≤ A :=
  ⟨C * C ^ (n - 1), by finiteness, fun j => (j.shape_one hC h2 h4).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))⟩

theorem alpha_bdd : Bdd fun j : LateIndex C => alphaExp j.ε := by
  refine ⟨ENNReal.ofReal 2, ENNReal.ofReal_ne_top, fun j => ?_⟩
  obtain ⟨h0, h1, -⟩ := j.param
  rw [Real.enorm_of_nonneg (by unfold alphaExp; linarith)]
  exact ENNReal.ofReal_le_ofReal (by unfold alphaExp; linarith)

theorem mass_bdd : Bdd fun j : LateIndex C => runningMass j.ε j.g j.lam j.R := by
  refine ⟨ENNReal.ofReal 2, ENNReal.ofReal_ne_top, fun j => ?_⟩
  have h := abs_le.1 j.mass
  rw [Real.enorm_of_nonneg (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem scale_eq (j : LateIndex C) : scaledChi j.ε j.g j.lam j.R = (cutMass j.ε 1)⁻¹ * runningMass j.ε j.g j.lam j.R := by
  have h0 : cutMass j.ε 1 ≠ 0 := by
    intro h
    have h1 := abs_le.1 j.mass
    rw [runningMass_eq_mul_scaledChi, h, zero_mul] at h1
    linarith [h1.1]
  rw [runningMass_eq_mul_scaledChi, inv_mul_cancel_left₀ h0]

theorem scaled_bdd (hC : C ≠ ⊤) : Bdd fun j : LateIndex C => scaledChi j.ε j.g j.lam j.R := by
  simp only [scale_eq]
  exact Bdd.mul ⟨C, hC, fun j => j.scale⟩ mass_bdd

theorem coupling_bdd (hC : C ≠ ⊤) : Bdd fun j : LateIndex C => runningCoupling j.ε j.g j.lam j.R := by
  refine ⟨C, hC, fun j => ?_⟩
  rw [Real.enorm_of_nonneg j.converge.coupling_pos.le]
  exact j.coupling.trans (mul_le_of_le_one_right zero_le j.e_le)

/-! ### The loops -/

theorem near_contact2 (hC : C ≠ ⊤) : Near (fun j : LateIndex C => signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.M2) fun j => contact j.data.M2 := by
  obtain ⟨A, hA, h⟩ := shape_bdd hC (n := 2) le_rfl (by norm_num)
  exact Near.contact (by norm_num) (fun j => j.shape_weight (n := 2) (by norm_num) rfl) hA h

theorem near_contact3 (hC : C ≠ ⊤) : Near (fun j : LateIndex C => signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.M3) fun j => contact j.data.M3 := by
  obtain ⟨A, hA, h⟩ := shape_bdd hC (n := 3) (by norm_num) (by norm_num)
  exact Near.contact (by norm_num) (fun j => j.shape_weight (n := 3) (by norm_num) rfl) hA h

theorem near_contact4 (hC : C ≠ ⊤) : Near (fun j : LateIndex C => signedConfigTrace (latticeHeatDensity j.R) (m := 6) j.data.M4) fun j => contact j.data.M4 := by
  obtain ⟨A, hA, h⟩ := shape_bdd hC (n := 4) (by norm_num) (by norm_num)
  exact Near.contact (by norm_num) (fun j => j.shape_weight (n := 4) (by norm_num) rfl) hA h

theorem reads_contact2 (j : LateIndex C) : Reads j.R (contactShape j.R (shapeWeight j.ε j.g j.lam j.R) : (Fin 2 → Site) → ℝ) (signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.M2) :=
  reads_contact (m := 1) j.pos (j.shape_weight (n := 2) (by norm_num) rfl)

theorem reads_contact3 (j : LateIndex C) : Reads j.R (contactShape j.R (shapeWeight j.ε j.g j.lam j.R) : (Fin 4 → Site) → ℝ) (signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.M3) :=
  reads_contact (m := 3) j.pos (j.shape_weight (n := 3) (by norm_num) rfl)

theorem reads_contact4 (j : LateIndex C) : Reads j.R (contactShape j.R (shapeWeight j.ε j.g j.lam j.R) : (Fin 6 → Site) → ℝ) (signedConfigTrace (latticeHeatDensity j.R) (m := 6) j.data.M4) :=
  reads_contact (m := 5) j.pos (j.shape_weight (n := 4) (by norm_num) rfl)

theorem factor_bdd (hC : C ≠ ⊤) (n : ℕ) (d : ℝ) : Bdd fun j : LateIndex C => alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R ^ n / d := by
  have h (n : ℕ) : Bdd fun j : LateIndex C => scaledChi j.ε j.g j.lam j.R ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using Bdd.const 1
    | succ n ih => simpa only [pow_succ] using ih.mul (scaled_bdd hC)
  simpa only [div_eq_mul_inv] using ((alpha_bdd.mul mass_bdd).mul (h n)).mul (Bdd.const d⁻¹)

theorem rho_near (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, ‖j.data.rho - alphaExp j.ε * j.data.y * j.data.x ^ 2 / 2 * contact j.data.M2 Set.univ‖ₑ ≤ A * j.err := by
  obtain ⟨A, hA, h⟩ := (near_contact2 hC).mass (by norm_num)
  obtain ⟨B, hB, hb⟩ := factor_bdd (C := C) hC 2 2
  refine ⟨B * A, by finiteness, fun j => ?_⟩
  have h1 : j.data.rho = alphaExp j.ε * j.data.y * j.data.x ^ 2 / 2 * signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.M2 Set.univ := by
    rw [← j.reads_contact2.mass.tsum_eq]
    exact (loopMasses _ _ _ _ j.param j.pos j.finite).2.1
  rw [h1, ← mul_sub, enorm_mul]
  exact (mul_le_mul' (hb j) (h j)).trans_eq (mul_assoc _ _ _).symm

theorem tau_near (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, ‖j.data.tau - alphaExp j.ε * j.data.y * j.data.x / 12 * contact j.data.M3 Set.univ‖ₑ ≤ A * j.err := by
  obtain ⟨A, hA, h⟩ := (near_contact3 hC).mass (by norm_num)
  obtain ⟨B, hB, hb⟩ := factor_bdd (C := C) hC 1 12
  refine ⟨B * A, by finiteness, fun j => ?_⟩
  have h1 : j.data.tau = alphaExp j.ε * j.data.y * j.data.x / 12 * signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.M3 Set.univ := by
    rw [← j.reads_contact3.mass.tsum_eq]
    have h2 := (loopMasses _ _ _ _ j.param j.pos j.finite).2.2.1
    have hg := j.converge.coupling_pos.ne'
    change runningCoupling j.ε j.g j.lam j.R * couplingLoop j.ε j.g j.lam j.R = _
    rw [h2, shapeMass]
    change _ = alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R / 12 * _
    field_simp
  simp only [pow_one] at hb
  rw [h1, ← mul_sub, enorm_mul]
  exact (mul_le_mul' (hb j) (h j)).trans_eq (mul_assoc _ _ _).symm

/-! ### The forcings -/

private theorem smul_pin {m : ℕ} [NeZero m] (c : LateIndex C → ℝ) (μ : LateIndex C → SignedMeasure (Fin m → Space)) : Near (fun j => c j • (μ j).map pinConfig) fun j => c j • μ j :=
  Near.of_zero fun j => by
    have e : c j • (μ j).map pinConfig - c j • μ j = c j • ((μ j).map pinConfig - μ j) := VectorMeasure.ext fun s _ => by
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine le_antisymm ((configNorm_smul_le _ _).trans ?_) zero_le
    rw [configNorm_pin, mul_zero]

theorem eta_near (hC : C ≠ ⊤) : Near (fun j : LateIndex C => j.data.eta.map displacementConfig) fun j => j.data.etaModel (alphaExp j.ε) := by
  have h (j : LateIndex C) : j.data.eta.map displacementConfig =
      j.data.rho • j.data.P.map displacementConfig - (alphaExp j.ε * j.data.y * j.data.x ^ 2 / 2) • signedConfigTrace (latticeHeatDensity j.R) (m := 2) j.data.M2 := by
    refine (reads_displacement j.defect_summable).2.symm.trans ((((reads_displacement j.profile_summable).smul _).sub (j.reads_contact2.smul _)).congr fun x => ?_).2
    have h0 : x.1 0 = 0 := x.2 0 rfl
    have hx : (![0, x.1 1] : Fin 2 → Site) = x.1 := by
      funext i
      fin_cases i
      · exact h0.symm
      · rfl
    rw [h0, sub_zero, profileDefect, hx]
    rfl
  simp only [h]
  exact Near.sub (by norm_num) (Near.refl _) ((near_contact2 hC).smul (factor_bdd hC 2 2))

theorem F4_near (hC : C ≠ ⊤) : Near (fun j : LateIndex C => j.data.F4) fun j => j.data.quarticModel (alphaExp j.ε) := by
  have h (j : LateIndex C) : j.data.F4 = (6 * j.data.tau) • (quarticT j.data.P).map pinConfig -
      (alphaExp j.ε * j.data.y * j.data.x / 2) • signedConfigTrace (latticeHeatDensity j.R) (m := 4) j.data.M3 - (6 * j.data.g) • (quarticD j.data.P j.data.eta).map pinConfig := by
    refine ((((reads_quarticT j.profile_summable).2.smul _).sub (j.reads_contact3.smul _)).sub ((reads_quarticD j.profile_summable j.defect_summable).smul _) |>.congr fun x => ?_).2
    rw [quarticForcing, mul_assoc 6 (runningCoupling j.ε j.g j.lam j.R)]
    rfl
  simp only [h]
  have hf := factor_bdd (C := C) hC 1 2
  simp only [pow_one] at hf
  exact ((smul_pin _ _).sub (by norm_num) ((near_contact3 hC).smul hf)).sub (by norm_num) (smul_pin _ _)

private theorem triple {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) : #B + 1 = 4 ∧ #Bᶜ + 1 = 4 ∧ B.Nonempty ∧ Bᶜ.Nonempty := by
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  exact ⟨by omega, by omega, card_pos.1 (by omega), card_pos.1 (by omega)⟩

private theorem quarticTree_reindex {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Site) :
    quarticTree ε g lam R (x ∘ e) = quarticTree ε g lam R x :=
  tsum_congr fun w => e.prod_comp fun i => profileWeight ε g lam R (x i - w)

theorem F6_near (hC : C ≠ ⊤) : Near (fun j : LateIndex C => j.data.F6) fun j => j.data.sexticModel (alphaExp j.ε) := by
  have h (j : LateIndex C) : j.data.F6 = (alphaExp j.ε * j.data.y * j.data.x) •
        (∑ B ∈ tripleSplits, ((signedJoin (latticeHeatLaw j.R) B j.data.M2 j.data.M2).map pinConfig -
          (36 * j.data.g ^ 2) • (signedJoin (latticeHeatLaw j.R) B ((quarticT j.data.P).map pinConfig) ((quarticT j.data.P).map pinConfig)).map pinConfig) -
          (1 / 2 : ℝ) • signedConfigTrace (latticeHeatDensity j.R) (m := 6) j.data.M4) -
      (36 * j.data.x) • (∑ B ∈ tripleSplits, (j.data.g ^ 2 • (sexticD j.data.P j.data.eta B).map pinConfig +
        (j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau)) • (sexticT j.data.P B).map pinConfig)) := by
    have hT := reads_quarticT (ε := j.ε) (g := j.g) (lam := j.lam) (R := j.R) j.profile_summable
    refine (((Reads.sub (Reads.sum tripleSplits fun B hB => ?_) (j.reads_contact4.smul _)).smul _).sub ((Reads.sum tripleSplits fun B _ =>
      ((reads_sexticD j.profile_summable j.defect_summable B).smul _).add ((reads_sexticT j.profile_summable B).smul _)).smul _) |>.congr
        (w := fun x => alphaExp j.ε * j.data.y * j.data.x * (∑ B ∈ tripleSplits, (joinShape j.R B (shapeWeight j.ε j.g j.lam j.R) (shapeWeight j.ε j.g j.lam j.R) x -
          36 * j.data.g ^ 2 * joinShape j.R B (quarticTree j.ε j.g j.lam j.R) (quarticTree j.ε j.g j.lam j.R) x) - 1 / 2 * contactShape j.R (shapeWeight j.ε j.g j.lam j.R) x) -
          36 * j.data.x * ∑ B ∈ tripleSplits, (j.data.g ^ 2 * sexticTreeDeriv j.ε j.g j.lam j.R (profileDefect j.ε j.g j.lam j.R) B x +
            (j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau)) * sexticTree j.ε j.g j.lam j.R B x)) fun x => ?_).2
    · obtain ⟨b1, b2, -, -⟩ := triple hB
      have h2 := reads_join (R := j.R) b1 b2 (quarticTree j.ε j.g j.lam j.R) quarticTree_reindex hT.1
      rw [hT.2.2] at h2
      exact (reads_join b1 b2 (shapeWeight j.ε j.g j.lam j.R) (fun e x => Present.shapeWeight_reindex e x) (j.shape_weight (n := 2) (by norm_num) rfl)).sub (h2.smul _)
    · have e1 : ∑ B ∈ tripleSplits, (j.data.g ^ 2 * sexticTreeDeriv j.ε j.g j.lam j.R (profileDefect j.ε j.g j.lam j.R) B x.1 +
            (j.data.g ^ 2 * j.data.rho - 2 * (j.data.g * j.data.tau)) * sexticTree j.ε j.g j.lam j.R B x.1) =
          runningCoupling j.ε j.g j.lam j.R ^ 2 * ∑ B ∈ tripleSplits, (sexticTreeDeriv j.ε j.g j.lam j.R (profileDefect j.ε j.g j.lam j.R) B x.1 +
            (massLoop j.ε j.g j.lam j.R - 2 * couplingLoop j.ε j.g j.lam j.R) * sexticTree j.ε j.g j.lam j.R B x.1) := by
        rw [mul_sum]
        refine sum_congr rfl fun B _ => ?_
        change runningCoupling j.ε j.g j.lam j.R ^ 2 * _ + (runningCoupling j.ε j.g j.lam j.R ^ 2 * massLoop j.ε j.g j.lam j.R -
          2 * (runningCoupling j.ε j.g j.lam j.R * (runningCoupling j.ε j.g j.lam j.R * couplingLoop j.ε j.g j.lam j.R))) * _ = _
        ring
      rw [e1, sexticForcing]
      change _ = alphaExp j.ε * runningMass j.ε j.g j.lam j.R * scaledChi j.ε j.g j.lam j.R * _ - 36 * scaledChi j.ε j.g j.lam j.R * _
      rw [neg_add_eq_sub]
      congr 1
      ring
  simp only [h]
  have hx := scaled_bdd (C := C) hC
  have hf := factor_bdd (C := C) hC 1 1
  simp only [pow_one, div_one] at hf
  have hg2 : Bdd fun j : LateIndex C => 36 * j.data.g ^ 2 := by
    simp only [sq]
    exact (Bdd.const 36).mul ((coupling_bdd (C := C) hC).mul (coupling_bdd hC))
  obtain ⟨A, hA, hM⟩ : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, cOne j.data.M2 ≤ A := shape_bdd hC (n := 2) le_rfl (by norm_num)
  have hPi (j : LateIndex C) : cOne ((quarticT j.data.P).map pinConfig) ≤ C ^ 4 := by
    refine (cOne_pin_le _).trans ((cOne_tree_le _ _).trans ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ zero_le j.profile_one 4
  refine Near.sub (by norm_num) (Near.smul hf (Near.sub (by norm_num) (Near.sum (by norm_num) _ fun B hB => ?_) ((near_contact4 hC).smul (Bdd.const _)))) (Near.smul ((Bdd.const 36).mul hx)
    (Near.sum (by norm_num) _ fun B _ => (smul_pin _ _).add (by norm_num) (smul_pin _ _)))
  obtain ⟨b1, b2, b3, b4⟩ := triple hB
  exact ((Near.pin _).trans (by norm_num) (Near.join (by norm_num) b3 b4 b1 b2 hA (fun j => ⟨hM j, hM j⟩) (fun j => by rw [sub_self, configNorm_zero]) fun j => by rw [sub_self, configNorm_zero])).sub
    (by norm_num) (Near.smul hg2 ((Near.pin _).trans (by norm_num) (Near.join (by norm_num) b3 b4 b1 b2 (ENNReal.pow_ne_top hC) (fun j => ⟨hPi j, hPi j⟩) (fun j => configNorm_pin _) fun j => configNorm_pin _)))

end LateIndex

end Phi44Eps.Proofs.Compare
