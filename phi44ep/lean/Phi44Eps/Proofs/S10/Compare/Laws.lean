module

public import Phi44Eps.Proofs.S10.Compare.Near
import Phi44Eps.Proofs.S10.Compare.Errors
import Phi44Eps.Proofs.S10.Compare.Linear
import Phi44Eps.Proofs.S10.Compare.Loops
import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S10.LateLaw.Evolution
import Phi44Eps.Proofs.S10.LocalLimit.HeatLimit
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Proof
import Phi44Eps.Proofs.S7.Norms.Trees

/-!
# A late law satisfies the equations of the continuum

Paper `paper/phi44eps.tex`, lines 3646–3667 and 3680–3690. The laws of a `LateIndex` satisfy `IsLate` with one constant, for every number `s` with `R⁻² ≤ ε² s`; and so do their images under an orthogonal map of `ℝ³`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow KernelNorm

variable {C : ℝ≥0∞} {m : ℕ}

/-! ### Masses -/

theorem mass_conv {G : Type*} [MeasurableSpace G] [Add G] [MeasurableAdd₂ G] (α β : SignedMeasure G) : signedConv α β Set.univ = α Set.univ * β Set.univ := by
  rw [← mass_univ, integral_conv α β (f := fun _ => 1) measurable_const (B := 1) fun _ => by simp]
  simp only [mass_univ]
  have h : (fun _ : G => β Set.univ) = fun _ => β Set.univ • (1 : ℝ) := by funext; rw [smul_eq_mul, mul_one]
  rw [h, VectorMeasure.integral_fun_smul, mass_univ, smul_eq_mul, mul_comm]

theorem mass_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) : μ.map φ Set.univ = μ Set.univ := by
  rw [VectorMeasure.map_apply _ hφ MeasurableSet.univ, Set.preimage_univ]

theorem mass_jumps {Q : SignedMeasure Space} (hQ : Q Set.univ = 1) (j : ℝ) (μ : SignedMeasure (Fin m → Space)) : jumps Q j μ Set.univ = 0 := by
  have h (i : Fin m) : (signedConv μ (Q.map (edgeShift {i})) - μ) Set.univ = 0 := by
    rw [_root_.sub_apply, mass_conv, mass_map _ (measurable_edgeShift _), hQ, mul_one, sub_self]
  rw [jumps, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [h, sum_const_zero, smul_zero]

namespace LateIndex

theorem P_mass (j : LateIndex C) : j.data.P Set.univ = 1 := siteMeasure_mass j.converge.profile.2

theorem K_mass (j : LateIndex C) : j.data.K Set.univ = 1 := siteMeasure_mass (Present.hasSum_kernel j.R)

theorem E4_mass (j : LateIndex C) : j.data.E4 Set.univ = 0 := (mass_lattice j.quartic_weight.2).trans (shapeMass_quarticRemainder j.param j.pos j.finite)

theorem F4_mass (j : LateIndex C) : j.data.F4 Set.univ = 0 :=
  (mass_lattice (forcing_dominated j.param j.pos j.finite).summable.abs).trans (Present.mass_eq_zero (remainderNorms j.ε j.g j.lam j.R j.param j.pos j.finite).2.2.1)

theorem PK_mass (j : LateIndex C) : signedConv j.data.P j.data.K Set.univ = 1 := by rw [mass_conv, P_mass, K_mass, one_mul]

theorem K_near : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, displacementNorm (j.data.K - signedDiff heatLaw 0) ≤ A * j.err := by
  obtain ⟨c, hc, D, h⟩ := latticeHeatKernelLimit
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, fun j => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := h j.R j.one_le
  have e : j.data.K - signedDiff heatLaw 0 = signedDiff (latticeHeatLaw j.R) heatLaw := by
    rw [← signedDiff_eq_sub (latticeHeatLaw j.R) heatLaw, atoms_heatLaw]
    rfl
  rw [e]
  exact h3.trans_eq (ENNReal.ofReal_mul' (Real.rpow_nonneg j.pos.le _))

theorem E4_eq (j : LateIndex C) : configNorm (j.data.E4 - (j.data.M2 - (6 * j.data.g) • quarticT j.data.P)) = 0 := by
  have h1 : j.data.E4 = j.data.M2 - (6 * j.data.g) • (quarticT j.data.P).map pinConfig :=
    (Reads.sub (R := j.R) ⟨(j.shape_weight (n := 2) (by norm_num) rfl).2, rfl⟩ ((reads_quarticT j.profile_summable).2.smul _)).2
  have h2 : j.data.E4 - (j.data.M2 - (6 * j.data.g) • quarticT j.data.P) = -(6 * j.data.g) • ((quarticT j.data.P).map pinConfig - quarticT j.data.P) := by
    rw [h1]
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h2]
  refine le_antisymm ((configNorm_smul_le _ _).trans ?_) zero_le
  rw [configNorm_pin, mul_zero]

/-- **The equations of a late law.** -/
theorem exists_isLate (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (j : LateIndex C) (s : ℝ≥0∞), j.err ≤ ENNReal.ofReal j.ε ^ 2 * s →
    IsLate A (ENNReal.ofReal j.ε) s (alphaExp j.ε) (cutMass j.ε 1)⁻¹ j.ε j.data := by
  obtain ⟨a1, ha1, h1⟩ := alpha_bdd (C := C)
  obtain ⟨a2, ha2, h2⟩ := mass_bdd (C := C)
  obtain ⟨a3, ha3, h3⟩ := K_near (C := C)
  obtain ⟨a4, ha4, h4⟩ := rho_near hC
  obtain ⟨a5, ha5, h5⟩ := tau_near hC
  obtain ⟨a6, ha6, h6⟩ := eta_near hC
  obtain ⟨a7, ha7, h7⟩ := F4_near hC
  obtain ⟨a8, ha8, h8⟩ := F6_near hC
  obtain ⟨a9, ha9, h9⟩ := beta_near hC
  obtain ⟨a0, ha0, h0⟩ := er_near hC
  set A : ℝ≥0∞ := C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0 with hA
  have hAt : A ≠ ⊤ := by finiteness
  refine ⟨A, hAt, fun j s hs => ?_⟩
  have tr {X a : ℝ≥0∞} (h : X ≤ a * j.err) (ha : a ≤ A) : X ≤ A * (ENNReal.ofReal j.ε ^ 2 * s) := h.trans (mul_le_mul' ha hs)
  have tl {X a y : ℝ≥0∞} (h : X ≤ a * y) (ha : a ≤ A) : X ≤ A * y := h.trans (mul_le_mul' ha le_rfl)
  have b0 : C ≤ A := by simp only [hA, add_assoc]; exact le_self_add
  have b (x y z : ℝ≥0∞) (h : A = x + y + z) : y ≤ A := by rw [h, add_assoc]; exact (le_self_add (a := y) (b := z)).trans (le_add_of_nonneg_left zero_le)
  have c1 : C * C ≤ A := b C _ (C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have c2 : C * C ^ 2 ≤ A := b (C + C * C) _ (C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have c3 : C * C ^ 3 ≤ A := b (C + C * C + C * C ^ 2) _ (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r1 : a1 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3) _ (a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r2 : a2 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1) _ (a3 + a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r3 : a3 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2) _ (a4 + a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r4 : a4 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3) _ (a5 + a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r5 : a5 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4) _ (a6 + a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r6 : a6 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5) _ (a7 + a8 + a9 + a0) (by rw [hA]; ring)
  have r7 : a7 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6) _ (a8 + a9 + a0) (by rw [hA]; ring)
  have r8 : a8 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6 + a7) _ (a9 + a0) (by rw [hA]; ring)
  have r9 : a9 ≤ A := b (C + C * C + C * C ^ 2 + C * C ^ 3 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) _ a0 hA
  have r0 : a0 ≤ A := le_add_of_nonneg_left zero_le
  have m2 := j.shape_one hC (n := 2) le_rfl (by norm_num)
  have m3 := j.shape_one hC (n := 3) (by norm_num) (by norm_num)
  have m4 := j.shape_one hC (n := 4) (by norm_num) (by norm_num)
  simp only [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, pow_one] at m2 m3 m4
  have hmass2 : j.data.M2 Set.univ = 6 * j.data.g :=
    (mass_lattice (j.shape_weight (n := 2) (by norm_num) rfl).2).trans (loopMasses j.ε j.g j.lam j.R j.param j.pos j.finite).2.2.2.2
  exact
    { a_le := (h1 j).trans r1
      b_le := j.scale.trans b0
      y_le := (h2 j).trans r2
      x_eq := j.scale_eq
      g_le := by
        change ‖runningCoupling j.ε j.g j.lam j.R‖ₑ ≤ _
        rw [Real.enorm_of_nonneg j.converge.coupling_pos.le]
        exact tl j.coupling b0
      P_one := j.profile_one.trans b0
      P_mass := j.P_mass
      P_even := siteMeasure_neg j.profile_summable (profile_neg j.param j.pos)
      K_one := ((dOne_siteMeasure_le (kernel_summable j.R)).trans j.kernel).trans b0
      K_mass := j.K_mass
      K_even := siteMeasure_neg (kernel_summable j.R) (kernel_neg j.R)
      K_near := tr (h3 j) r3
      eta_one := tl j.defect_one c1
      eta_even := siteMeasure_neg j.defect_summable (defect_neg j.param j.pos j.finite)
      M2_one := tl m2 c1
      M3_one := tl m3 c2
      M4_one := tl m4 c3
      E4_one := tl (j.quartic_one hC) c1
      E4_norm := tl j.quartic b0
      E4_mass := j.E4_mass
      E6_one := tl (j.sextic_one hC) c2
      g_eq := hmass2
      rho_eq := tr (h4 j) r4
      tau_eq := tr (h5 j) r5
      eta_eq := tr (h6 j) r6
      E4_eq := j.E4_eq
      F4_eq := tr (h7 j) r7
      F6_eq := tr (h8 j) r8
      beta_eq := tr (h9 j) r9
      er_eq := tr (h0 j) r0
      Pdot_eq := rfl
      eta_mass := siteMeasure_mass (loopMasses j.ε j.g j.lam j.R j.param j.pos j.finite).2.2.2.1
      E4dot_eq := (congrArg configNorm (sub_self _)).trans configNorm_zero
      E4dot_mass := by
        change (jumps (signedConv j.data.P j.data.K) _ j.data.E4 + _ • j.data.E4 + j.data.F4) Set.univ = 0
        rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, mass_jumps j.PK_mass, j.E4_mass, j.F4_mass, smul_zero, add_zero, add_zero]
      E6dot_eq := by
        have e : j.data.E6dot - (jumps (signedConv j.data.P j.data.K) (alphaExp j.ε * j.data.y) j.data.E6 - (6 - 3 * alphaExp j.ε - 6 * j.data.rho) • j.data.E6 + j.data.F6) = 0 := by
          change jumps (signedConv j.data.P j.data.K) (alphaExp j.ε * j.data.y) j.data.E6 + (-(6 - 3 * alphaExp j.ε - 6 * j.data.rho)) • j.data.E6 + j.data.F6 - _ = 0
          refine VectorMeasure.ext fun s _ => ?_
          simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply]
          ring
        rw [e, configNorm_zero] }

end LateIndex

end Phi44Eps.Proofs.Compare
