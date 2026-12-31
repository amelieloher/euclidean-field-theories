module

public import Phi44Eps.Proofs.S10.Compare.Setting
import Phi44Eps.Proofs.S10.Compare.Stream
import Phi44Eps.Proofs.S10.Compare.Weighted
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# The system of inequalities for two late laws

Paper `paper/phi44eps.tex`, lines 3706–3748. The differences of `E₄`, `E₆` and `P` are bounded by the evolution, that of `y` by the backward integration, and that of `μ₂` by `g`, `P` and `E₄`. For small `ε` the terms with a factor `ε` are absorbed:
`‖base‖_w ≤ C (𝓘 + ‖g - g̃‖_w)`. All other differences are bounded by `𝓘 + ‖base‖_w`, with the powers of `ε` of the distance.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

variable {C : ℝ≥0∞} {c K : ℝ}

/-! ### The equations of the numbers -/

private theorem deriv_scale {f : ℝ → ℝ} {N R v : ℝ} (hN : 0 < N) (hR : 0 < R) (h : HasDerivAt f ((N * R)⁻¹ * v) (N * R)) : HasDerivAt (fun r => f (N * r)) (R⁻¹ * v) R := by
  have h1 : HasDerivAt (fun r : ℝ => N * r) N R := by simpa using (hasDerivAt_id R).const_mul N
  refine (h.comp R h1).congr_deriv ?_
  field_simp

namespace Duo

/-- The function `f` of (e.fix.scalar). -/
@[expose] noncomputable def rest (D : Duo C) (R : ℝ) : ℝ := -((D.fst R).beta - (D.snd R).beta) * (D.fst R).g ^ 2 + ((D.fst R).er - (D.snd R).er)

/-- (e.fix.scalar). -/
theorem coupling_deriv (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) :
    HasDerivAt (fun r => (D.fst r).g - (D.snd r).g) (R⁻¹ * ((D.ε - (D.snd R).beta * ((D.fst R).g + (D.snd R).g)) * ((D.fst R).g - (D.snd R).g) + D.rest R)) R := by
  obtain ⟨i, h1, h2, h3, h4⟩ := D.late₁ R hR
  obtain ⟨i', h1', h2', h3', h4'⟩ := D.late₂ R hR
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have e1 := (couplingEquationIdentity _ _ _ _ i.param i.pos i.finite).2.2.2
  have e2 := (couplingEquationIdentity _ _ _ _ i'.param i'.pos i'.finite).2.2.2
  rw [h1, h2, h3, h4] at e1
  rw [h1', h2', h3', h4'] at e2
  refine ((deriv_scale D.pos₁ hR0 e1).sub (deriv_scale D.pos₂ hR0 e2)).congr_deriv ?_
  unfold rest
  change _ = R⁻¹ * ((D.ε - runningBeta D.ε D.g₂ D.lam₂ (D.N₂ * R) * (runningCoupling D.ε D.g₁ D.lam₁ (D.N₁ * R) + runningCoupling D.ε D.g₂ D.lam₂ (D.N₂ * R))) *
    (runningCoupling D.ε D.g₁ D.lam₁ (D.N₁ * R) - runningCoupling D.ε D.g₂ D.lam₂ (D.N₂ * R)) +
    (-(runningBeta D.ε D.g₁ D.lam₁ (D.N₁ * R) - runningBeta D.ε D.g₂ D.lam₂ (D.N₂ * R)) * runningCoupling D.ε D.g₁ D.lam₁ (D.N₁ * R) ^ 2 +
      (couplingError D.ε D.g₁ D.lam₁ (D.N₁ * R) - couplingError D.ε D.g₂ D.lam₂ (D.N₂ * R))))
  ring

/-- The difference of `ρ`. -/
private noncomputable def dr (D : Duo C) (R : ℝ) : ℝ≥0∞ := ‖(D.fst R).rho - (D.snd R).rho‖ₑ

/-- The backward integration of the difference of the masses. -/
private theorem mass_backward (D : Duo C) {θ : ℝ} {w : ℝ → ℝ} (hw : IsComparisonWeight θ D.S w) :
    weightedSup D.S w D.dy ≤ 8 * weightedSup D.S w D.dr + weightedSup D.S w fun R => ENNReal.ofReal R / D.S := by
  have key (R : ℝ) (hR : R ∈ lengthWindow D.S) : HasDerivAt (fun r => (D.fst r).y - (D.snd r).y)
        (R⁻¹ * ((alphaExp D.ε * ((D.fst R).y + (D.snd R).y - 1) - (D.fst R).rho) * ((D.fst R).y - (D.snd R).y) + -(((D.fst R).rho - (D.snd R).rho) * (D.snd R).y))) R ∧ (D.fst R).rho ≤ 1 / 100 := by
    obtain ⟨i, h1, h2, h3, h4⟩ := D.late₁ R hR
    obtain ⟨i', h1', h2', h3', h4'⟩ := D.late₂ R hR
    have hR0 : 0 < R := one_pos.trans_le hR.1
    have e1 := (runningEquations _ _ _ _ i.param i.pos i.finite).2.2.2.2.2.1
    have e2 := (runningEquations _ _ _ _ i'.param i'.pos i'.finite).2.2.2.2.2.1
    have hl := i.loop
    rw [h1, h2, h3, h4] at e1 hl
    rw [h1', h2', h3', h4'] at e2
    refine ⟨((deriv_scale D.pos₁ hR0 e1).sub (deriv_scale D.pos₂ hR0 e2)).congr_deriv ?_, hl⟩
    change _ = R⁻¹ * ((alphaExp D.ε * (runningMass D.ε D.g₁ D.lam₁ (D.N₁ * R) + runningMass D.ε D.g₂ D.lam₂ (D.N₂ * R) - 1) - massLoop D.ε D.g₁ D.lam₁ (D.N₁ * R)) *
      (runningMass D.ε D.g₁ D.lam₁ (D.N₁ * R) - runningMass D.ε D.g₂ D.lam₂ (D.N₂ * R)) +
      -((massLoop D.ε D.g₁ D.lam₁ (D.N₁ * R) - massLoop D.ε D.g₂ D.lam₂ (D.N₂ * R)) * runningMass D.ε D.g₂ D.lam₂ (D.N₂ * R)))
    ring
  have hy (R : ℝ) (hR : R ∈ lengthWindow D.S) : |(D.fst R).y - 1| ≤ 1 / 20 ∧ |(D.snd R).y - 1| ≤ 1 / 20 := ⟨D.mass₁ R hR, D.mass₂ R hR⟩
  have h := weightedSup_backward hw (fun R hR => (key R hR).1) (fun R hR => ?_) fun R hR => ?_
  · have e1 (R : ℝ) : D.dy R = ENNReal.ofReal |(D.fst R).y - (D.snd R).y| := Real.enorm_eq_ofReal_abs _
    have e2 (R : ℝ) (hR : R ∈ lengthWindow D.S) : ENNReal.ofReal |-(((D.fst R).rho - (D.snd R).rho) * (D.snd R).y)| ≤ 2 * D.dr R := by
      obtain ⟨-, h2⟩ := hy R hR
      rw [← Real.enorm_eq_ofReal_abs, enorm_neg, enorm_mul, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
      have := abs_le.1 h2
      constructor <;> linarith
    rw [show D.dy = fun R => ENNReal.ofReal |(D.fst R).y - (D.snd R).y| from funext e1]
    refine h.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul' le_rfl ((weightedSup_mono e2).trans (weightedSup_const_mul_le 2))).trans_eq ?_
    rw [← mul_assoc]
    norm_num
  · obtain ⟨h1, h2⟩ := hy R hR
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    have h5 := (key R hR).2
    have h6 := D.ε_pos
    have h7 : 3 / 2 ≤ alphaExp D.ε := by unfold alphaExp; linarith
    nlinarith
  · obtain ⟨h1, h2⟩ := hy R hR
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The forcing terms -/

private noncomputable def f4 (D : Duo C) (r : ℝ) : ℝ≥0∞ :=
  configNorm (remainder ((D.fst r).E4dot - (D.snd r).E4dot) ((D.fst r).E4 - (D.snd r).E4) (signedConv (D.fst r).P (D.fst r).K) (alphaExp D.ε * (D.fst r).y) (D.ε + 4 * (D.fst r).rho))

private noncomputable def f6 (D : Duo C) (r : ℝ) : ℝ≥0∞ :=
  configNorm (remainder ((D.fst r).E6dot - (D.snd r).E6dot) ((D.fst r).E6 - (D.snd r).E6) (signedConv (D.fst r).P (D.fst r).K) (alphaExp D.ε * (D.fst r).y) (-(6 - 3 * alphaExp D.ε - 6 * (D.fst r).rho)))

private noncomputable def fP (D : Duo C) (r : ℝ) : ℝ≥0∞ :=
  configNorm (remainder (((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig) (((D.fst r).P - (D.snd r).P).map displacementConfig) (meanLaw (D.fst r) (D.snd r)) (alphaExp D.ε * (D.fst r).y) (alphaExp D.ε * (D.fst r).y))

/-- The size `ε` of a situation. -/
private noncomputable def se (D : Duo C) : ℝ≥0∞ := ENNReal.ofReal D.ε

end Duo

/-! ### The system -/

namespace Setting

open Duo

private theorem dom_inv {X : Setting C c K → ℝ≥0∞} (k : ℕ) (h : Dom X fun i => i.e ^ k * i.J) : Dom (fun i => i.e⁻¹ ^ k * X i) J :=
  (h.mul fun i => i.e⁻¹ ^ k).trans (Dom.of_le fun i => by rw [← mul_assoc, ← mul_pow, mul_comm (i.e⁻¹), i.mul_inv, one_pow, one_mul])

private theorem base_dom : Dom (nrm (C := C) (c := c) (K := K) base) J := Dom.of_le fun _ => le_add_of_nonneg_left zero_le

private theorem init_dom (k : ℕ) : Dom (fun i : Setting C c K => i.e ^ k * i.init) fun i => i.e ^ k * i.J := Dom.of_le fun i => mul_le_mul' le_rfl i.init_le_J

private noncomputable def G4 (D : Duo C) (R : ℝ) : ℝ≥0∞ := se D * (base D R + (se D)⁻¹ * dt 6 D R)

private noncomputable def G6 (D : Duo C) (R : ℝ) : ℝ≥0∞ := se D ^ 2 * (base D R + (se D)⁻¹ * dt 6 D R + (se D)⁻¹ * d4 D R + (se D)⁻¹ ^ 2 * dt 8 D R)

private noncomputable def GP (D : Duo C) (R : ℝ) : ℝ≥0∞ := dy D R + se D * base D R + dm D R

private theorem f4_le (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) f4) (nrm G4) := nrm_dom (forcing4_bound hC)

private theorem f6_le (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) f6) (nrm G6) := nrm_dom (forcing6_bound hC)

private theorem fP_le (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) fP) (nrm GP) := nrm_dom (forcingP_bound hC)

private theorem d4_stream (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) d4) fun i => ENNReal.ofReal (i.w 1) * i.D.d4 1 + nrm f4 i := by
  obtain ⟨A, hA, h⟩ := exists_stream_E4 hC
  exact ⟨A, hA, fun i => h i.D i.weight i.θ_le⟩

private theorem d6_stream (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) d6) fun i => ENNReal.ofReal (i.w 1) * i.D.d6 1 + nrm f6 i := by
  obtain ⟨A, hA, h⟩ := exists_stream_E6 hC
  exact ⟨A, hA, fun i => h i.D i.weight i.θ_le⟩

private theorem dp_stream (hC : C ≠ ⊤) : Dom (nrm (C := C) (c := c) (K := K) dp) fun i => ENNReal.ofReal (i.w 1) * i.D.dp 1 + nrm fP i := by
  obtain ⟨A, hA, h⟩ := exists_stream_P hC
  exact ⟨A, hA, fun i => h i.D i.weight i.θ_le⟩

private theorem G4_le (i : Setting C c K) : nrm G4 i ≤ i.e * (nrm base i + i.e⁻¹ * nrm (dt 6) i) :=
  (nrm_mul se (fun D R => base D R + (se D)⁻¹ * dt 6 D R) i).trans (mul_le_mul' le_rfl ((nrm_add _ _ i).trans (add_le_add le_rfl (nrm_mul (fun D => (se D)⁻¹) (dt 6) i))))

/-- The weighted norm of the terms that have a factor `ε²`. -/
private theorem square_le (F : Duo C → ℝ → ℝ≥0∞) (i : Setting C c K) : nrm (fun D R => se D ^ 2 * F D R) i ≤ i.e ^ 2 * nrm F i := nrm_mul (fun D => se D ^ 2) F i

private theorem G6_le (i : Setting C c K) : nrm G6 i ≤ i.e ^ 2 * (nrm base i + i.e⁻¹ * nrm (dt 6) i + i.e⁻¹ * nrm d4 i + i.e⁻¹ ^ 2 * nrm (dt 8) i) := by
  refine (square_le (fun D R => base D R + (se D)⁻¹ * dt 6 D R + (se D)⁻¹ * d4 D R + (se D)⁻¹ ^ 2 * dt 8 D R) i).trans (mul_le_mul' le_rfl ?_)
  refine (nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add le_rfl ?_)) ?_)) ?_)
  exacts [nrm_mul (fun D => (se D)⁻¹) (dt 6) i, nrm_mul (fun D => (se D)⁻¹) d4 i, nrm_mul (fun D => (se D)⁻¹ ^ 2) (dt 8) i]

private theorem dom_inv_one {X : Setting C c K → ℝ≥0∞} (h : Dom X fun i => i.e ^ 1 * i.J) : Dom (fun i => i.e⁻¹ * X i) J := by
  have h2 := dom_inv 1 h
  simpa only [pow_one] using h2

/-- `‖E₄ - Ẽ₄‖_w ≤ C ε (𝓘 + ‖base‖_w)`. -/
theorem d4_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) d4) fun i => i.e ^ 1 * i.J := by
  have h1 : Dom (nrm (C := C) (c := c) (K := K) f4) fun i => i.e ^ 1 * i.J := by
    have h2 := (base_dom.add (dom_inv_one (mid_dom hC hc hK (Or.inr rfl)))).mul fun i => i.e
    exact (f4_le hC).trans ((Dom.of_le G4_le).trans (h2.trans (Dom.of_le fun i => by rw [pow_one])))
  have h2 : Dom (fun i : Setting C c K => ENNReal.ofReal (i.w 1) * i.D.d4 1) fun i => i.e ^ 1 * i.J := (Dom.of_le fun i => i.init_d4).trans (init_dom 1)
  exact (d4_stream hC).trans (h2.add h1)

/-- `‖E₆ - Ẽ₆‖_w ≤ C ε² (𝓘 + ‖base‖_w)`. -/
theorem d6_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) d6) fun i => i.e ^ 2 * i.J := by
  have h1 : Dom (nrm (C := C) (c := c) (K := K) f6) fun i => i.e ^ 2 * i.J := by
    have h2 := (((base_dom.add (dom_inv_one (mid_dom hC hc hK (Or.inr rfl)))).add (dom_inv_one (d4_dom hC hc hK))).add (dom_inv 2 (high_dom hC hc hK (Or.inr rfl)))).mul fun i => i.e ^ 2
    exact (f6_le hC).trans ((Dom.of_le G6_le).trans h2)
  have h2 : Dom (fun i : Setting C c K => ENNReal.ofReal (i.w 1) * i.D.d6 1) fun i => i.e ^ 2 * i.J := (Dom.of_le fun i => i.init_d6).trans (init_dom 2)
  exact (d6_stream hC).trans (h2.add h1)

/-- `𝓘 + ‖g - g̃‖_w + ε (𝓘 + ‖base‖_w)`. -/
private noncomputable def M (i : Setting C c K) : ℝ≥0∞ := i.init + nrm dg i + i.e * i.J

private theorem eJ_dom : Dom (fun i : Setting C c K => i.e * i.J) M := Dom.of_le fun _ => le_add_of_nonneg_left zero_le

private theorem init_dom_M : Dom (init (C := C) (c := c) (K := K)) M := Dom.of_le fun _ => le_self_add.trans le_self_add

private theorem dm_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) dm) M := by
  have h1 : Dom (fun i : Setting C c K => i.e * (nrm dp i + nrm sl i)) M := by
    have h2 : Dom (fun i : Setting C c K => nrm dp i + nrm sl i) J := by
      refine Dom.add ((Dom.of_le fun i => ?_).trans base_dom) ((Dom.of_le fun i => i.slack_le_init).trans (Dom.of_le fun i => i.init_le_J))
      exact nrm_mono (fun D R => ((le_add_of_nonneg_left zero_le).trans le_self_add).trans le_self_add) i
    exact (h2.mul fun i => i.e).trans eJ_dom
  have h2 : Dom (nrm (C := C) (c := c) (K := K) dg) M := Dom.of_le fun _ => (le_add_of_nonneg_left zero_le).trans le_self_add
  have h3 : Dom (nrm (C := C) (c := c) (K := K) d4) M := by
    have h4 := d4_dom hC hc hK
    simp only [pow_one] at h4
    exact h4.trans eJ_dom
  refine (nrm_dom (G := fun D R => se D * (dp D R + sl D R) + dg D R + d4 D R) (shape_bound hC)).trans ((Dom.of_le fun i => ?_).trans ((h1.add h2).add h3))
  exact (nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add ((nrm_mul se (fun D R => dp D R + sl D R) i).trans (mul_le_mul' le_rfl (nrm_add _ _ i))) le_rfl)) le_rfl)

private theorem mixed_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) fun D R => se D * base D R + dm D R) M :=
  (Dom.of_le fun i => (nrm_add _ _ i).trans (add_le_add (nrm_mul se base i) le_rfl)).trans (((base_dom.mul fun i => i.e).trans eJ_dom).add (dm_dom hC hc hK))

private theorem dy_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) dy) M := by
  have h1 : Dom (nrm (C := C) (c := c) (K := K) dr) M := by
    obtain ⟨A, hA, h⟩ := loop_bound hC
    exact (nrm_dom (G := fun D R => se D * base D R + dm D R) ⟨A, hA, fun j => (h j).1⟩).trans (mixed_dom hC hc hK)
  exact (Dom.of_le fun i => i.D.mass_backward i.weight).trans ((h1.const_mul (B := 8) (by norm_num)).add ((Dom.of_le fun i => i.window_le_init).trans init_dom_M))

private theorem GP_le (i : Setting C c K) : nrm GP i ≤ nrm dy i + nrm (fun D R => se D * base D R + dm D R) i := by
  refine (nrm_mono (G := fun D R => dy D R + (se D * base D R + dm D R)) (fun D R => (add_assoc _ _ _).le) i).trans (nrm_add _ _ i)

private theorem dp_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) dp) M := by
  have h1 : Dom (nrm (C := C) (c := c) (K := K) fP) M := (fP_le hC).trans ((Dom.of_le GP_le).trans ((dy_dom hC hc hK).add (mixed_dom hC hc hK)))
  exact (dp_stream hC).trans (((Dom.of_le fun i => i.init_dp).trans init_dom_M).add h1)

private theorem base_dom_M (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) base) M := by
  refine (Dom.of_le fun i => ?_).trans ((((dy_dom hC hc hK).add (dp_dom hC hc hK)).add (dm_dom hC hc hK)).add ((Dom.of_le fun i => i.slack_le_init).trans init_dom_M))
  exact (nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add (nrm_add _ _ i) le_rfl)) le_rfl)

private theorem base_ne_top (hC : C ≠ ⊤) (i : Setting C c K) : nrm base i ≠ ⊤ := by
  obtain ⟨A, hA, h⟩ := base_bdd hC
  obtain ⟨B, hB⟩ := i.weight.bounded
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal B * A) (by finiteness) (weightedSup_le fun R hR => ?_)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hB R hR)) (h ⟨i.D, R, hR⟩)

/-- **The terms with a factor `ε` are absorbed.** -/
theorem exists_absorb (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ i : Setting C c K, A * i.e ≤ 2⁻¹ → i.J ≤ (4 * A + 1) * (i.init + nrm dg i) := by
  obtain ⟨A, hA, h⟩ := base_dom_M (C := C) (c := c) (K := K) hC hc hK
  refine ⟨A, hA, fun i hi => ?_⟩
  set X := i.init + nrm dg i with hX
  set Y := nrm base i with hY
  have hYt : Y ≠ ⊤ := base_ne_top hC i
  have h1 : Y ≤ 2 * A * X + 2⁻¹ * Y := by
    calc Y ≤ A * (X + i.e * (i.init + Y)) := h i
      _ = A * X + A * (i.e * i.init) + A * i.e * Y := by ring
      _ ≤ A * X + A * (1 * X) + 2⁻¹ * Y := add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' i.e_le le_self_add))) (mul_le_mul' hi le_rfl)
      _ = _ := by ring
  have h2 : Y ≤ 4 * A * X := by
    have h3 : 2⁻¹ * Y ≠ ⊤ := by finiteness
    have h4 : 2⁻¹ * Y + 2⁻¹ * Y ≤ 2 * A * X + 2⁻¹ * Y := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact h1
    have h5 := (ENNReal.add_le_add_iff_right h3).1 h4
    calc Y = 2 * (2⁻¹ * Y) := by rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (2 * A * X) := mul_le_mul' le_rfl h5
      _ = _ := by ring
  calc i.J = i.init + Y := rfl
    _ ≤ X + 4 * A * X := add_le_add le_self_add h2
    _ = _ := by ring

/-! ### The distance and the scalar equation -/

/-- `‖dist‖_w ≤ C (𝓘 + ‖base‖_w)`. -/
theorem dist_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) dist) J := by
  have h1 : Dom (nrm (C := C) (c := c) (K := K) fun D R => D.dy R + D.dp R) J := (Dom.of_le fun i => nrm_mono (fun D R => le_self_add.trans le_self_add) i).trans base_dom
  have h2 : Dom (nrm (C := C) (c := c) (K := K) fun D R => ∑ l ∈ Icc 1 4, dt l D R) J :=
    (Dom.of_le fun i => nrm_mono (fun D R => sum_le_sum_of_subset (Icc_subset_Icc_right (by norm_num))) i).trans (total_dom hC hc hK)
  have h3 : Dom (nrm (C := C) (c := c) (K := K) fun D R => (se D)⁻¹ * (D.d4 R + dt 5 D R + dt 6 D R)) J := by
    have h := dom_inv 1 (((d4_dom hC hc hK).add (mid_dom hC hc hK (Or.inl rfl))).add (mid_dom hC hc hK (Or.inr rfl)))
    simp only [pow_one] at h
    exact (Dom.of_le fun i => (nrm_mul (fun D => (se D)⁻¹) (fun D R => D.d4 R + dt 5 D R + dt 6 D R) i).trans (mul_le_mul' le_rfl ((nrm_add _ _ i).trans (add_le_add (nrm_add _ _ i) le_rfl)))).trans h
  have h4 : Dom (nrm (C := C) (c := c) (K := K) fun D R => (se D)⁻¹ ^ 2 * (D.d6 R + dt 7 D R + dt 8 D R)) J :=
    (Dom.of_le fun i => (nrm_mul (fun D => (se D)⁻¹ ^ 2) (fun D R => D.d6 R + dt 7 D R + dt 8 D R) i).trans (mul_le_mul' le_rfl ((nrm_add _ _ i).trans (add_le_add (nrm_add _ _ i) le_rfl)))).trans
      (dom_inv 2 (((d6_dom hC hc hK).add (high_dom hC hc hK (Or.inl rfl))).add (high_dom hC hc hK (Or.inr rfl))))
  refine (Dom.of_le fun i => ?_).trans (((h1.add h2).add h3).add h4)
  exact (nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add (nrm_add _ _ i) le_rfl)) le_rfl)

private noncomputable def H (D : Duo C) (R : ℝ) : ℝ≥0∞ := se D ^ 2 * (base D R + (se D)⁻¹ * d4 D R + (se D)⁻¹ ^ 2 * d6 D R)

private theorem H_le (i : Setting C c K) : nrm H i ≤ i.e ^ 2 * (nrm base i + i.e⁻¹ * nrm d4 i + i.e⁻¹ ^ 2 * nrm d6 i) := by
  refine (square_le (fun D R => base D R + (se D)⁻¹ * d4 D R + (se D)⁻¹ ^ 2 * d6 D R) i).trans (mul_le_mul' le_rfl ?_)
  refine (nrm_add _ _ i).trans (add_le_add ((nrm_add _ _ i).trans (add_le_add le_rfl ?_)) ?_)
  exacts [nrm_mul (fun D => (se D)⁻¹) d4 i, nrm_mul (fun D => (se D)⁻¹ ^ 2) d6 i]

/-- `‖f‖_w ≤ C ε² (𝓘 + ‖base‖_w)`. -/
theorem rest_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (nrm (C := C) (c := c) (K := K) fun D R => ENNReal.ofReal |D.rest R|) fun i => i.e ^ 2 * i.J := by
  obtain ⟨A, hA, h1⟩ := beta_bound hC
  obtain ⟨B, hB, h2⟩ := coupling_size hC
  have h3 : ∀ j : At C, ENNReal.ofReal |j.1.rest j.2| ≤ (A * B ^ 2 + A) * H j.1 j.2 := fun j => by
    obtain ⟨b1, b2⟩ := h1 j
    rw [← Real.enorm_eq_ofReal_abs, rest, add_mul]
    refine (enorm_add_le _ _).trans (add_le_add ?_ b2)
    rw [enorm_mul, enorm_neg, enorm_pow]
    calc _ ≤ A * base j.1 j.2 * (B * size j) ^ 2 := mul_le_mul' b1 (pow_le_pow_left₀ zero_le (h2 j).1 2)
      _ = A * B ^ 2 * (size j ^ 2 * base j.1 j.2) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_self_add.trans le_self_add))
  have h5 : Dom (nrm (C := C) (c := c) (K := K) fun D R => ENNReal.ofReal |D.rest R|) (nrm H) := nrm_dom ⟨A * B ^ 2 + A, by finiteness, h3⟩
  exact h5.trans ((Dom.of_le H_le).trans (((base_dom.add (dom_inv_one (d4_dom hC hc hK))).add (dom_inv 2 (d6_dom hC hc hK))).mul fun i => i.e ^ 2))

end Setting

end Phi44Eps.Proofs.Compare
