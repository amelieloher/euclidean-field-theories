module

public import Phi44Eps.Proofs.S10.Compare.Duo
public import Phi44Eps.Proofs.S10.Compare.Jumps
public import Phi44Eps.Proofs.S10.Compare.Plain
public import Phi44Eps.Proofs.S10.Compare.Profile
public import Phi44Eps.Proofs.S10.Compare.Values
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Compare.Sextic

/-!
# The bounds for two laws at one length

Paper `paper/phi44eps.tex`, lines 3700–3742. The differences of the numbers and of the measures of two laws at a length of the window, with one constant for all situations. The powers of `ε` in front of a difference are those of the degree calculus.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare.Duo

variable {C : ℝ≥0∞}

/-! ### The differences -/

/-- `|y - ỹ|`. -/
@[expose] noncomputable def dy (D : Duo C) (R : ℝ) : ℝ≥0∞ := ‖(D.fst R).y - (D.snd R).y‖ₑ

/-- `‖P - P̃‖`. -/
@[expose] noncomputable def dp (D : Duo C) (R : ℝ) : ℝ≥0∞ := displacementNorm ((D.fst R).P - (D.snd R).P)

/-- `‖μ₂ - μ̃₂‖`. -/
@[expose] noncomputable def dm (D : Duo C) (R : ℝ) : ℝ≥0∞ := configNorm ((D.fst R).M2 - (D.snd R).M2)

/-- `|g - g̃|`. -/
@[expose] noncomputable def dg (D : Duo C) (R : ℝ) : ℝ≥0∞ := ‖(D.fst R).g - (D.snd R).g‖ₑ

/-- `‖E₄ - Ẽ₄‖`. -/
@[expose] noncomputable def d4 (D : Duo C) (R : ℝ) : ℝ≥0∞ := configNorm ((D.fst R).E4 - (D.snd R).E4)

/-- `‖E₆ - Ẽ₆‖`. -/
@[expose] noncomputable def d6 (D : Duo C) (R : ℝ) : ℝ≥0∞ := configNorm ((D.fst R).E6 - (D.snd R).E6)

/-- `‖T_ℓ‖`. -/
@[expose] noncomputable def dt (l : ℕ) (D : Duo C) (R : ℝ) : ℝ≥0∞ := formNorm (D.form l R)

/-- `ε² R⁻²`. -/
@[expose] noncomputable def sl (D : Duo C) (R : ℝ) : ℝ≥0∞ := ENNReal.ofReal D.ε ^ 2 * ENNReal.ofReal (R ^ (-2 : ℝ))

/-- `|y - ỹ| + ‖P - P̃‖ + ‖μ₂ - μ̃₂‖ + ε² R⁻²`. -/
@[expose] noncomputable def base (D : Duo C) (R : ℝ) : ℝ≥0∞ := D.dy R + D.dp R + D.dm R + D.sl R

private noncomputable def N0 (j : At C) : ℝ≥0∞ := j.1.base j.2

private theorem unit_size (j : At C) : size j * (size j)⁻¹ = 1 := ENNReal.mul_inv_cancel (size_ne_zero j) (size_ne_top j)

section Builders

variable {A : ℝ≥0∞} {N : At C → ℝ≥0∞} {k : ℕ}

private abbrev Pair (C A : ℝ≥0∞) : Prop := IsPair A (size (C := C)) slack (fun j => alphaExp j.1.ε) (fun j => (cutMass j.1.ε 1)⁻¹) (fun j => j.1.ε) (fun j => j.1.fst j.2) fun j => j.1.snd j.2

private theorem close_y (hp : Pair C A) (h : ∀ j : At C, j.1.dy j.2 ≤ N j) : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y :=
  ⟨A + 1, ENNReal.add_ne_top.2 ⟨hp.ne_top, ENNReal.one_ne_top⟩, fun j => ⟨by rw [pow_zero, mul_one]; exact (hp.fst j).y_le.trans le_self_add, by rw [pow_zero, mul_one]; exact (hp.snd j).y_le.trans le_self_add,
    (h j).trans (by rw [pow_zero, one_mul]; exact le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))⟩⟩

private theorem close_P (hp : Pair C A) (h : ∀ j : At C, j.1.dp j.2 ≤ N j) : CloseLaw size N 0 0 (fun j => (j.1.fst j.2).P) fun j => (j.1.snd j.2).P :=
  ⟨A + 1, ENNReal.add_ne_top.2 ⟨hp.ne_top, ENNReal.one_ne_top⟩, fun j => ⟨by rw [pow_zero, mul_one]; exact (hp.fst j).P_one.trans le_self_add, by rw [pow_zero, mul_one]; exact (hp.snd j).P_one.trans le_self_add,
    (h j).trans (by rw [pow_zero, one_mul]; exact le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))⟩⟩

private theorem close_g (hp : Pair C A) (h : ∀ j : At C, j.1.dg j.2 ≤ size j ^ k * N j) : CloseNum size N 1 k (fun j => (j.1.fst j.2).g) fun j => (j.1.snd j.2).g :=
  ⟨A + 1, ENNReal.add_ne_top.2 ⟨hp.ne_top, ENNReal.one_ne_top⟩, fun j => ⟨by rw [pow_one]; exact (hp.fst j).g_le.trans (mul_le_mul' le_self_add le_rfl), by rw [pow_one]; exact (hp.snd j).g_le.trans (mul_le_mul' le_self_add le_rfl),
    (h j).trans (le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))⟩⟩

private theorem close_config (hA : A ≠ ⊤) {m i : ℕ} (hm : 1 ≤ m) {μ μ' : At C → SignedMeasure (Fin m → Space)} (h1 : ∀ j, cOne (μ j) ≤ A * size j ^ i) (h2 : ∀ j, cOne (μ' j) ≤ A * size j ^ i)
    (h : ∀ j, configNorm (μ j - μ' j) ≤ size j ^ k * N j) : CloseConfig size N i k μ μ' := by
  obtain ⟨K, hK⟩ := kernelCalculusNorms m hm
  have hs {ν : SignedMeasure (Fin m → Space)} {x : ℝ≥0∞} (hν : cOne ν ≤ A * x) : configNorm ν ≤ (ENNReal.ofReal K * A + 1) * x :=
    ((hK ν).2.trans (mul_le_mul' le_rfl hν)).trans (by rw [← mul_assoc]; exact mul_le_mul' le_self_add le_rfl)
  exact ⟨ENNReal.ofReal K * A + 1, by finiteness, fun j => ⟨hs (h1 j), hs (h2 j), (h j).trans (le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))⟩⟩

private theorem close_M2 (hp : Pair C A) (h : ∀ j : At C, j.1.dm j.2 ≤ size j ^ k * N j) : CloseConfig size N 1 k (fun j => (j.1.fst j.2).M2) fun j => (j.1.snd j.2).M2 :=
  close_config hp.ne_top (by norm_num) (fun j => by rw [pow_one]; exact (hp.fst j).M2_one) (fun j => by rw [pow_one]; exact (hp.snd j).M2_one) h

private theorem close_E4 (hp : Pair C A) (h : ∀ j : At C, j.1.d4 j.2 ≤ size j ^ 1 * N j) : CloseConfig size N 2 1 (fun j => (j.1.fst j.2).E4) fun j => (j.1.snd j.2).E4 :=
  ⟨A + 1, ENNReal.add_ne_top.2 ⟨hp.ne_top, ENNReal.one_ne_top⟩, fun j => ⟨(hp.fst j).E4_norm.trans (mul_le_mul' le_self_add le_rfl), (hp.snd j).E4_norm.trans (mul_le_mul' le_self_add le_rfl),
    (h j).trans (le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))⟩⟩

private theorem close_E6 (hp : Pair C A) (h : ∀ j : At C, j.1.d6 j.2 ≤ size j ^ 2 * N j) : CloseConfig size N 2 2 (fun j => (j.1.fst j.2).E6) fun j => (j.1.snd j.2).E6 :=
  close_config hp.ne_top (by norm_num) (fun j => (hp.fst j).E6_one) (fun j => (hp.snd j).E6_one) h

end Builders

private theorem le_base (j : At C) : j.1.dy j.2 ≤ j.1.base j.2 ∧ j.1.dp j.2 ≤ j.1.base j.2 ∧ j.1.dm j.2 ≤ j.1.base j.2 ∧ slack j ≤ j.1.base j.2 := by
  unfold base
  refine ⟨?_, ?_, ?_, le_add_of_nonneg_left zero_le⟩
  · rw [add_assoc, add_assoc]; exact le_self_add
  · exact ((le_add_of_nonneg_left zero_le).trans le_self_add).trans le_self_add
  · exact (le_add_of_nonneg_left zero_le).trans le_self_add

private theorem le_scaled (j : At C) (x : ℝ≥0∞) (k : ℕ) : x = size j ^ k * ((size j)⁻¹ ^ k * x) := by rw [← mul_assoc, ← mul_pow, unit_size, one_pow, one_mul]

/-! ### The bounds -/

/-- The sizes. -/
theorem base_bdd (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, j.1.base j.2 ≤ A := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  have hA := hp.ne_top
  obtain ⟨K, hK⟩ := kernelCalculusNorms 4 (by norm_num)
  obtain ⟨K', hK'⟩ := kernelCalculusNorms 2 (by norm_num)
  refine ⟨A + A + ENNReal.ofReal K' * (A + A) + ENNReal.ofReal K * (A + A) + 1, by finiteness, fun j => ?_⟩
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (slack_le j)
  · exact enorm_sub_le.trans (add_le_add (hp.fst j).y_le (hp.snd j).y_le)
  · refine (hK' _).2.trans (mul_le_mul' le_rfl ((cOne_displacement_le _).trans ?_))
    exact (dOne_sub_le _ _).trans (add_le_add (hp.fst j).P_one (hp.snd j).P_one)
  · refine (hK _).2.trans (mul_le_mul' le_rfl ((cOne_sub_le _ _).trans (add_le_add ?_ ?_)))
    · exact (hp.fst j).M2_one.trans (mul_le_of_le_one_right zero_le (size_le j))
    · exact (hp.snd j).M2_one.trans (mul_le_of_le_one_right zero_le (size_le j))

theorem coupling_size (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, ‖(j.1.fst j.2).g‖ₑ ≤ A * size j ∧ ‖(j.1.snd j.2).g‖ₑ ≤ A * size j := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  exact ⟨A, hp.ne_top, fun j => ⟨(hp.fst j).g_le, (hp.snd j).g_le⟩⟩

theorem zero_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, ∑ l ∈ Icc 1 4, formNormZero (j.1.form l j.2) ≤ A * j.1.base j.2 := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  exact exists_zero_sum hC (N := N0) (fun j => (le_base j).2.2.2) (close_y hp fun j => (le_base j).1) (close_P hp fun j => (le_base j).2.1) (close_M2 hp fun j => by rw [pow_zero, one_mul]; exact (le_base j).2.2.1)

theorem forcing4_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C,
    configNorm (remainder ((j.1.fst j.2).E4dot - (j.1.snd j.2).E4dot) ((j.1.fst j.2).E4 - (j.1.snd j.2).E4) (signedConv (j.1.fst j.2).P (j.1.fst j.2).K) (alphaExp j.1.ε * (j.1.fst j.2).y) (j.1.ε + 4 * (j.1.fst j.2).rho)) ≤
      A * (size j * (j.1.base j.2 + (size j)⁻¹ * dt 6 j.1 j.2)) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  let N : At C → ℝ≥0∞ := fun j => j.1.base j.2 + (size j)⁻¹ * dt 6 j.1 j.2
  have b (j : At C) : j.1.base j.2 ≤ N j := le_self_add
  have hs (j : At C) : slack j ≤ N j := (le_base j).2.2.2.trans (b j)
  have hy := close_y hp (N := N) fun j => (le_base j).1.trans (b j)
  have h6 (j : At C) : formNorm (j.1.form 6 j.2) ≤ 1 * (size j ^ 1 * N j) := by
    rw [one_mul]
    refine (le_scaled j (dt 6 j.1 j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact le_add_of_nonneg_left zero_le
  exact hp.forcing_E4 hs hy (close_P hp fun j => (le_base j).2.1.trans (b j)) (close_M2 hp fun j => by rw [pow_zero, one_mul]; exact (le_base j).2.2.1.trans (b j)) (close_M3 hC hs hy ENNReal.one_ne_top h6)

theorem forcing6_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C,
    configNorm (remainder ((j.1.fst j.2).E6dot - (j.1.snd j.2).E6dot) ((j.1.fst j.2).E6 - (j.1.snd j.2).E6) (signedConv (j.1.fst j.2).P (j.1.fst j.2).K) (alphaExp j.1.ε * (j.1.fst j.2).y)
      (-(6 - 3 * alphaExp j.1.ε - 6 * (j.1.fst j.2).rho))) ≤
      A * (size j ^ 2 * (j.1.base j.2 + (size j)⁻¹ * dt 6 j.1 j.2 + (size j)⁻¹ * j.1.d4 j.2 + (size j)⁻¹ ^ 2 * dt 8 j.1 j.2)) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  let N : At C → ℝ≥0∞ := fun j => j.1.base j.2 + (size j)⁻¹ * dt 6 j.1 j.2 + (size j)⁻¹ * j.1.d4 j.2 + (size j)⁻¹ ^ 2 * dt 8 j.1 j.2
  have b (j : At C) : j.1.base j.2 ≤ N j := by simp only [N, add_assoc]; exact le_self_add
  have hs (j : At C) : slack j ≤ N j := (le_base j).2.2.2.trans (b j)
  have hy := close_y hp (N := N) fun j => (le_base j).1.trans (b j)
  have h6 (j : At C) : formNorm (j.1.form 6 j.2) ≤ 1 * (size j ^ 1 * N j) := by
    rw [one_mul]
    refine (le_scaled j (dt 6 j.1 j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact ((le_add_of_nonneg_left zero_le).trans le_self_add).trans le_self_add
  have h8 (j : At C) : formNorm (j.1.form 8 j.2) ≤ 1 * (size j ^ 2 * N j) := by
    rw [one_mul]
    exact (le_scaled j (dt 8 j.1 j.2) 2).le.trans (mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le))
  have h4 (j : At C) : j.1.d4 j.2 ≤ size j ^ 1 * N j := by
    refine (le_scaled j (j.1.d4 j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact (le_add_of_nonneg_left zero_le).trans le_self_add
  exact hp.forcing_E6 hs hy (close_P hp fun j => (le_base j).2.1.trans (b j)) (close_M2 hp fun j => by rw [pow_zero, one_mul]; exact (le_base j).2.2.1.trans (b j)) (close_M3 hC hs hy ENNReal.one_ne_top h6)
    (close_M4 hC hs hy ENNReal.one_ne_top h8) (close_E4 hp h4)

/-- `μ₂` from `g`, `P` and `E₄`. -/
theorem shape_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, j.1.dm j.2 ≤ A * (size j * (j.1.dp j.2 + j.1.sl j.2) + j.1.dg j.2 + j.1.d4 j.2) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  let N : At C → ℝ≥0∞ := fun j => (j.1.dp j.2 + j.1.sl j.2) + (size j)⁻¹ * j.1.dg j.2 + (size j)⁻¹ * j.1.d4 j.2
  have b (j : At C) : j.1.dp j.2 + j.1.sl j.2 ≤ N j := by simp only [N, add_assoc]; rw [← add_assoc]; exact le_self_add
  have hg := close_g hp (N := N) (k := 1) fun j => by
    refine (le_scaled j (j.1.dg j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact (le_add_of_nonneg_left zero_le).trans le_self_add
  have h4 := close_E4 hp (N := N) fun j => by
    refine (le_scaled j (j.1.d4 j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact le_add_of_nonneg_left zero_le
  obtain ⟨B, hB, h⟩ := hp.close_M2 (N := N) (r := 1) (fun j => (le_add_of_nonneg_left zero_le).trans (b j)) (close_P hp fun j => le_self_add.trans (b j)) le_rfl hg (h4.mono size_le (by norm_num) le_rfl)
  refine ⟨B, hB, fun j => (h j).2.2.trans_eq ?_⟩
  simp only [N, pow_one, mul_add, ← mul_assoc, unit_size, one_mul]

/-- The differences of `ρ` and `η`. -/
theorem loop_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, ‖(j.1.fst j.2).rho - (j.1.snd j.2).rho‖ₑ ≤ A * (size j * j.1.base j.2 + j.1.dm j.2) ∧
    displacementNorm ((j.1.fst j.2).eta - (j.1.snd j.2).eta) ≤ A * (size j * j.1.base j.2 + j.1.dm j.2) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  let N : At C → ℝ≥0∞ := fun j => j.1.base j.2 + (size j)⁻¹ * j.1.dm j.2
  have b (j : At C) : j.1.base j.2 ≤ N j := le_self_add
  have hs (j : At C) : slack j ≤ N j := (le_base j).2.2.2.trans (b j)
  have hy := close_y hp (N := N) fun j => (le_base j).1.trans (b j)
  have hM := close_M2 hp (N := N) (k := 1) fun j => by
    refine (le_scaled j (j.1.dm j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact le_add_of_nonneg_left zero_le
  obtain ⟨B, hB, h1⟩ := hp.close_rho hs hy le_rfl hM
  obtain ⟨B', hB', h2⟩ := hp.close_eta hs hy (close_P hp fun j => (le_base j).2.1.trans (b j)) le_rfl hM
  have e (j : At C) : size j ^ 1 * N j = size j * j.1.base j.2 + j.1.dm j.2 := by
    simp only [N, pow_one, mul_add, ← mul_assoc, unit_size, one_mul]
  refine ⟨B + B', by finiteness, fun j => ⟨?_, ?_⟩⟩
  · rw [← e]
    exact (h1 j).2.2.trans (mul_le_mul' le_self_add le_rfl)
  · rw [← e]
    exact (h2 j).2.2.trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)

theorem forcingP_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C,
    configNorm (remainder (((j.1.fst j.2).Pdot - (j.1.snd j.2).Pdot).map displacementConfig) (((j.1.fst j.2).P - (j.1.snd j.2).P).map displacementConfig) (meanLaw (j.1.fst j.2) (j.1.snd j.2)) (alphaExp j.1.ε * (j.1.fst j.2).y)
      (alphaExp j.1.ε * (j.1.fst j.2).y)) ≤ A * (j.1.dy j.2 + size j * j.1.base j.2 + j.1.dm j.2) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  obtain ⟨B, hB, h1⟩ := loop_bound hC
  obtain ⟨D, hD, h2⟩ := hp.forcing_P
  refine ⟨D * (1 + B + 1), by finiteness, fun j => (h2 j).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have h3 : size j ^ 2 * slack j ≤ size j * j.1.base j.2 + j.1.dm j.2 := by
    refine le_trans (mul_le_mul' ?_ (le_base j).2.2.2) le_self_add
    rw [sq]
    exact mul_le_of_le_one_right zero_le (size_le j)
  rw [add_assoc (j.1.dy j.2), add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add le_self_add ((h1 j).2.trans (mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le)))) (h3.trans (le_add_of_nonneg_left zero_le))

/-- The differences of `β` and `e`. -/
theorem beta_bound (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, ‖(j.1.fst j.2).beta - (j.1.snd j.2).beta‖ₑ ≤ A * j.1.base j.2 ∧
    ‖(j.1.fst j.2).er - (j.1.snd j.2).er‖ₑ ≤ A * (size j ^ 2 * (j.1.base j.2 + (size j)⁻¹ * j.1.d4 j.2 + (size j)⁻¹ ^ 2 * j.1.d6 j.2)) := by
  obtain ⟨A, hp⟩ := exists_isPair hC
  obtain ⟨B, hB, h1⟩ := hp.close_beta (N := N0) (fun j => (le_base j).2.2.2) (close_y hp fun j => (le_base j).1) (close_P hp fun j => (le_base j).2.1)
  let N : At C → ℝ≥0∞ := fun j => j.1.base j.2 + (size j)⁻¹ * j.1.d4 j.2 + (size j)⁻¹ ^ 2 * j.1.d6 j.2
  have b (j : At C) : j.1.base j.2 ≤ N j := by simp only [N, add_assoc]; exact le_self_add
  have h4 := close_E4 hp (N := N) fun j => by
    refine (le_scaled j (j.1.d4 j.2) 1).le.trans (mul_le_mul' le_rfl ?_)
    rw [pow_one]
    exact (le_add_of_nonneg_left zero_le).trans le_self_add
  have h6 := close_E6 hp (N := N) fun j => (le_scaled j (j.1.d6 j.2) 2).le.trans (mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le))
  obtain ⟨B', hB', h2⟩ := hp.close_er (fun j => (le_base j).2.2.2.trans (b j)) (close_y hp fun j => (le_base j).1.trans (b j)) (close_M2 hp fun j => by rw [pow_zero, one_mul]; exact (le_base j).2.2.1.trans (b j)) h4 h6
  refine ⟨B + B', by finiteness, fun j => ⟨?_, (h2 j).2.2.trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)⟩⟩
  refine (h1 j).2.2.trans ?_
  rw [pow_zero, one_mul]
  exact mul_le_mul' le_self_add le_rfl

end Phi44Eps.Proofs.Compare.Duo
