module

public import Phi44Eps.Statements.S19.BlockStatements
public import Phi44Eps.Statements.S19.TransportStatements
public import Phi44Eps.Proofs.S19.Block.Step
import Phi44Eps.Proofs.S19.Transport.Block

/-!
# The recursion along the chain of blocks

Paper `paper/phi44eps.tex`, proof of Lemma 19.8, lines 8557–8576. With `U_j = E|u_j|²`, `V_j = E|v_j|²` and `W_j = E ‖v_j‖²` (the weights belong to `h_{R_j}`), `recursion` gives `V_j ≤ 1 + U_j`, `W_j ≤ D (1 + U_j)` and
`1 + U_j ≤ Y (1 + a + b D)^j`, from the bounds `chain_step` in every block.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.BlockChain

/-! ### The lengths -/

variable {X : UpperChain}

theorem len_pos (h0 : 0 < X.R₀) (j : ℕ) : 0 < X.len j := mul_pos h0 (Real.exp_pos _)

theorem len_zero (X : UpperChain) : X.len 0 = X.R₀ := by simp [UpperChain.len]

theorem len_succ (X : UpperChain) (j : ℕ) : X.len (j + 1) = X.len j * Real.exp (-X.K) := by
  rw [UpperChain.len, UpperChain.len, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem len_anti (h0 : 0 < X.R₀) (hK : 0 ≤ X.K) {i j : ℕ} (hij : i ≤ j) : X.len j ≤ X.len i := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) h0.le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hK

theorem block_K (h0 : 0 < X.R₀) (j : ℕ) : (X.block j).K = X.K := by
  have h1 := len_pos h0 j
  change Real.log (X.len j / X.len (j + 1)) = X.K
  rw [len_succ, div_mul_eq_div_div, div_self h1.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-! ### The vectors `v_j` are functions of the observations up to `R_j` -/

variable {Ω : Type} [MeasurableSpace Ω] {H : ℝ → Ω → TorusField X.N}

omit [MeasurableSpace Ω] in
private theorem obsSigma_mono {N : ℕ} {H : ℝ → Ω → TorusField N} {S S' : Set ℝ} (h : S ⊆ S') : obsSigma H S ≤ obsSigma H S' := by
  have h1 : Measurable fun (w : S' → TorusField N) (u : S) => w ⟨u, h u.2⟩ := Measurable.of_eval fun u => measurable_pi_apply _
  rintro s ⟨t, ht, rfl⟩
  exact ⟨_, h1 ht, rfl⟩

omit [MeasurableSpace Ω] in
private theorem measurable_obsSigma {N : ℕ} {H : ℝ → Ω → TorusField N} {S : Set ℝ} {u : ℝ} (hu : u ∈ S) : Measurable[obsSigma H S] (H u) :=
  (measurable_pi_apply (⟨u, hu⟩ : S)).comp (comap_measurable (obsPath H S))

omit [MeasurableSpace Ω] in
theorem measurable_vec (h0 : 0 < X.R₀) (hK : 0 ≤ X.K) {J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat}
    (hJ : ∀ j < X.M, Continuous fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) :
    ∀ j ≤ X.M, Measurable[obsSigma H (coarseLengths (X.len j) ⊤)] fun ω => X.vec J (fun i => H (X.len i) ω) j
  | 0, _ => measurable_const
  | j + 1, hj => by
    have h1 := measurable_vec h0 hK hJ j (Nat.le_of_succ_le hj)
    have h2 := obsSigma_mono (H := H) (fun u (hu : u ∈ coarseLengths (X.len j) ⊤) => (⟨(len_anti h0 hK (Nat.le_succ j)).trans hu.1, hu.2⟩ : u ∈ coarseLengths (X.len (j + 1)) ⊤))
    have h3 : Measurable[obsSigma H (coarseLengths (X.len (j + 1)) ⊤)] (H (X.len j)) := measurable_obsSigma ⟨len_anti h0 hK (Nat.le_succ j), le_top⟩
    have h4 : Measurable[obsSigma H (coarseLengths (X.len (j + 1)) ⊤)] (H (X.len (j + 1))) := measurable_obsSigma ⟨le_rfl, le_top⟩
    have h5 : Continuous fun p : (X.block j).Fld × (X.block j).Fld × (X.block j).Fld => (X.block j).v' (J j p.2.1) p.1 p.2.2 :=
      (((hJ j hj).comp continuous_snd).matrix_mulVec continuous_fst).const_smul (X.block j).ρ
    exact h5.measurable.comp (Measurable.prodMk (h1.mono h2 le_rfl) (h3.prodMk h4))

/-! ### The recursion -/

/-- The numbers of one step (lines 8562–8575). -/
private theorem step_arith {ρ a b C D U V W U' V' W' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 0 ≤ 1 - ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 2 * C ≤ D) (hV : V ≤ 1 + U) (hW : W ≤ D * (1 + U)) (hU : 0 ≤ U)
    (h1 : U ≤ U') (h2 : U' ≤ (1 + a) * U + b * W) (h3 : V' ≤ ρ * V + (1 - ρ) * U') (h4 : W' ≤ C * V + 1 / 2 * W) :
    V' ≤ 1 + U' ∧ W' ≤ D * (1 + U') ∧ 1 + U' ≤ (1 + a + b * D) * (1 + U) := by
  have e1 := mul_le_mul_of_nonneg_left hV hρ0
  have e2 := mul_le_mul_of_nonneg_left h1 hρ0
  have e3 := mul_le_mul_of_nonneg_left hV hC
  have e4 := mul_le_mul_of_nonneg_left hW hb
  have e5 := mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ 1 + U)
  have e6 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ D)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The recursion** (lines 8557–8576). -/
theorem recursion {P : Measure Ω} {φ : Ω → TorusField X.N} (hch : IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P) (h0 : 0 < X.R₀) (hK : 0 ≤ X.K)
    {J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat} (hJ : ∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h))
    (hB : ∀ j < X.M, (X.block j).IsContractive) {a b C D Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 2 * C ≤ D)
    (hvar : ∀ j < X.M, ∀ h v : (X.block j).Fld, ∫ k, sqNorm ((X.block j).u' (J j h) v k - (X.block j).u h v) ∂(X.block j).obs h ≤ a * sqNorm ((X.block j).u h v) + b * (X.block j).normSq h v)
    (hwt : ∀ j < X.M, ∀ h v : (X.block j).Fld, Integrable (nextSq (X.block j) (J j h) v) ((X.block j).obs h) ∧
      ∫ k, nextSq (X.block j) (J j h) v k ∂(X.block j).obs h ≤ C * sqNorm v + 1 / 2 * (X.block j).normSq h v)
    (iu : Integrable (fun ω => sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N))) P) (iw : Integrable (fun ω => (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N)) P)
    (hv0 : sqNorm (zeroWave X.N) ≤ 1) (hw0 : ∫ ω, (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N) ∂P ≤ D) (hu0 : 1 + ∫ ω, sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N)) ∂P ≤ Y) :
    ∀ j ≤ X.M, (Integrable (fun ω => sqNorm ((X.block j).u (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j))) P ∧ Integrable (fun ω => sqNorm (X.vec J (fun i => H (X.len i) ω) j)) P ∧
        Integrable (fun ω => (X.block j).normSq (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j)) P) ∧
      ∫ ω, sqNorm (X.vec J (fun i => H (X.len i) ω) j) ∂P ≤ 1 + ∫ ω, sqNorm ((X.block j).u (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j)) ∂P ∧
      ∫ ω, (X.block j).normSq (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j) ∂P ≤ D * (1 + ∫ ω, sqNorm ((X.block j).u (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j)) ∂P) ∧
      1 + ∫ ω, sqNorm ((X.block j).u (H (X.len j) ω) (X.vec J (fun i => H (X.len i) ω) j)) ∂P ≤ Y * (1 + a + b * D) ^ j := by
  have hP := hch.isProbabilityMeasure
  have hsq {N : ℕ} [NeZero N] (f : Ω → TorusField N) : 0 ≤ ∫ ω, sqNorm (f ω) ∂P := integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  intro j
  induction j with
  | zero =>
    intro _
    have hU := hsq fun ω => (X.block 0).u (H (X.len 0) ω) (zeroWave X.N)
    refine ⟨⟨iu, integrable_const (sqNorm (zeroWave X.N)), iw⟩, ?_, ?_, ?_⟩
    · change ∫ _ω, sqNorm (zeroWave X.N) ∂P ≤ 1 + ∫ ω, sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N)) ∂P
      rw [integral_const, probReal_univ, one_smul]
      linarith
    · exact hw0.trans (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right hU))
    · rw [pow_zero, mul_one]
      exact hu0
  | succ j ih =>
    intro hj
    obtain ⟨⟨i1, i2, i3⟩, c1, c2, c3⟩ := ih (Nat.le_of_succ_le hj)
    have hBj := hB j hj
    obtain ⟨⟨k1, k2, k3⟩, d1, d2, d3, d4⟩ := chain_step hBj hch (hJ j hj).1 (hJ j hj).2 (measurable_vec h0 hK (fun j hj => (hJ j hj).1) j (Nat.le_of_succ_le hj)) (hvar j hj) (hwt j hj) i1 i2 i3
    obtain ⟨e1, e2, e3⟩ := step_arith (Transport.rho_nonneg hBj) (Transport.one_sub_rho_nonneg hBj) ha hb hC hD c1 c2 (hsq _) d1 d2 d3 d4
    refine ⟨⟨k1, k2, k3⟩, e1, e2, e3.trans ?_⟩
    have hD0 : 0 ≤ D := by linarith
    calc _ ≤ (1 + a + b * D) * (Y * (1 + a + b * D) ^ j) := mul_le_mul_of_nonneg_left c3 (by positivity)
      _ = _ := by rw [pow_succ]; ring

end Phi44Eps.Proofs.BlockChain
