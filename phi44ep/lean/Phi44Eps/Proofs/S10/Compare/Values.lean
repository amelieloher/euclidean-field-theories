module

public import Phi44Eps.Proofs.S10.Compare.Duo
public import Phi44Eps.Proofs.S10.Compare.Plain
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.Compare.Rotate
import Phi44Eps.Proofs.S10.Compare.Zero

/-!
# Two laws at zero source

Paper `paper/phi44eps.tex`, lines 3700–3706. The derivatives of the difference `T_ℓ` at zero source are the forms of the differences of the measures `χ̄ P` and `χ̄⁴ μ₂`, up to the errors of the lattice, and the orders `1` and `3` vanish there. Conversely the forms
`T₆` and `T₈` bound the differences of `μ₃` and `μ₄`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LateFixed NormFlow

/-! ### Numbers and measures -/

section Close

variable {ι : Type*} {e N : ι → ℝ≥0∞} {m : ℕ}

theorem CloseNum.pow (he : ∀ j, e j ≤ 1) {u u' : ι → ℝ} (h : CloseNum e N 0 0 u u') (n : ℕ) : CloseNum e N 0 0 (fun j => u j ^ n) fun j => u' j ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using IsPair.close_const (e := e) (N := N) 1 0
  | succ n ih => simpa only [pow_succ] using ih.mul he h (n := 0) (r := 0) le_rfl le_rfl le_rfl

private theorem close_inv {y y' : ι → ℝ} (h : CloseNum e N 0 0 y y') (h1 : ∀ j, 1 / 2 ≤ y j) (h2 : ∀ j, 1 / 2 ≤ y' j) : CloseNum e N 0 0 (fun j => (y j)⁻¹) fun j => (y' j)⁻¹ := by
  obtain ⟨A, hA, h⟩ := h
  have hb {x : ℝ} (hx : 1 / 2 ≤ x) : ‖x⁻¹‖ₑ ≤ 2 := by
    rw [Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by rw [inv_le_comm₀ (by linarith) two_pos]; linarith)
  refine ⟨2 + 4 * A, by finiteness, fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [pow_zero, mul_one]; exact (hb (h1 j)).trans le_self_add
  · rw [pow_zero, mul_one]; exact (hb (h2 j)).trans le_self_add
  · have e1 : (y j)⁻¹ - (y' j)⁻¹ = (y j)⁻¹ * (y' j)⁻¹ * (y' j - y j) := by
      have := h1 j
      have := h2 j
      have h3 : y j ≠ 0 := by linarith
      have h4 : y' j ≠ 0 := by linarith
      field_simp
    rw [e1, enorm_mul, enorm_mul, enorm_sub_rev]
    calc _ ≤ 2 * 2 * (A * (e j ^ 0 * N j)) := mul_le_mul' (mul_le_mul' (hb (h1 j)) (hb (h2 j))) (h j).2.2
      _ = 4 * A * (e j ^ 0 * N j) := by ring
      _ ≤ _ := mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl

/-- The differences of `μ` from those of `u μ`. -/
private theorem close_unscale (he : ∀ j, e j ≤ 1) (hm : 1 ≤ m) {i k : ℕ} (hk : k ≤ i) {u u' v v' : ι → ℝ} (hv : CloseNum e N 0 0 v v') (hu : CloseNum e N 0 0 u u') (h1 : ∀ j, v j * u j = 1) (h2 : ∀ j, v' j * u' j = 1)
    {μ μ' : ι → SignedMeasure (Fin m → Space)} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : ∀ j, cOne (μ j) ≤ C * e j ^ i) (hμ' : ∀ j, cOne (μ' j) ≤ C * e j ^ i)
    (h : ∀ j, configNorm (u j • μ j - u' j • μ' j) ≤ C * (e j ^ k * N j)) : CloseConfig e N i k μ μ' := by
  obtain ⟨K, hK⟩ := kernelCalculusNorms m hm
  obtain ⟨U, hU, hu⟩ := hu
  have hs {x : ℝ} {ν : SignedMeasure (Fin m → Space)} {j : ι} (hx : ‖x‖ₑ ≤ U * e j ^ 0) (hν : cOne ν ≤ C * e j ^ i) : configNorm (x • ν) ≤ (U * (ENNReal.ofReal K * C) + C) * e j ^ i := by
    rw [pow_zero, mul_one] at hx
    calc _ ≤ U * (ENNReal.ofReal K * (C * e j ^ i)) := (configNorm_smul_le _ _).trans (mul_le_mul' hx ((hK _).2.trans (mul_le_mul' le_rfl hν)))
      _ = U * (ENNReal.ofReal K * C) * e j ^ i := by ring
      _ ≤ _ := mul_le_mul' le_self_add le_rfl
  have hl : CloseConfig e N i k (fun j => u j • μ j) fun j => u' j • μ' j :=
    ⟨U * (ENNReal.ofReal K * C) + C, by finiteness, fun j => ⟨hs (hu j).1 (hμ j), hs (hu j).2.1 (hμ' j), (h j).trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)⟩⟩
  have h3 := hl.smul he hm hv (n := i) (r := k) (by omega) (by omega) (by omega)
  have e1 : (fun j => v j • u j • μ j) = μ := funext fun j => by rw [smul_smul, h1, one_smul]
  have e2 : (fun j => v' j • u' j • μ' j) = μ' := funext fun j => by rw [smul_smul, h2, one_smul]
  rwa [e1, e2] at h3

end Close

namespace Duo

variable {C : ℝ≥0∞}

/-- The difference `T_ℓ` of the derivatives of the two laws at the length `R`. -/
@[expose] noncomputable def form (D : Duo C) (l : ℕ) (R : ℝ) : SourceForm l :=
  jetForm D.ε (D.N₁ * R) (logZJet D.ε D.g₁ D.lam₁ (D.N₁ * R)) l - rotateForm D.O (jetForm D.ε (D.N₂ * R) (logZJet D.ε D.g₂ D.lam₂ (D.N₂ * R)) l)

private noncomputable def lead₁ (j : At C) (n : ℕ) : SignedMeasure (Fin (2 * n) → Space) := lead j.1.ε j.1.g₁ j.1.lam₁ (j.1.N₁ * j.2) n

private noncomputable def lead₂ (j : At C) (n : ℕ) : SignedMeasure (Fin (2 * n) → Space) := lead j.1.ε j.1.g₂ j.1.lam₂ (j.1.N₂ * j.2) n

private theorem zero_odd (j : At C) {l : ℕ} (hl : Odd l) : formNormZero (j.1.form l j.2) = 0 := by
  obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₁ j.2 j.2.2
  obtain ⟨i', h1', h2', h3', h4'⟩ := j.1.late₂ j.2 j.2.2
  refine le_antisymm (iSup_le fun a => iSup₂_le fun q hq => ?_) zero_le
  have hc (i : Fin l) : HasCompactSupport (q i) := KernelNorm.unitTest_compact (hq i)
  have e1 := i.jetZero_odd hl hc
  have e2 := i'.jetZero_odd hl fun k => (hc k).comp_homeomorph j.1.O.toHomeomorph
  rw [h1, h2, h3, h4] at e1
  rw [h1', h2', h3', h4'] at e2
  have e3 : j.1.form l j.2 0 q = jetZero j.1.ε j.1.g₁ j.1.lam₁ (j.1.N₁ * j.2) l q - jetZero j.1.ε j.1.g₂ j.1.lam₂ (j.1.N₂ * j.2) l (fun k => q k ∘ j.1.O) := rfl
  rw [e3, e1]
  change ENNReal.ofReal |0 - jetZero j.1.ε j.1.g₂ j.1.lam₂ (j.1.N₂ * j.2) l (fun k => q k ∘ j.1.O.toHomeomorph)| ≤ 0
  rw [e2, sub_zero, abs_zero, ENNReal.ofReal_zero]

private theorem zero_even (hC : C ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C,
    formNormZero (j.1.form (2 * n) j.2) ≤ A * (configNorm (lead₁ j n - (lead₂ j n).map (rotateConfig j.1.O)) + size j ^ 2 * slack j) ∧
      configNorm (lead₁ j n - (lead₂ j n).map (rotateConfig j.1.O)) ≤ formNorm (j.1.form (2 * n) j.2) + A * (size j ^ 2 * slack j) := by
  obtain ⟨A, hA, h⟩ := LateIndex.exists_zero_near hC hn h4
  obtain ⟨D, hD, hz⟩ := exists_zero_le (2 * n) (by omega)
  have ht := turn_ne_top (2 * n)
  set E : ℝ≥0∞ := A + turn (2 * n) * A with hE
  have hEt : E ≠ ⊤ := by finiteness
  refine ⟨D * (1 + E) + E, by finiteness, fun j => ?_⟩
  obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₁ j.2 j.2.2
  obtain ⟨i', h1', h2', h3', h4'⟩ := j.1.late₂ j.2 j.2.2
  have hl : 1 ≤ 2 * n := by omega
  have p := form_pair hl j.1.O (i.jetZero_shifts hl) (i'.jetZero_shifts hl) (i'.jetZero_homogeneous hl) (lead i.ε i.g i.lam i.R n) (lead i'.ε i'.g i'.lam i'.R n)
  have r1 : i.err ≤ size j ^ 2 * slack j := by rw [LateIndex.err, h4]; exact error₁ j
  have r2 : i'.err ≤ size j ^ 2 * slack j := by rw [LateIndex.err, h4']; exact error₂ j
  have r3 := add_le_add ((h i).trans (mul_le_mul' le_rfl r1)) (mul_le_mul' (le_refl (turn (2 * n))) ((h i').trans (mul_le_mul' le_rfl r2)))
  rw [← mul_assoc (turn (2 * n)), ← add_mul] at r3
  have m := multilinear_sub (i.jetZero_multilinear hl) (multilinear_turned (i'.jetZero_multilinear hl) j.1.O)
  rw [h1, h2, h3, h4, h1', h2', h3', h4'] at p r3
  rw [h1, h2, h3, h4, h1', h2', h3', h4'] at m
  have hp := formNorm_plain_le (j.1.form (2 * n) j.2)
  constructor
  · refine (hz _ m).trans ?_
    calc _ ≤ D * (configNorm (lead₁ j n - (lead₂ j n).map (rotateConfig j.1.O)) + E * (size j ^ 2 * slack j)) := mul_le_mul' le_rfl (p.1.trans (add_le_add le_rfl r3))
      _ ≤ D * ((1 + E) * (configNorm (lead₁ j n - (lead₂ j n).map (rotateConfig j.1.O)) + size j ^ 2 * slack j)) := by
        rw [mul_add (1 + E)]
        exact mul_le_mul' le_rfl (add_le_add (le_mul_of_one_le_left zero_le le_self_add) (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl))
      _ = D * (1 + E) * _ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul' le_self_add le_rfl
  · exact p.2.trans (add_le_add hp (r3.trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)))

/-! ### The differences of the measures -/

variable {N : At C → ℝ≥0∞}

private theorem small (hs : ∀ j, slack j ≤ N j) {k : ℕ} (hk : k ≤ 2) (j : At C) : size j ^ 2 * slack j ≤ size j ^ k * N j :=
  mul_le_mul' (pow_le_pow_right_of_le_one' (size_le j) hk) (hs j)

theorem half_le (j : At C) : 1 / 2 ≤ (j.1.fst j.2).y ∧ 1 / 2 ≤ (j.1.snd j.2).y := by
  have h1 := abs_le.1 (j.1.mass₁ j.2 j.2.2)
  have h2 := abs_le.1 (j.1.mass₂ j.2 j.2.2)
  constructor
  · change 1 / 2 ≤ runningMass j.1.ε j.1.g₁ j.1.lam₁ (j.1.N₁ * j.2)
    linarith
  · change 1 / 2 ≤ runningMass j.1.ε j.1.g₂ j.1.lam₂ (j.1.N₂ * j.2)
    linarith

/-- The factors `χ̄⁻¹`. -/
private theorem scale_inv (hC : C ≠ ⊤) (hy : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y) :
    CloseNum size N 0 0 (fun j => cutMass j.1.ε 1 * (j.1.fst j.2).y⁻¹) (fun j => cutMass j.1.ε 1 * (j.1.snd j.2).y⁻¹) ∧
      ∀ j : At C, cutMass j.1.ε 1 * (j.1.fst j.2).y⁻¹ * (j.1.fst j.2).x = 1 ∧ cutMass j.1.ε 1 * (j.1.snd j.2).y⁻¹ * (j.1.snd j.2).x = 1 := by
  refine ⟨(CloseNum.const N hC (fun j : At C => j.1.unscale) 0).mul size_le (close_inv hy (fun j => (half_le j).1) fun j => (half_le j).2) le_rfl le_rfl le_rfl, fun j => ?_⟩
  obtain ⟨A, hp⟩ := exists_isPair hC
  obtain ⟨h1, h2⟩ := half_le j
  have h3 : (j.1.fst j.2).y ≠ 0 := by linarith
  have h4 : (j.1.snd j.2).y ≠ 0 := by linarith
  have h0 : cutMass j.1.ε 1 ≠ 0 := by
    intro h
    have : (j.1.fst j.2).y = 0 := by
      change runningMass j.1.ε j.1.g₁ j.1.lam₁ (j.1.N₁ * j.2) = 0
      obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₁ j.2 j.2.2
      rw [← h1, ← h2, ← h3, ← h4, runningMass_eq_mul_scaledChi, h1, h, zero_mul]
    exact h3 this
  have e1 := (hp.fst j).x_eq
  have e2 := (hp.snd j).x_eq
  rw [e1, e2]
  constructor <;> field_simp

/-- The differences of `μ_n` from the form of order `2n`. -/
private theorem close_shape (hC : C ≠ ⊤) (hs : ∀ j, slack j ≤ N j) (hy : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y) {n k i : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4) (hk : k ≤ i) (hk2 : k ≤ 2)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hT : ∀ j : At C, formNorm (j.1.form (2 * n) j.2) ≤ A * (size j ^ k * N j)) {M M' : At C → SignedMeasure (Fin (2 * n) → Space)}
    (h1 : ∀ j, lead₁ j n = ((-1) ^ (n - 1) * (j.1.fst j.2).x ^ (2 * n)) • M j) (h2 : ∀ j, (lead₂ j n).map (rotateConfig j.1.O) = ((-1) ^ (n - 1) * (j.1.snd j.2).x ^ (2 * n)) • M' j)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hM : ∀ j, cOne (M j) ≤ B * size j ^ i) (hM' : ∀ j, cOne (M' j) ≤ B * size j ^ i) : CloseConfig size N i k M M' := by
  obtain ⟨P, hp⟩ := exists_isPair hC
  obtain ⟨D, hD, hz⟩ := zero_even hC hn h4
  obtain ⟨hv, hv1⟩ := scale_inv hC hy
  have hx := (hp.close_x hy).pow size_le (2 * n)
  have hsign (x : ℝ) : (-1 : ℝ) ^ (n - 1) * x * ((-1) ^ (n - 1) * 1) = x := by
    rw [mul_one, mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  have key {a x : ℝ} (h : a * x = 1) : (-1 : ℝ) ^ (n - 1) * a ^ (2 * n) * ((-1) ^ (n - 1) * x ^ (2 * n)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, h, neg_mul_neg, one_mul, one_pow, one_pow, one_mul]
  refine close_unscale size_le (by omega) hk (u := fun j => (-1) ^ (n - 1) * (j.1.fst j.2).x ^ (2 * n)) (u' := fun j => (-1) ^ (n - 1) * (j.1.snd j.2).x ^ (2 * n))
    (v := fun j => (-1) ^ (n - 1) * (cutMass j.1.ε 1 * (j.1.fst j.2).y⁻¹) ^ (2 * n)) (v' := fun j => (-1) ^ (n - 1) * (cutMass j.1.ε 1 * (j.1.snd j.2).y⁻¹) ^ (2 * n))
    ((IsPair.close_const _ 0).mul size_le (hv.pow size_le (2 * n)) le_rfl le_rfl le_rfl) ((IsPair.close_const _ 0).mul size_le hx le_rfl le_rfl le_rfl) (fun j => key (hv1 j).1) (fun j => key (hv1 j).2)
    (C := B + (A + D)) (by finiteness) (fun j => (hM j).trans (mul_le_mul' le_self_add le_rfl)) (fun j => (hM' j).trans (mul_le_mul' le_self_add le_rfl)) fun j => ?_
  rw [← h1, ← h2]
  refine ((hz j).2.trans (add_le_add (hT j) (mul_le_mul' le_rfl (small hs hk2 j)))).trans ?_
  rw [← add_mul]
  exact mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl

theorem close_M3 (hC : C ≠ ⊤) (hs : ∀ j, slack j ≤ N j) (hy : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hT : ∀ j : At C, formNorm (j.1.form 6 j.2) ≤ A * (size j ^ 1 * N j)) : CloseConfig size N 2 1 (fun j => (j.1.fst j.2).M3) fun j => (j.1.snd j.2).M3 := by
  obtain ⟨P, hp⟩ := exists_isPair hC
  exact close_shape hC hs hy (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hT (fun j => rfl) (fun j => map_smul_signed _ _ (measurable_rotateConfig _)) hp.ne_top
    (fun j => (hp.fst j).M3_one) fun j => (hp.snd j).M3_one

theorem close_M4 (hC : C ≠ ⊤) (hs : ∀ j, slack j ≤ N j) (hy : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hT : ∀ j : At C, formNorm (j.1.form 8 j.2) ≤ A * (size j ^ 2 * N j)) : CloseConfig size N 3 2 (fun j => (j.1.fst j.2).M4) fun j => (j.1.snd j.2).M4 := by
  obtain ⟨P, hp⟩ := exists_isPair hC
  exact close_shape hC hs hy (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hT (fun j => rfl) (fun j => map_smul_signed _ _ (measurable_rotateConfig _)) hp.ne_top
    (fun j => (hp.fst j).M4_one) fun j => (hp.snd j).M4_one

/-- **The differences at zero source.** -/
theorem exists_zero_sum (hC : C ≠ ⊤) (hs : ∀ j, slack j ≤ N j) (hy : CloseNum size N 0 0 (fun j => (j.1.fst j.2).y) fun j => (j.1.snd j.2).y)
    (hP : CloseLaw size N 0 0 (fun j => (j.1.fst j.2).P) fun j => (j.1.snd j.2).P) (hM : CloseConfig size N 1 0 (fun j => (j.1.fst j.2).M2) fun j => (j.1.snd j.2).M2) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : At C, ∑ l ∈ Icc 1 4, formNormZero (j.1.form l j.2) ≤ A * N j := by
  obtain ⟨P, hp⟩ := exists_isPair hC
  obtain ⟨D, hD, h1⟩ := zero_even hC (n := 1) le_rfl (by norm_num)
  obtain ⟨E, hE, h2⟩ := zero_even hC (n := 2) (by norm_num) (by norm_num)
  have hx := hp.close_x hy
  obtain ⟨F, hF, c1⟩ := CloseConfig.smul size_le (by norm_num) hx (IsPair.close_law_config hP) (n := 0) (r := 0) le_rfl le_rfl le_rfl
  obtain ⟨G, hG, c2⟩ := CloseConfig.smul size_le (by norm_num) ((IsPair.close_const ((-1) ^ (2 - 1)) 0).mul size_le (hx.pow size_le (2 * 2)) (n := 0) (r := 0) le_rfl le_rfl le_rfl) hM (n := 0) (r := 0)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D * (F + 1) + E * (G + 1), by finiteness, fun j => ?_⟩
  have hsum : ∑ l ∈ Icc 1 4, formNormZero (j.1.form l j.2) = formNormZero (j.1.form 1 j.2) + formNormZero (j.1.form 2 j.2) + formNormZero (j.1.form 3 j.2) + formNormZero (j.1.form 4 j.2) := by
    rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) from rfl]
    simp [add_assoc]
  have h0 := small hs (k := 0) (by norm_num) j
  have g1 := (h1 j).1
  have g2 := (h2 j).1
  have l1 : lead₁ j 1 = (j.1.fst j.2).x • (j.1.fst j.2).P.map displacementConfig := by
    obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₁ j.2 j.2.2
    have h := i.lead_one
    rw [LateIndex.data, h1, h2, h3, h4] at h
    exact h
  have l2 : (lead₂ j 1).map (rotateConfig j.1.O) = (j.1.snd j.2).x • (j.1.snd j.2).P.map displacementConfig := by
    obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₂ j.2 j.2.2
    have h := i.lead_one
    rw [LateIndex.data, h1, h2, h3, h4] at h
    refine (congrArg (fun μ : SignedMeasure (Fin 2 → Space) => μ.map (rotateConfig j.1.O)) h).trans ((map_smul_signed _ _ (measurable_rotateConfig _)).trans ?_)
    exact congrArg _ (displacement_rotate j.1.O _).symm
  have l4 : (lead₂ j 2).map (rotateConfig j.1.O) = ((-1) ^ (2 - 1) * (j.1.snd j.2).x ^ (2 * 2)) • (j.1.snd j.2).M2 := map_smul_signed _ _ (measurable_rotateConfig _)
  rw [l1, l2] at g1
  rw [l4] at g2
  rw [hsum, zero_odd j (l := 1) (by decide), zero_odd j (l := 3) (by decide), zero_add, add_zero, add_mul]
  refine add_le_add (g1.trans ?_) (g2.trans ?_)
  · rw [mul_assoc, add_mul, one_mul]
    refine mul_le_mul' le_rfl (add_le_add ((c1 j).2.2.trans_eq (by rw [pow_zero, one_mul])) (h0.trans_eq (by rw [pow_zero, one_mul])))
  · rw [mul_assoc, add_mul, one_mul]
    refine mul_le_mul' le_rfl (add_le_add ((c2 j).2.2.trans_eq (by rw [pow_zero, one_mul])) (h0.trans_eq (by rw [pow_zero, one_mul])))

end Duo

end Phi44Eps.Proofs.Compare
