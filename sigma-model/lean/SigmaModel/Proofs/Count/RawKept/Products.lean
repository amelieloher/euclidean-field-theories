module

public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Perturbations of finite products of rotation jets at L7075–L7077. -/

public section

namespace SigmaModel.CountRawKept

variable {G : Type} [AddCommGroup G] {n : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- A product of finitely many uniformly bounded smooth factors is Lipschitz in their jet
budgets, with a constant depending only on the number of factors and their bounds. -/
theorem product_jet_difference {ι : Type} (s : Finset ι) (B : ℝ) (hB : 1 ≤ B)
    (hu : 0 < u) :
    let K := (((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial * (1 + B)) ^ s.card
    1 ≤ K ∧ ∀ (f g : ι → Config G n → ℂ) (τ : ℝ), 0 ≤ τ →
      (∀ i ∈ s, T.JetLe 7 u o E (f i) B ∧ T.JetLe 7 u o E (g i) B ∧
        T.JetLe 7 u o E (fun q => f i q - g i q) τ) →
      (∀ i ∈ s, ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
        ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ 7 (fun z => f i (rotateSpins A z q)) 0 ∧
        ContDiffAt ℝ 7 (fun z => g i (rotateSpins A z q)) 0) →
      T.JetLe 7 u o E (fun q => ∏ i ∈ s, f i q) K ∧
      T.JetLe 7 u o E (fun q => ∏ i ∈ s, g i q) K ∧
      T.JetLe 7 u o E (fun q => (∏ i ∈ s, f i q) - ∏ i ∈ s, g i q) (K * τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    refine ⟨le_rfl, fun f g τ hτ _ _ => ⟨?_, ?_, ?_⟩⟩
    · simpa using (Tools.jetLe_const (T := T) (r := 7) (u := u)
        (o := o) (E := E) (n := n) (1 : ℂ))
    · simpa using (Tools.jetLe_const (T := T) (r := 7) (u := u)
        (o := o) (E := E) (n := n) (1 : ℂ))
    · simpa using (Tools.jetLe_mono (T := T) (r := 7) (u := u)
        (o := o) (E := E) (n := n) (𝕜 := ℂ) Tools.jetLe_zero hτ)
  | @insert i s hi ih =>
    let C : ℝ := ((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial
    let K := (C * (1 + B)) ^ s.card
    change 1 ≤ K ∧ _ at ih
    obtain ⟨hK, ih⟩ := ih
    have hC : 1 ≤ C := by norm_num [C]
    let D := C * K + C * B * K
    have hCK : 1 ≤ C * K := one_le_mul_of_one_le_of_one_le hC hK
    have hCBK : 0 ≤ C * B * K := by positivity
    have heq : (C * (1 + B)) ^ (insert i s).card = D := by
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      dsimp [D, K]
      ring
    rw [show (((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial * (1 + B)) ^
      (insert i s).card = D from heq]
    refine ⟨hCK.trans (le_add_of_nonneg_right hCBK), ?_⟩
    intro f g τ hτ hj hs
    obtain ⟨hf, hg, hd⟩ := ih f g τ hτ
      (fun j hj' => hj j (Finset.mem_insert_of_mem hj'))
      (fun j hj' => hs j (Finset.mem_insert_of_mem hj'))
    obtain ⟨hfi, hgi, hdi⟩ := hj i (Finset.mem_insert_self ..)
    have sf q hq m A := (hs i (Finset.mem_insert_self ..) q hq m A).1
    have sg q hq m A := (hs i (Finset.mem_insert_self ..) q hq m A).2
    have pf q hq m A : ContDiffAt ℝ 7
        (fun z => ∏ j ∈ s, f j (rotateSpins A z q)) 0 :=
      contDiffAt_prod fun j hj' => (hs j (Finset.mem_insert_of_mem hj') q hq m A).1
    have pg q hq m A : ContDiffAt ℝ 7
        (fun z => ∏ j ∈ s, g j (rotateSpins A z q)) 0 :=
      contDiffAt_prod fun j hj' => (hs j (Finset.mem_insert_of_mem hj') q hq m A).2
    simp only [Finset.prod_insert hi]
    refine ⟨?_, ?_, ?_⟩
    · apply Tools.jetLe_mono (Tools.jetLe_mul hu hfi hf sf pf)
      change C * B * K ≤ D
      exact le_add_of_nonneg_left (by positivity)
    · apply Tools.jetLe_mono (Tools.jetLe_mul hu hgi hg sg pg)
      change C * B * K ≤ D
      exact le_add_of_nonneg_left (by positivity)
    · have h₁ := Tools.jetLe_mul hu hdi hf (fun q hq m A => (sf q hq m A).sub
          (sg q hq m A)) pf
      have h₂ := Tools.jetLe_mul hu hgi hd sg (fun q hq m A =>
        (pf q hq m A).sub (pg q hq m A))
      have h₃ := Tools.jetLe_add h₁ h₂
        (fun q hq m A => ((sf q hq m A).sub (sg q hq m A)).mul (pf q hq m A))
        (fun q hq m A => (sg q hq m A).mul ((pf q hq m A).sub (pg q hq m A)))
      have he : (fun q => f i q * (∏ j ∈ s, f j q) - g i q * (∏ j ∈ s, g j q)) =
          fun q => (f i q - g i q) * (∏ j ∈ s, f j q) +
            g i q * ((∏ j ∈ s, f j q) - ∏ j ∈ s, g j q) := by
        funext q
        ring
      rw [he]
      apply Tools.jetLe_mono h₃
      change C * τ * K + C * B * (K * τ) ≤ D * τ
      dsimp [D]
      ring_nf
      exact le_rfl

end SigmaModel.CountRawKept
