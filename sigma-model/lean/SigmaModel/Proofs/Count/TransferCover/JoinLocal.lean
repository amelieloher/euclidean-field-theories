module

public import SigmaModel.Proofs.Count.TransferCover.JoinDifference
public import SigmaModel.Proofs.Count.TransferCover.ExpDifference
public import SigmaModel.Proofs.Count.TransferCover.JoinCard

/-! Uniform continuity of the mask-change join on each finite coefficient fiber
(L7028, L7071). -/

public section

namespace SigmaModel

open Classical Bg.Polymer Finset

private theorem exp_factor_bound (B : ℝ) (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖NormedSpace.exp z - 1‖ ≤ Real.exp B + 1 := by
  rw [← Complex.exp_eq_exp_ℂ]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, norm_one]
  have hz' : Real.exp z.re ≤ Real.exp B :=
    Real.exp_le_exp.mpr ((le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz))
  exact add_le_add hz' le_rfl

private theorem exp_factor_difference (B η : ℝ) (hm : η ≤ 1)
    (z w : ℂ) (hw : ‖w‖ ≤ B) (hz : ‖z - w‖ ≤ η) :
    ‖(NormedSpace.exp z - 1) - (NormedSpace.exp w - 1)‖ ≤ 2 * Real.exp B * η := by
  rw [sub_sub_sub_cancel_right, ← Complex.exp_eq_exp_ℂ]
  refine (norm_exp_sub_exp_le_of_norm_sub_le_one z w (hz.trans hm)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) (by norm_num))
    hz (norm_nonneg _) (mul_nonneg (by norm_num) (Real.exp_nonneg _))

private theorem factors_on_key {G I : Type} {n : ℕ} (supp : I → Finset G)
    (hf : ∀ P : Finset G, {l | supp l ⊆ P}.Finite)
    (P : Finset G) (J : Finset (EdgeOf G))
    (K L : WeightFamily ℂ n G) (D D' : I → Config G n → ℂ) (V : Config G n)
    (B B' C' η : ℝ) (hB : B ≤ B') (heB : Real.exp B + 1 ≤ B')
    (hC : 1 ≤ C') (heC : 2 * Real.exp B ≤ C') (hη : 0 ≤ η) (hm : η ≤ 1)
    (hD : ∀ l, supp l ⊆ P → ‖D l V‖ ≤ B ∧ ‖D' l V‖ ≤ B ∧ ‖D l V - D' l V‖ ≤ η)
    (hK : ∀ Q ⊆ P, ∀ E ⊆ J, ‖K Q E V‖ ≤ B ∧ ‖L Q E V‖ ≤ B ∧
      ‖K Q E V - L Q E V‖ ≤ η) :
    let T := (joinCover_finite_fiber supp hf P J).toFinset
    let f : I ⊕ Selections.CorrKey G → ℂ :=
      Sum.elim (fun l => NormedSpace.exp (D l V) - 1) (fun a => K a.1 a.2 V)
    let g : I ⊕ Selections.CorrKey G → ℂ :=
      Sum.elim (fun l => NormedSpace.exp (D' l V) - 1) (fun a => L a.1 a.2 V)
    ∀ E ∈ T, ∀ x ∈ E, ‖f x‖ ≤ B' ∧ ‖g x‖ ≤ B' ∧ ‖f x - g x‖ ≤ C' * η := by
  classical
  intro T f g E hE x hx
  have hE' := (Set.Finite.mem_toFinset (joinCover_finite_fiber supp hf P J)).mp hE
  have hs : Sum.elim supp Prod.fst x ⊆ P := by
    intro y hy
    rw [← hE'.1]
    exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
  cases x with
  | inl l =>
    obtain ⟨h₁, h₂, h₃⟩ := hD l hs
    exact ⟨(exp_factor_bound B _ h₁).trans heB, (exp_factor_bound B _ h₂).trans heB,
      (exp_factor_difference B η hm _ _ h₂ h₃).trans (mul_le_mul_of_nonneg_right heC hη)⟩
  | inr a =>
    have hJ : a.2 ⊆ J := by
      intro j hj
      rw [← hE'.2]
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_toRight.mpr hx, hj⟩
    obtain ⟨h₁, h₂, h₃⟩ := hK a.1 hs a.2 hJ
    exact ⟨h₁.trans hB, h₂.trans hB,
      h₃.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hη)⟩

private theorem join_fiber_cost_bound {G I : Type} (supp : I → Finset G)
    (hi : Function.Injective supp) (P : Finset G) (J : Finset (EdgeOf G))
    (N : ℕ) (hP : P.card ≤ N) (hJ : J.card ≤ N) (B : ℝ) (hB : 1 ≤ B) :
    let T := (joinCover_finite_fiber supp
      (joinCover_finite_supports_of_injective supp hi) P J).toFinset
    let D : ℕ := 2 ^ N + 2 ^ (2 * N)
    (∑ E ∈ T, (E.card : ℝ) * B ^ E.card) ≤ (2 : ℝ) ^ D * D * B ^ D := by
  intro T D
  have hD : 2 ^ P.card + 2 ^ (P.card + J.card) ≤ D := by
    apply Nat.add_le_add
    · exact Nat.pow_le_pow_right (by decide) hP
    · apply Nat.pow_le_pow_right (by decide)
      omega
  obtain ⟨hT, hE⟩ := joinCover_fiber_card_le supp hi P J
  have hT' : T.card ≤ 2 ^ D :=
    hT.trans (Nat.pow_le_pow_right (by decide) hD)
  have hE' (E : Finset (I ⊕ Selections.CorrKey G)) (he : E ∈ T) : E.card ≤ D :=
    (hE E he).trans hD
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  calc
    _ ≤ ∑ _E ∈ T, (D : ℝ) * B ^ D := by
      apply Finset.sum_le_sum
      intro E he
      exact mul_le_mul (by exact_mod_cast hE' E he)
        (pow_le_pow_right₀ hB (hE' E he)) (pow_nonneg hB0 _) (Nat.cast_nonneg _)
    _ = (T.card : ℝ) * ((D : ℝ) * B ^ D) := by simp
    _ ≤ (2 : ℝ) ^ D * ((D : ℝ) * B ^ D) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT') (by positivity)
    _ = _ := by ring

/-- Bounded cardinalities of the joined key give a common tolerance for
all such keys, even if the carrier itself is infinite. -/
theorem joinCover_uniform_card {G I : Type} {n : ℕ} (supp : I → Finset G)
    (hi : Function.Injective supp) (N : ℕ) (B ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ (P : Finset G) (J : Finset (EdgeOf G)), P.card ≤ N → J.card ≤ N →
      ∀ (K L : WeightFamily ℂ n G) (D D' : I → Config G n → ℂ) (V : Config G n),
      (∀ l, supp l ⊆ P → ‖D l V‖ ≤ B ∧ ‖D' l V‖ ≤ B ∧ ‖D l V - D' l V‖ ≤ η) →
      (∀ Q ⊆ P, ∀ E ⊆ J, ‖K Q E V‖ ≤ B ∧ ‖L Q E V‖ ≤ B ∧
        ‖K Q E V - L Q E V‖ ≤ η) →
      ‖joinCover K supp D P J V - joinCover L supp D' P J V‖ ≤ ε := by
  classical
  let B' := max 1 (max B (Real.exp B + 1))
  let N' : ℕ := 2 ^ N + 2 ^ (2 * N)
  let C := (2 : ℝ) ^ N' * N' * B' ^ N'
  let C' := max 1 (2 * Real.exp B)
  have hB' : 1 ≤ B' := le_max_left _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 1 ≤ C' := le_max_left _ _
  have hC'0 : 0 ≤ C' := zero_le_one.trans hC'
  have hden : 0 < 1 + C * C' := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC hC'0)
  let η := min 1 (ε / (1 + C * C'))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε hden)
  refine ⟨η, hη, ?_⟩
  intro P J hP hJ K L D D' V hD hK
  let hf := joinCover_finite_supports_of_injective supp hi
  have hm : η ≤ 1 := min_le_left _ _
  have hb : B ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have heb : Real.exp B + 1 ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hec : 2 * Real.exp B ≤ C' := le_max_right _ _
  have hfac := factors_on_key supp hf P J K L D D' V B B' C' η
    hb heb hC' hec hη.le hm hD hK
  have hj := joinCover_difference_le supp hf K L D D' P J V B' (C' * η) hB'
    (mul_nonneg hC'0 hη.le) hfac
  have hcost := join_fiber_cost_bound supp hi P J N hP hJ B' hB'
  refine hj.trans ((mul_le_mul_of_nonneg_right hcost (mul_nonneg hC'0 hη.le)).trans ?_)
  change C * (C' * η) ≤ ε
  have hx : η ≤ ε / (1 + C * C') := min_le_right _ _
  calc
    C * (C' * η) = (C * C') * η := by ring
    _ ≤ (1 + C * C') * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = η * (1 + C * C') := mul_comm _ _
    _ ≤ ε := (le_div_iff₀ hden).mp hx

end SigmaModel
