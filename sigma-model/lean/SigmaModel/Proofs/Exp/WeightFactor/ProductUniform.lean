module

public import SigmaModel.Proofs.Exp.WeightFactor.JetProduct
public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! # Finite product comparison uniform in the scalar field (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

theorem mul_jet {f g : E → 𝕜} {A B : ℝ}
    (hf : LiftFlatScore.JetAt r f 0 A) (hg : LiftFlatScore.JetAt r g 0 B) :
    LiftFlatScore.JetAt r (fun z => f z*g z) 0 ((2:ℝ)^r*A*B) := by
  have H := IntegralBase.pair_deriv_bound hf.nonneg hg.nonneg
    (zero_le_one : 0 ≤ (1:ℝ)) zero_le_one hf.smooth hg.smooth
    (fun k hk => by simpa only [one_pow,mul_one] using hf.norm_le k hk)
    (fun k hk => by simpa only [one_pow,mul_one] using hg.norm_le k hk)
  refine ⟨H.1,fun j hj => (H.2 j hj).trans ?_⟩
  norm_num
  calc
    _ ≤ A*B*(2:ℝ)^r := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj)
      (mul_nonneg hf.nonneg hg.nonneg)
    _ = _ := by ring

/-- A single explicit bound suffices for the product and its difference. -/
theorem finite_product_jet_difference {I : Type*} (S : Finset I) (f g : I → E → 𝕜)
    {B e : ℝ} (hB : 1 ≤ B) (he : 0 ≤ e)
    (hf : ∀ i ∈ S, LiftFlatScore.JetAt r (f i) 0 B)
    (hg : ∀ i ∈ S, LiftFlatScore.JetAt r (g i) 0 B)
    (hd : ∀ i ∈ S, LiftFlatScore.JetAt r (fun z => f i z-g i z) 0 e) :
    let M := (2:ℝ)^r*B
    LiftFlatScore.JetAt r (fun z => ∏ i ∈ S, f i z) 0 (M^S.card) ∧
    LiftFlatScore.JetAt r (fun z => ∏ i ∈ S, g i z) 0 (M^S.card) ∧
    LiftFlatScore.JetAt r (fun z => (∏ i ∈ S, f i z)-∏ i ∈ S, g i z) 0
      ((S.card:ℝ)*M^S.card*e) := by
  classical
  let M := (2:ℝ)^r*B
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  change LiftFlatScore.JetAt r (fun z => ∏ i ∈ S, f i z) 0 (M^S.card) ∧
    LiftFlatScore.JetAt r (fun z => ∏ i ∈ S, g i z) 0 (M^S.card) ∧
    LiftFlatScore.JetAt r (fun z => (∏ i ∈ S, f i z)-∏ i ∈ S, g i z) 0
      ((S.card:ℝ)*M^S.card*e)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,sub_self,Nat.cast_zero,zero_mul]
    exact ⟨by simpa using LiftFlatScore.JetAt.const r (1:𝕜) (0:E),
      by simpa using LiftFlatScore.JetAt.const r (1:𝕜) (0:E),
      by simpa using LiftFlatScore.JetAt.const r (0:𝕜) (0:E)⟩
  | @insert i S hi ih =>
    obtain ⟨hF,hG,hFG⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hgi := hg i (Finset.mem_insert_self _ _)
    have hdi := hd i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ,Nat.cast_succ]
    refine ⟨(mul_jet hfi hF).mono (by dsimp [M]; ring_nf; exact le_rfl),
      (mul_jet hgi hG).mono (by dsimp [M]; ring_nf; exact le_rfl),?_⟩
    have H := (mul_jet hdi hF).add (mul_jet hgi hFG)
    have heq : (fun z => f i z*(∏ j ∈ S, f j z)-g i z*(∏ j ∈ S, g j z)) =
        fun z => (f i z-g i z)*(∏ j ∈ S, f j z) +
          g i z*((∏ j ∈ S, f j z)-∏ j ∈ S, g j z) := by
      funext z; ring
    rw [heq]
    apply H.mono
    have hbase : (2:ℝ)^r ≤ M := le_mul_of_one_le_right (by positivity) hB
    calc
      _ ≤ M*e*M^S.card + (2:ℝ)^r*B*((S.card:ℝ)*M^S.card*e) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase he)
          (by positivity)) le_rfl
      _ = _ := by dsimp [M]; ring

end SigmaModel.WeightFactor

