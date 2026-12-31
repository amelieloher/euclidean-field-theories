module

public import SigmaModel.Proofs.Step.Tail.CutoffPath
public import SigmaModel.Proofs.Exp.Integrands.Incoming
public import SigmaModel.Proofs.Step.OrbitDomination.Chart

/-! Attachment and graph cutoff jets for arbitrary unmarked regions, L2028–L2034.
The product estimate uses StepTail.cutoff_product_budget. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Squared differences of two vector fields with the same uniform jet budget. -/
theorem sq_difference_path_jet {n : ℕ} (v w : D → Amb n) (a : D) (R : ℝ)
    (hv : LiftFlatScore.JetAt 8 v a R) (hw : LiftFlatScore.JetAt 8 w a R) :
    LiftFlatScore.JetAt 8 (fun z => ‖v z - w z‖ ^ 2) a (2 ^ 10 * R ^ 2) := by
  have h := (hv.sub hw).inner (hv.sub hw)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.mono (by ring_nf; rfl)

/-- Every scalar cutoff composed with a squared difference has one common derivative bound. -/
theorem cutoff_difference_path_jet : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (v w : D → Amb n) (x : D) (R t a b : ℝ),
      1 ≤ R → 0 < t → t ≤ 1 → t ≤ b - a →
      LiftFlatScore.JetAt 8 v x R → LiftFlatScore.JetAt 8 w x R →
        LiftFlatScore.JetAt 8 (fun z => Bg.descendingCutoff a b (‖v z - w z‖ ^ 2)) x
          (C * t⁻¹ ^ 8 * R ^ 16) ∧
        ‖Bg.descendingCutoff a b (‖v x - w x‖ ^ 2)‖ ≤ 1 := by
  obtain ⟨C, hC, hcut⟩ := StepTail.cutoff_outer_budget
  let K := ((8 : ℕ).factorial : ℝ) * C * 2 ^ 80
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro D _ _ n v w x R t a b hR ht ht₁ hgap hv hw
  have hd := sq_difference_path_jet v w x R hv hw
  have hB : 1 ≤ (2 : ℝ) ^ 10 * R ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR)
  have h := hd.comp (hcut t a b _ ht ht₁ hgap)
  refine ⟨h.mono ?_, ?_⟩
  · rw [max_eq_right hB]
    dsimp [K]
    rw [mul_pow, ← pow_mul]
    exact le_of_eq (by ring)
  · have h := IntegrandBounded.cutoff_range a b (‖v x - w x‖ ^ 2)
    rw [Real.norm_of_nonneg h.1]
    exact h.2

open Classical in
/-- Attachment cutoff bounds without the special shape assumptions of a moved old term. -/
theorem att_path_jet : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (B P : Finset G') (V : D → Config G' n)
      (q : D → Config G n) (a : D) (R t : ℝ),
      1 ≤ R → 0 < t → t ≤ 1 →
      t ≤ (3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2 →
      (∀ x ∈ (X.free B ∅).filter (fun x => X.T.blockOf X.g X.T' x ∈
        wide X.g X.T' X.M 10 P),
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) x : Amb n)) a R ∧
        LiftFlatScore.JetAt 8 (fun z => (q z x : Amb n)) a R) →
      LiftFlatScore.JetAt 8 (fun z => X.att ⟨B, ∅, V z, q z⟩ P) a
        (((1 + ((X.free B ∅).card : ℝ)) * (C * t⁻¹ ^ 8 * R ^ 16)) ^ 8) := by
  obtain ⟨C, hC, hjet⟩ := cutoff_difference_path_jet
  refine ⟨C, hC, ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X B P V q a R t hR ht ht₁ hgap hpath
  classical
  let S := (X.free B ∅).filter fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P
  let A := C * t⁻¹ ^ 8 * R ^ 16
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ((one_le_inv₀ ht).mpr ht₁)))
    (one_le_pow₀ hR)
  have hb := StepTail.cutoff_product_budget S a A hA
    (fun x z => X.cutB (X.turnSq (V z) (q z) x)) (fun x hx => by
      exact hjet (fun z => (q z x : Amb n)) (fun z => (X.parent (V z) x : Amb n))
        a R t _ _ hR ht ht₁ hgap (hpath x hx).2 (hpath x hx).1)
  apply hb.mono
  have hcard : (S.card : ℝ) ≤ (X.free B ∅).card := by
    exact_mod_cast Finset.card_filter_le _ _
  gcongr

end SigmaModel.WindowRetained
