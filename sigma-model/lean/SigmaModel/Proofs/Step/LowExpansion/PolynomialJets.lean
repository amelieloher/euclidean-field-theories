module

public import SigmaModel.Proofs.Step.LowExpansion.PrimitiveJets
public import SigmaModel.Proofs.Step.LowExpansion.PolynomialTaylor
public import SigmaModel.Proofs.Step.Taylor.FamilyTail

/-! The old polynomial terms have a common parameter jet envelope, including
the affine compensation (L2038, L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux.FormalInput

open Classical LiftFlatScore PolynomialSums

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)

include D in
theorem relative_jet (o : X) (r : Site 0 0) :
    LiftFlatScore.JetAt 16 (fun z => pathRelative I (φ z) o r (τ z)) x (R^3000003) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hs (i : X) := jet_pow_mono (fineSpin_jet I φ τ x R D i) hR
    (by decide : (80*16+66)*16+48*16+71 ≤ 1000000)
  exact jet_pow_tang (hs o) (hs (o+I.fine.proj (toLattice r)))
    D.composition.two D.composition.binom

include D in
theorem square_jet (o : X) :
    LiftFlatScore.JetAt 16 (fun z => pathSquare I (φ z) o (τ z)) x (R^6000009) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have h (i : Fin 2) := jet_pow_add
    (jet_pow_inner (relative_jet I φ τ x R D o (step 0 0 i))
      (relative_jet I φ τ x R D o (step 0 0 i)) hR D.composition.binom)
    (jet_pow_inner (relative_jet I φ τ x R D o (-step 0 0 i))
      (relative_jet I φ τ x R D o (-step 0 0 i)) hR D.composition.binom) D.composition.two
  have hs := LiftFlatScore.JetAt.sum Finset.univ (fun i _ => h i)
  have hh := hs.smul (1/4)
  apply hh.mono
  simp only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ)≤1/4),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change (1/4:ℝ) * (2*R^6000008) ≤ R^6000009
  rw [show R^6000009 = R^6000008 * R by rw [← pow_succ]]
  have ha : 0 ≤ R^6000008 := pow_nonneg (zero_le_one.trans hR) _
  nlinarith only [mul_le_mul_of_nonneg_left hR ha,ha]

include D in
theorem poly_jet (o : X) {h : ℕ} (hh : h ≤ 3)
    (r : Fin h → Site 0 0 × Site 0 0) :
    LiftFlatScore.JetAt 16 (fun z => pathPoly I (φ z) o r (τ z)) x
      ((1+|compensation r|) * R^18000024) := by
  classical
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hprod (γ : Bool × Bool × Bool) :
      LiftFlatScore.JetAt 16 (fun z => ∏ i, inner ℝ
        (pathRelative I (φ z) o (sqMap γ (r i).1) (τ z))
        (pathRelative I (φ z) o (sqMap γ (r i).2) (τ z))) x (R^18000023) := by
    have hprodJ := Tools.jetAt_finset_prod (Finset.univ : Finset (Fin h)) (fun i _ =>
      jet_pow_inner (relative_jet I φ τ x R D o (sqMap γ (r i).1))
        (relative_jet I φ τ x R D o (sqMap γ (r i).2)) hR D.composition.binom)
    apply hprodJ.mono
    simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const, ← pow_mul]
    have hc : max 1 (h : ℝ) ≤ 4 := max_le (by norm_num) (by
      exact_mod_cast (hh.trans (by decide : 3 ≤ 4)))
    have hbin : (4:ℝ)^16 ≤ R^2 := by
      rw [show (4:ℝ)^16 = ((2:ℝ)^16)^2 by norm_num]
      exact pow_le_pow_left₀ (by positivity) D.composition.binom 2
    calc
      _ ≤ (R^2) * R^(6000007*3) := by
        gcongr
        exact (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hc 16).trans hbin
      _ = _ := by rw [← pow_add]
  have hs := LiftFlatScore.JetAt.sum I.sym (fun γ _ => hprod γ)
  have hAvg := hs.smul ((I.sym.card : ℝ)⁻¹)
  have hAvg' : LiftFlatScore.JetAt 16
      (fun z => ((I.sym.card : ℝ)⁻¹) • ∑ γ ∈ I.sym, ∏ i, inner ℝ
        (pathRelative I (φ z) o (sqMap γ (r i).1) (τ z))
        (pathRelative I (φ z) o (sqMap γ (r i).2) (τ z))) x (R^18000023) := by
    apply hAvg.mono
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.sum_const, nsmul_eq_mul]
    by_cases hs' : I.sym.card = 0
    · simp [hs', show 0 ≤ R^18000023 by positivity]
    · have hsc : (I.sym.card : ℝ) ≠ 0 := by exact_mod_cast hs'
      rw [← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
  have hComp : LiftFlatScore.JetAt 16
      (fun z => compensation r • pathSquare I (φ z) o (τ z)) x
        (|compensation r| * R^18000023) := by
    apply ((square_jet I φ τ x R D o).smul (compensation r)).mono
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (abs_nonneg _)
  have h := hAvg'.sub hComp
  have h' := h.mono (show R^18000023 + |compensation r| *R^18000023 ≤
      (1+|compensation r|)*R^18000024 by
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity))
  apply h'.congr
  filter_upwards [] with z
  unfold pathPoly compensation
  split_ifs <;> simp

end SigmaModel.LowExpansionAux.FormalInput
