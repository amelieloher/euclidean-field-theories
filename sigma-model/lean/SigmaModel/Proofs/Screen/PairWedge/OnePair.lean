module

public import SigmaModel.Proofs.Screen.PairWedge.Budget
public import SigmaModel.Proofs.Screen.PairWedge.PairCutoff
import Mathlib.Tactic.FinCases

/-! The averaged inverse norm of one separated tile pair, L5918–L5969. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPairWedge

open FormCalc Bg CostExteriorTwo ScreenRouting

variable {n t w L J k j : ℕ}

noncomputable section

@[expose] def multiplierConstant : ℝ := 2 * (4 * 225 ^ 2) + 8 * 1000 ^ 2

@[expose] def momentConstant (n L : ℕ) (K C : ℝ) : ℝ :=
  (16 * (1 + (L : ℝ)) ^ 2 * ((n : ℝ) - 1) ^ 2 + 2 * (81 * (n : ℝ)) ^ 2 * K ^ 2) * C

theorem multiplierConstant_pos : 0 < multiplierConstant := by norm_num [multiplierConstant]

theorem momentConstant_pos (hn : 3 ≤ n) {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < momentConstant n L K C := by
  have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold momentConstant
  positivity

theorem multiplier_le {ell : ℕ} (he : 0 < ell) {h : ℝ} (hh : 0 < h) (hhe : h ≤ ell) :
    2 * (4 * 225 ^ 2) + 8 * h ^ 2 * (1000 / (ell : ℝ)) ^ 2 ≤ multiplierConstant := by
  have h : h * (1000 / (ell : ℝ)) ≤ 1000 := by
    calc
      _ ≤ (ell : ℝ) * (1000 / (ell : ℝ)) := by gcongr
      _ = _ := by field_simp
  unfold multiplierConstant
  rw [mul_assoc 8, ← mul_pow]
  gcongr

theorem enlargement_card {X : Finset (Site t w)} {ell : ℕ} {T : Finset (Finset (Site t w))}
    (F : TileFamily X ell T) (he : 0 < ell) (D : T) :
    (enlargement F D).card ≤ 81 * D.val.card := by
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have h := ScreenHoleLabelEnergy.ball_card_le X (F.anchor D) (r := (3 * ell : ℝ))
    (by linarith)
  have hh : ((enlargement F D).card : ℝ) ≤ 81 * (D.val.card : ℝ) := by
    rw [F.card_eq, Nat.cast_mul]
    exact h.trans_eq (by ring)
  exact_mod_cast hh

private theorem pair_union (Q : Fin 2 → Finset (Site t w)) :
    Finset.univ.biUnion Q = Q 0 ∪ Q 1 := by
  ext x
  simp [Fin.exists_fin_two]

/-- The bound for one pair of separated tiles in the enclosing Gibbs box. -/
theorem one_pair (hcut : CutoffFamily.Stmt) (hdual : HodgeNormDual.Stmt)
    (hTwo : TwoRotations.Stmt) (hComplex : FormComplexify.Stmt)
    {K β C : ℝ} {B : ℕ → ℝ} {a : Site t w}
    {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (S : ScaleContext n L J k j t w K β B a μ)
    (hlog : ∑ m ∈ Finset.range (min J j + 1), ((L : ℝ) ^ m)⁻¹ *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ (min J j - m)) ^ 2 ≤
      C * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2)
    (F : TileFamily (square a (L ^ k)) (L ^ j) (screenTiles (square a (L ^ k)) a (L ^ j)))
    (D E : ↥(screenTiles (square a (L ^ k)) a (L ^ j)))
    (hsep : 10 * L ^ j ≤ siteMaxDist (F.anchor D) (F.anchor E))
    (A A' : Fin n × Fin n) (hA : A ∈ planes n) (hA' : A' ∈ planes n) :
    let Y := enlargement F D ∪ enlargement F E
    let h := (L : ℝ) ^ min J j
    let M := (screenTraceBound L (L ^ J) J β B (square a (L ^ k)) μ).toReal
    let V := wedgeField D.val E.val (planeGen A.1 A.2) (planeGen A'.1 A'.2)
    (∫ η, screenBoxInverse β h Y V η ∂μ) ≤
      multiplierConstant * momentConstant n L K C * M *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2 / β ^ 2 * D.val.card * E.val.card := by
  intro Y h M V
  have hL0 : 0 < L := by have := S.hL; omega
  have he : 0 < L ^ j := pow_pos hL0 j
  have hβ := S.beta_pos
  have hL' : (1 : ℝ) ≤ L := by have := S.hL; exact_mod_cast (show 1 ≤ L by omega)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhe : h ≤ (L ^ j : ℕ) := by
    push_cast
    exact pow_le_pow_right₀ hL' (min_le_right ..)
  obtain ⟨hd, hdist⟩ := cutoffs_disjoint F he D E hsep
  let Q : Fin 2 → Finset (Site t w) := ![enlargement F D, enlargement F E]
  let P : Fin 2 → Finset (Site t w) := ![D.val, E.val]
  let A₀ : Fin 2 → Fin n × Fin n := ![A, A']
  let G (i : Fin 2) := planeGen (A₀ i).1 (A₀ i).2
  have heq : Finset.univ.biUnion Q = Y := pair_union Q
  have hQ (i : Fin 2) : Q i ⊆ square a (L ^ k) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact enlargement_sub F D
    · exact enlargement_sub F E
  have hP (i : Fin 2) : P i ⊆ Q i := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact tile_sub_enlargement F D
    · exact tile_sub_enlargement F E
  have hPT (i : Fin 2) : P i ∈ screenTiles (square a (L ^ k)) a (L ^ j) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact D.property
    · exact E.property
  have hcard (i : Fin 2) : (Q i).card ≤ 81 * (P i).card := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact enlargement_card F he D
    · exact enlargement_card F he E
  have hG (i : Fin 2) : A₀ i ∈ planes n := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact hA
    · exact hA'
  have hdis (i i' : Fin 2) (hi : i ≠ i') : Disjoint (Q i) (Q i') := by
    have e : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · exact hd.symm
  have hsepQ (i i' : Fin 2) (hi : i ≠ i') (x : Site t w) (hx : x ∈ Q i)
      (y : Site t w) (hy : y ∈ Q i') : 1 < siteMaxDist x y := by
    have e : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdist x hx y hy
    · rw [maxDist_comm]
      exact hdist y hy x hx
  have hbond (i i' : Fin 2) (hi : i ≠ i') (x : Site t w) (hx : x ∈ Q i)
      (z : Fin 2) : x + step t w z ∉ Q i' := by
    intro hy
    have h₁ := hsepQ i i' hi x hx _ hy
    have h₂ := (maxDist_le_dist x (x + step t w z)).trans (PathGeometry.dist_step_le (x, z))
    omega
  have hsq (l : Fin 2 → Site t w) : pairχ F D E l ^ 2 ≤ 4 * 225 ^ 2 := by
    simpa using pairχ_sq F he (fun _ : Unit => (D, E)) (fun _ _ _ => Subsingleton.elim _ _) l
  have hdiff (x y : Site t w) (hxy : siteDist x y = 1) (l : Fin 1 → Site t w) :
      (pairχ F D E (Fin.cons x l) - pairχ F D E (Fin.cons y l)) ^ 2 ≤
        (1000 / (L ^ j : ℕ) : ℝ) ^ 2 := by
    simpa using pairχ_diff F he (fun _ : Unit => (D, E))
      (fun _ _ _ => Subsingleton.elim _ _) hxy l
  have hpoint (η : Config (Site t w) n) :
      screenBoxInverse β h Y V η ≤ multiplierConstant * tensorEnvelope β L (min J j) Q P A₀ η := by
    have ht := tensor_inverse hcut hdual hTwo (by have := S.hn; omega) hβ hh hL'
      (by norm_num : (0 : ℝ) ≤ 4 * 225 ^ 2) Q P hP hdis hbond G
      (fun i => plane_skew (A₀ i)) η (min J j) (pairχ F D E) (pairχ_symm F D E)
      hsq hdiff (fun l hl hc => pairχ_cross F he D E hd l (fun z => by
        have hz := hl z
        rw [heq] at hz
        exact (Finset.mem_union.mp hz).elim
          (fun hx => enlargement_sub F D hx) (fun hx => enlargement_sub F E hx)) hc)
      (fun q I hi => pairχ_one F he D E hd (labels I) (wedge_support _ _ _ _ q I hi))
    dsimp only at ht
    rw [heq] at ht
    have hbound := tensor_budget_le hComplex (by have := S.hn; omega) S.hL β (min J j)
      Q P A₀ hG hcard η
    refine ht.trans ?_
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
      (mul_le_mul_of_nonneg_right (multiplier_le he hh hhe) (tensorEnvelope_nonneg ..))
  have hi := inverse_integrable (p := 1) (by have := S.hn; omega) hβ hh Y V
    (wedge_continuous _ _ _ _) μ
  obtain ⟨hInt, hEst⟩ := tensor_envelope_integral S hlog Q P hPT hP hQ A₀ hG
  calc
    _ ≤ ∫ η, multiplierConstant * tensorEnvelope β L (min J j) Q P A₀ η ∂μ :=
      integral_mono hi (hInt.const_mul _) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      have he := mul_le_mul_of_nonneg_left hEst multiplierConstant_pos.le
      refine he.trans_eq ?_
      dsimp [momentConstant, P]
      ring

end

end SigmaModel.ScreenPairWedge
