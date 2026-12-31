module

public import Phi44Eps.Proofs.S7.Bounds.Absolute
import Phi44Eps.Proofs.S7.Bounds.Difference
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Norms.Proof
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The norm of `E_{6,R}`

Paper `paper/phi44eps.tex`, lines 2222–2235. The terms of `F_{6,R}` with `Π_R^B[η_R]`, with the loops and with the contact have total variation at most `C g_R³`. In the joins one factor `μ_{2,R}` or
`6 g_R Π_R` is replaced by `E_{4,R}`, so they are at most `C g_R ‖E_{4,R}‖_Lip ≤ C g_R³`. Lemma 7.10 and Lemma 7.9 give `‖E_{6,R}‖_BL ≤ C g_R³`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {r₀ θ : ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The factors, for every set of four labels -/

section Labels

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem tree_reindex (e : κ ≃ Fin 4) (x : κ → Site) : quarticTree ε g lam R (x ∘ e.symm) = quarticTree ε g lam R x := by
  rw [quarticTree, quarticTree, starShape, starShape]
  exact tsum_congr fun w => e.symm.prod_comp fun i => profileWeight ε g lam R (x i - w)

private theorem remainder_reindex (e : κ ≃ Fin 4) (x : κ → Site) : quarticRemainder ε g lam R (x ∘ e.symm) = quarticRemainder ε g lam R x := by
  rw [quarticRemainder, quarticRemainder, tree_reindex, shapeWeight_reindex]

omit [DecidableEq κ] in
private theorem tree_shift : Shift (quarticTree ε g lam R : (κ → Site) → ℝ) := fun x c => by
  rw [quarticTree, starShape, ← (Equiv.addRight c).tsum_eq, quarticTree, starShape]
  exact tsum_congr fun w => prod_congr rfl fun i _ => by rw [Equiv.coe_addRight, add_sub_add_right_eq_sub]

private theorem remainder_shift (hp : IsFlowParam ε g lam) (hR : 0 < R) : Shift (quarticRemainder ε g lam R : (κ → Site) → ℝ) := fun x c => by
  rw [quarticRemainder, quarticRemainder, tree_shift x c, shapeWeight_shift hp hR x c]

omit [DecidableEq κ] in
private theorem tree_sum {c : ℝ} (hL : LoopData c ε g lam R) (hκ : Fintype.card κ = 4) (p₀ : κ) :
    (Summable fun x : Pin p₀ => quarticTree ε g lam R x.1) ∧ ∑' x : Pin p₀, |quarticTree ε g lam R x.1| ≤ 1 := by
  let e : κ ≃ Fin 4 := Fintype.equivFinOfCardEq hκ
  have hF : Shift fun x : Fin 4 → Site => ENNReal.ofReal |quarticTree ε g lam R x| := fun x c => by simp only [tree_shift x c]
  have h1 : ∑' x : Pin p₀, ENNReal.ofReal |quarticTree ε g lam R x.1| ≤ ENNReal.ofReal 1 := by
    have h2 (x : Pin p₀) : ENNReal.ofReal |quarticTree ε g lam R x.1| = ENNReal.ofReal |quarticTree ε g lam R (x.1 ∘ e.symm)| := by rw [tree_reindex]
    rw [tsum_congr h2, tsum_pin_fin hF e p₀, tsum_pinned (show 0 < 4 by norm_num) fun x : Fin 4 → Site => ENNReal.ofReal |quarticTree ε g lam R x|]
    have h3 := tsum_star_le (fun _ : Fin 4 => profileWeight ε g lam R) (G := fun _ => 1) (fun _ _ => rfl) ⟨0, by norm_num⟩
    simp only [mul_one] at h3
    refine h3.trans_eq ?_
    rw [tsum_prod_maps fun (_ : Fin 4) y => ENNReal.ofReal |profileWeight ε g lam R y|, hL.profile_mass, prod_const_one, ENNReal.ofReal_one]
  obtain ⟨h4, h5⟩ := summable_of_ofReal (fun x : Pin p₀ => abs_nonneg (quarticTree ε g lam R x.1)) ENNReal.ofReal_ne_top h1
  exact ⟨h4.of_abs, h5.trans_eq (ENNReal.toReal_ofReal zero_le_one)⟩

private theorem weight_sum (hp : IsFlowParam ε g lam) (hR : 0 < R) {A : ℝ} (hA : 0 ≤ A) (h : OrderBound ε g lam R 2 0 A) (hκ : Fintype.card κ = 4) (p₀ : κ) :
    (Summable fun x : Pin p₀ => shapeWeight ε g lam R x.1) ∧ ∑' x : Pin p₀, |shapeWeight ε g lam R x.1| ≤ A := by
  have h0 (x : Pin p₀) : 0 ≤ shapeWeight ε g lam R x.1 := shapeWeight_nonneg (n := 2) hp hR (by norm_num) hκ x.1
  have h1 := h κ hκ p₀ p₀ p₀
  rw [pairSum_zero] at h1
  obtain ⟨h4, h5⟩ := summable_of_ofReal h0 ENNReal.ofReal_ne_top h1
  refine ⟨h4, ?_⟩
  simp only [abs_of_nonneg (h0 _)]
  exact h5.trans_eq (ENNReal.toReal_ofReal hA)

end Labels

/-! ### The terms that are small in total variation -/

/-- The terms of `F_{6,R}` without the joins. -/
private noncomputable def smallPart (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (x : Fin 6 → Site) : ℝ :=
  -(36 * scaledChi ε g lam R * runningCoupling ε g lam R ^ 2 * ∑ B ∈ tripleSplits,
      (sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x + (massLoop ε g lam R - 2 * couplingLoop ε g lam R) * sexticTree ε g lam R B x)) -
    alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R * (1 / 2 * contactShape R (shapeWeight ε g lam R) x)

private theorem sexticTree_sum {c : ℝ} (hL : LoopData c ε g lam R) {B : Finset (Fin 6)} {i₀ : Fin 6} (h₀ : i₀ ∈ B) : ∑' x : Pin i₀, ENNReal.ofReal |sexticTree ε g lam R B x.1| ≤ 1 := by
  refine (tsum_pair_le B _ _ h₀).trans_eq ?_
  simp only [hL.profile_mass, prod_const_one, mul_one]

private theorem sexticDeriv_sum {c : ℝ} (hL : LoopData c ε g lam R) {B : Finset (Fin 6)} {i₀ : Fin 6} (h₀ : i₀ ∈ B) :
    ∑' x : Pin i₀, ENNReal.ofReal |sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x.1| ≤ 7 * ENNReal.ofReal (c * runningCoupling ε g lam R) := by
  set P := profileWeight ε g lam R with hP
  set η := profileDefect ε g lam R with hη
  have h1 (x : Pin i₀) : ENNReal.ofReal |sexticTreeDeriv ε g lam R η B x.1| ≤
      ENNReal.ofReal |pairShape B η (fun _ => P) x.1| + ∑ j, ENNReal.ofReal |pairShape B P (Function.update (fun _ => P) j η) x.1| := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, ← ENNReal.ofReal_add (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _)))
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h2 : ∑' x : Pin i₀, ENNReal.ofReal |pairShape B η (fun _ => P) x.1| ≤ ENNReal.ofReal (c * runningCoupling ε g lam R) := by
    refine (tsum_pair_le B _ _ h₀).trans ?_
    simp only [hP, hL.profile_mass, prod_const_one, mul_one]
    exact hL.defect_mass
  have h3 (j : Fin 6) : ∑' x : Pin i₀, ENNReal.ofReal |pairShape B P (Function.update (fun _ => P) j η) x.1| ≤ ENNReal.ofReal (c * runningCoupling ε g lam R) := by
    refine (tsum_pair_le B _ _ h₀).trans ?_
    rw [hL.profile_mass, one_mul]
    refine (prod_le_prod (g := fun i => if i = j then ENNReal.ofReal (c * runningCoupling ε g lam R) else 1) fun i _ => ?_).trans_eq ?_
    · by_cases hi : i = j
      · subst hi
        simpa only [Function.update_self, ite_true] using hL.defect_mass
      · simpa only [Function.update_of_ne hi, ite_eq_right hi] using hL.profile_mass.le
    · rw [prod_ite_eq' univ j fun _ => ENNReal.ofReal (c * runningCoupling ε g lam R), ite_eq_left (mem_univ j)]
  refine (add_le_add h2 (sum_le_card_nsmul univ _ _ fun j _ => h3 j)).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem smallPart_sum {c M : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M) (hp : IsFlowParam ε g lam) (hR : 0 < R) (hg : 0 < runningCoupling ε g lam R) (hL : LoopData c ε g lam R)
    (hb : OrderBound ε g lam R 4 0 (M * runningCoupling ε g lam R ^ 3)) {i₀ : Fin 6} (h₀ : ∀ B ∈ tripleSplits, i₀ ∈ B) :
    ∑' x : Pin i₀, ENNReal.ofReal |smallPart ε g lam R x.1| ≤ ENNReal.ofReal ((3600 * c ^ 2 + c * (c * M)) * runningCoupling ε g lam R ^ 3) := by
  set γ := runningCoupling ε g lam R with hγ
  have hc0 : 0 < c := one_pos.trans_le hc
  have hw0 (x : Option (Option (Fin 6)) → Site) : 0 ≤ shapeWeight ε g lam R x := shapeWeight_nonneg (n := 4) hp hR (by norm_num) (by simp) x
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  have hC0 (x : Fin 6 → Site) : 0 ≤ contactShape R (shapeWeight ε g lam R) x := tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) (hw0 _)
  have hcon : ∑' x : Pin i₀, ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) x.1) ≤ ENNReal.ofReal c * ENNReal.ofReal (M * γ ^ 3) := by
    have h1 := tsum_contact_le hR.le hL.kernel_le hK0 hw0 (fun _ => 1) i₀
    simp only [mul_one] at h1
    refine h1.trans (mul_le_mul' le_rfl ?_)
    have h2 := hb (Option (Option (Fin 6))) (by simp) (some (some i₀)) none none
    rwa [pairSum_zero] at h2
  let D (B : Finset (Fin 6)) (x : Fin 6 → Site) := sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x
  let T (B : Finset (Fin 6)) (x : Fin 6 → Site) := sexticTree ε g lam R B x
  have hρσ : |massLoop ε g lam R - 2 * couplingLoop ε g lam R| ≤ 3 * (c * γ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hL.massLoop_nonneg, abs_of_nonneg (mul_nonneg zero_le_two hL.couplingLoop_nonneg)]
    linarith [hL.massLoop_le, hL.couplingLoop_le]
  have hpt (x : Pin i₀) : ENNReal.ofReal |smallPart ε g lam R x.1| ≤
      ENNReal.ofReal (36 * c * γ ^ 2) * ∑ B ∈ tripleSplits, (ENNReal.ofReal |D B x.1| + ENNReal.ofReal (3 * (c * γ)) * ENNReal.ofReal |T B x.1|) +
        ENNReal.ofReal c * ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) x.1) := by
    have h3 (B : Finset (Fin 6)) : 0 ≤ |D B x.1| + 3 * (c * γ) * |T B x.1| := by positivity
    have h4 (B : Finset (Fin 6)) : ENNReal.ofReal |D B x.1| + ENNReal.ofReal (3 * (c * γ)) * ENNReal.ofReal |T B x.1| = ENNReal.ofReal (|D B x.1| + 3 * (c * γ) * |T B x.1|) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    simp only [h4]
    rw [← ENNReal.ofReal_sum_of_nonneg fun B _ => h3 B, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le,
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (sum_nonneg fun B _ => h3 B)) (mul_nonneg hc0.le (hC0 _))]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.chi_nonneg) (sq_nonneg _))]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.chi_le (by norm_num)) (sq_nonneg _)) ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => (abs_add_le _ _).trans (add_le_add le_rfl ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hρσ (abs_nonneg _)
    · rw [abs_of_nonneg (mul_nonneg hL.factor_nonneg (mul_nonneg (by norm_num) (hC0 _)))]
      refine mul_le_mul hL.factor_le ?_ (mul_nonneg (by norm_num) (hC0 _)) hc0.le
      linarith [hC0 x.1]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h5 (B : Finset (Fin 6)) (hB : B ∈ tripleSplits) : ∑' x : Pin i₀, (ENNReal.ofReal |D B x.1| + ENNReal.ofReal (3 * (c * γ)) * ENNReal.ofReal |T B x.1|) ≤ ENNReal.ofReal (10 * (c * γ)) := by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    refine (add_le_add (sexticDeriv_sum hL (h₀ B hB)) (mul_le_mul' le_rfl (sexticTree_sum hL (h₀ B hB)))).trans_eq ?_
    rw [mul_one, show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (add_le_add (mul_le_mul' le_rfl (sum_le_card_nsmul tripleSplits _ _ h5)) (mul_le_mul' le_rfl hcon)).trans_eq ?_
  rw [card_tripleSplits, nsmul_eq_mul, show ((10 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le,
    ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### The joins -/

/-- The two joins with one factor `E_{4,R}`: their sum is the difference in `F_{6,R}`, and each is small against the test functions. -/
private theorem join_part {c M : ℝ} (hM : 0 ≤ M) (hp : IsFlowParam ε g lam) (hR : 0 < R) (hg : 0 < runningCoupling ε g lam R) (hL : LoopData c ε g lam R)
    (hb : OrderBound ε g lam R 2 0 (M * runningCoupling ε g lam R)) (hE : lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) < ⊤) {B : Finset (Fin 6)} (hB : B ∈ tripleSplits)
    {i₀ : Fin 6} (h₀ : i₀ ∈ B) {f : (Fin 6 → Space) → ℝ} (hf : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1) :
    ∃ J : (Fin 6 → Site) → ℝ, (∀ x : Pin i₀, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 -
        36 * runningCoupling ε g lam R ^ 2 * joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x.1 = J x.1) ∧
      (Summable fun x : Pin i₀ => J x.1 * f fun i => scaledSite R (x.1 i)) ∧
      |∑' x : Pin i₀, J x.1 * f fun i => scaledSite R (x.1 i)| ≤ (3 * M + 18) * runningCoupling ε g lam R * (lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)).toReal := by
  set γ := runningCoupling ε g lam R with hγ
  set L := (lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hB3 : #B = 3 := (mem_filter.1 hB).2.1
  have hB3' : #(Bᶜ : Finset (Fin 6)) = 3 := by rw [card_compl, Fintype.card_fin, hB3]
  have hc1 : Fintype.card (Option B) = 4 := by rw [Fintype.card_option, Fintype.card_coe, hB3]
  have hc2 : Fintype.card (Option (Bᶜ : Finset (Fin 6))) = 4 := by rw [Fintype.card_option, Fintype.card_coe, hB3']
  obtain ⟨sμ, -⟩ := weight_sum hp hR (by positivity) hb hc1 (some ⟨i₀, h₀⟩)
  obtain ⟨sμ', bμ'⟩ := weight_sum hp hR (by positivity) hb hc2 none
  obtain ⟨sT, bT⟩ := tree_sum hL hc1 (some ⟨i₀, h₀⟩)
  obtain ⟨sT', -⟩ := tree_sum hL hc2 none
  have sE : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => quarticRemainder ε g lam R y.1 := sμ.sub (sT.mul_left (6 * γ))
  have sE' : Summable fun u : Pin (none : Option (Bᶜ : Finset (Fin 6))) => quarticRemainder ε g lam R u.1 := sμ'.sub (sT'.mul_left (6 * γ))
  have hEs : Shift (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) := remainder_shift hp hR
  have hφ (x : Fin 6 → Site) : |f fun i => scaledSite R (x i)| ≤ 1 := hf.2 _
  have s1 := (join_sum (R := R) (φ := fun x => f fun i => scaledSite R (x i)) h₀ (shapeWeight_shift hp hR) sE sμ' hφ).1
  have s2 := (join_sum (R := R) (φ := fun x => f fun i => scaledSite R (x i)) h₀ (remainder_shift hp hR) sT sE' hφ).1
  have b1 := join_left_le h₀ hB3' (Fintype.equivFinOfCardEq hc1) hE hEs (remainder_reindex _) (shapeWeight_shift hp hR) sE sμ' hf
  have b2 := join_right_le h₀ hB3' (Fintype.equivFinOfCardEq hc2) hE hEs (remainder_reindex _) (remainder_shift hp hR) sT sE' hf
  refine ⟨fun x => joinShape R B (quarticRemainder ε g lam R) (shapeWeight ε g lam R) x + 6 * γ * joinShape R B (quarticTree ε g lam R) (quarticRemainder ε g lam R) x, fun x => ?_, ?_, ?_⟩
  · have t1 := join_fiber (R := R) h₀ (shapeWeight_shift hp hR) sμ sμ' x
    have t2 := join_fiber (R := R) h₀ tree_shift sT sT' x
    have t3 := join_fiber (R := R) h₀ (shapeWeight_shift hp hR) sE sμ' x
    have t4 := join_fiber (R := R) h₀ (remainder_shift hp hR) sT sE' x
    simp only [joinShape]
    rw [← tsum_mul_left, ← tsum_mul_left, ← t1.tsum_sub (t2.mul_left _), ← t3.tsum_add (t4.mul_left _)]
    refine tsum_congr fun p => ?_
    simp only [quarticRemainder]
    ring
  · refine (s1.add (s2.mul_left (6 * γ))).congr fun x => ?_
    ring
  · have h1 (x : Pin i₀) : (joinShape R B (quarticRemainder ε g lam R) (shapeWeight ε g lam R) x.1 + 6 * γ * joinShape R B (quarticTree ε g lam R) (quarticRemainder ε g lam R) x.1) *
          (f fun i => scaledSite R (x.1 i)) =
        joinShape R B (quarticRemainder ε g lam R) (shapeWeight ε g lam R) x.1 * (f fun i => scaledSite R (x.1 i)) +
          6 * γ * (joinShape R B (quarticTree ε g lam R) (quarticRemainder ε g lam R) x.1 * f fun i => scaledSite R (x.1 i)) := by ring
    rw [tsum_congr h1, s1.tsum_add (s2.mul_left (6 * γ)), tsum_mul_left]
    refine (abs_add_le _ _).trans ((add_le_add (b1.trans (mul_le_mul_of_nonneg_left bμ' (by positivity))) ?_).trans_eq (b := 3 * L * (M * γ) + 6 * γ * (3 * L * 1)) (by ring))
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left bT (by positivity))) (by positivity)

/-! ### The forcing term and the remainder -/

private theorem forcing_test {c M M' : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hp : IsFlowParam ε g lam) (hR : 0 < R) (hg : 0 < runningCoupling ε g lam R) (hL : LoopData c ε g lam R)
    (hb : OrderBound ε g lam R 2 0 (M * runningCoupling ε g lam R)) (hb' : OrderBound ε g lam R 4 0 (M' * runningCoupling ε g lam R ^ 3))
    (hE : lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) < ⊤) {i₀ : Fin 6} (h₀ : ∀ B ∈ tripleSplits, i₀ ∈ B) {f : (Fin 6 → Space) → ℝ} (hf : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1) :
    ∑' x : Pin i₀, sexticForcing ε g lam R x.1 * f (fun i => scaledSite R (x.1 i)) ≤ (3600 * c ^ 2 + c * (c * M')) * runningCoupling ε g lam R ^ 3 +
      c * (10 * ((3 * M + 18) * runningCoupling ε g lam R * (lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)).toReal)) := by
  have hc0 : 0 < c := one_pos.trans_le hc
  set K := (3 * M + 18) * runningCoupling ε g lam R * (lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)).toReal with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hj (B : Finset (Fin 6)) (hB : B ∈ tripleSplits) := join_part hM hp hR hg hL hb hE hB (h₀ B hB) hf
  choose! J hJ1 hJ2 hJ3 using hj
  set κ := alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R with hκ
  have hφ (x : Pin i₀) : |f fun i => scaledSite R (x.1 i)| ≤ 1 := hf.2 _
  obtain ⟨s1, b1⟩ := summable_of_ofReal (fun x : Pin i₀ => abs_nonneg (smallPart ε g lam R x.1)) ENNReal.ofReal_ne_top (smallPart_sum hc hM' hp hR hg hL hb' h₀)
  rw [ENNReal.toReal_ofReal (by positivity)] at b1
  have h1 (x : Pin i₀) : ‖smallPart ε g lam R x.1 * f fun i => scaledSite R (x.1 i)‖ ≤ |smallPart ε g lam R x.1| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hφ x)
  have s2 := Summable.of_norm_bounded s1 h1
  have b2 := (le_abs_self _).trans ((tsum_of_norm_bounded s1.hasSum h1).trans b1)
  have h2 (x : Pin i₀) : sexticForcing ε g lam R x.1 * f (fun i => scaledSite R (x.1 i)) =
      smallPart ε g lam R x.1 * f (fun i => scaledSite R (x.1 i)) + κ * ∑ B ∈ tripleSplits, J B x.1 * f fun i => scaledSite R (x.1 i) := by
    have h3 : ∑ B ∈ tripleSplits, (joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 -
        36 * runningCoupling ε g lam R ^ 2 * joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x.1) = ∑ B ∈ tripleSplits, J B x.1 := sum_congr rfl fun B hB => hJ1 B hB x
    rw [sexticForcing, h3, smallPart, ← sum_mul]
    ring
  rw [tsum_congr h2, s2.tsum_add ((summable_sum fun B hB => hJ2 B hB).mul_left κ), tsum_mul_left, Summable.tsum_finsetSum fun B hB => hJ2 B hB]
  refine add_le_add b2 ?_
  have h4 : ∑ B ∈ tripleSplits, ∑' x : Pin i₀, J B x.1 * f (fun i => scaledSite R (x.1 i)) ≤ 10 * K := by
    refine (sum_le_card_nsmul tripleSplits _ K fun B hB => (le_abs_self _).trans (hJ3 B hB)).trans_eq ?_
    rw [card_tripleSplits, nsmul_eq_mul]
    norm_num
  exact (mul_le_mul_of_nonneg_left h4 hL.factor_nonneg).trans (mul_le_mul_of_nonneg_right hL.factor_le (by positivity))

/-- `‖F_{6,R}‖_BL ≤ C g_R³`. -/
theorem exists_sextic_forcing (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    blNorm R (sexticForcing ε g lam R) ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ 3) := by
  obtain ⟨c, hc, hdata⟩ := exists_loopData hθ h1
  obtain ⟨M, hM, hmass⟩ := exists_order_bound hθ h1 4 0
  obtain ⟨K, hK, hrem⟩ := exists_quartic_remainder hθ h1
  have hc0 : 0 < c := one_pos.trans_le hc
  refine ⟨3600 * c ^ 2 + c * (c * M) + c * (10 * ((3 * M + 18) * K)), by positivity, fun {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hE := hrem hh R hR
  have hb := hmass 2 le_rfl (by norm_num) hh R hR
  have hb' := hmass 4 (by norm_num) le_rfl hh R hR
  rw [pow_zero, one_mul] at hb hb'
  rw [show 2 - 1 = 1 from rfl, pow_one] at hb
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  have h2 := forcing_test hc hM.le hM.le hh.param hR0 hg (hdata hh R hR) hb hb' (hE.trans_lt ENNReal.ofReal_lt_top) (i₀ := ⟨0, by norm_num⟩) (fun B hB => (mem_filter.1 hB).2.2) hf
  have h3 : shapeIntegral R (sexticForcing ε g lam R) f = ∑' x : Pin (⟨0, by norm_num⟩ : Fin 6), sexticForcing ε g lam R x.1 * f fun i => scaledSite R (x.1 i) :=
    tsum_pinned (show 0 < 6 by norm_num) fun x : Fin 6 → Site => sexticForcing ε g lam R x * f fun i => scaledSite R (x i)
  rw [h3]
  refine h2.trans ?_
  have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by norm_num)) hc0.le)).trans_eq ?_
  ring

/-- `‖E_{6,R}‖_BL ≤ C g_R³`. -/
theorem exists_sextic_remainder (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    blNorm R (sexticRemainder ε g lam R) ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ 3) := by
  obtain ⟨b, hb, hF⟩ := exists_sextic_forcing hθ h1
  obtain ⟨K, hK, hstart⟩ := exists_remainder_start h1
  obtain ⟨C, hC, hcomp⟩ := exists_compare 3
  refine ⟨C * (K + 8 * b), by positivity, fun {ε g lam R₁} hh R hR => ?_⟩
  have hmem : r₀ ∈ Set.Icc r₀ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hg := (hh.at hθ h1 hR).2.2.2.2.1
  have hfin := (remainderNorms ε g lam R hh.param (one_pos.trans_le (h1.trans hR.1)) (hh.strip R hR).1).2.1
  refine (ENNReal.le_ofReal_iff_toReal_le hfin.ne (by positivity)).2 ?_
  refine hcomp hθ.le_one h1 hh (fun r => (blNorm r (sexticRemainder ε g lam r)).toReal) K b hK hb (fun t ht => ?_) (hstart hh.param (hh.strip r₀ hmem).1 (hh.strip r₀ hmem).2).2 R hR
  obtain ⟨ht1, hχ, -, -, hg, -, hρ0, hρ, -⟩ := hh.at hθ h1 ht
  have ht0 : 0 < t := one_pos.trans_le ht1
  obtain ⟨-, -, -, -, -, hcont, -, hder⟩ := remainderNorms ε g lam t hh.param ht0 hχ
  refine ⟨ENNReal.toReal_nonneg, hcont, upperRight_mono hder ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (ENNReal.toReal_le_of_le_ofReal (by positivity) (hF hh t ht))) (inv_nonneg.2 ht0.le)
  have hα := (alphaExp_bounds hh.param).2
  exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

end Phi44Eps.Proofs.Present
