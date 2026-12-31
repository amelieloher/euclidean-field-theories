module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Bounds

/-! PolynomialTerms (L1642–L1646): the weighted coefficient norm, the load and the
count of origins give the site estimate of order two or four. -/

public section

namespace SigmaModel

open Classical LocSiteSums ExpPolynomialTerms

namespace ExpPolynomialTerms

noncomputable def budget (L : ℕ) (C t : ℝ) (σ : ℕ → ℕ → ℝ) (A : ℝ)
    (p : ℕ × ℕ) : ℝ :=
  (20*L+1 : ℝ)^2*(6*C+3)^2*Real.exp (t*C)*(1+8/σ p.1 p.2)^2 *
    (Real.exp (σ p.1 p.2)*max 0 A)

private theorem budget_nonneg (L : ℕ) (C t : ℝ) (σ : ℕ → ℕ → ℝ) (A : ℝ)
    (p : ℕ × ℕ) : 0 ≤ budget L C t σ A p := by
  unfold budget
  positivity

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem site_majorant (hg : X.g.IsLawful) {L : ℕ} (hside : X.g.side ≤ 5*L)
    (hM' : 1 ≤ X.M') (hM : X.M' ≤ X.M) (hbig : (X.M : ℝ) ≤ X.big)
    (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C)
    (σ : ℕ → ℕ → ℝ) (A : ℝ) (ha : CoefBound X.poly σ A)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (hcut : ∀ p ∈ polyOrders, 4*t*C ≤ σ p.1 p.2*X.M')
    (j : Fin 2) (K : ℝ) (hK : 12288*∑ p ∈ polyOrders, budget L C t σ A p ≤ K) :
    SiteLe X.T' X.M' t (fun l : G' × Finset G' => X.supp (.term (.poly j) l.1 l.2 0))
      (fun l => majorant X j l.1 l.2) (K*X.big^8*X.eps^(2*((j : ℕ)+1))) := by
  intro y Y hy
  let F := polyOrders.filter (fun p => p.1 = (j : ℕ)+1)
  let e (l : G' × Finset G') :=
    Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0)))
  have hA : CoefBound X.poly σ (max 0 A) :=
    fun p hp => ⟨(ha p hp).1, fun S => ((ha p hp).2 S).trans (le_max_right _ _)⟩
  have hb (p : ℕ × ℕ) (hp : p ∈ F) :
      ∑ l ∈ Y, e l * grouped X p l ≤ budget L C t σ A p * X.big^2 := by
    have hp' := (Finset.mem_filter.mp hp).1
    refine (site_grouped X hg hside hM' hM hbig t C ht hC σ _ hA hload
      p hp' (hcut p hp') j y Y hy).trans_eq ?_
    unfold budget
    ring
  change ∑ l ∈ Y, e l * (scale X j * ∑ p ∈ F, grouped X p l) ≤ _
  calc
    _ = scale X j * ∑ p ∈ F, ∑ l ∈ Y, e l * grouped X p l := by
      simp_rw [mul_left_comm (e _), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ scale X j * ∑ p ∈ F, budget L C t σ A p * X.big^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (scale_nonneg X j)
    _ ≤ scale X j * ∑ p ∈ polyOrders, budget L C t σ A p * X.big^2 := by
      apply mul_le_mul_of_nonneg_left _ (scale_nonneg X j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => mul_nonneg (budget_nonneg L C t σ A p) (sq_nonneg _))
    _ = (12288*∑ p ∈ polyOrders, budget L C t σ A p) *
        X.big^8*X.eps^(2*((j : ℕ)+1)) := by
      rw [← Finset.sum_mul]
      unfold scale
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) (by unfold StepData.eps; positivity)

end ExpPolynomialTerms

theorem PolynomialTerms.proof_of (hS : LargeStep.Stmt) : PolynomialTerms.Stmt := by
  intro n Cl t hn _ ht
  obtain ⟨C₀,hC₀,hproj⟩ := LoadProjection.proof 86
  let C := 64*C₀
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨P₀,hlarge⟩ := hS n 0 Cl hn
  refine ⟨8,2,P₀,fun L hL σ a => ?_⟩
  let K := max 1 (max (5*(L : ℝ))
    (max (∑ p ∈ polyOrders, |4*t*C/σ p.1 p.2|)
      (12288*∑ p ∈ polyOrders, budget L C t σ a p)))
  have hK : 1 ≤ K := le_max_left _ _
  have hKL : 5*(L : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKσ : (∑ p ∈ polyOrders, |4*t*C/σ p.1 p.2|) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKB : 12288*∑ p ∈ polyOrders, budget L C t σ a p ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨1,le_rfl,fun W _ => ⟨1,le_rfl,fun Kc _ => ⟨K,hK,fun P hP => ?_⟩⟩⟩
  obtain ⟨H₀,hH₀⟩ := hlarge P hP L hL K hK
  refine ⟨H₀,fun H hH k hk X₀ hX => ?_⟩
  intro 𝕜 _ G G' _ _ X r δ κ hdata hreg
  subst X₀
  have hlarge' := hH₀ H hH σ a W Kc k hk X.toStepData hX
  have hg : X.g.IsLawful := by
    obtain ⟨ε,κ',D,_,hO,_⟩ := hX.kernels
    exact hO.grid.lawful
  have hside : X.g.side ≤ 5*L := by
    rcases hX.side with h | h <;> omega
  have hM' : 1 ≤ X.M' := by exact_mod_cast hK.trans hlarge'.range.2
  have hM : X.M' ≤ X.M := hlarge'.ratioM.1
  have hMM : X.M ≤ 2*X.M' := by exact_mod_cast hlarge'.ratioM.2
  have hbig : (X.M : ℝ) ≤ X.big := by
    unfold StepData.big
    linarith [hlarge'.one_le_p]
  have hR : 8 ≤ 20*(X.M : ℝ)/X.g.side+3 := by
    have hside' : (X.g.side : ℝ) ≤ 5*(L : ℝ) := by exact_mod_cast hside
    have h : (X.g.side : ℝ) ≤ X.M := hside'.trans (hKL.trans hlarge'.range.1)
    have hdiv : (1 : ℝ) ≤ (X.M : ℝ)/X.g.side :=
      (le_div_iff₀ (by exact_mod_cast hg.side_pos : (0 : ℝ) < X.g.side)).mpr
        (by simpa using h)
    rw [mul_div_assoc]
    linarith
  have hload {h : ℕ} (r' : Fin h → Site 0 0 × Site 0 0) (x : G) :
      (X.T'.load X.M' (polySupport X r' x) : ℝ) ≤ C*(1+(polyRadius r' : ℝ)/X.M') :=
    key_load X hg hreg.coarse hM' hM hMM C₀ hC₀ hproj r' x
  have hcut (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 4*t*C ≤ σ p.1 p.2*X.M' := by
    have hσ := (hX.coef p hp).1
    have hsum := Finset.single_le_sum (f := fun p => |4*t*C/σ p.1 p.2|)
      (fun p _ => abs_nonneg _) hp
    have hdiv : 4*t*C/σ p.1 p.2 ≤ (X.M' : ℝ) :=
      (le_abs_self _).trans (hsum.trans (hKσ.trans hlarge'.range.2))
    have he := (div_le_iff₀ hσ).mp hdiv
    simpa [mul_comm] using he
  intro j
  refine ⟨majorant X j, majorant_bound X hlarge' hg hreg.coarse hR hX.coef r j, ?_⟩
  exact site_majorant X hg hside hM' hM hbig t C ht hC σ a hX.coef
    hload hcut j K hKB

end SigmaModel
