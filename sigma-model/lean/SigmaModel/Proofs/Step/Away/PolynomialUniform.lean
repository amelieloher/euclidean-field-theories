module

public import SigmaModel.Proofs.Step.Away.PolynomialTail
public import SigmaModel.Proofs.Exp.PolynomialTerms.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Scales

/-! Uniform polynomial envelopes strengthened on large supports (LowAway, L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical ExpPolynomialTerms
open LocSiteSums (polyRadius)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private noncomputable def polyBudget (L : ℕ) (C t : ℝ) (σ : ℕ → ℕ → ℝ)
    (A : ℝ) (p : ℕ × ℕ) : ℝ :=
  pointConstant L C t (σ p.1 p.2) * (Real.exp (σ p.1 p.2)*max 0 A)

private theorem polyBudget_nonneg (L : ℕ) (C t : ℝ) (σ : ℕ → ℕ → ℝ)
    (A : ℝ) (p : ℕ × ℕ) : 0 ≤ polyBudget L C t σ A p := by
  unfold polyBudget pointConstant
  positivity

private theorem site_majorant_boosted {L : ℕ} (hX : PolyScales X L)
    (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C) (σ : ℕ → ℕ → ℝ) (A : ℝ)
    (ha : CoefBound X.poly σ A)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (hcut : ∀ p ∈ polyOrders, 4*t*C ≤ (σ p.1 p.2/2)*X.M')
    (htail : ∀ p ∈ polyOrders, X.b^2*Real.exp (-σ p.1 p.2*X.M/4) ≤ 1)
    (j : Fin 2) (K : ℝ) (hK : 12288*∑ p ∈ polyOrders, polyBudget L C t σ A p ≤ K) :
    SiteLe X.T' X.M' t (fun l : G' × Finset G' => X.supp (.term (.poly j) l.1 l.2 0))
      (fun l => longBoost X (.term (.poly j) l.1 l.2 0) * majorant X j l.1 l.2)
      (K*X.big^8*X.eps^(2*((j : ℕ)+1))) := by
  intro y Y hy
  let F := polyOrders.filter (fun p => p.1 = (j : ℕ)+1)
  let e (l : G' × Finset G') :=
    Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      longBoost X (.term (.poly j) l.1 l.2 0)
  have hA : CoefBound X.poly σ (max 0 A) :=
    fun p hp => ⟨(ha p hp).1, fun S => ((ha p hp).2 S).trans (le_max_right _ _)⟩
  have hb (p : ℕ × ℕ) (hp : p ∈ F) :
      ∑ l ∈ Y, e l * grouped X p l ≤ polyBudget L C t σ A p * X.big^2 := by
    have hp' := (Finset.mem_filter.mp hp).1
    have h := boosted_grouped X hX t C ht hC σ _ hA hload p hp' (hcut p hp')
      (htail p hp') j y Y hy
    have he : pointConstant L C t (σ p.1 p.2) * X.big^2 *
        (Real.exp (σ p.1 p.2)*max 0 A) = polyBudget L C t σ A p * X.big^2 := by
      unfold polyBudget
      ring
    simpa only [e, mul_assoc, he] using h.trans_eq he
  change ∑ l ∈ Y, Real.exp _ * (longBoost X _ * (scale X j * ∑ p ∈ F, grouped X p l)) ≤ _
  calc
    _ = scale X j * ∑ p ∈ F, ∑ l ∈ Y, e l * grouped X p l := by
      simp_rw [← mul_assoc, show ∀ l : G' × Finset G',
        Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
          longBoost X (.term (.poly j) l.1 l.2 0) = e l from fun _ => rfl]
      simp_rw [mul_comm (e _) (scale X j), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ scale X j * ∑ p ∈ F, polyBudget L C t σ A p * X.big^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (scale_nonneg X j)
    _ ≤ scale X j * ∑ p ∈ polyOrders, polyBudget L C t σ A p * X.big^2 := by
      apply mul_le_mul_of_nonneg_left _ (scale_nonneg X j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => mul_nonneg (polyBudget_nonneg L C t σ A p) (sq_nonneg _))
    _ = (12288*∑ p ∈ polyOrders, polyBudget L C t σ A p) *
        X.big^8*X.eps^(2*((j : ℕ)+1)) := by
      rw [← Finset.sum_mul]
      unfold scale
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) (by unfold StepData.eps; positivity)

private theorem tail_scale {X₀ : StepData} {J σ : ℝ} (hJ : 1 ≤ J)
    (hσ : 0 < σ) (hc : 4/σ ≤ J) (hX : X₀.IsLarge 2 J) :
    X₀.b^2 * Real.exp (-σ*X₀.M/4) ≤ 1 := by
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hcoef : 1/J ≤ σ/4 := by
    apply (div_le_iff₀ hJ₀).mpr
    have h := (div_le_iff₀ hσ).mp hc
    linarith
  have he : Real.exp (-σ*X₀.M/4) ≤ Real.exp (-(X₀.M : ℝ)/J) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) X₀.M)
    rw [show -(X₀.M : ℝ)/J = -(1/J * X₀.M) by ring]
    linarith
  calc
    _ ≤ X₀.b^2 * Real.exp (-(X₀.M : ℝ)/J) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ (J * X₀.big^2) * (X₀.b^2 * Real.exp (-(X₀.M : ℝ)/J)) :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hJ
        (one_le_pow₀ hX.normal.big))
    _ ≤ 1 := by simpa only [mul_assoc] using hX.tail

/-- The ordinary polynomial majorants retain their order even after long labels
are multiplied by the square of the strength. -/
theorem boosted_poly_uniform (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (t : ℝ) (hn : 3 ≤ n) (ht : 0 ≤ t) :
    ForDiskSteps n Cl fun m K r _ _ X =>
      X.g.IsLawful ∧ (2000 : ℝ) ≤ X.g.side ∧ ∀ j : Fin 2, X.KindBound r (.poly j) (majorant X j) ∧
        SiteLe X.T' X.M' t (fun l : _ × Finset _ => X.supp (.term (.poly j) l.1 l.2 0))
          (fun l => longBoost X (.term (.poly j) l.1 l.2 0) * majorant X j l.1 l.2)
          (K*X.big^m*X.eps^(2*((j : ℕ)+1))) := by
  obtain ⟨C₀,hC₀,hproj⟩ := LoadProjection.proof 86
  let C := 64*C₀
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨P₀,hlarge⟩ := hLarge n 2 Cl hn
  refine ⟨8,2000,P₀,fun L hL σ a => ?_⟩
  let J := 200 + 5*(L : ℝ) + (∑ p ∈ polyOrders, |8*t*C/σ p.1 p.2|) +
    (∑ p ∈ polyOrders, |4/σ p.1 p.2|)
  let K := max 1 (12288*∑ p ∈ polyOrders, polyBudget L C t σ a p)
  have hJ : 1 ≤ J := by
    dsimp [J]
    linarith [Nat.cast_nonneg (α := ℝ) L,
      Finset.sum_nonneg (fun p _ => abs_nonneg (8*t*C/σ p.1 p.2)) (s := polyOrders),
      Finset.sum_nonneg (fun p _ => abs_nonneg (4/σ p.1 p.2)) (s := polyOrders)]
  have hJbounds : 200 ≤ J ∧ (5*(L : ℝ)) ≤ J ∧
      (∑ p ∈ polyOrders, |8*t*C/σ p.1 p.2|) ≤ J ∧
      (∑ p ∈ polyOrders, |4/σ p.1 p.2|) ≤ J := by
    dsimp [J]
    have h₁ := Finset.sum_nonneg (fun p _ => abs_nonneg (8*t*C/σ p.1 p.2)) (s := polyOrders)
    have h₂ := Finset.sum_nonneg (fun p _ => abs_nonneg (4/σ p.1 p.2)) (s := polyOrders)
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨1,le_rfl,fun W _ => ⟨1,le_rfl,fun Kc _ => ⟨K,le_max_left _ _,fun P hP => ?_⟩⟩⟩
  obtain ⟨H₀,hLg⟩ := hlarge P hP L (by omega) J hJ
  refine ⟨H₀,fun H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ hdata hR => ?_⟩
  subst X₀
  have hLrg := hLg H hH σ a W Kc k hk X.toStepData hX
  obtain ⟨ε,κ',B',_,hO,_⟩ := hX.kernels
  have hside : X.g.side ≤ 5*L := by rcases hX.side with h | h <;> omega
  have hsideL : 2000 ≤ X.g.side := by rcases hX.side with h | h <;> omega
  have hs : PolyScales X L :=
    ⟨hO.grid.lawful,hR.coarse,hside,by exact_mod_cast hsideL,
      hJbounds.1.trans hLrg.range.2,hLrg.ratioM.2,hLrg.ratioM.1,
      by unfold StepData.big; linarith [hLrg.one_le_p],hLrg.normal.strength⟩
  have hM' : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' by linarith [hs.M'])
  have hRng : 8 ≤ 20*(X.M : ℝ)/X.g.side+3 := by
    have hb : (X.g.side : ℝ) ≤ X.M :=
      (show (X.g.side : ℝ) ≤ 5*(L : ℝ) by exact_mod_cast hside).trans
        (hJbounds.2.1.trans hLrg.range.1)
    have hdiv : (1 : ℝ) ≤ (X.M : ℝ)/X.g.side :=
      (le_div_iff₀ (by exact_mod_cast hs.grid.side_pos : (0 : ℝ) < X.g.side)).mpr
        (by simpa using hb)
    rw [mul_div_assoc]
    linarith
  have hload {h : ℕ} (d : Fin h → Site 0 0 × Site 0 0) (x : G) :
      (X.T'.load X.M' (polySupport X d x) : ℝ) ≤ C*(1+(polyRadius d : ℝ)/X.M') :=
    key_load X hs.grid hs.coarse hM' hs.Mle (by exact_mod_cast hs.ratio) C₀ hC₀ hproj d x
  have hcut p (hp : p ∈ polyOrders) : 4*t*C ≤ (σ p.1 p.2/2)*X.M' := by
    have hσ := (hX.coef p hp).1
    have hsum := Finset.single_le_sum (f := fun p => |8*t*C/σ p.1 p.2|)
      (fun p _ => abs_nonneg _) hp
    have hdiv : 8*t*C/σ p.1 p.2 ≤ (X.M' : ℝ) :=
      (le_abs_self _).trans (hsum.trans (hJbounds.2.2.1.trans hLrg.range.2))
    have he := (div_le_iff₀ hσ).mp hdiv
    nlinarith
  have htail p (hp : p ∈ polyOrders) : X.b^2*Real.exp (-σ p.1 p.2*X.M/4) ≤ 1 := by
    have hsum := Finset.single_le_sum (f := fun p => |4/σ p.1 p.2|)
      (fun p _ => abs_nonneg _) hp
    exact tail_scale hJ (hX.coef p hp).1
      ((le_abs_self _).trans (hsum.trans hJbounds.2.2.2)) hLrg
  refine ⟨hs.grid,hs.sideLarge,fun j => ?_⟩
  exact ⟨majorant_bound X hLrg hs.grid hs.coarse hRng hX.coef r j,
    site_majorant_boosted X hs t C ht hC σ a hX.coef hload hcut htail j K (le_max_right _ _)⟩

end SigmaModel.Away
