module

public import YMFlow.M2.Proofs.TorusMoment.ZESymb
public import YMFlow.M2.Proofs.TorusMoment.WRow
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Taylor.Taylor27

/-!
# The cubic bound of the symbol of the `E` kernel
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}
variable (d : AdmissibleData N c C Cj L α H) {ι : Type} [Fintype ι]
  (Xf : ι → Finset (Link (Torus L))) (κf : ι → ℝ)

/-- `Σ_b |(σ lift e' - σ lift e)_b|`. -/
def dsz (σ : PointSym) (e₀ e e' : Link (Torus L)) : ℝ := ∑ b, |((dlt σ e₀ e e' b : ℤ) : ℝ)|

theorem dsz_nonneg (σ : PointSym) (e₀ e e' : Link (Torus L)) : 0 ≤ dsz σ e₀ e e' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The constant of one `(σ, X, e₀)`. -/
def cTerm (σ : PointSym) (X : Finset (Link (Torus L))) (e₀ : Link (Torus L)) (i i' : Dir) : ℝ :=
  ∑ e, ∑ e', |wd σ i e.2 * wd σ i' e'.2 * hX d X e e'| * (8 * dsz σ e₀ e e' ^ 3)

theorem cTerm_nonneg (σ : PointSym) (X : Finset (Link (Torus L))) (e₀ : Link (Torus L)) (i i' : Dir) :
    0 ≤ cTerm d σ X e₀ i i' :=
  Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
    mul_nonneg (abs_nonneg _) (by have := dsz_nonneg σ e₀ e e'; positivity)

theorem wH_eq (X : Finset (Link (Torus L))) (ξ : Lie N) (hξ : inner ℝ ξ ξ = (1 : ℝ)) (σ : PointSym)
    (i i' : Dir) (e e' : Link (Torus L)) :
    wH d X ξ (wd σ i) (wd σ i') e e' = wd σ i e.2 * wd σ i' e'.2 * hX d X e e' := by
  unfold wH
  rw [hessE_atLink, hξ, mul_one]

theorem term_le (hP : 4 ≤ (L : ℕ)) (X : Finset (Link (Torus L))) (hXd : 10 * sdiam X ≤ (L : ℕ))
    {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X) (ξ : Lie N) (hξ : inner ℝ ξ ξ = (1 : ℝ)) (σ : PointSym)
    (i i' : Dir) (k : Dir → ℝ) :
    ‖∑ e, ∑ e', ((wd σ i e.2 * wd σ i' e'.2 * hX d X e e' : ℝ) : ℂ) * ewave k (dlt σ e₀ e e')‖ ≤
      cTerm d σ X e₀ i i' * ‖k‖ ^ 3 := by
  have h := wH_symbol_le d X hP hXd he₀ ξ (wd σ i) (wd σ i') (cfK σ k) (ellK σ k)
  simp only [wH_eq d X ξ hξ, ← ewave_dlt] at h
  refine h.trans ?_
  unfold cTerm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e' _ => ?_
  rw [mul_assoc |wd σ i e.2 * wd σ i' e'.2 * hX d X e e'|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (wd σ i e.2 * wd σ i' e'.2 * hX d X e e'))
  have hk : |affF (cfK σ k) (ellK σ k) e₀ e' - affF (cfK σ k) (ellK σ k) e₀ e| ≤
      ‖k‖ * dsz σ e₀ e e' := by
    rw [← kdot_lamL, ← kdot_lamL, ← Lib.OneStep.kdot_sub]
    exact abs_kdot_le k _
  have h0 := abs_nonneg (affF (cfK σ k) (ellK σ k) e₀ e' - affF (cfK σ k) (ellK σ k) e₀ e)
  have h3 := pow_le_pow_left₀ h0 hk 3
  rw [mul_pow] at h3
  nlinarith

/-- **The symbol of the `E` kernel is `O(|k|³)`.** -/
theorem symbE_le (hN : 2 ≤ N) (hP : 4 ≤ (L : ℕ)) (hXf : ∀ a, 10 * sdiam (Xf a) ≤ (L : ℕ)) :
    ∃ Cst : ℝ, ∀ (k : Dir → ℝ) (i i' : Dir), ‖symbE d Xf κf i i' k‖ ≤ Cst * ‖k‖ ^ 3 := by
  haveI := Lib.Misc.exists_idx hN
  obtain ⟨a₀⟩ := this
  set ξ := lieBasis N a₀
  have hξ : inner ℝ ξ ξ = (1 : ℝ) := Lib.Taylor.inner_basis_self a₀
  let Ct : Dir → Dir → ℝ := fun i i' => ∑ σ : PointSym, ∑ a : ι, ∑ e₀ : Link (Torus L),
    |κf a| * cTerm d σ (Xf a) e₀ i i'
  have hCt : ∀ i i', 0 ≤ Ct i i' := fun i i' => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (cTerm_nonneg d _ _ _ _ _)
  refine ⟨∑ i, ∑ i', Ct i i', fun k i i' => ?_⟩
  have hk3 : 0 ≤ ‖k‖ ^ 3 := by positivity
  have h1 : ‖symbE d Xf κf i i' k‖ ≤ Ct i i' * ‖k‖ ^ 3 := by
    unfold symbE
    simp only [Ct, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e₀ _ => ?_)
    split_ifs with he
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (term_le d hP (Xf a) (hXf a) he ξ hξ σ i i' k) (abs_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (cTerm_nonneg d _ _ _ _ _)) hk3
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hk3)
  have h2 : Ct i i' ≤ ∑ i'', Ct i i'' :=
    Finset.single_le_sum (f := fun i'' => Ct i i'') (fun _ _ => hCt i _) (Finset.mem_univ i')
  have h3 : ∑ i'', Ct i i'' ≤ ∑ j, ∑ i'', Ct j i'' :=
    Finset.single_le_sum (f := fun j => ∑ i'', Ct j i'')
      (fun j _ => Finset.sum_nonneg fun _ _ => hCt j _) (Finset.mem_univ i)
  exact h2.trans h3

end YMFlow.M2.Proofs.TorusMoment
