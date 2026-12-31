module

public import SigmaModel.Proofs.Exp.BondTerms.DefectScales
public import SigmaModel.Proofs.Exp.BondTerms.BondLocal

/-!
# Uniform powers and constants for the unassigned bond bounds (L1354, L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

theorem OtherCutBounds.mono {O O' : StepOps Lattice Lattice} {R R' t : ℝ}
    (h : OtherCutBounds O O' R t) (hR : R ≤ R') (ht : 0 ≤ t) (hR' : 0 ≤ R') :
    OtherCutBounds O O' R' t :=
  ⟨h.root.mono hR le_rfl ht hR', h.root'.mono hR le_rfl ht hR',
    h.M.mono hR le_rfl ht hR', h.Mt.mono hR le_rfl ht hR',
    h.N.mono hR le_rfl ht hR', h.Nt.mono hR le_rfl ht hR'⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

theorem scale_Kc {K : ℝ} (hK : 1 ≤ K) (_hKc : 0 ≤ X.Kc) (hK' : 12 * X.Kc ≤ K)
    (hX : X.toStepData.IsLarge 1 K) : 3 * X.Kc * X.u ≤ 1 / 2 := by
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hs := hX.small
  rw [pow_one] at hs
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hsmall : K * (X.eps * X.p) ≤ 1 := by
    calc
      _ ≤ K * X.big * X.eps := by
        rw [mul_comm X.eps X.p, ← mul_assoc]
        gcongr
      _ ≤ _ := hs
  have hh : K * X.u ≤ 2 := by
    have hu := mul_le_mul_of_nonneg_left hX.window.2 (show 0 ≤ K by linarith)
    nlinarith
  have hk := mul_le_mul_of_nonneg_right hK' hX.ratioU.1.le
  linarith

theorem tailRate_le {c K : ℝ} (hc : 0 < c) (hg : X.g.IsLawful) (hK : 0 < K)
    (hRate : 1000000 * (X.g.side : ℝ) / c ≤ K) :
    tailRate X.g c (cutRange X.M) ≤ Real.exp (4 * c) * Real.exp (-(X.M : ℝ) / K) := by
  unfold tailRate
  rw [show -c * ((cutRange X.M : ℝ) / X.g.side - 3) =
      c + (-c * ((cutRange X.M : ℝ) / X.g.side - 2)) by ring, Real.exp_add]
  have hL : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  calc
    _ ≤ Real.exp c * (Real.exp (3 * c) * Real.exp (-(X.M : ℝ) / K)) :=
      mul_le_mul_of_nonneg_left (exp_cut_le (M := X.M) hc hL hK hRate) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show c + 3 * c = 4 * c by ring]

theorem uTail_mono {c₀ R : ℝ} (hR : 0 ≤ R) (hc₀ : c₀ ≤ 1) :
    uTailBudget c₀ R ≤ uTailBudget 1 R := by
  unfold uTailBudget uLinearBudget coarseBudget
  have hs := Real.sqrt_le_sqrt hc₀
  gcongr

theorem zBudget_mono {c₀ R : ℝ} (hR : 0 ≤ R) (hc₀ : c₀ ≤ 1) :
    zBudget c₀ R ≤ zBudget 1 R := by
  unfold zBudget zLinearBudget coarseBudget
  have hs := Real.sqrt_le_sqrt hc₀
  gcongr

theorem tail_to_budget {K C c : ℝ} (hK : 1 ≤ K) (hX : X.toStepData.IsNormal)
    (hC : 0 ≤ C) (hc : 0 < c) (hg : X.g.IsLawful)
    (hRate : 1000000 * (X.g.side : ℝ) / c ≤ K)
    (hCK : C * Real.exp (4 * c) ≤ K) :
    C * tailRate X.g c (cutRange X.M) ≤
      K * X.big ^ 2 * Real.exp (-(X.M : ℝ) / K) := by
  have ht := tailRate_le X hc hg (by linarith : 0 < K) hRate
  calc
    _ ≤ C * (Real.exp (4 * c) * Real.exp (-(X.M : ℝ) / K)) :=
      mul_le_mul_of_nonneg_left ht hC
    _ ≤ K * Real.exp (-(X.M : ℝ) / K) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hX.big)) (Real.exp_pos _).le

theorem bond_budget_le {R c K : ℝ} (hR : 0 ≤ R) (hK : 1 ≤ K) (hc : 0 < c)
    (hg : X.g.IsLawful) (hX : X.toStepData.IsLarge 1 K) (hKc : 0 ≤ X.Kc)
    (hc₀ : X.S.c₀ ≤ 1) (hRate : 1000000 * (X.g.side : ℝ) / c ≤ K)
    (hU : uTailBudget 1 R * Real.exp (4 * c) ≤ K)
    (hZ : zBudget 1 R * Real.exp (4 * c) ≤ K) (hMean : meanBudget R X.Kc ≤ K) :
    uTailBudget X.S.c₀ R * tailRate X.g c (cutRange X.M) +
      meanBudget R X.Kc * (1 + X.M) ^ 2 * X.u ^ 4 ≤
      K * X.big ^ 2 * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K)) ∧
    zBudget X.S.c₀ R * tailRate X.g c (cutRange X.M) ≤
      K * X.big ^ 2 * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K)) := by
  have hu : 0 ≤ uTailBudget 1 R := by unfold uTailBudget coarseBudget uLinearBudget; positivity
  have hz : 0 ≤ zBudget 1 R := by unfold zBudget coarseBudget zLinearBudget; positivity
  have ht := tailRate_le X hc hg (by linarith : 0 < K) hRate
  have ht₀ : 0 ≤ tailRate X.g c (cutRange X.M) := by unfold tailRate; positivity
  have hUt := (mul_le_mul_of_nonneg_right (uTail_mono hR hc₀) ht₀).trans
    (tail_to_budget X hK hX.normal hu hc hg hRate hU)
  have hZt := (mul_le_mul_of_nonneg_right (zBudget_mono hR hc₀) ht₀).trans
    (tail_to_budget X hK hX.normal hz hc hg hRate hZ)
  have hbig : 1 + (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith [hX.one_le_p]
  have hMean' : meanBudget R X.Kc * (1 + X.M) ^ 2 * X.u ^ 4 ≤ K * X.big ^ 2 * X.u ^ 4 := by
    have h₀ : 0 ≤ meanBudget R X.Kc := by unfold meanBudget; positivity
    gcongr
  constructor
  · calc
      _ ≤ K * X.big ^ 2 * Real.exp (-(X.M : ℝ) / K) + K * X.big ^ 2 * X.u ^ 4 :=
        add_le_add hUt hMean'
      _ = _ := by ring
  · refine hZt.trans ?_
    rw [mul_add]
    have h : 0 ≤ K * X.big ^ 2 * X.u ^ 4 := by positivity
    linarith

end SigmaModel.BondTerms
