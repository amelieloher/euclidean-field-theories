module

public import SigmaModel.Proofs.Exp.MarkedJet.AffinePower
public import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
public import SigmaModel.Proofs.Obs.Window.Decay

/-! # MarkedJet: absolute bounds for the affine matrices (L1576) -/

public section

namespace SigmaModel.MarkedJets

open ObsEnergy ObsWindow Bg
open scoped Matrix

private theorem row_sum {I J : Type} {A : I → J → ℝ} {R C : ℝ}
    (h : KernelLe (fun _ _ => 0) 0 A R C) (S : Finset J) (i : I) :
    ∑ j ∈ S, |A i j| ≤ R := by
  have hh := h.1 i
  simp only [zero_mul, Real.exp_zero, one_mul] at hh
  simpa only [Real.norm_eq_abs] using (hh.1.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans hh.2

private theorem col_sum {I J : Type} {A : I → J → ℝ} {R C : ℝ}
    (h : KernelLe (fun _ _ => 0) 0 A R C) (S : Finset I) (j : J) :
    ∑ i ∈ S, |A i j| ≤ C :=
  row_sum (show KernelLe (fun _ _ => 0) 0 (fun j i => A i j) C R from ⟨h.2, h.1⟩) S j

private theorem unweight {I J : Type} {A d : I → J → ℝ} {a R C : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a A R C) :
    KernelLe (fun _ _ => 0) 0 A R C := by
  have hb (i : I) (j : J) : ‖A i j‖ ≤ Real.exp (a * d i j) * ‖A i j‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  constructor
  · intro i
    simp only [zero_mul, Real.exp_zero, one_mul]
    have hs := (h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hb i)
    exact ⟨hs, (hs.tsum_le_tsum (hb i) (h.1 i).1).trans (h.1 i).2⟩
  · intro j
    simp only [zero_mul, Real.exp_zero, one_mul]
    have hs := (h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i j)
    exact ⟨hs, (hs.tsum_le_tsum (fun i => hb i j) (h.2 j).1).trans (h.2 j).2⟩

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem affine_budget {B R N C a K : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hC : 0 ≤ C) (hB : 4 + 4 * R + N + C ≤ B)
    (hroot : KernelLe (fun _ _ => 0) 0 X.ker.root R R)
    (hcs : |√X.S.c₀| ≤ 1) {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : X.T.IsCoarse X.g X.T') (hcard : (Fintype.card X.g.block : ℝ) ≤ N)
    (havg : X.O.avg = X.g.avg) (hsite : IsSiteDist X.T.dist K) (ha : 0 ≤ a)
    (hcov : KernelLe X.T.dist a (X.covK s.B s.m) C C) : AffineBudget X s B := by
  classical
  have hg' : KernelLe (fun _ _ => 0) 0 (gradKer X.T.step) 2 4 := by
    simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using
      grad_bound X.T (a := 0) le_rfl
  have hp := (KernelProduct.proof (EdgeOf G) (EdgeOf G) G ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 X.ker.root (gradKer X.T.step)
    R R 2 4 le_rfl hR hR (by norm_num) (by norm_num)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => by simp) hroot hg').2
  change KernelLe (fun _ _ => 0) 0 (kerMul X.ker.root (gradKer X.T.step)) (R * 2) (R * 4) at hp
  have hq : KernelLe (fun _ _ => 0) 0 X.ker.avg N N := by
    have h := avg_bound hg hc (a := 0) (N := N) le_rfl hN hcard
    change KernelLe (fun _ _ => 0) 0 (foldKernel X.T'.lift X.T.proj X.O.avg) N N
    rw [havg]
    simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using h
  have hrow (S : Finset G) (h : RowOf G ⊕ G') : ∑ x ∈ S, |X.rowK h x| ≤ B := by
    cases h with
    | inl ρ =>
      by_cases hρ : ρ.1 = 0
      · simp only [StepOn.rowK, Sum.elim_inl, rowKer, hρ, ite_true, abs_mul, ← Finset.mul_sum]
        exact (mul_le_mul hcs (row_sum hg' S ρ.2) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          zero_le_one).trans (by linarith)
      · simp only [StepOn.rowK, Sum.elim_inl, rowKer, hρ, ite_false]
        exact (row_sum hp S ρ.2).trans (by linarith)
    | inr Y =>
      simp only [StepOn.rowK, Sum.elim_inr, abs_neg]
      exact (row_sum hq S Y).trans (by linarith)
  refine ⟨hrow _, hrow _, ?_, ?_⟩
  · intro x
    rw [sum_sites (X.rows s.B s.m) (fun h => |X.rowK h x|)]
    have hsub : X.rows s.B s.m ⊆ (Finset.univ ×ˢ X.edges s.B).disjSum s.B :=
      Finset.filter_subset _ _
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
    rw [Finset.sum_disjSum, Finset.sum_product]
    simp only [StepOn.rowK, Sum.elim_inl, Sum.elim_inr, abs_neg, Fin.sum_univ_two, rowKer,
      ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      ite_false, abs_mul, ← Finset.mul_sum]
    have h₁ := mul_le_mul hcs (col_sum hg' (X.edges s.B) x)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
    have h₂ := col_sum hp (X.edges s.B) x
    have h₃ := col_sum hq s.B x
    linarith
  · intro x
    rw [sum_sites (X.free s.B s.m) (fun y => |X.covK s.B s.m x y|)]
    exact (row_sum (unweight ha hsite.nonneg hcov) _ x).trans (by linarith)

end SigmaModel.MarkedJets

