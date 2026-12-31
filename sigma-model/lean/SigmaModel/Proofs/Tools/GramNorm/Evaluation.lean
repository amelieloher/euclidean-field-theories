module

public import SigmaModel.Proofs.Tools.GramNorm.Gram
public import SigmaModel.Proofs.Step.Evaluation.GramEvaluation

/-!
Absolute evaluation and interchange with coefficientwise sums of Gram series (L1943, L1962).
Use these for arbitrary degrees when the leg weights dominate the vector norms, and
`GramEvaluation.proof` for bounded degrees with an additional common factor on the legs.
-/

public section

namespace SigmaModel.Tools

variable {X X' : Type} {ω : Leg X X' → ℝ} {n : ℕ}

private theorem evalSummand_le_weight {F : Gram X X'} {φ : Leg X X' → Amb n}
    (hω : ∀ a, 0 ≤ ω a) (hφ : ∀ a, ‖φ a‖ ≤ ω a) (m : Sym2 (Leg X X') →₀ ℕ) :
    |F.evalSummand φ m| ≤ |MvPowerSeries.coeff m F| *
      m.prod (fun s k => letterWeight ω s ^ k) := by
  unfold Gram.evalSummand Finsupp.prod
  rw [abs_mul, Finset.abs_prod]
  simp only [abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Finset.prod_le_prod₀ (fun s _ => pow_nonneg (abs_nonneg _) _)
  intro s _
  apply pow_le_pow_left₀ (abs_nonneg _)
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, letterWeight, Sym2.lift_mk]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hφ a) (hφ b) (norm_nonneg _) (hω a))

/-- If the leg norms are dominated by their weights, evaluation is absolutely bounded. -/
theorem normLe_eval {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N)
    (φ : Leg X X' → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ ω a) :
    F.HasEval φ ∧ (∑' m, |F.evalSummand φ m|) ≤ N := by
  obtain ⟨hs, hN⟩ := normLe_weightedSum hF
  have h := hs.of_nonneg_of_le (fun _ => abs_nonneg _) (evalSummand_le_weight hF.1 hφ)
  exact ⟨h, (h.tsum_le_tsum (evalSummand_le_weight hF.1 hφ) hs).trans hN⟩

/-- A bound on the absolute evaluation sum controls the value of the Gram series. -/
theorem abs_gramEval_le {F : Gram X X'} {φ : Leg X X' → Amb n}
    (h : F.HasEval φ) : |F.eval φ| ≤ ∑' m, |F.evalSummand φ m| := by
  unfold Gram.HasEval at h
  simpa only [Gram.eval, Gram.evalSummand, Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := F.evalSummand φ) (by simpa only [Real.norm_eq_abs] using h)

/-- Bounded degree allows a common factor on the legs, with an explicit value bound. -/
theorem normLe_eval_of_degree {F : Gram X X'} {N R : ℝ} {D : ℕ}
    (hF : F.NormLe ω N) (hR : 1 ≤ R) (φ : Leg X X' → Amb n)
    (hφ : ∀ a, ‖φ a‖ ≤ R * ω a)
    (hD : ∀ m, MvPowerSeries.coeff m F ≠ 0 → m.sum (fun _ k => k) ≤ D) :
    F.HasEval φ ∧ |F.eval φ| ≤ N * R ^ (2 * D) := by
  obtain ⟨h, hN⟩ := GramEvaluation.proof X X' n D F ω N R φ hF hR hφ hD
  exact ⟨h, (abs_gramEval_le h).trans hN⟩

/-- Weighted summable Gram families can be evaluated before or after coefficientwise summation. -/
theorem gramEval_gramSum {ι : Type*} {F : ι → Gram X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 < ω a) (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b)
    (φ : Leg X X' → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ ω a) :
    (gramSum F).HasEval φ ∧ Summable (fun i => |(F i).eval φ|) ∧
      (gramSum F).eval φ = ∑' i, (F i).eval φ := by
  let M := Sym2 (Leg X X') →₀ ℕ
  let f : ι × M → ℝ := fun p => (F p.1).evalSummand φ p.2
  have hE (i : ι) := normLe_eval (hF i) φ hφ
  have ht : Summable (fun i => ∑' m, |(F i).evalSummand φ m|) :=
    hb.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun i => (hE i).2
  have hfs : Summable (fun p => |f p|) :=
    (summable_prod_of_nonneg fun p : ι × M => abs_nonneg (f p)).mpr
      ⟨fun i => (hE i).1, ht⟩
  have hsa : Summable f := hfs.of_abs
  have hswap : Summable (fun p : M × ι => f (p.2, p.1)) :=
    (Equiv.prodComm M ι).summable_iff.mpr hsa
  have he : Summable (fun i => |(F i).eval φ|) :=
    hb.of_nonneg_of_le (fun _ => abs_nonneg _) fun i =>
      (abs_gramEval_le (hE i).1).trans (hE i).2
  refine ⟨(normLe_eval (normLe_gramSum hω hF hb).2 φ hφ).1, he, ?_⟩
  calc
    (gramSum F).eval φ = ∑' m : M, ∑' i, f (i, m) := by
      unfold Gram.eval
      apply tsum_congr
      intro m
      change (∑' i, MvPowerSeries.coeff m (F i)) *
        m.prod (fun s k => letterEval φ s ^ k) = _
      change _ = ∑' i, MvPowerSeries.coeff m (F i) *
        m.prod (fun s k => letterEval φ s ^ k)
      rw [tsum_mul_right]
    _ = ∑' p : M × ι, f (p.2, p.1) := hswap.tsum_prod.symm
    _ = ∑' p : ι × M, f p := (Equiv.prodComm M ι).tsum_eq f
    _ = ∑' i, (F i).eval φ := hsa.tsum_prod

end SigmaModel.Tools
