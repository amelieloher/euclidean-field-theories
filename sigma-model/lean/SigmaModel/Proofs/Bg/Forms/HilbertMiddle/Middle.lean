module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
import SigmaModel.Proofs.Bg.Oper.Uniqueness.Intertwining

/-!
# `HilbertComplexMiddle.Stmt`

The middle differential intertwines the unit Hodge resolvents by their weak equations
(L4741, L4747, L5752–L5757). Closedness of the central graph extends the identity to
bounded Borel symbols. Conjugating the symbol gives the identity for the graph adjoint.
-/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.Bg

open FormCalc Spectrum HilbertMiddle

namespace HilbertComplexMiddle

section Resolvent

variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G₀ : Submodule ℂ (WithLp 2 (E × F))} {G₁ : Submodule ℂ (WithLp 2 (F × H))}
  {G₂ : Submodule ℂ (WithLp 2 (H × K))}
  {P₁ : (ℝ≥0 → ℂ) → F →L[ℂ] F} {P₂ : (ℝ≥0 → ℂ) → H →L[ℂ] H}

private theorem unit_resolvent_mem (hG : IsClosedGraph G₁)
    (h₀₁ : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    (h₁₂ : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₁ → WithLp.toLp 2 (v, (0 : K)) ∈ G₂)
    (h₁ : IsFormCalculus (E := F) (F := WithLp 2 (E × H)) (jointGraph ℂ G₀ G₁) P₁)
    (h₂ : IsFormCalculus (E := H) (F := WithLp 2 (F × K)) (jointGraph ℂ G₁ G₂) P₂)
    (u : F) (v : H) (huv : WithLp.toLp 2 (u, v) ∈ G₁) :
    WithLp.toLp 2 (P₁ (resolventSymbol 1) u, P₂ (resolventSymbol 1) v) ∈ G₁ := by
  let : CompleteSpace G₁ := hG.closed.completeSpace_coe
  obtain ⟨p, hp, hpfst⟩ := (h₁.resolvent 1 one_pos u).exists
  obtain ⟨r, hr, hrfst⟩ := (h₂.resolvent 1 one_pos v).exists
  have hq := minPair_solves G₁ u
  have hout := outgoing_eq_of_unit_solutions hG.closed h₀₁ hp hq
  have hLift := lift_unit_solution h₁₂ huv hq
  have he := solvesGraphForm_unique (E := H) (F := WithLp 2 (F × K)) one_pos hLift hr
  have hy : (minPair G₁ u).snd = r.fst :=
    congrArg (fun w : WithLp 2 (H × WithLp 2 (F × K)) => w.fst) he
  have hp₁ : WithLp.toLp 2 (p.fst, p.snd.snd) ∈ G₁ := hp.1.2
  rwa [hpfst, hout, hy, hrfst] at hp₁

end Resolvent

section Symbols

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Submodule ℂ (WithLp 2 (F × H))}
  {P₁ : (ℝ≥0 → ℂ) → F →L[ℂ] F} {P₂ : (ℝ≥0 → ℂ) → H →L[ℂ] H}

private theorem symbol_mem (h₁ : IsCalculus P₁) (h₂ : IsCalculus P₂)
    (hclosed : IsClosed (G : Set (WithLp 2 (F × H))))
    (hR : ∀ u v, WithLp.toLp 2 (u, v) ∈ G →
      WithLp.toLp 2 (P₁ (resolventSymbol 1) u, P₂ (resolventSymbol 1) v) ∈ G)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) (u : F) (v : H) (huv : WithLp.toLp 2 (u, v) ∈ G) :
    WithLp.toLp 2 (P₁ m u, P₂ m v) ∈ G := by
  obtain ⟨hmeas, C, hC⟩ := hm
  let a (r : ℝ≥0) : ℝ := (m r).re
  let b (r : ℝ≥0) : ℝ := (m r).im
  have hreal (f : ℝ≥0 → ℝ) (hf : Measurable f) (hb : ∀ r, |f r| ≤ C) :
      WithLp.toLp 2 (P₁ (fun r => (f r : ℂ)) u, P₂ (fun r => (f r : ℂ)) v) ∈ G :=
    SpectrumIntertwining.proof F H P₁ P₂ h₁ h₂ (G.restrictScalars ℝ) hclosed hR
      f hf ⟨C, hb⟩ u v huv
  have haMeas : Measurable a := Complex.measurable_re.comp hmeas
  have hbMeas : Measurable b := Complex.measurable_im.comp hmeas
  have haBound (r) : |a r| ≤ C := (Complex.abs_re_le_norm (m r)).trans (hC r)
  have hbBound (r) : |b r| ≤ C := (Complex.abs_im_le_norm (m r)).trans (hC r)
  have ha : IsSymbol (fun r => (a r : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp haMeas, C, by simpa only [Complex.norm_real]⟩
  have hb : IsSymbol (fun r => (b r : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp hbMeas, C, by simpa only [Complex.norm_real]⟩
  have hib : IsSymbol (fun r => Complex.I * (b r : ℂ)) := by
    refine ⟨measurable_const.mul hb.1, C, fun r => ?_⟩
    simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      using hbBound r
  have hm_eq : m = fun r => (a r : ℂ) + Complex.I * (b r : ℂ) := by
    funext r
    rw [mul_comm]
    exact (Complex.re_add_im (m r)).symm
  rw [hm_eq, h₁.add _ _ ha hib, h₂.add _ _ ha hib, h₁.smul _ _ hb, h₂.smul _ _ hb]
  exact G.add_mem (hreal a haMeas haBound) (G.smul_mem _ (hreal b hbMeas hbBound))

private theorem adjoint_symbol_mem (h₁ : IsCalculus P₁) (h₂ : IsCalculus P₂)
    (hmem : ∀ n, IsSymbol n → ∀ u v, WithLp.toLp 2 (u, v) ∈ G →
      WithLp.toLp 2 (P₁ n u, P₂ n v) ∈ G)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) {v : H} {u : F} (h : GraphAdjoint G v u) :
    GraphAdjoint G (P₂ m v) (P₁ m u) := by
  let n (r : ℝ≥0) := star (m r)
  have hn : IsSymbol n := by
    obtain ⟨hmeas, C, hC⟩ := hm
    refine ⟨?_, C, fun r => ?_⟩
    · exact Complex.continuous_conj.measurable.comp hmeas
    · simpa only [n, Complex.star_def, Complex.norm_conj] using hC r
  have h₁adj : (P₁ n).adjoint = P₁ m := by simpa only [n, star_star] using (h₁.star n hn).symm
  have h₂adj : (P₂ n).adjoint = P₂ m := by simpa only [n, star_star] using (h₂.star n hn).symm
  intro w hw
  rw [← h₁adj, ← h₂adj, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  exact h _ (hmem n hn w.fst w.snd hw)

end Symbols

end HilbertComplexMiddle

open HilbertComplexMiddle in
/-- Bounded Borel symbols intertwine the middle differential and its adjoint. -/
theorem HilbertComplexMiddle.proof : HilbertComplexMiddle.Stmt := by
  intro H₀ H₁ H₂ H₃ _ _ _ _ _ _ _ _ _ _ _ _ G₀ G₁ G₂ hG h₀₁ h₁₂ P₁ P₂ h₁ h₂ m hm
  have hR := unit_resolvent_mem hG h₀₁ h₁₂ h₁ h₂
  have hmem (n : ℝ≥0 → ℂ) (hn : IsSymbol n) :=
    symbol_mem h₁.calculus h₂.calculus hG.closed hR hn
  exact ⟨hmem m hm, fun _ _ => adjoint_symbol_mem h₁.calculus h₂.calculus hmem hm⟩

end SigmaModel.Bg
