module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
import SigmaModel.Proofs.Bg.Oper.Uniqueness.Intertwining

/-!
# `HilbertComplexBottom.Stmt`

The Hodge intertwining at the bottom of the complex (L419–L420, L4725–L4728, L4741).
The weak equations give the unit-resolvent identity on the entire closed graph.
-/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.Bg
namespace HilbertComplexBottom

open FormCalc Spectrum

section Resolvent

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G₀ : Submodule ℂ (WithLp 2 (E × F))} {G₁ : Submodule ℂ (WithLp 2 (F × H))}
  {P₀ : (ℝ≥0 → ℂ) → E →L[ℂ] E} {P₁ : (ℝ≥0 → ℂ) → F →L[ℂ] F}

omit [CompleteSpace E] [CompleteSpace F] in
private theorem adjoint_of_unit_solution {u : E} {q : WithLp 2 (E × F)}
    (hq : SolvesGraphForm G₀ 1 u q) : GraphAdjoint G₀ q.snd (u - q.fst) := by
  intro w hw
  have he := hq.2 w hw
  change ⟪q.fst, w.fst⟫_ℂ + (1 : ℂ) * ⟪q.snd, w.snd⟫_ℂ = ⟪u, w.fst⟫_ℂ at he
  rw [one_mul] at he
  rw [inner_sub_left, sub_eq_iff_eq_add']
  exact he.symm

omit [CompleteSpace E] [CompleteSpace F] in
private theorem lift_unit_solution
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {u : E} {v : F} (huv : WithLp.toLp 2 (u, v) ∈ G₀) {q : WithLp 2 (E × F)}
    (hq : SolvesGraphForm G₀ 1 u q) :
    SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) (jointGraph ℂ G₀ G₁) 1 v
      (WithLp.toLp 2 (q.snd, WithLp.toLp 2 (u - q.fst, (0 : H)))) := by
  refine ⟨⟨adjoint_of_unit_solution hq, hcomplex q.fst q.snd hq.1⟩, ?_⟩
  intro w hw
  have hdiff : WithLp.toLp 2 (u - q.fst, v - q.snd) ∈ G₀ := G₀.sub_mem huv hq.1
  have hwAdj : GraphAdjoint G₀ w.fst w.snd.fst := hw.1
  have he := hwAdj _ hdiff
  change ⟪w.snd.fst, u - q.fst⟫_ℂ = ⟪w.fst, v - q.snd⟫_ℂ at he
  rw [← inner_conj_symm w.snd.fst, ← inner_conj_symm w.fst] at he
  have he' := star_injective he
  rw [WithLp.prod_inner_apply]
  change ⟪q.snd, w.fst⟫_ℂ + (1 : ℂ) *
    (⟪u - q.fst, w.snd.fst⟫_ℂ + ⟪(0 : H), w.snd.snd⟫_ℂ) = ⟪v, w.fst⟫_ℂ
  rw [one_mul, inner_zero_left, add_zero, he', inner_sub_left]
  exact add_sub_cancel _ _

private theorem resolvent_mem
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    (h₀ : IsFormCalculus G₀ P₀)
    (h₁ : IsFormCalculus (E := F) (F := WithLp 2 (E × H)) (jointGraph ℂ G₀ G₁) P₁)
    (u : E) (v : F) (huv : WithLp.toLp 2 (u, v) ∈ G₀) :
    WithLp.toLp 2 (P₀ (resolventSymbol 1) u, P₁ (resolventSymbol 1) v) ∈ G₀ := by
  obtain ⟨q, hq, hqfst⟩ := (h₀.resolvent 1 one_pos u).exists
  obtain ⟨r, hr, hrfst⟩ := (h₁.resolvent 1 one_pos v).exists
  have he := congrArg (fun p : WithLp 2 (F × WithLp 2 (E × H)) => p.fst)
    (solvesGraphForm_unique one_pos (lift_unit_solution hcomplex huv hq) hr)
  change q.snd = r.fst at he
  rw [← hqfst, ← hrfst, ← he]
  exact hq.1

end Resolvent

section Symbols

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))}
  {P₀ : (ℝ≥0 → ℂ) → E →L[ℂ] E} {P₁ : (ℝ≥0 → ℂ) → F →L[ℂ] F}

private theorem symbol_mem (h₀ : IsCalculus P₀) (h₁ : IsCalculus P₁)
    (hG : IsClosed (G : Set (WithLp 2 (E × F))))
    (hR : ∀ u v, WithLp.toLp 2 (u, v) ∈ G →
      WithLp.toLp 2 (P₀ (resolventSymbol 1) u, P₁ (resolventSymbol 1) v) ∈ G)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) (u : E) (v : F) (huv : WithLp.toLp 2 (u, v) ∈ G) :
    WithLp.toLp 2 (P₀ m u, P₁ m v) ∈ G := by
  have hreal (n : ℝ≥0 → ℝ) (hn : Measurable n) (hb : ∃ C : ℝ, ∀ r, |n r| ≤ C) :
      WithLp.toLp 2 (P₀ (fun r => (n r : ℂ)) u, P₁ (fun r => (n r : ℂ)) v) ∈ G :=
    SpectrumIntertwining.proof E F P₀ P₁ h₀ h₁ (G.restrictScalars ℝ) hG hR n hn hb u v huv
  obtain ⟨hmeas, C, hC⟩ := hm
  let a : ℝ≥0 → ℂ := fun r => (m r).re
  let b : ℝ≥0 → ℂ := fun r => (m r).im
  have har := Complex.measurable_re.comp hmeas
  have hbr := Complex.measurable_im.comp hmeas
  have hab (r : ℝ≥0) := (Complex.abs_re_le_norm (m r)).trans (hC r)
  have hbb (r : ℝ≥0) := (Complex.abs_im_le_norm (m r)).trans (hC r)
  have ha : IsSymbol a := ⟨Complex.continuous_ofReal.measurable.comp har, C, by simpa [a]⟩
  have hb : IsSymbol b := ⟨Complex.continuous_ofReal.measurable.comp hbr, C, by simpa [b]⟩
  have hib : IsSymbol (fun r => Complex.I * b r) :=
    ⟨measurable_const.mul hb.1, C, by simpa [b]⟩
  have hmab : m = fun r => a r + Complex.I * b r := by
    funext r
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [hmab, h₀.add _ _ ha hib, h₁.add _ _ ha hib, h₀.smul _ _ hb, h₁.smul _ _ hb]
  have hre := hreal (fun r => (m r).re) har ⟨C, hab⟩
  have him := hreal (fun r => (m r).im) hbr ⟨C, hbb⟩
  exact G.add_mem hre (G.smul_mem Complex.I him)

private theorem adjoint_symbol_mem (h₀ : IsCalculus P₀) (h₁ : IsCalculus P₁)
    (hmem : ∀ m, IsSymbol m → ∀ u v, WithLp.toLp 2 (u, v) ∈ G →
      WithLp.toLp 2 (P₀ m u, P₁ m v) ∈ G)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) {v : F} {u : E} (h : GraphAdjoint G v u) :
    GraphAdjoint G (P₁ m v) (P₀ m u) := by
  let n : ℝ≥0 → ℂ := fun r => star (m r)
  have hn : IsSymbol n := by
    obtain ⟨hmeas, C, hC⟩ := hm
    exact ⟨Complex.continuous_conj.measurable.comp hmeas, C, by simpa [n, Complex.star_def]⟩
  have ha₀ : (P₀ n).adjoint = P₀ m := by simpa [n] using (h₀.star n hn).symm
  have ha₁ : (P₁ n).adjoint = P₁ m := by simpa [n] using (h₁.star n hn).symm
  intro w hw
  rw [← ha₀, ← ha₁, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  exact h (WithLp.toLp 2 (P₀ n w.fst, P₁ n w.snd)) (hmem n hn w.fst w.snd hw)

end Symbols

end HilbertComplexBottom

open HilbertComplexBottom Spectrum in
/-- Bounded Borel multipliers intertwine the first differential and its adjoint. -/
theorem HilbertComplexBottom.proof : HilbertComplexBottom.Stmt := by
  intro H₀ H₁ H₂ _ _ _ _ _ _ _ _ _ G₀ G₁ hcomplex P₀ P₁ h₀ h₁ m hm
  have hmem : ∀ n, IsSymbol n → ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ →
      WithLp.toLp 2 (P₀ n u, P₁ n v) ∈ G₀ :=
    fun _ hn => symbol_mem h₀.calculus h₁.calculus h₀.graph.closed
      (resolvent_mem (G₁ := G₁) hcomplex h₀ h₁) hn
  exact ⟨hmem m hm, fun _ _ => adjoint_symbol_mem h₀.calculus h₁.calculus hmem hm⟩

end SigmaModel.Bg
