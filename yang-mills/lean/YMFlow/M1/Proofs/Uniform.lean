module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Proofs.Uniform.Decay
public import YMFlow.M1.Proofs.Uniform.Ortho
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc08

/-!
# Statement 4.14 (Uniform, note:901-910)

`Fluctuation.Stmt` (i), (iv) applied with the constants `η = c`, `ν` of `KmStrip.Stmt` to every `K_m`;
and `J_m^*` maps test fields to test fields: decay by `Uniform.decay_sum`, orthogonality to
gradients by `Uniform.l2inner_transpose_act` and Statement 4.9 (iv).
-/

public section

namespace YMFlow.M1.Uniform

open YMFlow

/-- A finitely supported function grows polynomially (of degree 0). -/
theorem growsPolyPt_finsupp (φ : Pt ℤ →₀ ℝ) : GrowsPolyPt (⇑φ) := by
  refine ⟨∑ x ∈ φ.support, ‖φ x‖, 0, fun x => ?_⟩
  by_cases hx : x ∈ φ.support
  · simpa using Finset.single_le_sum (f := fun x => ‖φ x‖) (fun _ _ => norm_nonneg _) hx
  · rw [Finsupp.notMem_support_iff.1 hx]
    simpa using Finset.sum_nonneg fun x _ => norm_nonneg (φ x)

theorem ldist_zero (e : Link ℤ) : ldist e (0, e.2) = pdist e.1 0 := rfl

/-- Decay of `J* g`. -/
theorem transpose_decay (J : Kern) (b : ℕ) (hb : 1 ≤ b) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hJ : ∀ e f : Link ℤ, |J e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))))
    (g : Field ℤ ℝ) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hgd : ∀ e : Link ℤ, |g e| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 0 : ℝ)))) :
    (∀ f, Summable fun e => J e f * g e) ∧ ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ f : Link ℤ,
      |J.transpose.act g f| ≤ C' * Real.exp (-(c' * (pdist f.1 0 : ℝ))) := by
  have hdec := fun f : Link ℤ => decay_sum hc hc₀ hC hC₀ (coarseZ b f.1) (fun e => J e f) g
    (fun e => hJ e f) hgd
  have hμ : 0 < min c c₀ / 2 := by have := lt_min hc hc₀; positivity
  set S : ℝ := ∑' e : Link ℤ, Real.exp (-(min c c₀ / 2 * (pdist e.1 0 : ℝ))) with hSdef
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨fun f => (hdec f).1, min c c₀ / 2, C * C₀ * S + 1, hμ, by positivity, fun f => ?_⟩
  rw [Lib.Misc.transpose_act_apply]
  refine ((hdec f).2).trans ?_
  have hle : (pdist f.1 0 : ℝ) ≤ (pdist (coarseZ b f.1) 0 : ℝ) := by
    exact_mod_cast (@Lib.LatticeSym.pdist_le_coarse_Scaling b hb f.1)
  have h1 : Real.exp (-(min c c₀ / 2 * (pdist (coarseZ b f.1) 0 : ℝ))) ≤
      Real.exp (-(min c c₀ / 2 * (pdist f.1 0 : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE := (Real.exp_pos (-(min c c₀ / 2 * (pdist f.1 0 : ℝ)))).le
  have h0 : 0 ≤ C * C₀ * S := by positivity
  calc (C * C₀ * S) * Real.exp (-(min c c₀ / 2 * (pdist (coarseZ b f.1) 0 : ℝ)))
      ≤ (C * C₀ * S) * Real.exp (-(min c c₀ / 2 * (pdist f.1 0 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ ≤ (C * C₀ * S + 1) * Real.exp (-(min c c₀ / 2 * (pdist f.1 0 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hE

/-- The conclusion for test fields, from the bounds of (i) and the clause (iv) for one kernel. -/
theorem testField_transpose (J : Kern) (b : ℕ) (hb : 1 ≤ b) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hJ : ∀ e f : Link ℤ, |J e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))))
    (hIV : ∀ φ : Pt ℤ → ℝ, GrowsPolyPt φ →
      J.act (grad φ) = grad fun x => φ fun α => x α / (b : ℤ))
    (g : Field ℤ ℝ) (hg : IsTestField g) : IsTestField (J.transpose.act g) := by
  obtain ⟨⟨c₀, C₀, hc₀, hC₀, hgd⟩, horth⟩ := hg
  have hgd' : ∀ e : Link ℤ, |g e| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 0 : ℝ))) := fun e => by
    have := hgd e
    rwa [neg_mul, ldist_zero] at this
  obtain ⟨hsum, c', C', hc', hC', hd⟩ := transpose_decay J b hb c C hc hC hJ g c₀ C₀ hc₀ hC₀.le hgd'
  refine ⟨⟨c', C', hc', hC', fun f => ?_⟩, fun φ => ?_⟩
  · rw [neg_mul, ldist_zero]
    exact hd f
  · obtain ⟨φb, hφb⟩ := exists_cellConst b hb φ
    have e1 : (⇑(gradFin φ) : Field ℤ ℝ) = grad (⇑φ) := funext fun e => gradFin_apply φ e
    have e2 : (⇑(gradFin φb) : Field ℤ ℝ) = grad fun x => φ fun α => x α / (b : ℤ) :=
      funext fun e => by
        rw [gradFin_apply]
        simp only [grad, hφb]
    rw [l2inner_transpose_act J g (gradFin φ) hsum, e1, hIV φ (growsPolyPt_finsupp φ), ← e2]
    exact horth φb

theorem proof (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε)
    (h9 : _root_.YMFlow.Fluctuation.Stmt N ε K) (h12 : _root_.YMFlow.KmStrip.Stmt N ε K) :
    _root_.YMFlow.Uniform.Stmt N ε K := by
  obtain ⟨c₁, ν, C₁, hc₁, hc₁le, hν, hm⟩ := h12
  obtain ⟨c, C, hc, hall⟩ := h9 c₁ ν hc₁ hc₁le hν
  have hb : 1 ≤ K.params.b := (show Odd K.b from K.b_odd).pos
  refine ⟨c, |C| + 1, hc, by positivity, fun m => ?_⟩
  obtain ⟨hI, -, -, hIV, -, -⟩ := hall (Kseq K.params m) (hm m).1
  obtain ⟨-, -, -, hG, hJ, -⟩ := hI
  have hC : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  have hC0 : 0 ≤ |C| + 1 := by positivity
  have hJ' : ∀ e f : Link ℤ, |Jseq K.params m e f| ≤
      (|C| + 1) * Real.exp (-(c * (pdist e.1 (coarseZ K.b f.1) : ℝ))) := fun e f =>
    (hJ e f).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  refine ⟨fun e e' => (hG e e').trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le), hJ', ?_⟩
  exact fun g hg => testField_transpose (Jseq K.params m) K.params.b hb c (|C| + 1) hc hC0 hJ' hIV g hg

end YMFlow.M1.Uniform
