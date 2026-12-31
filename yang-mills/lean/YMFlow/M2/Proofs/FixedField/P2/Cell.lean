module

public import YMFlow.M2.Proofs.FixedField.P1.Ward
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Torus.Torus13

/-!
# l.fixedfield (i), helper: pointwise decay of a density at order two

For a density `f` (`IsDensity`), `‖f₂(g,g')‖ ≤ S e^{-c(|g|+|g'|)/2}` (`dec2_of_density`): one term of the convergent
weighted sum, and `diam{0,g,g'} ≥ |g|, |g'|`. Translates of fields (`shiftF`) and of the pairing `Qp`
(`Qp_shift`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ}

theorem pdist_zero_left (x : Pt ℤ) : pdist 0 x = pdist x 0 := by
  rw [YMFlow.Lib.Series.pdist_eq_sub, sub_zero]

theorem tupleDiam_cons_ge (es : Fin 2 → Link ℤ) (i : Fin 2) :
    pdist (es i).1 0 ≤ tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) := by
  unfold tupleDiam
  have h := Finset.le_sup (f := fun st : Fin (2 + 1) × Fin (2 + 1) =>
    ldist ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) st.1)
      ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) st.2))
    (Finset.mem_univ (0, i.succ))
  simp only [Fin.cons_zero, Fin.cons_succ, ldist] at h
  rw [← pdist_zero_left]
  exact h

/-- **Pointwise decay of a density at order two.** -/
theorem dec2_of_density {f : (l : ℕ) → Form N l} (hf : IsDensity f) :
    ∃ c M : ℝ, 0 < c ∧ Dec2 (f 2) c M := by
  obtain ⟨-, c', hc', hs⟩ := hf 2 (by norm_num)
  refine ⟨c' / 2, ∑' es : Fin 2 → Link ℤ, Real.exp (c' * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es :
    Fin (2 + 1) → Link ℤ)) * ‖f 2 es‖, half_pos hc', fun g g' => ?_⟩
  set es : Fin 2 → Link ℤ := ![g, g']
  set T : ℝ := (tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) : ℝ)
  have h1 : Real.exp (c' * T) * ‖f 2 es‖ ≤ _ :=
    hs.le_tsum es fun _ _ => by positivity
  have hg : (pdist g.1 0 : ℝ) ≤ T := Nat.cast_le.2 (tupleDiam_cons_ge es 0)
  have hg' : (pdist g'.1 0 : ℝ) ≤ T := Nat.cast_le.2 (tupleDiam_cons_ge es 1)
  have hE : Real.exp (-(c' / 2 * ((pdist g.1 0 : ℝ) + pdist g'.1 0))) * Real.exp (c' * T) ≥ 1 := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hpos : 0 < Real.exp (c' * T) := Real.exp_pos _
  have h2 : ‖f 2 es‖ ≤ (∑' es : Fin 2 → Link ℤ, Real.exp (c' * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es :
      Fin (2 + 1) → Link ℤ)) * ‖f 2 es‖) / Real.exp (c' * T) := by
    rw [le_div_iff₀ hpos]; linarith
  refine h2.trans ?_
  rw [div_le_iff₀ hpos]
  have hS : 0 ≤ ∑' es : Fin 2 → Link ℤ, Real.exp (c' * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es :
      Fin (2 + 1) → Link ℤ)) * ‖f 2 es‖ := tsum_nonneg fun _ => by positivity
  nlinarith

/-! ## Translates -/

theorem shLe_apply (v : Pt ℤ) (e : Link ℤ) : Lib.Torus.shE v e = Lib.Misc.tl v e := rfl

end YMFlow.M2.Proofs.FixedField.P2
