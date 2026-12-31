module

public import YMFlow.M3.Proofs.FieldEnergyS.InsPi
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.OneStep.OneStep12

/-!
# l.fieldenergy, the end step (B:73-79)

A form of degree two which is the combination `K_{W₂} + aK_{W₀}` of the second derivatives of two local actions with the
Maxwell coefficients `0` and `1` has the Maxwell coefficient `a` (`hasMaxwellFull_comb`). So a symmetric form `f₂` with
exponential decay from the origin, which vanishes on gradients and whose sum over the translates is this combination,
has `Σ f₂(e,e')[A^{(1)}_e, A^{(1)}_{e'}] = a` by l.fieldmaxwell (`end_step`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

section Maxwell

variable {c c' : ℝ} {Cj Cj' : ℕ → ℝ}

/-- The second derivative of a local action at the flat field on the basis of the Lie algebra. -/
theorem coverForm_basis (W : LocalAction N c Cj) (e e' : Link ℤ) (α α' : LieIdx N) :
    coverForm W.a 2 one_le_two ![e, e'] ![lieBasis N α, lieBasis N α'] =
      if α = α' then W.kernel e e' else 0 := by
  rw [YMFlow.Lib.Resolvent.coverForm_scalar W.toLocalTerms (YMFlow.Lib.OneStep.coverForm_eq_hessian' W.toLocalTerms)
    (YMFlow.Lib.OneStep.coverForm_summable W.toLocalTerms), (lieBasis N).inner_eq_ite]
  split_ifs <;> simp

/-- **The Maxwell coefficient of `K_{W₂} + aK_{W₀}`.** -/
theorem hasMaxwellFull_comb (W0 : LocalAction N c Cj) (W2 : LocalAction N c' Cj') (h0 : W0.HasMaxwell 1)
    (h2 : W2.HasMaxwell 0) (a : ℝ) (F : Form N 2)
    (hF : ∀ es Ys, F es Ys = coverForm W2.a 2 one_le_two es Ys + a * coverForm W0.a 2 one_le_two es Ys) :
    F.HasMaxwellFull a := by
  obtain ⟨hs0, C0, hC0⟩ := h0
  obtain ⟨hs2, C2, hC2⟩ := h2
  have hb : ∀ (p q : Dir × LieIdx N) (z : Pt ℤ), F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] =
      if p.2 = q.2 then W2.kernel (0, p.1) (z, q.1) + a * W0.kernel (0, p.1) (z, q.1) else 0 := fun p q z => by
    rw [hF, coverForm_basis, coverForm_basis]
    split_ifs <;> simp
  refine ⟨fun p q => ?_, C2 + |a| * C0, fun k => ?_⟩
  · simp only [hb]
    by_cases h : p.2 = q.2
    · simp only [if_pos h]
      refine ((hs2 p.1 q.1).add ((hs0 p.1 q.1).mul_left |a|)).of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
      rw [← abs_mul]; exact abs_add_le _ _
    · simp only [if_neg h, abs_zero]; exact summable_zero
  have hk : 0 ≤ kEuc k := by unfold kEuc; positivity
  have hB2 : 0 ≤ C2 * kEuc k ^ 3 := (norm_nonneg _).trans (hC2 k)
  have hB0 : 0 ≤ C0 * kEuc k ^ 3 := (norm_nonneg _).trans (hC0 k)
  have hB : 0 ≤ (C2 + |a| * C0) * kEuc k ^ 3 := by
    have := mul_nonneg (abs_nonneg a) hB0
    nlinarith
  refine (pi_norm_le_iff_of_nonneg hB).2 fun p => (pi_norm_le_iff_of_nonneg hB).2 fun q => ?_
  by_cases h : p.2 = q.2
  · have e1 : F.symbolMat k p q = W2.kernel.symbolK k p.1 q.1 + (a : ℂ) * W0.kernel.symbolK k p.1 q.1 := by
      simp only [Form.symbolMat, Kern.symbolK, Matrix.of_apply, hb, if_pos h]
      have hw : ∀ (t : ℝ) (z : Pt ℤ), |t| = ‖(t : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ :=
        fun t z => by rw [norm_mul, exp_I_sum_eq_ewave, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have s2 := Summable.of_norm ((hs2 p.1 q.1).congr fun z => hw _ z)
      have s0 := Summable.of_norm ((hs0 p.1 q.1).congr fun z => hw _ z)
      rw [← tsum_mul_left, ← Summable.tsum_add s2 (s0.mul_left _)]
      refine tsum_congr fun z => ?_
      rw [exp_I_sum_eq_ewave]; push_cast; ring
    have e2 : (F.symbolMat k - (a : ℂ) • symbolK0Full N k) p q =
        (W2.kernel.symbolK k - ((0 : ℝ) : ℂ) • symbolK0 k) p.1 q.1 +
          (a : ℂ) * (W0.kernel.symbolK k - ((1 : ℝ) : ℂ) • symbolK0 k) p.1 q.1 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, e1, symbolK0Full, Matrix.of_apply, if_pos h, smul_eq_mul]
      push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have k2 := (Lib.Misc.norm_entry_le_mnorm _ p.1 q.1).trans (hC2 k)
    have k0 := mul_le_mul_of_nonneg_left ((Lib.Misc.norm_entry_le_mnorm _ p.1 q.1).trans (hC0 k)) (abs_nonneg a)
    calc _ ≤ C2 * kEuc k ^ 3 + |a| * (C0 * kEuc k ^ 3) := add_le_add k2 k0
      _ = _ := by ring
  · have e1 : F.symbolMat k p q = 0 := by simp [Form.symbolMat, hb, if_neg h]
    simp only [Matrix.sub_apply, Matrix.smul_apply, e1, symbolK0Full, Matrix.of_apply, if_neg h, smul_zero, sub_zero,
      norm_zero]
    exact hB

end Maxwell

/-! ## The density with the one form `f₂` -/

/-- The family of forms which is `f₂` in degree two and zero in the other degrees. -/
def oneForm (f2 : Form N 2) : (l : ℕ) → Form N l := Function.update (fun _ => 0) 2 f2

theorem oneForm_two (f2 : Form N 2) : oneForm f2 2 = f2 := Function.update_self _ _ _

theorem tupleDiam_cons_le (es : Fin 2 → Link ℤ) :
    (tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) : ℝ) ≤
      (pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0 := by
  have h : tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) ≤ pdist (es 0).1 0 + pdist (es 1).1 0 := by
    have hk : ∀ i : Fin 3, (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) i = (0, 0) ∨
        (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) i = es 0 ∨
        (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) i = es 1 := by
      intro i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    unfold tupleDiam
    refine Finset.sup_le fun ij _ => ?_
    have hc := fun x y : Pt ℤ => YMFlow.Lib.LatticeSym.pdist_comm' x y
    have ht := YMFlow.Lib.LatticeSym.pdist_triangle (es 0).1 0 (es 1).1
    have ht' := YMFlow.Lib.LatticeSym.pdist_triangle (es 1).1 0 (es 0).1
    have hs : ∀ x : Pt ℤ, pdist x x = 0 := YMFlow.Lib.LatticeSym.pdist_self'
    rw [hc 0 (es 1).1] at ht
    rw [hc 0 (es 0).1] at ht'
    have s0 := hs 0
    have s1 := hs (es 0).1
    have s2 := hs (es 1).1
    have c1 := hc 0 (es 0).1
    have c2 := hc 0 (es 1).1
    unfold ldist
    rcases hk ij.1 with h1 | h1 | h1 <;> rcases hk ij.2 with h2 | h2 | h2 <;> rw [h1, h2] <;>
      (try dsimp only) <;> omega
  exact_mod_cast h

/-- **The density.** -/
theorem isDensity_oneForm {f2 : Form N 2} (hs : f2.IsSymm) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ es, ‖f2 es‖ ≤ C * Real.exp (-(c * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) :
    IsDensity (oneForm f2) := by
  intro l _
  by_cases hl : l = 2
  · subst hl
    rw [oneForm_two]
    refine ⟨hs, c / 2, half_pos hc, ?_⟩
    have hC : 0 ≤ C := by
      have h := (ContinuousMultilinearMap.opNorm_nonneg _).trans (hb fun _ => (0, 0))
      exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
    have hg : Summable fun e : Link ℤ => Real.exp (-(c / 2 * (pdist e.1 0 : ℝ))) := by
      have h := (YMFlow.Lib.Critical.hasSum_link (fun x => (Real.exp_pos _).le) (YMFlow.Lib.Ward.summable_exp_pdist (half_pos hc) (0 : Pt ℤ))).summable
      exact h
    have h2 := ((YMFlow.Lib.Critical.hasSum_tuple_prod hg (fun _ => (Real.exp_pos _).le) 2).summable.mul_left C)
    refine h2.of_nonneg_of_le (fun _ => by positivity) fun es => ?_
    have hd := tupleDiam_cons_le es
    rw [Fin.prod_univ_two, ← Real.exp_add]
    calc Real.exp (c / 2 * (tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) : ℝ)) * ‖f2 es‖
        ≤ Real.exp (c / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)) *
          (C * Real.exp (-(c * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) :=
          mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd (half_pos hc).le)) (hb es)
            (ContinuousMultilinearMap.opNorm_nonneg _)
            (Real.exp_pos _).le
      _ = C * (Real.exp (c / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)) *
          Real.exp (-(c * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · have e : oneForm f2 l = 0 := Function.update_of_ne hl _ _
    rw [e]
    refine ⟨fun _ _ _ => rfl, 1, one_pos, summable_zero.congr fun es => ?_⟩
    have h0 : ‖(0 : Form N l) es‖ = 0 := le_antisymm
      (ContinuousMultilinearMap.opNorm_le_bound le_rfl fun m => by simp) (ContinuousMultilinearMap.opNorm_nonneg _)
    rw [h0, mul_zero]

/-- **The end step**: the insertion of `A^{(1)}` into `f₂` is `a`. -/
theorem end_step (hFM : M2.FieldMaxwell.Stmt N) {X : Lie N} (hX : ‖X‖ = 1) {c c' : ℝ} {Cj Cj' : ℕ → ℝ}
    (W0 : LocalAction N c Cj) (W2 : LocalAction N c' Cj') (h0 : W0.HasMaxwell 1) (h2 : W2.HasMaxwell 0) (a : ℝ)
    {f2 : Form N 2} (hs : f2.IsSymm) {C r : ℝ} (hr : 0 < r)
    (hb : ∀ es, ‖f2 es‖ ≤ C * Real.exp (-(r * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (hg : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), f2.evalFin ![gradFin φ, A] = 0)
    (hF : ∀ es Ys, (∑' x : Pt ℤ, f2 fun i => (es i).shiftBy x) Ys =
      coverForm W2.a 2 one_le_two es Ys + a * coverForm W0.a 2 one_le_two es Ys) :
    ∑' es : Fin 2 → Link ℤ, f2 es (fun i => magA1 X (es i)) = a := by
  have hM : (densityForm (oneForm f2)).HasMaxwellFull a := by
    refine hasMaxwellFull_comb W0 W2 h0 h2 a _ fun es Ys => ?_
    unfold densityForm
    rw [oneForm_two]; exact hF es Ys
  have h := (hFM X hX (oneForm f2) (isDensity_oneForm hs hr hb) (by rw [oneForm_two]; exact hg) a hM).1
  rw [densityCoeff, if_neg two_ne_zero, oneForm_two] at h
  rw [← h, Nat.factorial_two]
  push_cast; ring

end YMFlow.M3.Proofs.FieldEnergyS
