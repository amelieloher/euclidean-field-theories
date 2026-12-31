module

public import YMFlow.M2.Proofs.FieldDensity.Terms
public import YMFlow.M2.Proofs.FieldDensity.Comm
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.SUChart.SUChart11
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus02

/-!
# The forms of `W°` are a conjugation-invariant density (x.fielddensity, helper)

Clauses 1, 2, 3 and 9 of `PartW`. The form `D^lW°(1) = Σ_S D^l a_S(1)` is symmetric termwise. Its decay
comes from `|D^l a_S(1)| ≤ ‖a_S‖_{C^l}`, from `diam{0, e_1, …, e_l} ≤ d(S)` when every `e_i ∈ S`, and from
`|S|^l ≤ K exp((c/2) d(S))`: so `Σ_es exp((c/2) diam) |𝔣_l(es)| ≤ K Σ_S exp(c d(S)) ‖a_S‖_{C^l} < ∞`.
The identity `K_{W°} = coverForm` reorders an absolutely convergent double series. `𝔣_1 = 0` and the
conjugation invariance of `𝔣_2` hold termwise (`Comm.lean`).
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.FieldDensity

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The forms of `W°` in norm-summable form. -/
theorem summable_derivForm (W : LocalTerms N c Cj) (l : ℕ) (es : Fin l → Link ℤ) :
    Summable fun S => derivForm (W.a S) S l es :=
  Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (f := fun S => derivForm (W.a S) S l es) (summable_norm_derivForm W l es)

theorem form_apply (W : LocalTerms N c Cj) (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Wcirc.form W l es Xs = ∑' S, derivForm (W.a S) S l es Xs :=
  ContinuousMultilinearMap.tsum_eval (summable_derivForm W l es) Xs

/-- Clause 9: `𝔣_2` is invariant under the constant conjugations. -/
theorem wcirc_conjInv (W : LocalTerms N c Cj) : IsConjInvDensity (Wcirc.form W) := by
  intro V es Xs
  rw [form_apply, form_apply]
  exact tsum_congr fun S => Lib.SUChart.derivForm_adSU (W.a S) (W.gauge S) V S es Xs

/-- Clause 3: `𝔣_1 = 0`. -/
theorem wcirc_form_one (W : LocalTerms N c Cj) : Wcirc.form W 1 = 0 := by
  funext es
  show ∑' S, derivForm (W.a S) S 1 es = 0
  have h : ∀ S, derivForm (W.a S) S 1 es = 0 := fun S => by
    rw [derivForm_one_eq_zero S (W.a S) (W.dep S) (W.smooth S) (W.gauge S)]
    rfl
  simp only [h, tsum_zero]

/-- The derivative forms are symmetric. -/
theorem derivForm_perm (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) {l : ℕ} (σ : Equiv.Perm (Fin l))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    derivForm (W.a S) S l (es ∘ σ) (Xs ∘ σ) = derivForm (W.a S) S l es Xs := by
  by_cases h : ∀ i, es i ∈ S
  · have h' : ∀ i, (es ∘ σ) i ∈ S := fun i => h (σ i)
    rw [Lib.Taylor.derivForm_apply_mem _ _ _ _ h', Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    have hcd : ContDiffAt ℝ (l : WithTop ℕ∞) (chart (W.a S) S 1) 0 :=
      (W.smooth S 1).of_le (by exact_mod_cast le_top)
    exact Lib.LatticeSym.iteratedFDeriv_comp_perm l _ _ hcd σ (fun i => Pi.single ⟨es i, h i⟩ (Xs i))
  · have h' : ¬ ∀ i, (es ∘ σ) i ∈ S := fun h' => h fun i => by
      simpa using h' (σ.symm i)
    rw [Lib.Taylor.derivForm_of_not_mem _ _ _ _ h', Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    rfl

theorem wcirc_symm (W : LocalTerms N c Cj) (l : ℕ) : (Wcirc.form W l).IsSymm := by
  intro σ es Xs
  rw [form_apply, form_apply]
  exact tsum_congr fun S => derivForm_perm W S σ es Xs

/-! ### Decay -/

theorem tupleDiam_le {l : ℕ} (S : Finset (Link ℤ)) (es : Fin l → Link ℤ) (h : ∀ i, es i ∈ S) :
    tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (l + 1) → Link ℤ) ≤ dOrigin S := by
  have h0 : ∀ i, pdist (es i).1 0 ≤ dOrigin S := fun i =>
    (Finset.le_sup (f := fun e : Link ℤ => pdist e.1 0) (h i)).trans (le_max_right _ _)
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  obtain ⟨s, t⟩ := st
  unfold ldist
  refine Fin.cases ?_ (fun i => ?_) s <;> refine Fin.cases ?_ (fun j => ?_) t
  · simp [pdist, CoordAbs.cabs]
  · simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Lib.LatticeSym.pdist_comm']
    exact h0 j
  · simp only [Fin.cons_zero, Fin.cons_succ]
    exact h0 i
  · simp only [Fin.cons_succ]
    refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (b := (es i, es j))
      (Finset.mem_product.2 ⟨h i, h j⟩)

/-- The weighted term: `exp((c/2) d(S)) ‖a_S‖_{C^l}` when every `e_i ∈ S`, else `0`. -/
@[expose] noncomputable def wt (W : LocalTerms N c Cj) (l : ℕ) (p : Finset (Link ℤ) × (Fin l → Link ℤ)) :
    ℝ :=
  if ∀ i, p.2 i ∈ p.1 then Real.exp (c / 2 * dOrigin p.1) * (cNorm (W.a p.1) p.1 l).toReal else 0

theorem wt_nonneg (W : LocalTerms N c Cj) (l : ℕ) : 0 ≤ wt W l := by
  intro p
  unfold wt
  split_ifs
  · positivity
  · exact le_rfl

theorem tsum_wt (W : LocalTerms N c Cj) (l : ℕ) (S : Finset (Link ℤ)) :
    Summable (fun es => wt W l (S, es)) ∧
      ∑' es, wt W l (S, es) = (S.card : ℝ) ^ l *
        (Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S l).toReal) := by
  classical
  set E := Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S l).toReal
  have hsupp : ∀ es ∉ Fintype.piFinset (fun _ : Fin l => S), wt W l (S, es) = 0 := by
    intro es hes
    have : ¬ ∀ i, es i ∈ S := fun h => hes (Fintype.mem_piFinset.2 h)
    simp only [wt, this, if_false]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  have : ∀ es ∈ Fintype.piFinset (fun _ : Fin l => S), wt W l (S, es) = E := by
    intro es hes
    have : ∀ i, es i ∈ S := Fintype.mem_piFinset.1 hes
    simp only [wt, this, implies_true, if_true, E]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem summable_wt (W : LocalTerms N c Cj) (l : ℕ) : Summable (wt W l) := by
  have hc : 0 < c / 2 := half_pos W.c_pos
  set K := 64 ^ l * ((4 * l).factorial : ℝ) * Real.exp (c / 2) / (c / 2) ^ (4 * l)
  refine (summable_prod_of_nonneg (wt_nonneg W l)).2 ⟨fun S => (tsum_wt W l S).1, ?_⟩
  have hs := (ENNReal.summable_toReal (Lib.OneStep.weighted_ne_top W l)).mul_left K
  refine Summable.of_nonneg_of_le (fun S => tsum_nonneg fun es => wt_nonneg W l _) (fun S => ?_) hs
  rw [(tsum_wt W l S).2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hcard := Lib.Graphs.card_pow_le_exp hc l S
  have hexp : Real.exp (c * dOrigin S) = Real.exp (c / 2 * dOrigin S) * Real.exp (c / 2 * dOrigin S) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S l).toReal := by positivity
  calc (S.card : ℝ) ^ l * (Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S l).toReal)
      ≤ (K * Real.exp (c / 2 * dOrigin S)) *
          (Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S l).toReal) :=
        mul_le_mul_of_nonneg_right hcard h0
    _ = K * (Real.exp (c * dOrigin S) * (cNorm (W.a S) S l).toReal) := by rw [hexp]; ring

theorem wcirc_decay (W : LocalTerms N c Cj) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ =>
      Real.exp (c / 2 * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (l + 1) → Link ℤ)) *
        ‖Wcirc.form W l es‖ := by
  have hsw := (summable_prod_of_nonneg (fun p => wt_nonneg W l p.swap)).1 (summable_wt W l).prod_symm
  refine Summable.of_nonneg_of_le (fun es => by positivity) (fun es => ?_) hsw.2
  have hn : ‖Wcirc.form W l es‖ ≤ ∑' S, ‖derivForm (W.a S) S l es‖ :=
    norm_tsum_le_tsum_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
      (f := fun S => derivForm (W.a S) S l es) (summable_norm_derivForm W l es)
  have hexp0 : 0 ≤ Real.exp (c / 2 *
      tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (l + 1) → Link ℤ)) := by positivity
  refine (mul_le_mul_of_nonneg_left hn hexp0).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun S => ?_) ((summable_norm_derivForm W l es).mul_left _)
    (hsw.1 es)
  show _ ≤ wt W l (S, es)
  unfold wt
  split_ifs with h
  · have h1 := tupleDiam_le S es h
    have h2 : ‖derivForm (W.a S) S l es‖ ≤ (cNorm (W.a S) S l).toReal :=
      (Lib.Torus.norm_derivForm_le _ _ _ _).trans (Lib.Taylor.norm_derivX_le W S 1 le_rfl)
    refine mul_le_mul (Real.exp_le_exp.2 ?_) h2 (by positivity) (by positivity)
    have : (tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (l + 1) → Link ℤ) : ℝ) ≤
        dOrigin S := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left this (half_pos W.c_pos).le
  · rw [Lib.Taylor.derivForm_of_not_mem _ _ _ _ h,
      norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ), mul_zero]

/-- Clause 1: the forms of `W°` are a density. -/
theorem wcirc_isDensity (W : LocalTerms N c Cj) : IsDensity (Wcirc.form W) :=
  fun l _ => ⟨wcirc_symm W l, c / 2, half_pos W.c_pos, wcirc_decay W l⟩

/-! ### `K_{W°}` is the cover form -/

theorem tl_shiftBy (x : Pt ℤ) (e : Link ℤ) : Lib.Misc.tl x (e.shiftBy x) = e := by
  simp [Lib.Misc.tl, Link.shiftBy]

/-- Clause 2: `densityForm (Wcirc.form W) = coverForm W.a 2`. -/
theorem wcirc_densityForm (W : LocalTerms N c Cj) :
    densityForm (Wcirc.form W) = coverForm W.a 2 (by norm_num) := by
  funext es
  rw [Lib.OneStep.coverForm_eq]
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
    (f := Lib.OneStep.sm W.a 2 es) (Lib.OneStep.summable_norm_sm W 2 (by norm_num) es)
  have hterm : ∀ t : Pt ℤ × Finset (Link ℤ),
      Lib.OneStep.sm W.a 2 es t = derivForm (W.a t.2) t.2 2 (fun i => (es i).shiftBy t.1) := by
    intro t
    have := Lib.OneStep.sm_eq W.a W.dep 2 (fun i => (es i).shiftBy t.1) t
    simp only [tl_shiftBy] at this
    exact this
  rw [hsm.tsum_prod' fun x => by
    simpa only [hterm] using summable_derivForm W 2 (fun i => (es i).shiftBy x)]
  unfold densityForm Wcirc.form
  exact tsum_congr fun x => tsum_congr fun S => (hterm (x, S)).symm

end YMFlow.M2.Proofs.FieldDensity
