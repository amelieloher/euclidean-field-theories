module

public import YMFlow.M2.Proofs.FieldDensity.Slice
public import YMFlow.Paper.Defs.S11
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M2.Proofs.FieldDensity.Log
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus02

/-!
# `W° ∘ exp` along finite slices (x.fielddensity, helper)

For links `e_i` and directions `X_i`, `t ↦ W°(exp(Σ_i t_i X_i at e_i)) = Σ_S a_S(exp(Σ_i t_i X_i at e_i))`. Near
`0` every term is `C^j` with the bound `‖D^m‖ ≤ K_m ‖a_S‖_{C^j}` (`Slice.lean`), and `Σ_S ‖a_S‖_{C^j}` converges,
so the series is `C^j` at `0` and is differentiated term by term (`Series.lean`). At `0` the derivative of
the term `S` in the unit directions is `derivForm a_S S l es Xs`: the slice is `chart a_S S 1` composed with a
linear map. These are the clauses on `W°` of `PartW` except the density, the conjugation invariance and
`𝔣_1 = 0`, `𝔣_2(∇φ, A) = 0`.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.FieldDensity

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The linear map `t ↦ ((Σ_i t_i X_i at e_i)_y)_{y ∈ S}`. -/
@[expose] noncomputable def lamS {k : ℕ} (S : Finset (Link ℤ)) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    (Fin k → ℝ) →L[ℝ] (S → Lie N) :=
  ContinuousLinearMap.pi fun y : S => ellMap es Xs y

/-- At `A = 0` the slice is the chart at the flat field composed with `lamS`. -/
theorem sliceFn_zero_eq {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hS : DependsOn f (S : Set (Link ℤ))) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    sliceFn f 0 es Xs = chart f S 1 ∘ lamS S es Xs := by
  funext t
  show f _ = f _
  apply hS
  intro y hy
  have hy' : y ∈ S := hy
  simp only [expMul, extendZero, dif_pos hy', expField, lamS, ContinuousLinearMap.pi_apply,
    ellMap_apply, zero_add, Pi.one_apply, mul_one]

theorem lamS_single {k : ℕ} (S : Finset (Link ℤ)) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (i : Fin k) :
    lamS S es Xs (Pi.single i 1) = fun y : S => atLink (es i) (Xs i) y := by
  funext y
  simp only [lamS, ContinuousLinearMap.pi_apply, ellMap_apply]
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The derivative at `0` of the slice of one term in the unit directions is the derivative form. -/
theorem iteratedFDeriv_slice_units {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hS : DependsOn f (S : Set (Link ℤ))) (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) {l : ℕ}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    iteratedFDeriv ℝ l (sliceFn f 0 es Xs) 0 (fun i => Pi.single i 1) = derivForm f S l es Xs := by
  classical
  have hc : ContDiffAt ℝ l (chart f S 1) (lamS S es Xs 0) := by
    rw [map_zero]
    exact (hf 1).of_le (by exact_mod_cast le_top)
  rw [sliceFn_zero_eq hS, Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt _ hc le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, lamS_single]
  by_cases h : ∀ i, es i ∈ S
  · rw [Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    congr 1
    funext i y
    simp only [atLink, Pi.single_apply, Subtype.ext_iff]
  · rw [Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [show (0 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) Xs = 0 from rfl]
    apply ContinuousMultilinearMap.map_coord_zero _ i₀
    funext y
    have : (y : Link ℤ) ≠ es i₀ := fun h => hi₀ (h ▸ y.2)
    simp [atLink, this]

/-- One term at a point `t₀` of the ball: smoothness and the bound of `Slice.slice_bound`. -/
theorem term_at (W : LocalTerms N c Cj) {m : ℕ} (hm1 : 1 ≤ m) {δ C : ℝ} (hC1 : 1 ≤ C)
    (hψ : PsiBound N m δ C) (hδ : PsiExp N δ) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N)
    {t0 : Fin k → ℝ} (ht0 : (∑ i, ‖Xs i‖) * ‖t0‖ < δ) (S : Finset (Link ℤ)) :
    ContDiffAt ℝ m (sliceFn (W.a S) 0 es Xs) t0 ∧
      ‖iteratedFDeriv ℝ m (sliceFn (W.a S) 0 es Xs) t0‖ ≤
        m.factorial * (m * (cNorm (W.a S) S m).toReal) * (C * ∑ i, ‖Xs i‖) ^ m := by
  set A : Field ℤ (Lie N) := 0 + ∑ i, t0 i • atLink (es i) (Xs i) with hAdef
  have hA : ∀ y ∈ S, ‖A y‖ < δ := by
    intro y _
    have h1 : A y = ellMap es Xs y t0 := by rw [ellMap_apply, hAdef, zero_add]
    rw [h1]
    calc ‖ellMap es Xs y t0‖ ≤ ‖ellMap es Xs y‖ * ‖t0‖ := (ellMap es Xs y).le_opNorm t0
      _ ≤ (∑ i, ‖Xs i‖) * ‖t0‖ := by gcongr; exact norm_ellMap_le es Xs y
      _ < δ := ht0
  obtain ⟨h1, h2⟩ := slice_bound (W.dep S) (W.smooth S) hm1 hC1 hψ hδ hA es Xs
  have hsh : (fun h => sliceFn (W.a S) 0 es Xs (t0 + h)) = sliceFn (W.a S) A es Xs :=
    funext fun h => sliceFn_shift _ _ es Xs t0 h
  have hsh' : sliceFn (W.a S) 0 es Xs = fun t => sliceFn (W.a S) A es Xs (t - t0) := by
    funext t
    rw [← hsh]
    simp
  refine ⟨?_, ?_⟩
  · rw [hsh']
    have h0 : ContDiffAt ℝ m (sliceFn (W.a S) A es Xs) (t0 - t0) := by rw [sub_self]; exact h1
    exact ContDiffAt.comp (g := sliceFn (W.a S) A es Xs) (f := fun t => t - t0) t0 h0
      (contDiffAt_id.sub contDiffAt_const)
  · have e := iteratedFDeriv_comp_add_left (f := sliceFn (W.a S) 0 es Xs) (𝕜 := ℝ) m t0 0
    rw [add_zero, hsh] at e
    rw [← e]
    refine h2.trans ?_
    gcongr
    calc ∑ i ∈ Finset.Icc 1 m, ‖derivX (W.a S) S (expField A) i‖
        ≤ ∑ _i ∈ Finset.Icc 1 m, (cNorm (W.a S) S m).toReal :=
          Finset.sum_le_sum fun i hi => Lib.Taylor.norm_derivX_le W S _ (Finset.mem_Icc.mp hi).2
      _ = m * (cNorm (W.a S) S m).toReal := by simp

/-- The value of a term is at most `‖a_S‖_{C^j}`. -/
theorem norm_slice_le (W : LocalTerms N c Cj) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N)
    (S : Finset (Link ℤ)) (j : ℕ) (t : Fin k → ℝ) :
    ‖sliceFn (W.a S) 0 es Xs t‖ ≤ (cNorm (W.a S) S j).toReal := by
  have h := Lib.Taylor.norm_derivX_le W S (expField (0 + ∑ i, t i • atLink (es i) (Xs i))) (Nat.zero_le j)
  rwa [derivX, norm_iteratedFDeriv_zero, Lib.OneStep.chart_zero'] at h

/-- The series of the slices: smooth at `0` to every order and differentiated term by term. -/
theorem wcirc_slice (W : LocalTerms N c Cj) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (j : ℕ) :
    ContDiffAt ℝ j (fun t => ∑' S, sliceFn (W.a S) 0 es Xs t) 0 ∧
      ∀ m ≤ j, iteratedFDeriv ℝ m (fun t => ∑' S, sliceFn (W.a S) 0 es Xs t) 0 =
        ∑' S, iteratedFDeriv ℝ m (sliceFn (W.a S) 0 es Xs) 0 ∧
        Summable fun S => iteratedFDeriv ℝ m (sliceFn (W.a S) 0 es Xs) 0 := by
  obtain ⟨δ1, hδ1, C, hC1, hb1⟩ := psiL_bound (N := N) (j + 1)
  obtain ⟨δ2, hδ2, he2⟩ := psiL_exp (N := N)
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hψ : PsiBound N (j + 1) δ C := fun b hb => hb1 b (lt_of_lt_of_le hb (min_le_left _ _))
  have hexp : PsiExp N δ := fun b x hb hx =>
    he2 b x (lt_of_lt_of_le hb (min_le_right _ _)) (lt_of_lt_of_le hx (min_le_right _ _))
  set ρ := ∑ i, ‖Xs i‖
  have hρ : 0 ≤ ρ := Finset.sum_nonneg fun i _ => norm_nonneg _
  set r := δ / (ρ + 1)
  have hr : 0 < r := div_pos hδ (by linarith)
  have hball : ∀ t ∈ Metric.ball (0 : Fin k → ℝ) r, ρ * ‖t‖ < δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    calc ρ * ‖t‖ ≤ (ρ + 1) * ‖t‖ := by gcongr; linarith
      _ < (ρ + 1) * r := by gcongr
      _ = δ := by simp only [r]; field_simp
  set u : ℕ → Finset (Link ℤ) → ℝ := fun m S =>
    (m.factorial * m * (C * ρ) ^ m + 1) * (cNorm (W.a S) S j).toReal
  have hu : ∀ m ≤ j, Summable (u m) := fun m _ => by
    have := (Lib.Graphs.summable_card_pow_mul W 0 j).mul_left (m.factorial * m * (C * ρ) ^ m + 1)
    simpa [u] using this
  have hK : ∀ m : ℕ, 0 ≤ (m.factorial : ℝ) * m * (C * ρ) ^ m := fun m => by
    have : 0 ≤ C * ρ := mul_nonneg (by linarith) hρ
    positivity
  have hf : ∀ S, ∀ t ∈ Metric.ball (0 : Fin k → ℝ) r, ContDiffAt ℝ j (sliceFn (W.a S) 0 es Xs) t :=
    fun S t ht => (term_at W (by omega) hC1 hψ hexp es Xs (hball t ht) S).1.of_le
      (by exact_mod_cast Nat.le_succ j)
  have hb : ∀ m ≤ j, ∀ S, ∀ t ∈ Metric.ball (0 : Fin k → ℝ) r,
      ‖iteratedFDeriv ℝ m (sliceFn (W.a S) 0 es Xs) t‖ ≤ u m S := by
    intro m hm S t ht
    have hc0 : 0 ≤ (cNorm (W.a S) S j).toReal := ENNReal.toReal_nonneg
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [norm_iteratedFDeriv_zero]
      simpa [u] using norm_slice_le W es Xs S j t
    · have h := (term_at W hm1 hC1 (hψ.mono (by omega)) hexp es Xs (hball t ht) S).2
      refine h.trans ?_
      have h1 := Lib.OneStep.cNorm_toReal_mono W S hm
      have h2 : (m.factorial : ℝ) * (m * (cNorm (W.a S) S m).toReal) * (C * ρ) ^ m ≤
          (m.factorial * m * (C * ρ) ^ m) * (cNorm (W.a S) S j).toReal := by
        have : (m.factorial : ℝ) * (m * (cNorm (W.a S) S m).toReal) * (C * ρ) ^ m =
            (m.factorial * m * (C * ρ) ^ m) * (cNorm (W.a S) S m).toReal := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (hK m)
      refine h2.trans ?_
      simp only [u]
      nlinarith
  have hs : IsOpen (Metric.ball (0 : Fin k → ℝ) r) := Metric.isOpen_ball
  have hs' : IsPreconnected (Metric.ball (0 : Fin k → ℝ) r) := (convex_ball 0 r).isPreconnected
  have h0 : (0 : Fin k → ℝ) ∈ Metric.ball (0 : Fin k → ℝ) r := Metric.mem_ball_self hr
  refine ⟨(Lib.Series.contDiffOn_tsum_local hs hs' h0 hf hu hb).contDiffAt (hs.mem_nhds h0), fun m hm => ?_⟩
  exact ⟨Lib.Series.iteratedFDeriv_tsum_local hs hs' h0 hf hu hb m hm 0 h0,
    .of_norm_bounded (hu m hm) fun S => hb m hm S 0 h0⟩

/-- Clause 5: `Σ_S a_S(U)` converges. -/
theorem summable_a' (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) : Summable fun S => W.a S U :=
  (Lib.OneStep.summable_a W U).of_norm

/-- Clause 7: the norms of the derivative forms are summable. -/
theorem summable_norm_derivForm (W : LocalTerms N c Cj) (l : ℕ) (es : Fin l → Link ℤ) :
    Summable fun S => ‖derivForm (W.a S) S l es‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun S => ?_)
    (by simpa using Lib.Graphs.summable_card_pow_mul W 0 l)
  exact (Lib.Torus.norm_derivForm_le _ _ _ _).trans (Lib.Taylor.norm_derivX_le W S 1 le_rfl)

/-- Clause 6: `A ↦ W°(exp A)` is smooth along the finite slices at `0`. -/
theorem wcirc_smoothSlices (W : LocalTerms N c Cj) (j : ℕ) :
    SmoothSlicesAt j (fun A => Wcirc W (expField A)) 0 :=
  fun _ es Xs => (wcirc_slice W es Xs j).1

/-- Clause 8: the forms `Wcirc.form` are the derivatives of `A ↦ W°(exp A)` at `0`. -/
theorem wcirc_form_eq (W : LocalTerms N c Cj) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Wcirc.form W l es Xs = dirDeriv (fun A => Wcirc W (expField A)) 0 es Xs := by
  obtain ⟨h, hsum⟩ := (wcirc_slice W es Xs l).2 l le_rfl
  have hsF := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (f := fun S => derivForm (W.a S) S l es) (summable_norm_derivForm W l es)
  have e1 : Wcirc.form W l es Xs = ∑' S, derivForm (W.a S) S l es Xs :=
    ContinuousMultilinearMap.tsum_eval hsF Xs
  have hfun : (fun t : Fin l → ℝ => Wcirc W (expField (0 + ∑ i, t i • atLink (es i) (Xs i)))) =
      fun t => ∑' S, sliceFn (W.a S) 0 es Xs t := rfl
  have e2 : dirDeriv (fun A => Wcirc W (expField A)) 0 es Xs =
      (∑' S, iteratedFDeriv ℝ l (sliceFn (W.a S) 0 es Xs) 0) (fun i => Pi.single i 1) := by
    unfold dirDeriv
    rw [hfun, h]
  rw [e1, e2, ContinuousMultilinearMap.tsum_eval hsum]
  refine tsum_congr fun S => ?_
  exact (iteratedFDeriv_slice_units (W.dep S) (W.smooth S) es Xs).symm

end YMFlow.M2.Proofs.FieldDensity
