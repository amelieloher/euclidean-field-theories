module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# YMFlow.Lib.Resolvent.Resolvent02

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Lp.Family`
- `YMFlow.M2.Proofs.GaussEquation.Kernel`
- `YMFlow.M2.Proofs.PertConv.Kern`
- `YMFlow.M1.Proofs.Hinv.Maps`
- `YMFlow.M1.Proofs.KForm.Scalar`
- `YMFlow.M1.Proofs.Legendre.Coercive`
- `YMFlow.M1.Proofs.Normal.Curl`
- `YMFlow.M1.Proofs.Scaling.Kernel`
- `YMFlow.M2.Proofs.CritCoeff.Calc.BD`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The family lemma**: uniform bounds of the derivatives of the orders `≤ n + 1` on an open set give a
`C^n` map into `ℓ∞` with the same bounds for the orders `≤ n`. -/
theorem famLp_contDiffOn (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → E → F) {s : Set E} {M : ℝ}, IsOpen s → 0 ≤ M →
    (∀ i, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (f i) s) →
    (∀ i, ∀ x ∈ s, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ M) →
    ContDiffOn ℝ (n : WithTop ℕ∞) (famLp f) s ∧
      ∀ x ∈ s, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (famLp f) x‖ ≤ M := by
  induction n with
  | zero =>
    intro F _ _ f s M hs hM hf hb
    have hval : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ M := fun i x hx => by
      simpa [norm_iteratedFDeriv_zero] using hb i x hx 0 (by omega)
    refine ⟨?_, fun x hx k hk => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hs x hx
      have hdiff : ∀ i, ∀ z ∈ Metric.ball x δ, DifferentiableAt ℝ (f i) z := fun i z hz =>
        ((hf i).differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds (hball hz))
      have hlip := fun y (hy : y ∈ Metric.ball x δ) => famLp_lip f hM hdiff
        (fun i z hz => hval i z (hball hz))
        (fun i z hz => by simpa [norm_iteratedFDeriv_one] using hb i z (hball hz) 1 le_rfl) hy
      refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
      refine ⟨min δ (ε / (M + 1)), lt_min hδ (by positivity), fun y hy => ?_⟩
      have hy1 : y ∈ Metric.ball x δ := lt_of_lt_of_le hy (min_le_left _ _)
      have hy2 : dist y x < ε / (M + 1) := lt_of_lt_of_le hy (min_le_right _ _)
      rw [dist_eq_norm] at hy2 ⊢
      calc ‖famLp f y - famLp f x‖ ≤ M * ‖y - x‖ := hlip y hy1
        _ ≤ (M + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
        _ < (M + 1) * (ε / (M + 1)) := by
            exact mul_lt_mul_of_pos_left hy2 (by positivity)
        _ = ε := by field_simp
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [norm_iteratedFDeriv_zero]
      exact norm_lpOf_le hM fun i => hval i x hx
  | succ n ih =>
    intro F _ _ f s M hs hM hf hb
    have hval : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ M := fun i x hx => by
      simpa [norm_iteratedFDeriv_zero] using hb i x hx 0 (by omega)
    set f' : ι → E → E →L[ℝ] F := fun i => fderiv ℝ (f i) with hf'def
    have hf' : ∀ i, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (f' i) s := fun i =>
      (hf i).fderiv_of_isOpen hs (by push_cast; exact le_rfl)
    have hb' : ∀ i, ∀ x ∈ s, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (f' i) x‖ ≤ M :=
      fun i x hx k hk => by
        rw [hf'def, norm_iteratedFDeriv_fderiv]
        exact hb i x hx (k + 1) (by omega)
    obtain ⟨hc', hbd'⟩ := ih f' hs hM hf' hb'
    set L : lp (fun _ : ι => E →L[ℝ] F) ∞ →L[ℝ] E →L[ℝ] lp (fun _ : ι => F) ∞ := lpEval with hL
    have hder : ∀ x ∈ s, HasFDerivAt (famLp f) (L (famLp f' x)) x := by
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hs x hx
      have hd2 : ∀ i, ∀ z ∈ Metric.ball x δ, ContDiffAt ℝ 2 (f i) z := fun i z hz =>
        ((hf i).contDiffAt (hs.mem_nhds (hball hz))).of_le (by push_cast; norm_cast; omega)
      have hM2 : ∀ i, ∀ z ∈ Metric.ball x δ, ‖iteratedFDeriv ℝ 2 (f i) z‖ ≤ M := fun i z hz =>
        hb i z (hball hz) 2 (by omega)
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine IsBigO.trans_isLittleO (g := fun h : E => ‖h‖ ^ 2) ?_
        (isLittleO_norm_pow_id one_lt_two)
      refine IsBigO.of_bound M ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
      have hxh : x + h ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        simpa using hh
      have hx' : x ∈ s := hx
      have hm1 : Memℓp (fun i => f i (x + h)) ∞ := memℓp_of_bound fun i => hval i _ (hball hxh)
      have hm2 : Memℓp (fun i => f i x) ∞ := memℓp_of_bound fun i => hval i x hx'
      have hm3 : Memℓp (fun i => f' i x) ∞ := memℓp_of_bound fun i => by
        simpa [norm_iteratedFDeriv_zero] using hb' i x hx' 0 (by omega)
      rw [famLp, famLp, lpOf_sub hm1 hm2, famLp, hL, lpEval_apply,
        lpOf_sub (hm1.sub hm2) (memℓp_eval _ h)]
      have hnorm : ‖(‖h‖ ^ 2 : ℝ)‖ = ‖h‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hnorm]
      refine norm_lpOf_le (by positivity) fun i => ?_
      have hT := taylor1_bound (hd2 i) (hM2 i) hxh
      rw [add_sub_cancel_left] at hT
      have hval' : (lpOf fun i => f' i x) i = f' i x := lpOf_apply hm3 i
      simp only [Pi.sub_apply, hval']
      exact hT
    refine ⟨?_, fun x hx k hk => ?_⟩
    · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (L.contDiff.comp_contDiffOn hc').congr fun x hx => (hder x hx).fderiv
    · rcases k with _ | k
      · rw [norm_iteratedFDeriv_zero]
        exact norm_lpOf_le hM fun i => hval i x hx
      · rw [← norm_iteratedFDeriv_fderiv]
        have heq : fderiv ℝ (famLp f) =ᶠ[𝓝 x] (L ∘ famLp f') := by
          filter_upwards [hs.mem_nhds hx] with z hz
          exact (hder z hz).fderiv
        rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
        have hca : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (famLp f') x :=
          hc'.contDiffAt (hs.mem_nhds hx)
        calc ‖iteratedFDeriv ℝ k (L ∘ famLp f') x‖
            ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (famLp f') x‖ :=
              L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast (by omega : k ≤ n))
          _ ≤ 1 * M := mul_le_mul norm_lpEval_le (hbd' x hx k (by omega)) (norm_nonneg _)
              zero_le_one
          _ = M := one_mul M

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c ν : ℝ} {Cj : ℕ → ℝ}

theorem enorm_hessTerm_le_GaussEquation (W : LocalTerms N c Cj) (e e' : Link ℤ)
    (a : Fin (Module.finrank ℝ (Lie N))) (t : LocalTerms.HessIdx e e') :
    ‖W.hessTerm e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) t‖ₑ ≤
      cNorm (W.a t.1.2) t.1.2 2 := by
  unfold LocalTerms.hessTerm
  set M := derivX (W.a t.1.2) t.1.2 1 2 with hM
  have h1 : ‖M ![Pi.single ⟨(e.1 - t.1.1, e.2), t.2.1⟩ (stdOrthonormalBasis ℝ (Lie N) a),
      Pi.single ⟨(e'.1 - t.1.1, e'.2), t.2.2⟩ (stdOrthonormalBasis ℝ (Lie N) a)]‖₊ ≤ ‖M‖₊ := by
    have := M.le_opNorm ![Pi.single ⟨(e.1 - t.1.1, e.2), t.2.1⟩ (stdOrthonormalBasis ℝ (Lie N) a),
      Pi.single ⟨(e'.1 - t.1.1, e'.2), t.2.2⟩ (stdOrthonormalBasis ℝ (Lie N) a)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single,
      (stdOrthonormalBasis ℝ (Lie N)).orthonormal.1 a, mul_one] at this
    exact this
  have h2 : (‖M‖₊ : ℝ≥0∞) ≤ supDeriv (W.a t.1.2) t.1.2 2 :=
    le_iSup (fun U => (‖derivX (W.a t.1.2) t.1.2 U 2‖₊ : ℝ≥0∞)) 1
  have h3 : supDeriv (W.a t.1.2) t.1.2 2 ≤ cNorm (W.a t.1.2) t.1.2 2 :=
    le_iSup₂ (f := fun i (_ : i ∈ Finset.range (2 + 1)) => supDeriv (W.a t.1.2) t.1.2 i) 2
      (by simp)
  rw [enorm_eq_nnnorm]
  exact (ENNReal.coe_le_coe.2 h1).trans (h2.trans h3)

theorem enorm_kernel_le_GaussEquation (W : LocalTerms N c Cj) (e e' : Link ℤ) :
    (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
      Module.finrank ℝ (Lie N) * ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2 := by
  have hd : ‖((Module.finrank ℝ (Lie N) : ℝ))⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [norm_inv, Real.norm_natCast]
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (Lie N)) with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  rw [← enorm_eq_nnnorm]
  unfold LocalTerms.kernel scalarPart
  rw [enorm_mul]
  refine (mul_le_of_le_one_left bot_le hd).trans ?_
  refine (enorm_sum_le _ _).trans ?_
  have : ∀ a : Fin (Module.finrank ℝ (Lie N)),
      ‖W.hessian e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a)‖ₑ ≤
        ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2 := fun a =>
    enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun t => YMFlow.Lib.Resolvent.enorm_hessTerm_le_GaussEquation W e e' a t)
  refine (Finset.sum_le_sum fun a _ => this a).trans ?_
  simp

theorem ldist_le_sdiam {e e' : Link ℤ} {x : Pt ℤ} {X : Finset (Link ℤ)}
    (h : (e.1 - x, e.2) ∈ X) (h' : (e'.1 - x, e'.2) ∈ X) : ldist e e' ≤ sdiam X := by
  have := Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2)
    (b := ((e.1 - x, e.2), (e'.1 - x, e'.2))) (Finset.mem_product.2 ⟨h, h'⟩)
  refine le_of_eq_of_le ?_ this
  simp only [ldist, pdist]
  congr 1
  funext i
  simp

theorem card_ind_le {α : Type} (φ : α → Link ℤ) (hφ : Function.Injective φ)
    (X : Finset (Link ℤ)) :
    ∑' a, (if φ a ∈ X then (1 : ℝ≥0∞) else 0) ≤ X.card := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective hφ (fun y => if y ∈ X then (1 : ℝ≥0∞) else 0)).trans ?_
  rw [tsum_eq_sum (s := X) (fun y hy => if_neg hy)]
  rw [Finset.sum_congr rfl fun y hy => if_pos hy]
  simp

theorem row_le_GaussEquation (W : LocalTerms N c Cj) (hν : 0 ≤ ν) (e : Link ℤ) :
    ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
      Module.finrank ℝ (Lie N) * ∑' X : Finset (Link ℤ), (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (ν * sdiam X)) * cNorm (W.a X) X 2)) := by
  classical
  set E : Finset (Link ℤ) → ℝ≥0∞ := fun X => ENNReal.ofReal (Real.exp (ν * sdiam X)) * cNorm (W.a X) X 2
  set ia : Pt ℤ × Finset (Link ℤ) → ℝ≥0∞ := fun t => if (e.1 - t.1, e.2) ∈ t.2 then 1 else 0
  set ib : Link ℤ → Pt ℤ × Finset (Link ℤ) → ℝ≥0∞ := fun e' t =>
    if (e'.1 - t.1, e'.2) ∈ t.2 then 1 else 0
  have step1 : ∀ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
      Module.finrank ℝ (Lie N) * ∑' t : Pt ℤ × Finset (Link ℤ), ia t * ib e' t * E t.2 := by
    intro e'
    calc ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞)
        ≤ ENNReal.ofReal (Real.exp (ν * ldist e e')) * (Module.finrank ℝ (Lie N) *
            ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2) := by
          gcongr; exact YMFlow.Lib.Resolvent.enorm_kernel_le_GaussEquation W e e'
      _ = Module.finrank ℝ (Lie N) * ∑' t : LocalTerms.HessIdx e e',
            ENNReal.ofReal (Real.exp (ν * ldist e e')) * cNorm (W.a t.1.2) t.1.2 2 := by
          rw [mul_left_comm, ENNReal.tsum_mul_left]
      _ ≤ _ := by
          gcongr
          have hs := tsum_subtype {t : Pt ℤ × Finset (Link ℤ) | (e.1 - t.1, e.2) ∈ t.2 ∧
            (e'.1 - t.1, e'.2) ∈ t.2} (fun t => ENNReal.ofReal (Real.exp (ν * ldist e e')) *
              cNorm (W.a t.2) t.2 2)
          refine le_of_eq_of_le hs (ENNReal.tsum_le_tsum fun t => ?_)
          simp only [Set.indicator_apply, Set.mem_setOf_eq, ia, ib, E]
          by_cases h1 : (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2
          · rw [if_pos h1, if_pos h1.1, if_pos h1.2, one_mul, one_mul]
            gcongr
            exact_mod_cast ldist_le_sdiam h1.1 h1.2
          · rw [if_neg h1]; exact bot_le
  refine (ENNReal.tsum_le_tsum step1).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [ENNReal.tsum_comm]
  have step2 : ∀ t : Pt ℤ × Finset (Link ℤ), ∑' e', ia t * ib e' t * E t.2 ≤
      ia t * ((t.2.card : ℝ≥0∞) * E t.2) := by
    intro t
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, mul_assoc]
    gcongr
    exact card_ind_le (fun e' : Link ℤ => (e'.1 - t.1, e'.2))
      (fun a b hab => by
        simp only [Prod.mk.injEq, sub_left_inj] at hab
        exact Prod.ext hab.1 hab.2) t.2
  refine (ENNReal.tsum_le_tsum step2).trans ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun X => ?_
  show ∑' x : Pt ℤ, ia (x, X) * ((X.card : ℝ≥0∞) * E X) ≤ _
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact card_ind_le (fun x : Pt ℤ => (e.1 - x, e.2))
    (fun a b hab => by simpa using hab) X

theorem card_exp_le (hc : 0 < c) (X : Finset (Link ℤ)) :
    (X.card : ℝ) ^ 2 * Real.exp (c / 2 * sdiam X) ≤
      16 * (1 + 32 / c) ^ 8 * Real.exp (c * dOrigin X) := by
  set d : ℝ := (dOrigin X : ℝ) with hd_def
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hcard : (X.card : ℝ) ≤ 4 * (2 * d + 1) ^ 4 := by rw [hd_def]; exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin X
  have hs : (sdiam X : ℝ) ≤ d := by
    rw [hd_def]; exact_mod_cast (le_max_left (sdiam X) _ : sdiam X ≤ dOrigin X)
  have h1 : 2 * d + 1 ≤ (1 + 32 / c) * (c / 16 * d + 1) := by
    have e1 : (1 + 32 / c) * (c / 16 * d + 1) = 1 + 2 * d + c / 16 * d + 32 / c := by
      field_simp; ring
    rw [e1]
    have : 0 ≤ c / 16 * d := by positivity
    have : 0 ≤ 32 / c := by positivity
    linarith
  have h2 : c / 16 * d + 1 ≤ Real.exp (c / 16 * d) := Real.add_one_le_exp _
  have h3 : (2 * d + 1) ^ 8 ≤ (1 + 32 / c) ^ 8 * Real.exp (c / 2 * d) := by
    calc (2 * d + 1) ^ 8 ≤ ((1 + 32 / c) * Real.exp (c / 16 * d)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (h1.trans (by gcongr)) 8
      _ = (1 + 32 / c) ^ 8 * Real.exp (c / 2 * d) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  calc (X.card : ℝ) ^ 2 * Real.exp (c / 2 * sdiam X)
      ≤ (4 * (2 * d + 1) ^ 4) ^ 2 * Real.exp (c / 2 * d) := by gcongr
    _ = 16 * (2 * d + 1) ^ 8 * Real.exp (c / 2 * d) := by ring
    _ ≤ 16 * ((1 + 32 / c) ^ 8 * Real.exp (c / 2 * d)) * Real.exp (c / 2 * d) := by gcongr
    _ = 16 * (1 + 32 / c) ^ 8 * Real.exp (c * d) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
open YMFlow

/-- A nonnegative real family with a finite sum in `ℝ≥0∞`. -/
theorem real_sum_le {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∑' i, ENNReal.ofReal (f i) ≤ B) : Summable f ∧ ∑' i, f i ≤ B.toReal := by
  have hs : Summable f := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top hB h)
    exact this.congr fun i => ENNReal.toReal_ofReal (hf i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hf), ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact ENNReal.toReal_mono hB h

/-- `T(c) = Σ_x e^{-c|x|}` as a real number. -/
def Treal (c : ℝ) : ℝ := (4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(c * (pdist x 0 : ℝ))))).toReal

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
variable {N : ℕ} {L : ℕ+}

/-- The permutation of the links induced by a symmetry. -/
def linkEquiv (Θ : Sym (Torus L)) : Link (Torus L) ≃ Link (Torus L) :=
  Equiv.ofBijective (fun e => (Θ.applyLink e).1)
    (Finite.injective_iff_bijective.mp (YMFlow.Lib.Graphs.applyLink_fst_injective Θ))

theorem linkEquiv_apply (Θ : Sym (Torus L)) (e : Link (Torus L)) :
    linkEquiv Θ e = (Θ.applyLink e).1 := rfl

/-- The one-link map of `Θ.pull`: identity if the orientation is kept, inversion otherwise. -/
def pullTau (Θ : Sym (Torus L)) (e : Link (Torus L)) (v : SU N) : SU N :=
  if (Θ.applyLink e).2 then v else v⁻¹

theorem pull_eq (Θ : Sym (Torus L)) (U : Field (Torus L) (SU N)) :
    Θ.pull U = fun e => pullTau Θ e (U (linkEquiv Θ e)) := rfl

theorem pull_injective (Θ : Sym (Torus L)) :
    Function.Injective (Θ.pull : Field (Torus L) (SU N) → Field (Torus L) (SU N)) := by
  intro U V h
  funext e'
  obtain ⟨e, rfl⟩ := (linkEquiv Θ).surjective e'
  have := congrFun h e
  simp only [pull_eq, pullTau] at this
  split_ifs at this
  · exact this
  · exact inv_injective this

theorem continuous_pull (Θ : Sym (Torus L)) :
    Continuous (Θ.pull : Field (Torus L) (SU N) → Field (Torus L) (SU N)) := by
  refine continuous_pi fun e => ?_
  simp only [pull_eq, pullTau]
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply _).inv

theorem measurable_pull (Θ : Sym (Torus L)) :
    Measurable (Θ.pull : Field (Torus L) (SU N) → Field (Torus L) (SU N)) :=
  (continuous_pull Θ).measurable

theorem pullTau_measurable (Θ : Sym (Torus L)) (e : Link (Torus L)) :
    Measurable (pullTau Θ e : SU N → SU N) := by
  unfold pullTau
  split_ifs <;> fun_prop

/-- The map `ζ ↦ ζ'` of the proof of Statement 2.15(b), for a fixed coarse field `X`. -/
def cSym (Θ : Sym (Torus L)) (X ζ : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if (Θ.applyLink e).2 then ζ (linkEquiv Θ e) else
    (X (linkEquiv Θ e))⁻¹ * (ζ (linkEquiv Θ e))⁻¹ * ((X (linkEquiv Θ e))⁻¹)⁻¹

theorem pull_mul (Θ : Sym (Torus L)) (X ζ : Field (Torus L) (SU N)) :
    Θ.pull (ζ * X) = cSym Θ X ζ * Θ.pull X := by
  funext e
  simp only [pull_eq, pullTau, cSym, Pi.mul_apply]
  split_ifs
  · rfl
  · group

theorem measurable_cSym (Θ : Sym (Torus L)) :
    Measurable (Function.uncurry (cSym Θ : Field (Torus L) (SU N) → _ → _)) := by
  refine measurable_pi_lambda _ fun e => ?_
  simp only [Function.uncurry, cSym]
  by_cases h : (Θ.applyLink e).2 <;> simp only [h, if_true, Bool.false_eq_true, if_false]
  · exact (measurable_pi_apply _).comp measurable_snd
  · fun_prop

theorem cSym_map (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (γ : ℝ) (Θ : Sym (Torus L)) (X : Field (Torus L) (SU N)) :
    (noiseField N L γ).map (cSym Θ X) = noiseField N L γ := by
  haveI := isProbabilityMeasure_noiseLaw (N := N) γ
  refine pi_perm_map (noiseLaw N γ) (linkEquiv Θ) (fun e v => if (Θ.applyLink e).2 then v else
    (X (linkEquiv Θ e))⁻¹ * v⁻¹ * ((X (linkEquiv Θ e))⁻¹)⁻¹) (fun e => ?_) (fun e => ?_)
  · by_cases h : (Θ.applyLink e).2 <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · exact measurable_id
    · fun_prop
  · by_cases h : (Θ.applyLink e).2 <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · exact Measure.map_id
    · exact noiseLaw_map_good ((good_conj hl hr (X (linkEquiv Θ e))⁻¹).comp (good_inv hi)) γ

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

variable {N : ℕ}

/-- The scalar part of the form `F` of degree two. -/
def diagK_KForm (F : Form N 2) : Kern := fun e e' =>
  (Module.finrank ℝ (Lie N) : ℝ)⁻¹ *
    ∑ a, F ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]

theorem diagK_eq_scalarPart (F : Form N 2) (h : Link ℤ → Link ℤ → Lie N → Lie N → ℝ)
    (hh : ∀ e e' X Y, h e e' X Y = F ![e, e'] ![X, Y]) : scalarPart h = YMFlow.Lib.Resolvent.diagK_KForm F := by
  funext e e'
  simp only [scalarPart, YMFlow.Lib.Resolvent.diagK_KForm, hh]

/-- The bilinear form of a form of degree two at a pair of links. -/
def bilin (F : Form N 2) (e e' : Link ℤ) : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => F ![e, e'] ![X, Y])
    (fun X X' Y => by
      have := (F ![e, e']).map_update_add ![0, Y] 0 X X'
      rw [YMFlow.Lib.Misc.update_zero_vec, YMFlow.Lib.Misc.update_zero_vec, YMFlow.Lib.Misc.update_zero_vec] at this
      exact this)
    (fun r X Y => by
      have := (F ![e, e']).map_update_smul ![0, Y] 0 r X
      rw [YMFlow.Lib.Misc.update_zero_vec, YMFlow.Lib.Misc.update_zero_vec] at this
      exact this)
    (fun X Y Y' => by
      have := (F ![e, e']).map_update_add ![X, 0] 1 Y Y'
      rw [YMFlow.Lib.Misc.update_one_vec, YMFlow.Lib.Misc.update_one_vec, YMFlow.Lib.Misc.update_one_vec] at this
      exact this)
    (fun r X Y => by
      have := (F ![e, e']).map_update_smul ![X, 0] 1 r Y
      rw [YMFlow.Lib.Misc.update_one_vec, YMFlow.Lib.Misc.update_one_vec] at this
      exact this)

theorem bilin_apply (F : Form N 2) (e e' : Link ℤ) (X Y : Lie N) :
    bilin F e e' X Y = F ![e, e'] ![X, Y] := rfl

theorem diagK_const (F : Form N 2) (e e' : Link ℤ) (c : ℝ)
    (h : ∀ X Y, F ![e, e'] ![X, Y] = c * inner ℝ X Y) :
    ∀ X Y, F ![e, e'] ![X, Y] = YMFlow.Lib.Resolvent.diagK_KForm F e e' * inner ℝ X Y := by
  intro X Y
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · have hs : Subsingleton (Lie N) := Module.finrank_zero_iff.1 h0
    rw [Subsingleton.elim X 0]
    simp only [inner_zero_left, mul_zero]
    exact (F ![e, e']).map_coord_zero (m := ![0, Y]) 0 rfl
  · have hd : YMFlow.Lib.Resolvent.diagK_KForm F e e' = c := by
      simp only [YMFlow.Lib.Resolvent.diagK_KForm, h]
      have : ∀ a, inner ℝ (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) = (1 : ℝ) := by
        intro a
        simp
      simp only [this, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (Module.finrank ℝ (Lie N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      field_simp
    rw [hd, h]

/-- A form of degree two whose coefficients are invariant under conjugation is `diagK F ⟨·,·⟩`
(Statement 2.10, clause 2). -/
theorem form_eq_diagK (hC : _root_.YMFlow.Commutant.Stmt N) (F : Form N 2) (e e' : Link ℤ)
    (hconj : ∀ (V : SU N) (X Y : Lie N), F ![e, e'] ![adSU V X, adSU V Y] = F ![e, e'] ![X, Y]) :
    ∀ X Y, F ![e, e'] ![X, Y] = YMFlow.Lib.Resolvent.diagK_KForm F e e' * inner ℝ X Y := by
  obtain ⟨c, hc⟩ := hC.2.1 (bilin F e e') (fun V X Y => hconj V X Y)
  exact diagK_const F e e' c hc

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix Filter Topology
open scoped ComplexConjugate
open YMFlow

theorem plaq_mem_plaqAround (S : Finset (Link ℤ)) (p : Plaq ℤ) (k : Fin 4)
    (h : p.links k ∈ S) : p ∈ plaqAround S := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  unfold plaqAround
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨⟨Plaq.links (x, ⟨(i, j), hij⟩) k, h, ?_⟩, ⟨k, h⟩⟩
  rw [Finset.mem_image]
  fin_cases k
  · exact ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(1, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(2, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩

theorem curl_eq_zero_of_not_mem (A : Link ℤ →₀ ℝ) (p : Plaq ℤ) (h : p ∉ plaqAround A.support) :
    curl (⇑A) p = 0 := by
  have hk : ∀ k, A (p.links k) = 0 := fun k => by
    by_contra hne
    exact h (plaq_mem_plaqAround _ p k (Finsupp.mem_support_iff.2 hne))
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  unfold curl
  rw [h0, h1, h2, h3]
  ring

theorem sum_curl_le_curlSq (A : Link ℤ →₀ ℝ) (F : Finset (Plaq ℤ)) :
    ∑ p ∈ F, curl (⇑A) p ^ 2 ≤ curlSq A := by
  classical
  unfold curlSq
  calc ∑ p ∈ F, curl (⇑A) p ^ 2 = ∑ p ∈ F.filter (· ∈ plaqAround A.support), curl (⇑A) p ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ plaqAround A.support
        · simp [hp]
        · simp [hp, curl_eq_zero_of_not_mem A p hp]
    _ ≤ ∑ p ∈ plaqAround A.support, curl (⇑A) p ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          (fun _ _ _ => sq_nonneg _)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow

/-- The pulled real field `A^σ(e) = s_e A(σ e)`. -/
def pullR (σ : PointSym) (A : Link ℤ → ℝ) : Link ℤ → ℝ := fun e => YMFlow.Lib.LatticeSym.sg σ e * A (YMFlow.Lib.LatticeSym.linkMap σ e)

/-- The sum of `A` around the plaquette with corner `x` in the directions `i`, `j` (any order). -/
def curlg (A : Link ℤ → ℝ) (x : Pt ℤ) (i j : Dir) : ℝ :=
  A (x, i) + A (x + unit i, j) - A (x + unit j, i) - A (x, j)

theorem curl_eq_curlg (A : Link ℤ → ℝ) (p : Plaq ℤ) : curl A p = curlg A p.1 p.2.1.1 p.2.1.2 := rfl

theorem curlg_swap (A : Link ℤ → ℝ) (x : Pt ℤ) (i j : Dir) : curlg A x j i = - curlg A x i j := by
  simp only [curlg]; ring

/-- The vector subtracted from the image of a base point when the link is reversed. -/
def fl (σ : PointSym) (k : Dir) : Pt ℤ := if σ.2 k then unit k else 0

/-- The base point of the image of the plaquette `(x; i, j)`. -/
def ub (σ : PointSym) (x : Pt ℤ) (i j : Dir) : Pt ℤ := YMFlow.Lib.LatticeSym.ap σ x - fl σ (σ.1 i) - fl σ (σ.1 j)

theorem lk_eq (σ : PointSym) (y : Pt ℤ) (k : Dir) : YMFlow.Lib.LatticeSym.linkMap σ (y, k) = (YMFlow.Lib.LatticeSym.ap σ y - fl σ (σ.1 k), σ.1 k) := by
  rw [YMFlow.Lib.LatticeSym.lk_def]
  unfold fl
  split_ifs <;> simp

theorem curlg_pull (σ : PointSym) (A : Link ℤ → ℝ) (x : Pt ℤ) (i j : Dir) :
    curlg (pullR σ A) x i j = (if σ.2 (σ.1 i) then -1 else 1) * (if σ.2 (σ.1 j) then -1 else 1) *
      curlg A (ub σ x i j) (σ.1 i) (σ.1 j) := by
  simp only [curlg, pullR, lk_eq, YMFlow.Lib.LatticeSym.sg_def, ub, YMFlow.Lib.LatticeSym.ap_add, YMFlow.Lib.LatticeSym.ap_unit]
  unfold fl
  by_cases h1 : σ.2 (σ.1 i) = true <;> by_cases h2 : σ.2 (σ.1 j) = true <;>
    simp only [h1, h2, if_true, if_false, Bool.false_eq_true, neg_smul, one_smul, sub_zero] <;>
    ring_nf

/-- The image of a plaquette (sorting the two directions). -/
def pm (σ : PointSym) (p : Plaq ℤ) : Plaq ℤ :=
  if h : σ.1 p.2.1.1 < σ.1 p.2.1.2 then
    (ub σ p.1 p.2.1.1 p.2.1.2, ⟨(σ.1 p.2.1.1, σ.1 p.2.1.2), h⟩)
  else
    (ub σ p.1 p.2.1.1 p.2.1.2, ⟨(σ.1 p.2.1.2, σ.1 p.2.1.1),
      lt_of_le_of_ne (not_lt.1 h) (σ.1.injective.ne p.2.2.ne')⟩)

/-- The sign. -/
def eps (σ : PointSym) (p : Plaq ℤ) : ℝ :=
  (if σ.2 (σ.1 p.2.1.1) then -1 else 1) * (if σ.2 (σ.1 p.2.1.2) then -1 else 1) *
    (if σ.1 p.2.1.1 < σ.1 p.2.1.2 then 1 else -1)

theorem eps_sq (σ : PointSym) (p : Plaq ℤ) : eps σ p * eps σ p = 1 := by
  unfold eps
  split_ifs <;> norm_num

theorem curl_pull (σ : PointSym) (A : Link ℤ → ℝ) (p : Plaq ℤ) :
    curl (pullR σ A) p = eps σ p * curl A (pm σ p) := by
  rw [curl_eq_curlg, curl_eq_curlg, curlg_pull]
  unfold eps pm
  by_cases h : σ.1 p.2.1.1 < σ.1 p.2.1.2
  · simp only [h, dif_pos, if_true, mul_one]
  · simp only [h, dif_neg, if_false, not_false_eq_true]
    rw [curlg_swap A _ (σ.1 p.2.1.1)]
    ring

theorem pm_fst (σ : PointSym) (p : Plaq ℤ) : (pm σ p).1 = ub σ p.1 p.2.1.1 p.2.1.2 := by
  unfold pm; split_ifs <;> rfl

theorem pm_snd_of_lt (σ : PointSym) (p : Plaq ℤ) (h : σ.1 p.2.1.1 < σ.1 p.2.1.2) :
    (pm σ p).2.1 = (σ.1 p.2.1.1, σ.1 p.2.1.2) := by
  unfold pm; rw [dif_pos h]

theorem pm_snd_of_not_lt (σ : PointSym) (p : Plaq ℤ) (h : ¬ σ.1 p.2.1.1 < σ.1 p.2.1.2) :
    (pm σ p).2.1 = (σ.1 p.2.1.2, σ.1 p.2.1.1) := by
  unfold pm; rw [dif_neg h]

theorem ub_swap (σ : PointSym) (x : Pt ℤ) (i j : Dir) : ub σ x j i = ub σ x i j := by
  unfold ub; abel

theorem ap_fl (σ : PointSym) (i : Dir) :
    YMFlow.Lib.LatticeSym.ap (inversePointSym σ) (fl σ (σ.1 i)) = - fl (inversePointSym σ) i := by
  unfold fl
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, inversePointSym, YMFlow.Lib.LatticeSym.ap_unit, Equiv.symm_apply_apply]
    simp
  · have h' : ¬ (inversePointSym σ).2 i = true := by simpa [inversePointSym] using h
    simp [h, h', YMFlow.Lib.LatticeSym.ap_zero']

theorem ub_inv (σ : PointSym) (x : Pt ℤ) (i j : Dir) :
    ub (inversePointSym σ) (ub σ x i j) (σ.1 i) (σ.1 j) = x := by
  unfold ub
  simp only [YMFlow.Lib.LatticeSym.ap_sub, YMFlow.Lib.LatticeSym.ap_ap_inv, ap_fl]
  have h1 : (inversePointSym σ).1 (σ.1 i) = i := by simp [inversePointSym]
  have h2 : (inversePointSym σ).1 (σ.1 j) = j := by simp [inversePointSym]
  rw [h1, h2]
  abel

theorem pm_inv_pm (σ : PointSym) (p : Plaq ℤ) : pm (inversePointSym σ) (pm σ p) = p := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have e1 : ∀ a : Dir, (inversePointSym σ).1 (σ.1 a) = a := fun a => by simp [inversePointSym]
  by_cases h : σ.1 i < σ.1 j
  · have hs := pm_snd_of_lt σ (x, ⟨(i, j), hij⟩) h
    have hf := pm_fst σ (x, ⟨(i, j), hij⟩)
    have hl : (inversePointSym σ).1 (pm σ (x, ⟨(i, j), hij⟩)).2.1.1 <
        (inversePointSym σ).1 (pm σ (x, ⟨(i, j), hij⟩)).2.1.2 := by
      rw [hs]; simp only [e1]; exact hij
    have hs2 := pm_snd_of_lt (inversePointSym σ) _ hl
    have hf2 := pm_fst (inversePointSym σ) (pm σ (x, ⟨(i, j), hij⟩))
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [hf2, hf, hs]
      exact ub_inv σ x i j
    · rw [hs2, hs]; simp only [e1]
  · have hs := pm_snd_of_not_lt σ (x, ⟨(i, j), hij⟩) h
    have hf := pm_fst σ (x, ⟨(i, j), hij⟩)
    have hl : ¬ (inversePointSym σ).1 (pm σ (x, ⟨(i, j), hij⟩)).2.1.1 <
        (inversePointSym σ).1 (pm σ (x, ⟨(i, j), hij⟩)).2.1.2 := by
      rw [hs]; simp only [e1]; exact not_lt.2 hij.le
    have hs2 := pm_snd_of_not_lt (inversePointSym σ) _ hl
    have hf2 := pm_fst (inversePointSym σ) (pm σ (x, ⟨(i, j), hij⟩))
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [hf2, hf, hs]
      simp only
      rw [← ub_swap σ x i j]
      exact ub_inv σ x j i
    · rw [hs2, hs]; simp only [e1]

/-- The bijection of the plaquettes of `ℤ⁴` induced by a point symmetry. -/
def pmEquiv (σ : PointSym) : Plaq ℤ ≃ Plaq ℤ where
  toFun := pm σ
  invFun := pm (inversePointSym σ)
  left_inv p := pm_inv_pm σ p
  right_inv p := by
    have := pm_inv_pm (inversePointSym σ) p
    rwa [YMFlow.Lib.LatticeSym.inv_inv_PS] at this

theorem pullR_unitField (σ : PointSym) (e : Link ℤ) :
    pullR σ (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) = fun f => YMFlow.Lib.LatticeSym.sg σ e * unitField e f := by
  funext f
  simp only [pullR, unitField_apply]
  by_cases h : f = e
  · subst h; simp
  · have : YMFlow.Lib.LatticeSym.linkMap σ f ≠ YMFlow.Lib.LatticeSym.linkMap σ e := fun h' => h (YMFlow.Lib.LatticeSym.lk_injective σ h')
    simp [h, this]

theorem curl_smul_field (r : ℝ) (A : Link ℤ → ℝ) (p : Plaq ℤ) :
    curl (fun f => r * A f) p = r * curl A p := by
  simp only [curl]; ring

theorem curl_unit_pm (σ : PointSym) (e : Link ℤ) (p : Plaq ℤ) :
    curl (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) (pm σ p) = eps σ p * YMFlow.Lib.LatticeSym.sg σ e * curl (unitField e) p := by
  have h := curl_pull σ (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) p
  rw [pullR_unitField, curl_smul_field] at h
  have h2 := eps_sq σ p
  calc curl (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) (pm σ p)
      = (eps σ p * eps σ p) * curl (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) (pm σ p) := by rw [h2, one_mul]
    _ = eps σ p * (eps σ p * curl (unitField (YMFlow.Lib.LatticeSym.linkMap σ e)) (pm σ p)) := by ring
    _ = _ := by rw [← h]; ring

theorem curlKern_symInv (σ : PointSym) : Kern.pull σ curlKern = curlKern := by
  funext e e'
  show YMFlow.Lib.LatticeSym.sg σ e * YMFlow.Lib.LatticeSym.sg σ e' * curlKern (YMFlow.Lib.LatticeSym.linkMap σ e) (YMFlow.Lib.LatticeSym.linkMap σ e') = curlKern e e'
  rw [curlKern_eq_tsum (YMFlow.Lib.LatticeSym.linkMap σ e) (YMFlow.Lib.LatticeSym.linkMap σ e'), curlKern_eq_tsum e e', ← (pmEquiv σ).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  show _ = curl (unitField e) p * curl (unitField e') p
  rw [show (pmEquiv σ) p = pm σ p from rfl, curl_unit_pm, curl_unit_pm]
  have h1 := eps_sq σ p
  have h2 := YMFlow.Lib.LatticeSym.sg_sq σ e
  have h3 := YMFlow.Lib.LatticeSym.sg_sq σ e'
  calc YMFlow.Lib.LatticeSym.sg σ e * YMFlow.Lib.LatticeSym.sg σ e' * (eps σ p * YMFlow.Lib.LatticeSym.sg σ e * curl (unitField e) p * (eps σ p * YMFlow.Lib.LatticeSym.sg σ e' * curl (unitField e') p))
      = (eps σ p * eps σ p) * (YMFlow.Lib.LatticeSym.sg σ e * YMFlow.Lib.LatticeSym.sg σ e) * (YMFlow.Lib.LatticeSym.sg σ e' * YMFlow.Lib.LatticeSym.sg σ e') *
          (curl (unitField e) p * curl (unitField e') p) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
open YMFlow

/-- The weight `exp(ν max(0, |f| - |e|))`. -/
def wt (ν : ℝ) (e f : Link ℤ) : ℝ :=
  Real.exp (ν * max 0 ((pdist f.1 0 : ℝ) - pdist e.1 0))

/-- `Σ_f |K(e,f)| wt ν e f`. -/
def kw (ν : ℝ) (K : Kern) (e : Link ℤ) : ℝ≥0∞ :=
  ∑' f, ENNReal.ofReal (|K e f| * wt ν e f)

theorem wt_pos (ν : ℝ) (e f : Link ℤ) : 0 < wt ν e f := Real.exp_pos _

theorem wt_le_mul {ν : ℝ} (hν : 0 ≤ ν) (e g f : Link ℤ) : wt ν e f ≤ wt ν e g * wt ν g f := by
  unfold wt
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν)
  refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
  have h1 := le_max_right (0 : ℝ) ((pdist g.1 0 : ℝ) - pdist e.1 0)
  have h2 := le_max_right (0 : ℝ) ((pdist f.1 0 : ℝ) - pdist g.1 0)
  linarith

theorem ofReal_abs_tsum_le {α : Type} (a : α → ℝ) :
    ENNReal.ofReal |∑' x, a x| ≤ ∑' x, ENNReal.ofReal |a x| := by
  by_cases h : Summable a
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.abs]
    exact ENNReal.ofReal_le_ofReal (by simpa using norm_tsum_le_tsum_norm h.norm)
  · rw [tsum_eq_zero_of_not_summable h]; simp

theorem kw_comp {ν : ℝ} (hν : 0 ≤ ν) (K K' : Kern) (Q : ℝ≥0∞) (hQ : ∀ g, kw ν K' g ≤ Q)
    (e : Link ℤ) : kw ν (K.comp K') e ≤ kw ν K e * Q := by
  unfold kw at *
  calc ∑' f, ENNReal.ofReal (|(K.comp K') e f| * wt ν e f)
      ≤ ∑' f, ∑' g, ENNReal.ofReal (|K e g| * wt ν e g) *
          ENNReal.ofReal (|K' g f| * wt ν g f) := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
        calc ENNReal.ofReal |(K.comp K') e f| * ENNReal.ofReal (wt ν e f)
            ≤ (∑' g, ENNReal.ofReal |K e g * K' g f|) * ENNReal.ofReal (wt ν e f) :=
              mul_le_mul_left (ofReal_abs_tsum_le _) _
          _ = ∑' g, ENNReal.ofReal |K e g * K' g f| * ENNReal.ofReal (wt ν e f) :=
              ENNReal.tsum_mul_right.symm
          _ ≤ _ := by
              refine ENNReal.tsum_le_tsum fun g => ?_
              rw [← ENNReal.ofReal_mul (abs_nonneg _),
                ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (wt_pos ν e g).le)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul]
              have := wt_le_mul hν e g f
              have h1 := abs_nonneg (K e g)
              have h2 := abs_nonneg (K' g f)
              calc |K e g| * |K' g f| * wt ν e f ≤ |K e g| * |K' g f| * (wt ν e g * wt ν g f) :=
                    mul_le_mul_of_nonneg_left this (mul_nonneg h1 h2)
                _ = _ := by ring
    _ = ∑' g, ENNReal.ofReal (|K e g| * wt ν e g) * ∑' f, ENNReal.ofReal (|K' g f| * wt ν g f) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun g => ENNReal.tsum_mul_left
    _ ≤ ∑' g, ENNReal.ofReal (|K e g| * wt ν e g) * Q :=
        ENNReal.tsum_le_tsum fun g => mul_le_mul_right (hQ g) _
    _ = _ := ENNReal.tsum_mul_right

theorem kw_idK (ν : ℝ) (e : Link ℤ) : kw ν Kern.idK e = 1 := by
  unfold kw
  rw [tsum_eq_single e]
  · simp [Kern.idK, wt]
  · intro f hf
    simp [Kern.idK, Ne.symm hf]

theorem max_pdist_le {b : ℕ} (hb : 1 ≤ b) (g f : Link ℤ) :
    max 0 ((pdist f.1 0 : ℝ) - pdist g.1 0) ≤ (pdist g.1 (coarseZ b f.1) : ℝ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  have h1 := YMFlow.Lib.LatticeSym.pdist_le_coarse_Scaling hb f.1
  have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (coarseZ b f.1) g.1 0
  have h3 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b f.1) g.1
  have : pdist f.1 0 ≤ pdist g.1 (coarseZ b f.1) + pdist g.1 0 := by omega
  have : (pdist f.1 0 : ℝ) ≤ pdist g.1 (coarseZ b f.1) + pdist g.1 0 := by exact_mod_cast this
  linarith

theorem cast_sup_le {ι : Type} (s : Finset ι) (f : ι → ℕ) (X : ℝ) (h0 : 0 ≤ X)
    (h : ∀ i ∈ s, (f i : ℝ) ≤ X) : ((s.sup f : ℕ) : ℝ) ≤ X := by
  have : s.sup f ≤ ⌊X⌋₊ := Finset.sup_le fun i hi => Nat.le_floor (h i hi)
  exact (Nat.cast_le.2 this).trans (Nat.floor_le h0)

theorem exp_tupleRadius_le {ν : ℝ} (hν : 0 ≤ ν) {l : ℕ} (es fs : Fin l → Link ℤ) :
    Real.exp (ν * (tupleRadius fs : ℝ)) ≤
      Real.exp (ν * (tupleRadius es : ℝ)) * ∏ s, wt ν (es s) (fs s) := by
  unfold wt
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν)
  have hm : ∀ s, 0 ≤ max 0 ((pdist (fs s).1 0 : ℝ) - pdist (es s).1 0) := fun s => le_max_left _ _
  have hs0 : 0 ≤ ∑ s, max 0 ((pdist (fs s).1 0 : ℝ) - pdist (es s).1 0) :=
    Finset.sum_nonneg fun s _ => hm s
  refine cast_sup_le _ _ _ (by positivity) fun s _ => ?_
  have h1 : (pdist (es s).1 0 : ℝ) ≤ (tupleRadius es : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ s)
  have h2 := le_max_right (0 : ℝ) ((pdist (fs s).1 0 : ℝ) - pdist (es s).1 0)
  have h3 := Finset.single_le_sum (fun t _ => hm t) (Finset.mem_univ s)
  linarith

theorem normSMulCML (N l : ℕ) :
    NormSMulClass ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :=
  ⟨fun c x => (NormedSpace.toNormSMulClass (𝕜 := ℝ)
    (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)).norm_smul c x⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem nnnorm_tsum_le {α E : Type} [NormedAddCommGroup E] [CompleteSpace E] (h : α → E) :
    (‖∑' x, h x‖₊ : ℝ≥0∞) ≤ ∑' x, (‖h x‖₊ : ℝ≥0∞) := by
  by_cases hs : Summable fun x => ‖h x‖
  · have h1 : Summable fun x => ‖h x‖₊ := by
      rw [← NNReal.summable_coe]; exact hs
    rw [← ENNReal.coe_tsum h1]
    exact ENNReal.coe_le_coe.2 (by
      rw [← NNReal.coe_le_coe, NNReal.coe_tsum]
      exact norm_tsum_le_tsum_norm hs)
  · have h1 : ¬ Summable fun x => ‖h x‖₊ := by
      rw [← NNReal.summable_coe]; exact hs
    have : ∑' x, (‖h x‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra hne
      exact h1 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)
    rw [this]
    exact le_top

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

/-- `C^∞` on `s` with the derivative of order `k` at most `M k`. -/
structure BD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ℕ → ℝ) (f : E → F) (s : Set E) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s
  bound : ∀ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ M k

/-- Sums of the absolute values of the bounds. -/
def mS (M : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), |M j|

theorem mS_nonneg (M : ℕ → ℝ) (n : ℕ) : 0 ≤ mS M n := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem le_mS (M : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : M k ≤ mS M n :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.BD

open scoped Topology
open Filter
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiffAt {M : ℕ → ℝ} {f : E → F} {s : Set E} (h : BD M f s) (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (k : ℕ) : ContDiffAt ℝ k f x :=
  (h.smooth.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le_top)

theorem weaken {M M' : ℕ → ℝ} {f : E → F} {s : Set E} (h : BD M f s) (hM : ∀ k, M k ≤ M' k) : BD M' f s :=
  ⟨h.smooth, fun k x hx => (h.bound k x hx).trans (hM k)⟩

theorem congr {M : ℕ → ℝ} {f g : E → F} {s : Set E} (h : BD M f s) (hs : IsOpen s) (hfg : ∀ x ∈ s, g x = f x) :
    BD M g s := by
  refine ⟨h.smooth.congr hfg, fun k x hx => ?_⟩
  have : g =ᶠ[𝓝 x] f := by filter_upwards [hs.mem_nhds hx] with y hy using hfg y hy
  rw [(this.iteratedFDeriv ℝ k).eq_of_nhds]
  exact h.bound k x hx

theorem fderiv {M : ℕ → ℝ} {f : E → F} {s : Set E} (h : BD M f s) (hs : IsOpen s) :
    BD (fun k => M (k + 1)) (_root_.fderiv ℝ f) s :=
  ⟨h.smooth.fderiv_of_isOpen hs (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]), fun k x hx => by
    rw [norm_iteratedFDeriv_fderiv]; exact h.bound (k + 1) x hx⟩

theorem prodMk {M M' : ℕ → ℝ} {f : E → F} {g : E → G} {s : Set E} (hf : BD M f s) (hg : BD M' g s)
    (hs : IsOpen s) : BD (fun k => max (M k) (M' k)) (fun x => (f x, g x)) s := by
  refine ⟨hf.smooth.prodMk hg.smooth, fun k x hx => ?_⟩
  rw [iteratedFDeriv_prodMk (hf.contDiffAt hs hx k) (hg.contDiffAt hs hx k) le_rfl]
  exact (ContinuousMultilinearMap.opNorm_prod _ _).trans_le (max_le_max (hf.bound k x hx) (hg.bound k x hx))

end YMFlow.Lib.Resolvent.BD

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous linear map of norm at most `1` on a set where its values are bounded by `R`. -/
theorem bd_clm (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {s : Set E} {R : ℝ} (hR : ∀ x ∈ s, ‖L x‖ ≤ R) :
    BD (fun _ => max R 1) (⇑L) s := by
  refine ⟨L.contDiff.contDiffOn, fun k x hx => ?_⟩
  match k with
  | 0 => rw [norm_iteratedFDeriv_zero]; exact (hR x hx).trans (le_max_left _ _)
  | 1 => rw [norm_iteratedFDeriv_one, L.fderiv]; exact hL.trans (le_max_right _ _)
  | k + 2 =>
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (⇑L) = fun _ => L := funext fun x => L.fderiv
    rw [this, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.BD

open scoped Topology
open Filter
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem clm_comp {M : ℕ → ℝ} {f : E → F} {s : Set E} (h : BD M f s) (hs : IsOpen s) (L : F →L[ℝ] G) {c : ℝ}
    (hL : ‖L‖ ≤ c) : BD (fun k => c * M k) (fun x => L (f x)) s := by
  refine ⟨L.contDiff.comp_contDiffOn h.smooth, fun k x hx => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (h.contDiffAt hs hx k) le_rfl).trans ?_
  exact mul_le_mul hL (h.bound k x hx) (norm_nonneg _) ((norm_nonneg _).trans hL)

end YMFlow.Lib.Resolvent.BD

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

/-- The bounds of a composition. -/
def cC (M M' : ℕ → ℝ) (n : ℕ) : ℝ := n.factorial * mS M n * (1 + mS M' n) ^ n

/-- The bounds of a product. -/
def cB (c : ℝ) (M M' : ℕ → ℝ) (n : ℕ) : ℝ :=
  c * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |M i| * |M' (n - i)|

end YMFlow.Lib.Resolvent
