module

public import YMFlow.M1.Proofs.ManySteps.Shift
public import Mathlib.Data.Fintype.Sort
import YMFlow.Lib.Laplace.Laplace01

/-!
# The shift expansion

For a symmetric form `F` of degree `l` and fields `A`, `Y`:
`Σ_es F(es)[A+Y] = Σ_k C(l,k) Σ_{es1, es2} F(es1 ++ es2)[A_{es1}, Y_{es2}]` (the first `k` arguments
`A`, the last `l - k` arguments `Y`), after integration over a Gaussian field `Y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {d : ℕ}

/-- A subset of cardinality `k` of `Fin (k+r)` is the image of the first `k` indices by a permutation. -/
theorem exists_perm_of_card {k r : ℕ} (S : Finset (Fin (k + r))) (hS : S.card = k) :
    ∃ τ : Equiv.Perm (Fin (k + r)), ∀ i : Fin (k + r), τ i ∈ S ↔ i.val < k := by
  have hl : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  refine ⟨finSumFinEquiv.symm.trans (finSumEquivOfFinset hS hl), fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumEquivOfFinset_inl,
      Fin.val_castAdd, Finset.orderEmbOfFin_mem, true_iff]
    exact j.2
  · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, finSumEquivOfFinset_inr,
      Fin.val_natAdd]
    have := Finset.orderEmbOfFin_mem Sᶜ hl j
    rw [Finset.mem_compl] at this
    simp [this]

/-- The pattern: the field `A` in the arguments of `S`, `Y` elsewhere. -/
theorem pat_bound {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)}
    (hZm : Measurable Zt) {M : ℕ → ℝ} (hM : MomBound μ Zt M) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}
    (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) {l : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (S : Finset (Fin l))
    (es : Fin l → Link ℤ) :
    Integrable (fun ω => F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s)))) μ ∧
      ∫ ω, |F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s)))| ∂μ ≤
        ‖F‖ * (1 + l * 2 ^ l * ((CA * (1 + (tupleRadius es : ℝ)) ^ q) ^ l + M l)) := by
  set a : ℝ := CA * (1 + (tupleRadius es : ℝ)) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨hpi, hpb⟩ := prod_moment hZm hM ha0 es
  have hpt : ∀ ω, |F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s)))| ≤
      ‖F‖ * ∏ s, (a + ‖Zt ω (es s)‖) := by
    intro ω
    rw [← Real.norm_eq_abs]
    refine (F.le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s _ => norm_nonneg _) fun s _ => ?_) (norm_nonneg _)
    have h1 : ‖A (es s)‖ ≤ a := by
      refine (hA _).trans ?_
      rw [ha]
      gcongr
      exact_mod_cast Lib.Laplace.tupleRadius_ge es s
    by_cases hs : s ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hs]
      have := norm_nonneg (Zt ω (es s))
      linarith
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hs]
      linarith
  have hmeas : Measurable fun ω => F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) := by
    refine F.cont.measurable.comp (measurable_pi_lambda _ fun s => ?_)
    by_cases hs : s ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hs]
      exact measurable_const
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hs]
      exact measurable_Y_apply hZm _
  have hint : Integrable (fun ω => F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s)))) μ := by
    refine (hpi.const_mul ‖F‖).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hpt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, |F (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s)))| ∂μ
      ≤ ∫ ω, ‖F‖ * ∏ s, (a + ‖Zt ω (es s)‖) ∂μ := integral_mono hint.abs (hpi.const_mul _) hpt
    _ = ‖F‖ * ∫ ω, ∏ s, (a + ‖Zt ω (es s)‖) ∂μ := integral_const_mul _ _
    _ ≤ ‖F‖ * (1 + l * 2 ^ l * (a ^ l + M l)) := by gcongr

section Expand

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d} {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}

/-- The canonical shift term: the first `k` arguments `A`, the last `r` arguments `Z̃`. -/
def Uterm (μ : Measure Ω₀) (Zt : Ω₀ → Field ℤ (Lie N)) (P : Poly N d) (A : Field ℤ (Lie N))
    (k r : ℕ) : ℝ :=
  ∑' es1 : Fin k → Link ℤ, ∑' es2 : Fin r → Link ℤ,
    ∫ ω, P.coef (k + r) (Fin.append es1 es2)
      (Fin.append (fun j => A (es1 j)) (fun j => Zt ω (es2 j))) ∂μ

theorem summable_pat (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (l : ℕ) (S : Finset (Fin l)) :
    Summable fun es : Fin l → Link ℤ =>
      ∫ ω, P.coef l es (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) ∂μ := by
  refine summable_abs_iff.1 (summable_of_bound (q := q) hM hν hP hCA l (fun _ => abs_nonneg _) fun es => ?_)
  exact (abs_integral_le_integral_abs).trans (pat_bound hZm hM hCA hA (P.coef l es) S es).2

theorem sum_pat_eq (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (k r : ℕ) (S : Finset (Fin (k + r))) (hS : S.card = k) :
    ∑' es : Fin (k + r) → Link ℤ,
      ∫ ω, P.coef (k + r) es (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) ∂μ =
        Uterm μ Zt P A k r := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_card S hS
  set VS : (Fin (k + r) → Link ℤ) → ℝ := fun es =>
    ∫ ω, P.coef (k + r) es (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) ∂μ with hVS
  set Vc : (Fin (k + r) → Link ℤ) → ℝ := fun es =>
    ∫ ω, P.coef (k + r) es (Fin.append (fun j => A (es (Fin.castAdd r j)))
      (fun j => Zt ω (es (Fin.natAdd k j)))) ∂μ with hVc
  have h1 : ∀ es, VS es = Vc (es ∘ τ) := by
    intro es
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [← P.symm (k + r) τ es]
    congr 1
    funext i
    simp only [Function.comp_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have := (hτ (Fin.castAdd r j)).2 (by simp)
      simp [Finset.piecewise_eq_of_mem _ _ _ this]
    · rw [Fin.append_right]
      have : τ (Fin.natAdd k j) ∉ S := fun h => by
        have := (hτ (Fin.natAdd k j)).1 h
        simp at this
      simp [Finset.piecewise_eq_of_notMem _ _ _ this]
  let e : (Fin (k + r) → Link ℤ) ≃ (Fin (k + r) → Link ℤ) :=
    Equiv.arrowCongr τ.symm (Equiv.refl (Link ℤ))
  have he : ∀ es, e es = es ∘ τ := fun es => by
    funext i; simp [e, Equiv.arrowCongr_apply]
  have hVSs : Summable VS := summable_pat hZm hM hν hP hCA hA (k + r) S
  have hVcs : Summable Vc := by
    have : Summable (Vc ∘ e) := hVSs.congr fun es => by simp [Function.comp_apply, he, h1]
    exact e.summable_iff.1 this
  have h2 : ∑' es, VS es = ∑' es, Vc es := by
    rw [tsum_congr h1]
    have := e.tsum_eq Vc
    rw [← this]
    exact tsum_congr fun es => by rw [he]
  rw [h2, ← (Fin.appendEquiv k r).tsum_eq Vc]
  have hp : Summable fun p : (Fin k → Link ℤ) × (Fin r → Link ℤ) => Vc (Fin.appendEquiv k r p) :=
    (Fin.appendEquiv k r).summable_iff.2 hVcs
  rw [hp.tsum_prod]
  unfold Uterm
  refine tsum_congr fun es1 => tsum_congr fun es2 => ?_
  simp [hVc, Fin.appendEquiv, Fin.append_left, Fin.append_right]

theorem summable_canon (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (k r : ℕ) :
    Summable fun es : Fin (k + r) → Link ℤ =>
      ∫ ω, P.coef (k + r) es (Fin.append (fun j => A (es (Fin.castAdd r j)))
        (fun j => Zt ω (es (Fin.natAdd k j)))) ∂μ := by
  classical
  have h := summable_pat hZm hM hν hP hCA hA (k + r)
    (Finset.univ.filter fun i : Fin (k + r) => i.val < k)
  refine h.congr fun es => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    have : Fin.castAdd r j ∈ Finset.univ.filter fun i : Fin (k + r) => i.val < k := by simp
    rw [Finset.piecewise_eq_of_mem _ _ _ this]
  · rw [Fin.append_right]
    have : Fin.natAdd k j ∉ Finset.univ.filter fun i : Fin (k + r) => i.val < k := by simp
    rw [Finset.piecewise_eq_of_notMem _ _ _ this]

theorem group_k (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (k l : ℕ) (hk : k ≤ l) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card = k),
      ∑' es : Fin l → Link ℤ,
        ∫ ω, P.coef l es (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) ∂μ =
      (l.choose k : ℝ) * Uterm μ Zt P A k (l - k) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun S hS => sum_pat_eq hZm hM hν hP hCA hA k r S (Finset.mem_filter.1 hS).2,
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun S : Finset (Fin (k + r)) => S.card = k) =
      Finset.powersetCard k Finset.univ := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem expand_l (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (l : ℕ) :
    ∑' es : Fin l → Link ℤ, ∫ ω, termVal (P.coef l es) A (Zt ω) es ∂μ =
      ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * Uterm μ Zt P A k (l - k) := by
  classical
  have hterm : ∀ es : Fin l → Link ℤ, ∫ ω, termVal (P.coef l es) A (Zt ω) es ∂μ =
      ∑ S : Finset (Fin l),
        ∫ ω, P.coef l es (S.piecewise (fun s => A (es s)) (fun s => Zt ω (es s))) ∂μ := by
    intro es
    rw [← integral_finsetSum _ fun S _ => (pat_bound hZm hM hCA hA (P.coef l es) S es).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [termVal]
    rw [show (fun s => A (es s) + Zt ω (es s)) =
      (fun s => A (es s)) + (fun s => Zt ω (es s)) from rfl,
      ContinuousMultilinearMap.map_add_univ]
  rw [tsum_congr hterm, Summable.tsum_finsetSum fun S _ => summable_pat hZm hM hν hP hCA hA l S]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (l + 1))
    (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact group_k hZm hM hν hP hCA hA k l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

omit [IsProbabilityMeasure μ] in
theorem Uterm_eq_zero (k r : ℕ) (h : d < k + r) : Uterm μ Zt P A k r = 0 := by
  unfold Uterm
  have h0 : P.coef (k + r) = 0 := P.coef_eq_zero _ h
  simp [h0]

/-- Regrouping `Σ_{l ≤ d} Σ_{k ≤ l}` as `Σ_{k ≤ d} Σ_{r ≤ d}`. -/
theorem regroup (f : ℕ → ℕ → ℝ) (hf : ∀ k r, d < k + r → f k r = 0) :
    ∑ l ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (l + 1), f k (l - k) =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1), f k r := by
  have h1 : ∀ l, ∑ k ∈ Finset.range (l + 1), f k (l - k) =
      ∑ kr ∈ Finset.antidiagonal l, f kr.1 kr.2 := fun l =>
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ f l).symm
  simp_rw [h1]
  rw [Finset.sum_sigma' (Finset.range (d + 1)) fun l => Finset.antidiagonal l,
    ← Finset.sum_product' (Finset.range (d + 1)) (Finset.range (d + 1)) f]
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.2) (fun x hx _ => ?_)
    (fun x hx _ y hy _ h => ?_) (fun b hb hne => ?_) (fun x _ _ => rfl)
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · obtain ⟨l, kr⟩ := x
    obtain ⟨l', kr'⟩ := y
    rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
    simp only at h hx hy
    subst h
    have : l = l' := by rw [← hx.2, ← hy.2]
    subst this
    rfl
  · have hb' : b.1 + b.2 < d + 1 := by
      by_contra hlt
      exact hne (hf _ _ (by omega))
    refine ⟨⟨b.1 + b.2, b⟩, ?_, hne, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨hb', rfl⟩

theorem eval_expand (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    ∫ ω, P.eval (A + Zt ω) ∂μ = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
      ((k + r).choose k : ℝ) * Uterm μ Zt P A k r := by
  rw [integral_eval_eq hZm hM hν hP hCA hA,
    Finset.sum_congr rfl fun l _ => expand_l hZm hM hν hP hCA hA l]
  have h1 : ∀ l, ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * Uterm μ Zt P A k (l - k) =
      ∑ k ∈ Finset.range (l + 1), (((k + (l - k)).choose k : ℕ) : ℝ) * Uterm μ Zt P A k (l - k) := by
    intro l
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  simp_rw [h1]
  exact regroup (fun k r => ((k + r).choose k : ℝ) * Uterm μ Zt P A k r)
    (fun k r h => by rw [Uterm_eq_zero k r h, mul_zero])

theorem sum_Rk_eq (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    ∑ k ∈ Finset.range (d + 1), ∑' es1 : Fin k → Link ℤ, Rk μ Zt P k es1 (fun j => A (es1 j)) =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        ((k + r).choose k : ℝ) * Uterm μ Zt P A k r := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hR : ∀ es1 : Fin k → Link ℤ, Rk μ Zt P k es1 (fun j => A (es1 j)) =
      ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) * ∑' es2 : Fin r → Link ℤ,
        ∫ ω, P.coef (k + r) (Fin.append es1 es2)
          (Fin.append (fun j => A (es1 j)) (fun j => Zt ω (es2 j))) ∂μ :=
    fun es1 => Rk_apply hZm hM hν.le hP k es1 _
  have hS : ∀ r : ℕ, Summable fun es1 : Fin k → Link ℤ => ∑' es2 : Fin r → Link ℤ,
      ∫ ω, P.coef (k + r) (Fin.append es1 es2)
        (Fin.append (fun j => A (es1 j)) (fun j => Zt ω (es2 j))) ∂μ := by
    intro r
    have h := (Fin.appendEquiv k r).summable_iff.2 (summable_canon hZm hM hν hP hCA hA k r)
    have h2 : Summable fun p : (Fin k → Link ℤ) × (Fin r → Link ℤ) =>
        ∫ ω, P.coef (k + r) (Fin.append p.1 p.2)
          (Fin.append (fun j => A (p.1 j)) (fun j => Zt ω (p.2 j))) ∂μ :=
      h.congr fun p => by simp [Fin.appendEquiv, Fin.append_left, Fin.append_right]
    exact h2.prod
  rw [tsum_congr hR, Summable.tsum_finsetSum fun r _ => (hS r).mul_left _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tsum_mul_left]
  rfl

theorem integral_eval_eq_Rk (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    ∫ ω, P.eval (A + Zt ω) ∂μ =
      ∑ k ∈ Finset.range (d + 1), ∑' es1 : Fin k → Link ℤ, Rk μ Zt P k es1 (fun j => A (es1 j)) := by
  rw [eval_expand hZm hM hν hP hCA hA, sum_Rk_eq hZm hM hν hP hCA hA]

end Expand

end YMFlow.M1.ManySteps
