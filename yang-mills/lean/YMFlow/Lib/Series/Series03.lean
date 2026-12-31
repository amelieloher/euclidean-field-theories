module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Series.Series03

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceAsymp.CumExp`
- `YMFlow.M2.Proofs.Pullback.Sums`
- `YMFlow.M2.Proofs.TaylorRules.Series`
- `YMFlow.M2.Proofs.ThirdGauge.Sums`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Legendre.Fields`
- `YMFlow.M1.Proofs.Lift.L1`
- `YMFlow.M1.Proofs.ManySteps.Expect`
- `YMFlow.M1.Proofs.Taylor.Act3`
- `YMFlow.M2.Proofs.CritField.Lp.Tsum`
- `YMFlow.M1.Proofs.Scaling.Vanish`
- `YMFlow.M1.Proofs.Scaling.Pull`
- `YMFlow.M1.Proofs.Taylor.Lik1`
- `YMFlow.M1.Proofs.Interpolation.Assemble`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.Data.PartD`
- `YMFlow.M1.Proofs.Byparts.Near`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open Finset
open scoped Nat

/-- Splitting the first part. -/
theorem expRHS_succ (r B v : ℕ) (G : (Fin (r + 1) → ℕ) → ℝ) :
    expRHS (r + 1) B v G = ∑ t ∈ range (v + 1),
      if t ≤ B then (t ! : ℝ)⁻¹ * expRHS r B (v - t) (fun n' => G (Fin.cons t n')) else 0 := by
  unfold expRHS
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => Fin (B + 1)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  have hterm : ∀ (t : Fin (B + 1)) (n' : Fin r → Fin (B + 1)),
      (if ∑ i, ((Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i : ℕ) = v then
        G (fun i => ((Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i : ℕ)) /
          ∏ i, (((Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i : ℕ)! : ℝ) else 0) =
      (if (t : ℕ) + ∑ i, (n' i : ℕ) = v then
        G (fun i => ((Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i : ℕ)) /
          (((t : ℕ)! : ℝ) * ∏ i, ((n' i : ℕ)! : ℝ)) else 0) := by
    intro t n'
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [hterm]
  -- the sum over `t : Fin (B+1)` as a sum over `range (v+1)`
  have key : ∀ t : Fin (B + 1), (∑ n' : Fin r → Fin (B + 1),
      if (t : ℕ) + ∑ i, (n' i : ℕ) = v then
        G (fun i => (Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i) /
          (((t : ℕ)! : ℝ) * ∏ i, ((n' i : ℕ)! : ℝ)) else 0) =
      if (t : ℕ) ≤ v then (((t : ℕ)! : ℝ)⁻¹ * ∑ n' : Fin r → Fin (B + 1),
        if ∑ i, (n' i : ℕ) = v - t then G (Fin.cons (t : ℕ) fun i => (n' i : ℕ)) /
          ∏ i, ((n' i : ℕ)! : ℝ) else 0) else 0 := by
    intro t
    split_ifs with htv
    · rw [mul_sum]
      refine sum_congr rfl fun n' _ => ?_
      have e : (fun i => ((Fin.cons t n' : Fin (r + 1) → Fin (B + 1)) i : ℕ)) =
          Fin.cons (t : ℕ) fun i => (n' i : ℕ) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      by_cases h : (t : ℕ) + ∑ i, (n' i : ℕ) = v
      · rw [if_pos h, if_pos (by omega), e, mul_div_assoc', inv_mul_eq_div, div_div]
      · rw [if_neg h, if_neg (by omega), mul_zero]
    · refine sum_eq_zero fun n' _ => ?_
      rw [if_neg (by omega)]
  rw [Fintype.sum_congr _ _ key]
  exact sum_fin_ite_eq B v (fun t => (t ! : ℝ)⁻¹ * ∑ n' : Fin r → Fin (B + 1),
    if ∑ i, (n' i : ℕ) = v - t then G (Fin.cons t fun i => (n' i : ℕ)) /
      ∏ i, ((n' i : ℕ)! : ℝ) else 0)

/-- The functions with `f⁻¹(0) = T` are the functions `Tᶜ → Fin r`, shifted. -/
theorem sum_fiber_zero {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (T : Finset α)
    (G : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ f ∈ univ.filter (fun f : α → Fin (r + 1) => univ.filter (fun a => f a = 0) = T), G (fib f) =
      ∑ g : ↥(Tᶜ) → Fin r, G (Fin.cons #T (fib g)) := by
  have hne : ∀ f : α → Fin (r + 1), univ.filter (fun a => f a = 0) = T → ∀ a, a ∉ T → f a ≠ 0 :=
    fun f hf a ha h0 => ha (hf ▸ by simp [h0])
  refine sum_bij' (fun f hf a => (f a).pred (hne f (mem_filter.1 hf).2 a (mem_compl.1 a.2)))
    (fun g _ a => if h : a ∈ T then 0 else (g ⟨a, mem_compl.2 h⟩).succ)
    (fun _ _ => mem_univ _) (fun g _ => ?_) (fun f hf => ?_) (fun g _ => ?_) (fun f hf => ?_)
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext a
    by_cases h : a ∈ T <;> simp [h, Fin.succ_ne_zero]
  · funext a
    by_cases h : a ∈ T
    · rw [dif_pos h]
      have := (mem_filter.1 hf).2
      rw [← this] at h
      exact ((mem_filter.1 h).2).symm
    · rw [dif_neg h]; simp
  · funext a
    have h : (a : α) ∉ T := mem_compl.1 a.2
    simp [h]
  · have hT := (mem_filter.1 hf).2
    congr 1
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero, fib, hT]
    · simp only [Fin.cons_succ, fib]
      refine card_bij' (fun a ha => ⟨a, mem_compl.2 fun haT => ?_⟩) (fun a _ => a.1)
        (fun a ha => ?_) (fun a ha => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      · rw [← hT] at haT
        have h1 := (mem_filter.1 ha).2
        have h2 := (mem_filter.1 haT).2
        rw [h1] at h2
        exact Fin.succ_ne_zero _ h2
      · simp only [mem_filter, mem_univ, true_and] at ha ⊢
        simp [ha]
      · simp only [mem_filter, mem_univ, true_and] at ha ⊢
        rw [← ha, Fin.succ_pred]

/-- **The exponential formula.** -/
theorem exp_formula (r : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : ℕ),
    Fintype.card α ≤ B → ∀ G : (Fin r → ℕ) → ℝ,
    ∑ f : α → Fin r, G (fib f) = (Fintype.card α)! * expRHS r B (Fintype.card α) G := by
  induction r with
  | zero =>
    intro α _ _ B _ G
    rw [expRHS_zero]
    rcases isEmpty_or_nonempty α with hα | hα
    · rw [Fintype.card_eq_zero, if_pos rfl, Fintype.sum_unique]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      congr 1
      funext i
      exact i.elim0
    · have : IsEmpty (α → Fin 0) := by
        obtain ⟨a⟩ := hα
        exact ⟨fun f => (f a).elim0⟩
      rw [Fintype.sum_empty, if_neg (Fintype.card_ne_zero), mul_zero]
  | succ r ih =>
    intro α _ _ B hB G
    rw [← sum_fiberwise univ (fun f : α → Fin (r + 1) => univ.filter (fun a => f a = 0))]
    simp only [sum_fiber_zero]
    have hcard : ∀ T : Finset α, Fintype.card ↥(Tᶜ) = Fintype.card α - #T := by
      intro T; rw [Fintype.card_coe, card_compl]
    have h1 : ∀ T : Finset α, ∑ g : ↥(Tᶜ) → Fin r, G (Fin.cons #T (fib g)) =
        ((Fintype.card α - #T)! : ℝ) *
          expRHS r B (Fintype.card α - #T) (fun n' => G (Fin.cons #T n')) := by
      intro T
      rw [ih ↥(Tᶜ) B ((hcard T) ▸ (Nat.sub_le _ _).trans hB) (fun n' => G (Fin.cons #T n')), hcard]
    simp only [h1]
    rw [← Finset.powerset_univ, sum_powerset_apply_card
      (fun t => ((Fintype.card α - t)! : ℝ) *
        expRHS r B (Fintype.card α - t) (fun n' => G (Fin.cons t n'))), card_univ,
      expRHS_succ, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have htv : t ≤ Fintype.card α := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [if_pos (htv.trans hB), nsmul_eq_mul]
    have e := Nat.choose_mul_factorial_mul_factorial htv
    have e' : ((Fintype.card α).choose t : ℝ) * (t ! : ℝ) * ((Fintype.card α - t)! : ℝ) =
        ((Fintype.card α)! : ℝ) := by exact_mod_cast e
    have ht0 : (t ! : ℝ) ≠ 0 := by positivity
    rw [← e']
    set X := expRHS r B (Fintype.card α - t) fun n' => G (Fin.cons t n')
    have e2 : ((Fintype.card α).choose t : ℝ) * (t ! : ℝ) * ((Fintype.card α - t)! : ℝ) *
        ((t ! : ℝ)⁻¹ * X) = ((Fintype.card α).choose t : ℝ) * (((Fintype.card α - t)! : ℝ) * X) *
          ((t ! : ℝ) * (t ! : ℝ)⁻¹) := by ring
    rw [e2, mul_inv_cancel₀ ht0, mul_one]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow

/-- A sum over `Fin (l+1) → β` is the sum over the first entry and the others. -/
theorem tsum_cons {β : Type} {l : ℕ} (Φ : (Fin (l + 1) → β) → ℝ≥0∞) :
    ∑' fs, Φ fs = ∑' f0 : β, ∑' fs : Fin l → β, Φ (Fin.cons f0 fs) := by
  have h := (Fin.consEquiv fun _ : Fin (l + 1) => β).tsum_eq Φ
  rw [← h, ENNReal.tsum_prod']
  rfl

/-- The constant of `polyexp`. -/
noncomputable def polyA (c D : ℝ) : ℝ := (max 1 (((⌈D⌉₊ + 1 : ℕ) : ℝ) / (c / 4))) ^ (⌈D⌉₊ + 1)

theorem polyA_pos (c D : ℝ) : 0 < polyA c D :=
  pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

/-- The bound `B` of the kernel sums. -/
noncomputable def bigB (c CJ D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (CJ * polyA c D) *
    (4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-((c / 2) * (pdist x 0 : ℝ)))))

theorem bigB_ne_top {c : ℝ} (hc : 0 < c) (CJ D : ℝ) : bigB c CJ D ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (tsum_pt_exp_ne_top (by positivity)))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth series on an open preconnected set.** -/
theorem contDiffOn_tsum' {κ : Type} {f : κ → E → ℝ} {s : Set E} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hne : s.Nonempty) {n : ℕ} (hf : ∀ j, ContDiffOn ℝ n (f j) s)
    (u : ℕ → κ → ℝ) (hu : ∀ i ≤ n, Summable (u i))
    (hfu : ∀ i ≤ n, ∀ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ u i j) :
    ContDiffOn ℝ n (fun x => ∑' j, f j x) s ∧
      ∀ i ≤ n, ∀ x ∈ s, iteratedFDeriv ℝ i (fun x => ∑' j, f j x) x =
        ∑' j, iteratedFDeriv ℝ i (f j) x := by
  set p : E → FormalMultilinearSeries ℝ E ℝ := fun x i => ∑' j, iteratedFDeriv ℝ i (f j) x
  have hsum : ∀ i ≤ n, ∀ x ∈ s, Summable fun j => iteratedFDeriv ℝ i (f j) x :=
    fun i hi x hx => Summable.of_norm_bounded (hu i hi) fun j => hfu i hi j x hx
  have hca : ∀ j, ∀ x ∈ s, ContDiffAt ℝ n (f j) x := fun j x hx =>
    (hf j x hx).contDiffAt (hs.mem_nhds hx)
  obtain ⟨x₀, hx₀⟩ := hne
  have hT : HasFTaylorSeriesUpToOn n (fun x => ∑' j, f j x) p s := by
    refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
    · have h0 := hsum 0 (Nat.zero_le _) x hx
      have := (h0.hasSum.map (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0)
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0).continuous).tsum_eq
      simp only [p, ContinuousMultilinearMap.curry0_apply]
      rw [show (∑' j, iteratedFDeriv ℝ 0 (f j) x) 0 = ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 0 => E) ℝ 0 (∑' j, iteratedFDeriv ℝ 0 (f j) x) from rfl, ← this]
      simp
    · have hm0 : m < n := by exact_mod_cast hm
      have hm' : m + 1 ≤ n := hm0
      have hd : ∀ j y, y ∈ s → HasFDerivAt (iteratedFDeriv ℝ m (f j))
          (fderiv ℝ (iteratedFDeriv ℝ m (f j)) y) y := fun j y hy =>
        (((hca j y hy).iteratedFDeriv_right (m := 1) (i := m) (by norm_cast; omega)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hb : ∀ j y, y ∈ s → ‖fderiv ℝ (iteratedFDeriv ℝ m (f j)) y‖ ≤ u (m + 1) j :=
        fun j y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hfu (m + 1) hm' j y hy
      have h := hasFDerivAt_tsum_of_isPreconnected (hu (m + 1) hm') hs hs' hd hb hx₀
        (hsum m (by omega) x₀ hx₀) hx
      have e : ∑' j, fderiv ℝ (iteratedFDeriv ℝ m (f j)) x = (p x (m + 1)).curryLeft := by
        have h1 := hsum (m + 1) hm' x hx
        have := (h1.hasSum.map (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
          ℝ).toContinuousLinearEquiv (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) => E) ℝ).continuous).tsum_eq
        simp only [fderiv_iteratedFDeriv, Function.comp_apply]
        exact this
      rw [e] at h
      exact h.hasFDerivWithinAt
    · have hm' : m ≤ n := by exact_mod_cast hm
      refine continuousOn_tsum (fun j => ?_) (hu m hm') (fun j x hx => hfu m hm' j x hx)
      intro x hx
      exact ((hca j x hx).iteratedFDeriv_right (m := 0) (i := m) (by norm_cast; omega)).continuousAt
        |>.continuousWithinAt
  refine ⟨hT.contDiffOn, fun i hi x hx => ?_⟩
  have := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at this
  exact this.symm

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow

/-- `Σ_f e^{-κ|f - y|}` over the fine links is `4 Σ_x e^{-κ|x|}` at most (`x ↦ x - y` is injective). -/
theorem tsum_fine_le (κ : ℝ) (y : Pt ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist f.1 y : ℝ)))) ≤
      4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) := by
  rw [tsum_link_eq (fun x => ENNReal.ofReal (Real.exp (-(κ * (pdist x y : ℝ)))))]
  refine mul_le_mul_right ?_ 4
  have hinj : Function.Injective fun x : Pt ℤ => x - y := sub_left_injective
  have := ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun x : Pt ℤ => ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))))
  refine le_trans (le_of_eq ?_) this
  refine tsum_congr fun x => ?_
  simp [pdist, CoordAbs.cabs]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow

theorem real_of_ennreal_tsum {β : Type} {g : β → ℝ} (h0 : ∀ j, 0 ≤ g j) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' j, ENNReal.ofReal (g j) ≤ ENNReal.ofReal C) : Summable g ∧ ∑' j, g j ≤ C := by
  have hne : ∑' j, ENNReal.ofReal (g j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable g := (ENNReal.summable_toReal hne).congr fun j => ENNReal.toReal_ofReal (h0 j)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_tsum_of_nonneg h0 hs]
  exact h

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Matrix
open scoped ComplexConjugate
open YMFlow

theorem summable_int_exp (a : ℝ) (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-a * |(n : ℝ)|) := by
  have hr : Real.exp (-a) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h0 : Summable fun n : ℕ => Real.exp (-a * |((n : ℤ) : ℝ)|) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    simp [abs_of_nonneg, mul_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h0, ?_⟩
  simpa using h0

theorem summable_pi_prod (g : ℤ → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ m : ℕ, Summable fun x : Fin m → ℤ => ∏ i, g (x i)
  | 0 => by simpa using (summable_of_hasFiniteSupport (f := fun _ : Fin 0 → ℤ => (1 : ℝ))
      (Set.toFinite _))
  | m + 1 => by
    have ih := summable_pi_prod g hg hg0 m
    have h2 := Summable.mul_of_nonneg hg ih hg0 (fun x => Finset.prod_nonneg fun i _ => hg0 _)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)).summable_iff]
    refine h2.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem summable_decay (c : ℝ) (hc : 0 < c) :
    Summable fun x : Pt ℤ => Real.exp (-c * (pdist x 0 : ℝ)) := by
  have h1 := summable_pi_prod (fun n : ℤ => Real.exp (-(c / 4) * |(n : ℝ)|))
    (summable_int_exp _ (by positivity)) (fun _ => (Real.exp_pos _).le) 4
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) h1
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hle : ∀ i, |((x i : ℤ) : ℝ)| ≤ (pdist x 0 : ℝ) := by
    intro i
    have : (x i).natAbs ≤ pdist x 0 := by
      unfold pdist
      have := Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
      exact le_trans (by simp [CoordAbs.cabs]) this
    have h2 : |((x i : ℤ) : ℝ)| = ((x i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs]; simp
    rw [h2]
    exact_mod_cast this
  have : ∑ i : Fin 4, -(c / 4) * |((x i : ℤ) : ℝ)| ≥ -c * (pdist x 0 : ℝ) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [← Finset.mul_sum]
    push_cast at this
    nlinarith
  linarith

theorem testField_bound {f : Field ℤ ℝ} (hf : IsTestField f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : Pt ℤ) (i : Dir),
      |f (x, i)| ≤ C * Real.exp (-c * (pdist x 0 : ℝ)) := by
  obtain ⟨c, C, hc, hC, h⟩ := hf.1
  exact ⟨c, C, hc, hC, fun x i => h (x, i)⟩

theorem testField_summable {f : Field ℤ ℝ} (hf : IsTestField f) (i : Dir) :
    Summable fun x : Pt ℤ => |f (x, i)| := by
  obtain ⟨c, C, hc, hC, h⟩ := testField_bound hf
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => h x i)
    ((summable_decay c hc).mul_left C)

theorem memℓ2_of_summable {A : Field ℤ ℝ} (h : Summable fun e : Link ℤ => |A e|) : Memℓ2 A := by
  unfold Memℓ2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun e => ?_)
    (h.mul_left (∑' e, |A e|))
  have h1 : |A e| ≤ ∑' e, |A e| := h.le_tsum e (fun _ _ => abs_nonneg _)
  rw [← sq_abs]
  nlinarith [abs_nonneg (A e)]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Filter
open scoped ENNReal NNReal

/-- The absolute column sums of `J` are summable and bounded by `M`. -/
def ColB (J : Kern) (M : ℝ) : Prop := ∀ f, Summable (fun e => |J e f|) ∧ ∑' e, |J e f| ≤ M

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series.ColB

open YMFlow Filter
open scoped ENNReal NNReal

theorem joint {J : Kern} {M : ℝ} (hJ : ColB J M) (B : Field ℤ ℝ)
    (hB : Summable fun f => |B f|) :
    Summable (fun p : Link ℤ × Link ℤ => |J p.1 p.2| * |B p.2|) := by
  have h0 : ∀ f e : Link ℤ, 0 ≤ |J e f| * |B f| := fun f e => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let F : Link ℤ × Link ℤ → ℝ := fun p => |J p.2 p.1| * |B p.1|
  have hF : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => h0 p.1 p.2)).2 ⟨fun f => ?_, ?_⟩
    · show Summable fun e : Link ℤ => |J e f| * |B f|
      exact (hJ f).1.mul_right _
    · refine Summable.of_nonneg_of_le (fun f => tsum_nonneg fun e => h0 f e) (fun f => ?_)
        (hB.mul_left M)
      show ∑' e : Link ℤ, |J e f| * |B f| ≤ M * |B f|
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hJ f).2 (abs_nonneg _)
  exact hF.prod_symm

theorem act_summable {J : Kern} {M : ℝ} (hJ : ColB J M) (B : Field ℤ ℝ)
    (hB : Summable fun f => |B f|) (e : Link ℤ) : Summable fun f => |J e f * B f| := by
  have := (hJ.joint B hB).prod_factor e
  simpa [abs_mul] using this

theorem act_norm {J : Kern} {M : ℝ} (hJ : ColB J M) (B : Field ℤ ℝ)
    (hB : Summable fun f => |B f|) :
    Summable (fun e => |J.act B e|) ∧ ∑' e, |J.act B e| ≤ M * ∑' f, |B f| := by
  set u : Link ℤ → ℝ := fun e => ∑' f, |J e f| * |B f| with hu
  have hjoint := hJ.joint B hB
  have hle : ∀ e, |J.act B e| ≤ u e := by
    intro e
    have h1 := hJ.act_summable B hB e
    have : |J.act B e| ≤ ∑' f, |J e f * B f| := by
      unfold Kern.act
      simp only [smul_eq_mul]
      have := norm_tsum_le_tsum_norm (f := fun f => J e f * B f)
        (by simpa [Real.norm_eq_abs] using h1)
      simpa [Real.norm_eq_abs] using this
    refine this.trans (le_of_eq (tsum_congr fun f => by rw [abs_mul]))
  have hus : Summable u := hjoint.prod
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hus, ?_⟩
  refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hus)
    hus).trans ?_
  have e1 : ∑' e, u e = ∑' f, ∑' e, |J e f| * |B f| := by
    simp only [hu]
    exact (hjoint.tsum_comm).symm
  rw [e1]
  have h0 : ∀ f : Link ℤ, ∑' e : Link ℤ, |J e f| * |B f| ≤ M * |B f| := fun f => by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hJ f).2 (abs_nonneg _)
  have hs : Summable fun f : Link ℤ => ∑' e : Link ℤ, |J e f| * |B f| :=
    Summable.of_nonneg_of_le (fun f => tsum_nonneg fun e => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      h0 (hB.mul_left M)
  calc ∑' f, ∑' e, |J e f| * |B f| ≤ ∑' f, M * |B f| := hs.tsum_le_tsum h0 (hB.mul_left M)
    _ = M * ∑' f, |B f| := tsum_mul_left

end YMFlow.Lib.Series.ColB

namespace YMFlow.Lib.Series

open MeasureTheory ProbabilityTheory YMFlow
variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

open scoped ENNReal in
/-- A finite weighted norm gives summable weighted coefficients. -/
theorem summable_wnorm {d : ℕ} {P : Poly N d} {ν : ℝ} (hP : P.wnorm ν ≠ ⊤) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ => Real.exp (ν * tupleRadius es) * ‖P.coef l es‖ := by
  by_cases hl : l ≤ d
  · have hle : (∑' es : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)) ≤ P.wnorm ν := by
      unfold Poly.wnorm
      exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
          ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
    have hne := ne_top_of_le_ne_top hP hle
    have := ENNReal.summable_toReal hne
    refine this.congr fun es => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp
  · have h0 : ∀ es, P.coef l es = 0 := fun es => by rw [P.coef_eq_zero l (by omega)]; rfl
    have h1 : ∀ es, ‖P.coef l es‖ = 0 := fun es => by rw [h0 es]; exact ContinuousMultilinearMap.opNorm_zero
    exact (summable_zero : Summable fun _ : Fin l → Link ℤ => (0 : ℝ)).congr fun es => by
      rw [h1 es, mul_zero]

theorem exp_poly_le {k : ℕ} {ν : ℝ} (hν : 0 < ν) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ k ≤ (k.factorial / ν ^ k * Real.exp ν) * Real.exp (ν * r) := by
  have h := pow_mul_exp_le k ν hν r hr
  have : (1 + r) ^ k = (1 + r) ^ k * Real.exp (-(ν * r)) * Real.exp (ν * r) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [this]
  gcongr

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

variable {N : ℕ}

theorem sum_pair_fun {α : Type*} [Fintype α] (G : (Fin 2 → α) → ℝ) :
    ∑ a, ∑ b, G ![a, b] = ∑ es, G es := by
  rw [← Fintype.sum_prod_type' (f := fun a b => G ![a, b])]
  exact (finTwoArrowEquiv α).symm.sum_comp G

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal Topology
open Filter
universe u v
variable {J : Type v} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem summable_wsum {w : J → ℝ} (hw : Summable w) (hw0 : ∀ t, 0 ≤ w t)
    (y : lp (fun _ : J => F) ∞) : Summable fun t => w t • y t :=
  Summable.of_norm_bounded (g := fun t => w t * ‖y‖) (hw.mul_right _) fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 t)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y t) (hw0 t)

omit [CompleteSpace F] in
theorem summable_norm_wsum {w : J → ℝ} (hw : Summable w) (hw0 : ∀ t, 0 ≤ w t)
    (y : lp (fun _ : J => F) ∞) : Summable fun t => ‖w t • y t‖ :=
  Summable.of_nonneg_of_le (fun t => norm_nonneg _) (fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 t)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y t) (hw0 t))
    (hw.mul_right ‖y‖)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Filter Topology
open YMFlow

/-- The weighted sum of `F` is summable, in `ℝ`. -/
theorem summable_of_onorm_ne_top {N l : ℕ} {ν : ℝ} (F : Form N l) (hF : F.onorm ν ≠ ⊤) :
    Summable fun es : Fin l → Link ℤ => Real.exp (ν * (tupleRadius es : ℝ)) * ‖F es‖ := by
  unfold Form.onorm at hF
  have h1 : ∀ es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
      (‖F es‖₊ : ENNReal) = ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ)) * ‖F es‖) := by
    intro es
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← coe_nnnorm_real' ]
  simp_rw [h1] at hF
  refine (ENNReal.summable_toReal hF).congr fun es => ?_
  exact ENNReal.toReal_ofReal (by positivity)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem summable_norm_F {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (hF : F.onorm ν ≠ ⊤) :
    Summable fun es : Fin l → Link ℤ => ‖F es‖ := by
  refine Summable.of_nonneg_of_le (fun es => by positivity) (fun es => ?_)
    (summable_of_onorm_ne_top F hF)
  have : 1 ≤ Real.exp (ν * (tupleRadius es : ℝ)) :=
    Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _))
  nlinarith [norm_nonneg (F es)]

theorem summable_norm_smul {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (hF : F.onorm ν ≠ ⊤)
    {B : ℝ} (u : Fin l → Link ℤ → ℝ) (hu : ∀ t e, |u t e| ≤ B) :
    Summable fun es : Fin l → Link ℤ => ‖(∏ t, u t (es t)) • F es‖ := by
  refine Summable.of_nonneg_of_le (fun es => by positivity) (fun es => ?_)
    ((summable_norm_F F hν hF).mul_left (B ^ l))
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∏ t, |u t (es t)| ≤ ∏ _t : Fin l, B :=
        Finset.prod_le_prod (fun t _ => abs_nonneg _) fun t _ => hu t _
    _ = B ^ l := by simp

theorem summable_term {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (hF : F.onorm ν ≠ ⊤)
    {B : ℝ} (u : Fin l → Link ℤ → ℝ) (hu : ∀ t e, |u t e| ≤ B) (X : Fin l → Lie N) :
    Summable fun es : Fin l → Link ℤ => (∏ t, u t (es t)) * F es X := by
  refine Summable.of_norm_bounded ((summable_norm_smul F hν hF u hu).mul_right (∏ t, ‖X t‖))
    fun es => ?_
  have e : (∏ t, u t (es t)) * F es X = ((∏ t, u t (es t)) • F es) X := by simp
  rw [e, Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ((∏ t, u t (es t)) • F es).le_opNorm X

theorem onorm_eq_ofReal_tsum {N l : ℕ} (F : Form N l) {ν : ℝ} (hF : F.onorm ν ≠ ⊤) :
    F.onorm ν = ENNReal.ofReal (∑' es : Fin l → Link ℤ, Real.exp (ν * (tupleRadius es : ℝ)) * ‖F es‖) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun es => by positivity) (summable_of_onorm_ne_top F hF)]
  unfold Form.onorm
  refine tsum_congr fun es => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, coe_nnnorm_real']

theorem tsum_norm_le_one {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (hF : F.onorm ν ≤ 1) :
    ∑' es : Fin l → Link ℤ, ‖F es‖ ≤ 1 := by
  have hne : F.onorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF
  rw [onorm_eq_ofReal_tsum F hne] at hF
  have h1 := (ENNReal.ofReal_le_one).1 hF
  refine le_trans (Summable.tsum_le_tsum (fun es => ?_) (summable_norm_F F hν hne)
    (summable_of_onorm_ne_top F hne)) h1
  have : 1 ≤ Real.exp (ν * (tupleRadius es : ℝ)) :=
    Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _))
  nlinarith [norm_nonneg (F es)]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

variable {N : ℕ} {ε : ℝ}

theorem sum_normsq (V : SU N) : ∑ s, ∑ t, ‖(V : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 = (N : ℝ) := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have h2 : ((V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ)).trace = N := by
    rw [Matrix.mem_unitaryGroup_iff.mp h]
    simp
  have h3 := congrArg Complex.re h2
  rw [Matrix.trace] at h3
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum] at h3
  rw [Complex.natCast_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem rho_mul_inv (hN : N ≠ 0) (V Q : SU N) :
    rho (V * Q⁻¹) = (2 * (N : ℝ))⁻¹ * ∑ s, ∑ t,
      ‖(V : Matrix (Fin N) (Fin N) ℂ) s t - (Q : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hV := sum_normsq V
  have hQ := sum_normsq Q
  have h1 : ∀ s t, ‖(V : Matrix (Fin N) (Fin N) ℂ) s t - (Q : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 =
      ‖(V : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 + ‖(Q : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 -
        2 * ((V : Matrix (Fin N) (Fin N) ℂ) s t * star ((Q : Matrix (Fin N) (Fin N) ℂ) s t)).re := by
    intro s t
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hV, hQ, ← Finset.mul_sum]
  unfold rho
  have hc : ((V * Q⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) =
      (V : Matrix (Fin N) (Fin N) ℂ) * star (Q : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [hc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  field_simp
  ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {ε : ℝ}

theorem sum_cov_aux {E : Type} [Fintype E] (Γ : E → E → ℝ) (c : E × LieIdx N → E × LieIdx N → ℝ)
    (hc : ∀ i j, c i j = if i.2 = j.2 then Γ i.1 j.1 else 0)
    (Dd : E → E → LieIdx N → LieIdx N → ℝ) :
    ∑ i : E × LieIdx N, ∑ j : E × LieIdx N, c i j * Dd i.1 j.1 i.2 j.2 =
    ∑ e, ∑ e', Γ e e' * ∑ a, Dd e e' a a := by
  classical
  simp only [hc, Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq Finset.univ a]
  simp

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

theorem sum_free_le {b : ℕ} {L : ℕ+} (g : Link (Torus L) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ e' : FreeT b L, g e'.1 ≤ ∑ e, g e := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun e => ¬ inTreeT b e) (by simp) g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hg e

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem sum_eq_tsum {α : Type} [Fintype α] (f : α → ℝ≥0∞) : ∑ a, f a = ∑' a, f a :=
  (tsum_fintype f).symm

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

/-- `Σ_T ‖x_i‖ₑ ofReal c = ofReal((Σ_T |x_i|) c)`. -/
theorem sum_enorm_mul {ι : Type*} (T : Finset ι) (x : ι → ℝ) (c : ℝ) :
    ∑ i ∈ T, ‖x i‖ₑ * ENNReal.ofReal c = ENNReal.ofReal ((∑ i ∈ T, |x i|) * c) := by
  rw [← Finset.sum_mul, ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  simp_rw [Real.enorm_eq_ofReal_abs]

end YMFlow.Lib.Series
