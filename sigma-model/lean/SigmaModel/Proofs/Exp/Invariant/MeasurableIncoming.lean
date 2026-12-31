module

public import SigmaModel.Proofs.Exp.Invariant.MeasurableTerms
public import SigmaModel.Proofs.Exp.Invariant.MeasurableSmooth

/-!
# WeightInvariant: measurability of kinetic tails, polynomials and masked smooth errors
(L1463–L1468, L1750).
-/

public section

open MeasureTheory

namespace SigmaModel.ExpInvariant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
variable (B : Finset G') (m : Finset (Mark G G'))
variable {V : Ω → Config G' n} {q : Ω → Config G n}

local notation "st" => (fun p => StepState.mk B m (V p) (q p))

theorem measurable_tailInSummand (hq : Measurable q) (P : Finset G') (e : EdgeOf G)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    Measurable (fun p => X.tailInSummand (st p) P e f) := by
  classical
  unfold StepOn.tailInSummand
  dsimp only
  split_ifs
  · exact (measurable_inner (measurable_diff X.T hq _) (measurable_diff X.T hq _)).const_mul _
  · exact measurable_const

theorem measurable_tailOutSummand (hV : Measurable V) (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    Measurable (fun p => X.tailOutSummand (st p) P e f) := by
  classical
  unfold StepOn.tailOutSummand
  dsimp only
  split_ifs
  · exact (measurable_inner (measurable_diff X.T' hV _) (measurable_diff X.T' hV _)).const_mul _
  · exact measurable_const

theorem measurable_tailIn (hq : Measurable q) (o : G') (P : Finset G') :
    Measurable (fun p => X.tailIn (st p) o P) := by
  change Measurable (fun p => ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
    (X.T.mask X.S.rStar X.u (q p) e / 2) * ∑' f, X.tailInSummand (st p) P e f)
  refine Finset.measurable_sum (X.edges B) fun e _ => ?_
  have ht : Measurable (fun p => ∑' f, X.tailInSummand (st p) P e f) :=
    Measurable.tsum fun f => measurable_tailInSummand X B m (V := V) hq P e f
  exact (((measurable_mask X.T X.S.rStar X.u hq e).div_const 2).const_mul _).mul ht

theorem measurable_tailOut (hV : Measurable V) (o : G') (P : Finset G') :
    Measurable (fun p => X.tailOut (st p) o P) := by
  classical
  change Measurable (fun p => ∑ e ∈ X.T'.bondsIn B, coarseEndWeight X.T' e o *
    ((if hasOutput m then X.T'.mask X.S.rStar X.u' (V p) e else 1) / 2) *
    ∑' f, X.tailOutSummand (st p) P e f)
  refine Finset.measurable_sum (X.T'.bondsIn B) fun e _ => ?_
  have ht : Measurable (fun p => ∑' f, X.tailOutSummand (st p) P e f) :=
    Measurable.tsum fun f => measurable_tailOutSummand X B m (q := q) hV P e f
  have hm : Measurable fun p => if hasOutput m then X.T'.mask X.S.rStar X.u' (V p) e else 1 := by
    by_cases h : hasOutput m
    · simpa only [h, ite_true] using measurable_mask X.T' X.S.rStar X.u' hV e
    · simp [h]
  exact ((hm.div_const 2).const_mul _).mul ht

theorem measurable_graphMask (hq : Measurable q) (E : Finset (EdgeOf G)) :
    Measurable (fun p => X.graphMask (st p) E) := by
  classical
  unfold StepOn.graphMask
  dsimp only
  by_cases h : ∀ e ∈ E, ¬ X.Near m 14 (X.T.bondPlace e)
  · rw [show (fun p => if (∀ e ∈ E, ¬ X.Near m 14 (X.T.bondPlace e)) then
        ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2) (‖X.T.diff (q p) e‖ ^ 2)
      else if X.T.Short X.u E (q p) then 1 else 0) =
        fun p => ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
          (‖X.T.diff (q p) e‖ ^ 2) by funext p; rw [ite_eq_left h]]
    exact Finset.measurable_prod _ fun e _ =>
      (measurable_cutoff _ _).comp ((measurable_diff X.T hq e).norm.pow_const 2)
  · simp only [h, ite_false]
    exact Measurable.ite ((measurable_short X.T X.u E).preimage hq)
      measurable_const measurable_const

theorem graphMask_zero_of_not_short (s : StepState n G G') (hu : 0 < X.u)
    (E : Finset (EdgeOf G)) (hs : ¬ X.T.Short X.u E s.q) : X.graphMask s E = 0 := by
  classical
  unfold StepOn.graphMask
  by_cases h : ∀ e ∈ E, ¬ X.Near s.m 14 (X.T.bondPlace e)
  · rw [ite_eq_left h]
    unfold Periods.Short at hs
    push Not at hs
    obtain ⟨e,he,hl⟩ := hs
    apply Finset.prod_eq_zero he
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    have hden : 0 < X.u ^ 2 - (X.u / 2) ^ 2 := by nlinarith
    apply (le_div_iff₀ hden).mpr
    nlinarith [sq_nonneg (‖X.T.diff s.q e‖ - X.u)]
  · rw [ite_eq_right h, ite_eq_right hs]

theorem measurable_polyTermOn {q : Ω → Config (Site 0 0) n} (hq : Measurable q)
    (sym : Finset (Bool × Bool × Bool)) {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0)
    (x : Site 0 0) : Measurable (fun p => polyTermOn sym d x (q p)) := by
  have ht (y : Site 0 0) : Measurable (fun p => tangAt (q p) x y) :=
    measurable_tang (measurable_spin hq x) (measurable_spin hq y)
  have h1 : Measurable (fun p => (∑ g ∈ sym, ∏ i,
      inner ℝ (tangAt (q p) x (x + sqMap g (d i).1))
        (tangAt (q p) x (x + sqMap g (d i).2))) / sym.card) :=
    (Finset.measurable_sum _ fun g _ => Finset.measurable_prod _ fun i _ =>
      measurable_inner (ht _) (ht _)).div_const _
  have h2 : Measurable (fun p => unitSquare (q p) x) :=
    (Finset.measurable_sum _ fun i _ => ((ht (x + step 0 0 i)).norm.pow_const 2).add
      ((ht (x - step 0 0 i)).norm.pow_const 2)).div_const 4
  unfold polyTermOn
  apply h1.sub
  by_cases hk : k = 1
  · simpa only [hk, ite_true] using h2.const_mul (∑ i, dispInner (d i).1 (d i).2)
  · simp [hk]

theorem measurable_polyExp (hq : Measurable q) (j : ℕ) (o : G') (P : Finset G') :
    Measurable (fun p => X.polyExp (st p) j o P) := by
  classical
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  unfold StepOn.polyExp
  apply Measurable.neg
  refine Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun x _ =>
    Measurable.tsum fun d => ?_).const_mul _
  by_cases h : blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges d x)) = P
  · simp only [h, ite_true]
    exact ((measurable_graphMask X B m (V := V) hq (X.polyEdges d x)).const_mul _).mul
      (measurable_polyTermOn (measurable_extend X.T hq) X.sym d _)
  · simp [h]

theorem measurable_smoothExp {r : ℕ} {δ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ) (hu : 0 < X.u)
    (hq : Measurable q) (p₀ : Ω) (o : G') (P : Finset G') :
    Measurable (fun p => X.smoothExp (st p) o P) := by
  classical
  unfold StepOn.smoothExp
  apply Measurable.neg
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun Q _ =>
    Finset.measurable_sum _ fun E _ => ?_
  have hm := measurable_graphMask X B m (V := V) hq E
  have hf' := (measurable_smooth_short X.T hf hu (q p₀) x Q E).comp hq
  have hmeas : Measurable (fun p => (X.graphMask (st p) E : 𝕜) *
      (if X.T.Short X.u E (q p) then X.F x Q E (q p) else 0)) :=
    (RCLike.continuous_ofReal.measurable.comp hm).mul hf'
  convert hmeas using 1
  funext p
  by_cases hs : X.T.Short X.u E (q p)
  · simp [hs]
  · simp [hs, graphMask_zero_of_not_short X (st p) hu E hs]

theorem measurable_expo {r : ℕ} {δ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ) (hu : 0 < X.u)
    (hV : Measurable V) (hq : Measurable q) (p₀ : Ω)
    (κ : TermKind) (o : G') (P : Finset G') : Measurable (fun p => X.expo (st p) κ o P) := by
  classical
  cases κ with
  | loc =>
    unfold StepOn.expo
    by_cases h : P = ∅
    · simp only [h, ite_true]
      exact RCLike.continuous_ofReal.measurable.comp (measurable_locExp X B m hV hq o)
    · simp [h]
  | mat j => exact RCLike.continuous_ofReal.measurable.comp (measurable_matExp X B m hV hq p₀ j o P)
  | res => exact RCLike.continuous_ofReal.measurable.comp (measurable_resExp X B m hV hq p₀ o P)
  | tail =>
    exact RCLike.continuous_ofReal.measurable.comp
      (((measurable_tailOut X B m (q := q) hV o P).sub
        (measurable_tailIn X B m (V := V) hq o P)).const_mul X.b)
  | poly j =>
    exact RCLike.continuous_ofReal.measurable.comp
      (measurable_polyExp X B m (V := V) hq (j+1) o P)
  | smooth => exact measurable_smoothExp X B m (V := V) hf hu hq p₀ o P

end SigmaModel.ExpInvariant


