module

public import SigmaModel.Statements.Step.Evaluation

/-! StepEvaluation, finite total degrees of the literal formal expressions (L1914–L1932). -/

public section

namespace SigmaModel.StepEvaluation

open Classical

/-- A coefficient vanishes when the total number of letters exceeds the bound. -/
@[expose] def LetterDegree {α : Type} (d : ℕ) (F : MvPowerSeries α ℝ) : Prop :=
  ∀ m, d < m.sum (fun _ k => k) → MvPowerSeries.coeff m F = 0

namespace LetterDegree

variable {α : Type} {d e : ℕ} {F H : MvPowerSeries α ℝ}

theorem mono (h : LetterDegree d F) (hle : d ≤ e) : LetterDegree e F :=
  fun m hm => h m (hle.trans_lt hm)

theorem zero : LetterDegree d (0 : MvPowerSeries α ℝ) := by
  intro m hm
  simp

theorem constant (c : ℝ) : LetterDegree d (MvPowerSeries.C c : MvPowerSeries α ℝ) := by
  classical
  intro m hm
  have hn : m ≠ 0 := by
    intro h
    subst m
    simp at hm
  simp [MvPowerSeries.coeff_C, hn]

theorem one : LetterDegree d (1 : MvPowerSeries α ℝ) := by
  simpa only [map_one] using (constant (α := α) (d := d) 1)

theorem add (hF : LetterDegree d F) (hH : LetterDegree d H) : LetterDegree d (F + H) := by
  intro m hm
  simp [hF m hm, hH m hm]

theorem neg (hF : LetterDegree d F) : LetterDegree d (-F) := by
  intro m hm
  simp [hF m hm]

theorem sub (hF : LetterDegree d F) (hH : LetterDegree d H) : LetterDegree d (F - H) := by
  intro m hm
  simp [hF m hm, hH m hm]

theorem smul (c : ℝ) (hF : LetterDegree d F) : LetterDegree d (c • F) := by
  intro m hm
  simp [hF m hm]

theorem mul (hF : LetterDegree d F) (hH : LetterDegree e H) :
    LetterDegree (d + e) (F * H) := by
  classical
  intro m hm
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  have hsum : m.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
    rw [← hp', Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  by_cases h : d < p.1.sum (fun _ k => k)
  · rw [hF _ h, zero_mul]
  · rw [hH _ (by omega), mul_zero]

theorem sum {ι : Type} (S : Finset ι) (f : ι → MvPowerSeries α ℝ)
    (h : ∀ i ∈ S, LetterDegree d (f i)) : LetterDegree d (∑ i ∈ S, f i) := by
  intro m hm
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi m hm

theorem gramSum {X X' ι : Type} (f : ι → Gram X X')
    (h : ∀ i, LetterDegree d (f i)) : LetterDegree d (SigmaModel.gramSum f) := by
  intro m hm
  change (∑' i, MvPowerSeries.coeff m (f i)) = 0
  simp [h _ m hm]

theorem of_polynomial {p : MvPolynomial α ℝ} (h : p.totalDegree ≤ d) :
    LetterDegree d (p : MvPowerSeries α ℝ) := by
  intro m hm
  rw [MvPolynomial.coeff_coe]
  exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (h.trans_lt hm)

end LetterDegree

/-- The bound holds uniformly over the coefficients in the expansion parameter. -/
@[expose] def FormalDegreeBound {X X' : Type} (d : ℕ) (F : Formal X X') : Prop :=
  ∀ j, LetterDegree d (PowerSeries.coeff j F)

namespace FormalDegreeBound

variable {X X' : Type} {d e : ℕ} {F H : Formal X X'}

theorem mono (h : FormalDegreeBound d F) (hle : d ≤ e) : FormalDegreeBound e F :=
  fun j => (h j).mono hle

theorem zero : FormalDegreeBound d (0 : Formal X X') := by
  intro j
  simpa only [map_zero] using LetterDegree.zero (d := d)

theorem constant {f : Gram X X'} (h : LetterDegree d f) :
    FormalDegreeBound d (PowerSeries.C f) := by
  intro j
  classical
  by_cases hj : j = 0 <;> simp [PowerSeries.coeff_C, hj, h, LetterDegree.zero]

theorem one : FormalDegreeBound d (1 : Formal X X') := by
  simpa only [map_one] using (constant (X := X) (X' := X') (LetterDegree.one (d := d)))

theorem parameter : FormalDegreeBound 0 (formalG : Formal X X') := by
  intro j
  classical
  by_cases hj : j = 1 <;>
    simp [formalG, PowerSeries.coeff_X, hj, LetterDegree.zero, LetterDegree.one]

theorem add (hf : FormalDegreeBound d F) (hh : FormalDegreeBound d H) :
    FormalDegreeBound d (F + H) := by
  intro j
  simpa only [map_add] using (hf j).add (hh j)

theorem neg (hf : FormalDegreeBound d F) : FormalDegreeBound d (-F) := by
  intro j
  simpa only [map_neg] using (hf j).neg

theorem sub (hf : FormalDegreeBound d F) (hh : FormalDegreeBound d H) :
    FormalDegreeBound d (F - H) := by
  intro j
  simpa only [map_sub] using (hf j).sub (hh j)

theorem smul (c : ℝ) (hf : FormalDegreeBound d F) :
    FormalDegreeBound d (c • F) := by
  intro j
  simpa only [PowerSeries.coeff_smul] using (hf j).smul c

theorem mul (hf : FormalDegreeBound d F) (hh : FormalDegreeBound e H) :
    FormalDegreeBound (d + e) (F * H) := by
  intro j
  rw [PowerSeries.coeff_mul]
  exact LetterDegree.sum _ _ fun p _ => (hf p.1).mul (hh p.2)

theorem pow (hf : FormalDegreeBound d F) (k : ℕ) :
    FormalDegreeBound (d * k) (F ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using one (d := 0)
  | succ k hk =>
    simpa only [pow_succ, Nat.mul_succ] using hk.mul hf

theorem sum {ι : Type} (S : Finset ι) (f : ι → Formal X X')
    (hf : ∀ i ∈ S, FormalDegreeBound d (f i)) :
    FormalDegreeBound d (∑ i ∈ S, f i) := by
  intro j
  rw [map_sum]
  exact LetterDegree.sum _ _ fun i hi => hf i hi j

theorem product {ι : Type} (S : Finset ι) (f : ι → Formal X X')
    (hf : ∀ i ∈ S, FormalDegreeBound d (f i)) :
    FormalDegreeBound (S.card * d) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem formalSum {ι : Type} (f : ι → Formal X X') (h : ∀ i, FormalDegreeBound d (f i)) :
    FormalDegreeBound d (SigmaModel.formalSum f) := by
  intro j
  simpa only [SigmaModel.formalSum, PowerSeries.coeff_mk] using
    LetterDegree.gramSum (fun i => PowerSeries.coeff j (f i)) (fun i => h i j)

end FormalDegreeBound

theorem letterPoly_degree {X X' : Type} (a b : Leg X X') :
    (letterPoly a b).totalDegree ≤ 1 := by
  cases a <;> cases b <;> simp [letterPoly]

private theorem letter_degree {X X' : Type} (a b : Leg X X') :
    LetterDegree 1 (letter a b) :=
  LetterDegree.of_polynomial (letterPoly_degree a b)

private theorem sqrt_degree {X X' : Type} {d : ℕ} {F : Formal X X'}
    (h : FormalDegreeBound d F) : FormalDegreeBound (3 * d) (formalSqrt F) := by
  have h1 := h.mono (show d ≤ 3 * d by omega)
  have h2 := (h.pow 2).mono (show d * 2 ≤ 3 * d by omega)
  have h3 := (h.pow 3).mono (show d * 3 ≤ 3 * d by omega)
  exact ((FormalDegreeBound.one.sub (h1.smul _)).sub (h2.smul _)).sub (h3.smul _)

private theorem invSqrt_degree {X X' : Type} {d : ℕ} {F : Formal X X'}
    (h : FormalDegreeBound d F) : FormalDegreeBound (3 * d) (formalInvSqrt F) := by
  have h1 := h.mono (show d ≤ 3 * d by omega)
  have h2 := (h.pow 2).mono (show d * 2 ≤ 3 * d by omega)
  have h3 := (h.pow 3).mono (show d * 3 ≤ 3 * d by omega)
  exact ((FormalDegreeBound.one.add (h1.smul _)).add (h2.smul _)).add (h3.smul _)

private theorem halfLog_degree {X X' : Type} {d : ℕ} {F : Formal X X'}
    (h : FormalDegreeBound d F) : FormalDegreeBound (3 * d) (formalHalfLog F) := by
  have h1 := h.mono (show d ≤ 3 * d by omega)
  have h2 := (h.pow 2).mono (show d * 2 ≤ 3 * d by omega)
  have h3 := (h.pow 3).mono (show d * 3 ≤ 3 * d by omega)
  exact ((h1.smul _).add (h2.smul _)).add (h3.smul _)

private def VecDegree {X X' : Type} (d : ℕ) (U : FormalVec X X') : Prop :=
  ∀ a, FormalDegreeBound d (U a)

private theorem legVec_degree {X X' : Type} (a : Leg X X') : VecDegree 0 (legVec a) := by
  intro b
  classical
  by_cases hab : a = b
  · subst b
    simpa [legVec] using (FormalDegreeBound.one (X := X) (X' := X') (d := 0))
  · simpa [legVec, Ne.symm hab] using (FormalDegreeBound.zero (X := X) (X' := X') (d := 0))

private theorem dot_degree {X X' : Type} {d e : ℕ} {U W : FormalVec X X'}
    (hu : VecDegree d U) (hw : VecDegree e W) :
    FormalDegreeBound (d + e + 1) (formalDot U W) := by
  apply FormalDegreeBound.formalSum
  intro p
  exact ((hu p.1).mul (hw p.2)).mul (FormalDegreeBound.constant (letter_degree p.1 p.2))

private theorem tang_degree {X X' : Type} {d e : ℕ} {T U : FormalVec X X'}
    (ht : VecDegree d T) (hu : VecDegree e U) :
    VecDegree (d + e + 1 + d) (formalTang T U) := by
  intro a
  exact ((hu a).mono (by omega)).sub ((dot_degree ht hu).mul (ht a))

private theorem kernel_degree {X X' A B : Type} {d : ℕ}
    (K : A → B → ℝ) (U : B → FormalVec X X') (hu : ∀ b, VecDegree d (U b)) (a : A) :
    VecDegree d (kerVec K U a) := by
  intro l
  exact FormalDegreeBound.formalSum _ fun b => (hu b l).smul _

private theorem outSpin_degree {X X' : Type} (Y : X') : VecDegree 3 (outSpin (X := X) Y) := by
  intro a
  have hg : FormalDegreeBound 0 (formalG : Formal X X') := FormalDegreeBound.parameter
  have ht : FormalDegreeBound 1 (formalG ^ 2 * PowerSeries.C (letter (.out Y) (.out Y))
      : Formal X X') :=
    (hg.pow 2).mul (FormalDegreeBound.constant (letter_degree _ _))
  have hp := (sqrt_degree ht).mul (legVec_degree (.pole : Leg X X') a)
  have hv := hg.mul (legVec_degree (.out Y : Leg X X') a)
  exact hp.add (hv.mono (by decide))

section InputDegrees

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem ref_degree (x : X) : VecDegree 3 (I.ref x) :=
  outSpin_degree _

private theorem dual_degree (r : RowOf X') : VecDegree 3 (I.dual r) :=
  kernel_degree _ _ outSpin_degree r

private theorem carry_degree (h : RowOf X ⊕ X') : VecDegree 3 (I.carry h) :=
  kernel_degree _ _ (dual_degree I) h

private theorem physicalAt_degree {d : ℕ} {q : X → FormalVec X X'}
    {v : X' → FormalVec X X'} (hd : 3 ≤ d) (hq : ∀ x, VecDegree d (q x))
    (hv : ∀ y, VecDegree d (v y)) (h : RowOf X ⊕ X') :
    VecDegree d (I.physicalAt q v h) := by
  intro a
  have hc := (carry_degree I h a).mono hd
  cases h with
  | inl r => exact (kernel_degree I.rows q hq r a).sub hc
  | inr Y => exact (((outSpin_degree Y a).mono hd).sub (hv Y a)).sub hc

private theorem offset_degree (h : RowOf X ⊕ X') : VecDegree 3 (I.offset h) :=
  physicalAt_degree I (by decide) (ref_degree I) outSpin_degree h

private theorem mean_degree (x : X) : VecDegree 20 (I.mean x) := by
  have h0 (y : X) := kernel_degree (kerT I.full) I.offset (offset_degree I) y
  have h1 (y : X) := tang_degree (ref_degree I y) (h0 y)
  have h2 := kernel_degree I.ops.cov _ h1 x
  have h3 := tang_degree (ref_degree I x) h2
  intro a
  exact ((h3 a).neg).mono (by decide)

private theorem residual_degree (h : RowOf X ⊕ X') : VecDegree 20 (I.residual h) := by
  intro a
  exact (kernel_degree I.full I.mean (mean_degree I) h a).add
    ((offset_degree I h a).mono (by decide))

private theorem chart_degree (x : X) : VecDegree 20 (I.chart x) := by
  intro a
  have h := FormalDegreeBound.parameter.mul
    (tang_degree (ref_degree I x) (legVec_degree (.noise x)) a)
  exact (mean_degree I x a).add (h.mono (by decide))

private theorem fineSpin_degree (x : X) : VecDegree 150 (I.fineSpin x) := by
  intro a
  have h := (sqrt_degree (dot_degree (chart_degree I x) (chart_degree I x))).mul (ref_degree I x a)
  exact (h.mono (by decide)).add ((chart_degree I x a).mono (by decide))

private theorem blockMean_degree (Y : X') : VecDegree 150 (I.blockMean Y) :=
  kernel_degree _ _ (fineSpin_degree I) Y

private theorem blockDir_degree (Y : X') : VecDegree 1100 (I.blockDir Y) := by
  intro a
  have h := FormalDegreeBound.one.sub (dot_degree (blockMean_degree I Y) (blockMean_degree I Y))
  exact ((invSqrt_degree h).mul (blockMean_degree I Y a)).mono (by decide)

private theorem physical_degree (h : RowOf X ⊕ X') : VecDegree 1100 (I.physical h) :=
  physicalAt_degree I (by decide) (fun x a => (fineSpin_degree I x a).mono (by decide))
    (blockDir_degree I) h

private theorem cross_degree (f : RowOf X') : FormalDegreeBound 1104 (I.crossTerm f) := by
  have h (r : RowOf X ⊕ X') : VecDegree 1100
      (r.elim (kerVec I.rows I.fineSpin) (fun Y => outSpin Y - I.blockDir Y)) := by
    intro a
    cases r with
    | inl r => exact (kernel_degree I.rows I.fineSpin (fineSpin_degree I) r a).mono (by decide)
    | inr Y => exact ((outSpin_degree Y a).mono (by decide)).sub (blockDir_degree I Y a)
  have hb := kernel_degree (kerT I.ops.isoM) _ h f
  exact dot_degree (dual_degree I f)
    (fun a => (hb a).sub ((dual_degree I f a).mono (by decide)))

private theorem normal_degree (h : RowOf X' ⊕ X') : FormalDegreeBound 7 (I.normalTerm h) := by
  have hb := kernel_degree I.ops.isoN I.dual (dual_degree I) h
  exact (dot_degree hb hb).smul _

private theorem defect_degree (f : RowOf X') : FormalDegreeBound 7 (I.defectTerm f) := by
  have hm := kernel_degree (kerT I.ops.isoM) I.carry (carry_degree I) f
  have hn := kernel_degree (kerT I.ops.isoN) _ (kernel_degree I.ops.isoN I.dual (dual_degree I)) f
  exact (dot_degree (dual_degree I f) (fun a => ((dual_degree I f a).sub (hm a)).sub (hn a))).smul _

private theorem relative_degree (o : X) (r : Site 0 0) : VecDegree 451 (I.relative o r) :=
  tang_degree (fineSpin_degree I o) (fineSpin_degree I _)

private theorem square_degree (o : X) : FormalDegreeBound 903 (I.square o) := by
  apply FormalDegreeBound.smul
  apply FormalDegreeBound.sum
  intro i hi
  exact (dot_degree (relative_degree I o _) (relative_degree I o _)).add
    (dot_degree (relative_degree I o _) (relative_degree I o _))

private theorem polyAt_degree (o : X) {h : ℕ} (hh : h ≤ 3)
    (r : Fin h → Site 0 0 × Site 0 0) : FormalDegreeBound 3000 (I.polyAt o r) := by
  unfold FormalInput.polyAt
  apply FormalDegreeBound.sub
  · apply FormalDegreeBound.smul
    apply FormalDegreeBound.sum
    intro γ hγ
    have hb := FormalDegreeBound.product Finset.univ
      (fun i : Fin h => formalDot (I.relative o (sqMap γ (r i).1))
        (I.relative o (sqMap γ (r i).2)))
      (fun i _ => dot_degree (relative_degree I o _) (relative_degree I o _))
    exact hb.mono (by simp; omega)
  · split
    · exact ((square_degree I o).smul _).mono (by decide)
    · exact FormalDegreeBound.zero

private theorem radial_degree (x y : X) : FormalDegreeBound 7 (I.radial x y) := by
  have h : VecDegree 3 (I.ref x - I.ref y) :=
    fun a => (ref_degree I x a).sub (ref_degree I y a)
  exact (dot_degree h h).smul _

private theorem covRadial_degree (x y : X) : FormalDegreeBound 7 (I.covRadial x y) :=
  FormalDegreeBound.formalSum _ fun z => (radial_degree I z y).smul _

private theorem mixed_degree {d : ℕ} {U : X → FormalVec X X'} (hu : ∀ x, VecDegree d (U x))
    (w : X) : FormalDegreeBound (3 + d + 1) (I.mixed U w) :=
  FormalDegreeBound.formalSum _ fun x => (dot_degree (ref_degree I w) (hu x)).smul _

private theorem tangentForm_degree {d : ℕ} {U : X → FormalVec X X'}
    (hu : ∀ x, VecDegree d (U x)) (x : X) :
    FormalDegreeBound (2 * d + 15) (I.tangentForm U x) := by
  apply FormalDegreeBound.formalSum
  intro w
  have h1 := (dot_degree (ref_degree I w) (hu x)).smul (I.prec x w)
  have h2 : FormalDegreeBound (7 + (3 + d + 1))
      (formalSum fun z => I.ops.cov w z • I.mixed U z -
        formalSum fun w' => I.covRadial w w' * (I.ops.cov w' z • I.mixed U z)) := by
    apply FormalDegreeBound.formalSum
    intro z
    apply FormalDegreeBound.sub
    · exact ((mixed_degree I hu z).smul _).mono (by omega)
    · exact FormalDegreeBound.formalSum _ fun w' =>
        (covRadial_degree I w w').mul ((mixed_degree I hu z).smul _)
  exact (h1.mul h2).mono (by omega)

/-- The short and full formal exponents have a finite uniform total letter degree. -/
theorem exponent_degree (Y : X') : FormalDegreeBound 3000 (I.exponentAt Y) := by
  have hg : ∀ k, FormalDegreeBound 0 ((formalG : Formal X X') ^ k) :=
    fun k => by simpa using FormalDegreeBound.parameter.pow k
  have harea : FormalDegreeBound 3000
      (formalG ^ 2 * formalSum (fun x => I.siteWeight Y x •
        formalHalfLog (formalDot (I.chart x) (I.chart x)))) := by
    have h := (hg 2).mul (FormalDegreeBound.formalSum _ fun x =>
      (halfLog_degree (dot_degree (chart_degree I x) (chart_degree I x))).smul (I.siteWeight Y x))
    exact h.mono (by decide)
  have hcross : FormalDegreeBound 3000
      (formalSum fun f => I.bondWeight Y f • (I.crossTerm f + I.defectTerm f)) :=
    FormalDegreeBound.formalSum _ fun f =>
      (((cross_degree I f).mono (by decide)).add ((defect_degree I f).mono (by decide))).smul _
  have hnormal : FormalDegreeBound 3000
      (formalSum fun h => I.normalWeight Y h • I.normalTerm h) :=
    FormalDegreeBound.formalSum _ fun h => ((normal_degree I h).mono (by decide)).smul _
  have hpoly : FormalDegreeBound 3000
      (∑ p ∈ polyOrders, formalG ^ (2 + 2 * p.1 - 2 * p.2) *
        formalSum (fun o => I.siteWeight Y o •
          formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
            I.poly p.1 p.2 r • I.polyAt o r)) := by
    apply FormalDegreeBound.sum
    intro p hp
    have hh : p.2 ≤ 3 := by
      simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hg _).mul (FormalDegreeBound.formalSum _ fun o =>
      (FormalDegreeBound.formalSum _ fun r => (polyAt_degree I o hh r).smul _).smul _)
  have hsquare : FormalDegreeBound 3000
      ((1 / 2 : ℝ) • formalSum (fun h => I.rowWeight Y h •
        (formalDot (I.physical h) (I.physical h) -
          formalDot (kerVec I.full I.chart h + I.offset h)
            (kerVec I.full I.chart h + I.offset h) +
          formalDot (I.residual h) (I.residual h)))) := by
    apply FormalDegreeBound.smul
    apply FormalDegreeBound.formalSum
    intro h
    have hu : VecDegree 20 (kerVec I.full I.chart h + I.offset h) := fun a =>
      (kernel_degree I.full I.chart (chart_degree I) h a).add
        ((offset_degree I h a).mono (by decide))
    have h1 := dot_degree (physical_degree I h) (physical_degree I h)
    have h2 := dot_degree hu hu
    have h3 := dot_degree (residual_degree I h) (residual_degree I h)
    exact (((h1.mono (by decide)).sub (h2.mono (by decide))).add
      (h3.mono (by decide))).smul _
  have hdet : FormalDegreeBound 3000
      ((1 / 2 : ℝ) • (formalG ^ 2 * formalSum (fun x => I.siteWeight Y x •
        (I.covRadial x x - (1 / 2 : ℝ) • formalSum fun z =>
          I.covRadial x z * I.covRadial z x)))) := by
    apply FormalDegreeBound.smul
    refine (hg 2).mul (e := 3000) ?_
    apply FormalDegreeBound.formalSum
    intro x
    have h1 := (covRadial_degree I x x).mono (show 7 ≤ 3000 by decide)
    have h2 : FormalDegreeBound 14 (formalSum fun z =>
        I.covRadial x z * I.covRadial z x) :=
      FormalDegreeBound.formalSum _ fun z => (covRadial_degree I x z).mul (covRadial_degree I z x)
    exact (h1.sub ((h2.smul _).mono (by decide))).smul _
  have hprec : FormalDegreeBound 3000
      ((1 / 2 : ℝ) • formalSum (fun y => I.siteWeight Y y •
        (I.tangentForm I.chart y - I.tangentForm I.mean y))) := by
    apply FormalDegreeBound.smul
    apply FormalDegreeBound.formalSum
    intro y
    exact (((tangentForm_degree I (chart_degree I) y).mono (by decide)).sub
      ((tangentForm_degree I (mean_degree I) y).mono (by decide))).smul _
  exact (((((harea.sub hcross).sub hnormal).sub hpoly).sub hsquare).add hdet).sub hprec

end InputDegrees

end SigmaModel.StepEvaluation
