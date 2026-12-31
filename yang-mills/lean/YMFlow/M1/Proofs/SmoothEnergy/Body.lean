module

public import YMFlow.M1.Proofs.SmoothEnergy.Basic
public import YMFlow.M1.Proofs.SmoothEnergy.CoordGood
public import YMFlow.M1.Statements.Energy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YMFlow.Lib.SUChart.SUChart06

/-!
# SmoothEnergy: `MixedBody` and `CoordBody` from the `Good` bounds of the mixed derivatives of `H - S`
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isCk_const_sub {R : Type} [DecidableEq R] {k : WithTop ℕ∞} {Υ G : Field R (SU N) → ℝ}
    {X : Finset (Link R)} {c : ℝ} (hG : ∀ U, G U = c - Υ U) (hΥ : IsCk k Υ X) : IsCk k G X := by
  intro U
  have : chart G X U = fun a => c - chart Υ X U a := funext fun a => hG _
  rw [this]
  exact contDiffAt_const.sub (hΥ U)

theorem good_mono_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {D D' B B' : ℝ} {φ : α → ℝ} (hDD : D ≤ D') (h : Good μ D' B φ) (hB : B ≤ B') :
    Good μ D B' φ := by
  refine ⟨h.1, ?_⟩
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hDD) h.1).trans
    (h.2.trans (ENNReal.ofReal_le_ofReal hB))

theorem good_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {D B : ℝ} {φ c : α → ℝ}
    (hc : Measurable c) (hc1 : ∀ x, |c x| ≤ 1) (h : Good μ D B φ) :
    Good μ D B (fun x => c x * φ x) := by
  refine ⟨hc.aestronglyMeasurable.mul h.1, le_trans (eLpNorm_mono fun x => ?_) h.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc1 x)

theorem inner_le_one {X Y : Lie N} (hX : ‖X‖ = 1) (hY : ‖Y‖ ≤ 1) : |inner ℝ X Y| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans (by rw [hX, one_mul]; exact hY)

section Body

variable {R : Type} [Fintype (Link R)] [DecidableEq R]

omit [Fintype (Link R)] [DecidableEq R] in
theorem abs_coef_le {j : ℕ} (es : Fin j → Link R)
    (As : Fin j → Field R (SU N) → Field R (Lie N)) (hA : ∀ i U, IsUnitFieldAt (es i) (As i U))
    (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) (U : Field R (SU N)) (a : Fin j → LieIdx N) :
    |∏ i, inner ℝ (b (a i)) (As i U (es i))| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => inner_le_one (b.orthonormal.1 _) (hA i U).2

omit [Fintype (Link R)] in
theorem unit_basis {j : ℕ} (es : Fin j → Link R) (b : OrthonormalBasis (LieIdx N) ℝ (Lie N))
    (a : Fin j → LieIdx N) (i : Fin j) : IsUnitFieldAt (es i) (atLink (es i) (b (a i))) :=
  ⟨fun f hf => by simp [atLink, hf], by simp [atLink, b.orthonormal.1 (a i)]⟩

theorem mixedBody_of_good (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) {F : Flow K} {m : ℕ}
    {hm : F.Def m} {D Cm : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ Cm)
    (hCk : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hGood : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
      (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
      Good (F.law m hm) D (SmoothEnergy.bound F m D Cm) (mixedDeriv (SmoothEnergy.gap F m hm) As)) :
    SmoothEnergy.MixedBody F m hm D Cm := by
  refine ⟨hCk, fun j hj1 hj5 es As hA => hGood j hj1 hj5 es As hA, fun j hj1 hj5 es As hA => ?_⟩
  have hexp : ∀ (U : Field (Torus (F.side m)) (SU N)) (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)),
      mixedDeriv (SmoothEnergy.gap F m hm) (fun i => As i U) U = ∑ a : Fin j → LieIdx N,
        (∏ i, inner ℝ (b (a i)) (As i U (es i))) *
          mixedDeriv (SmoothEnergy.gap F m hm) (fun i => atLink (es i) (b (a i))) U := fun U b =>
    mixedDeriv_expand hN h j _ U ((Lib.SUChart.contDiffAt_chartF hCk U).of_le (by exact_mod_cast hj5.trans (by norm_num)))
      b es (fun i => As i U) (fun i => hA i U)
  refine ⟨fun b U => ⟨fun a => ∏ i, inner ℝ (b (a i)) (As i U (es i)), fun a => abs_coef_le es As hA b U a,
    hexp U b⟩, fun hAm => ?_⟩
  have hfun : (fun U => mixedDeriv (SmoothEnergy.gap F m hm) (fun i => As i U) U) = fun U =>
      ∑ a : Fin j → LieIdx N, (∏ i, inner ℝ (lieBasis N (a i)) (As i U (es i))) *
        mixedDeriv (SmoothEnergy.gap F m hm) (fun i => atLink (es i) (lieBasis N (a i))) U :=
    funext fun U => hexp U (lieBasis N)
  rw [hfun]
  have hnn : 0 ≤ SmoothEnergy.bound F m D Cm := mul_nonneg hC (Real.exp_pos _).le
  have hs := good_sum (μ := F.law m hm) (D := D) hD (Finset.univ : Finset (Fin j → LieIdx N))
    (fun _ => SmoothEnergy.bound F m D Cm) (fun _ => hnn)
    (fun a U => (∏ i, inner ℝ (lieBasis N (a i)) (As i U (es i))) *
        mixedDeriv (SmoothEnergy.gap F m hm) (fun i => atLink (es i) (lieBasis N (a i))) U)
    (fun a _ => good_mul_bdd
      (Finset.measurable_prod _ fun i _ =>
        Measurable.const_inner ((measurable_pi_apply (es i)).comp (hAm i)))
      (fun U => abs_coef_le es As hA (lieBasis N) U a)
      (hGood j hj1 hj5 es _ (fun i => unit_basis es (lieBasis N) a i)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hs
  convert hs using 2
  push_cast
  rfl

theorem coordBody_of_good (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (hMix : Mixed.Stmt N)
    {F : Flow K} {m : ℕ} {hm : F.Def m} {D Cm : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ Cm)
    (hCk : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hGood : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
      (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
      Good (F.law m hm) D (SmoothEnergy.bound F m D Cm) (mixedDeriv (SmoothEnergy.gap F m hm) As))
    (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) :
    SmoothEnergy.CoordBody F m hm b D ((∑ j ∈ Finset.range 6, Kc N j) * Cm) := by
  have hnn : 0 ≤ SmoothEnergy.bound F m D Cm := mul_nonneg hC (Real.exp_pos _).le
  have hcg := coord_good hN h hMix (μ := F.law m hm) hD hnn (SmoothEnergy.gap F m hm)
    (fun U => (Lib.SUChart.contDiffAt_chartF hCk U).of_le (by exact_mod_cast (by norm_num : (5 : ℕ∞) ≤ 6)))
    hGood
  intro j hj1 hj5 es as
  have hg := hcg j hj1 hj5 es (fun i => b (as i)) (fun i => (b.orthonormal.1 (as i)).le)
  refine ⟨hg.1, hg.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold SmoothEnergy.bound at hnn ⊢
  have hK : Kc N j ≤ ∑ j ∈ Finset.range 6, Kc N j :=
    Finset.single_le_sum (f := Kc N) (fun i _ => Kc_nonneg N i) (Finset.mem_range.2 (by omega))
  have := Real.exp_pos (-(Real.log (F.βs m) ^ D))
  calc Kc N j * (Cm * Real.exp (-(Real.log (F.βs m) ^ D)))
      ≤ (∑ j ∈ Finset.range 6, Kc N j) * (Cm * Real.exp (-(Real.log (F.βs m) ^ D))) :=
        mul_le_mul_of_nonneg_right hK hnn
    _ = _ := by ring

end Body

end YMFlow.M1.SmoothEnergy
