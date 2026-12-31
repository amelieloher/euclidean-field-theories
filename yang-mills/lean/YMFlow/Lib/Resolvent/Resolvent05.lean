module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04

/-!
# YMFlow.Lib.Resolvent.Resolvent05

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Gen.KerOp`
- `YMFlow.M2.Proofs.FormalTorus.DN.Row`
- `YMFlow.M2.Proofs.ScalingAll.Sym.Cov`
- `YMFlow.M1.Proofs.DerivNorm.Part1`
- `YMFlow.M1.Proofs.Hinv.Kernel`
- `YMFlow.M1.Proofs.KmStrip`
- `YMFlow.M2.Proofs.CritField.Gen.CT`
- `YMFlow.M2.Proofs.CritField.Gen.Inv`
- `YMFlow.M2.Proofs.CritField.Gen.Smooth`
- `YMFlow.M1.Proofs.Analytic.Cov`
- `YMFlow.M1.Proofs.CondLaw.Cond`
- `YMFlow.M1.Proofs.Fluctuation.TbRows`
- `YMFlow.M1.Proofs.Stability.Kernel`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Fin`
- `YMFlow.M1.Proofs.Cubes.Links`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Res`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent.Rep

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}

theorem norm_le' {A : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {a : 𝔏 → 𝔏 → V →L[ℝ] V} {S : ℝ} (h : Rep A a S) (hS : 0 ≤ S) : ‖A‖ ≤ S :=
  ContinuousLinearMap.opNorm_le_bound _ hS fun y =>
    lp.norm_le_of_forall_le (mul_nonneg hS (norm_nonneg _)) fun e => h.norm_apply_le y e

/-- Two operators represented by the same kernel are equal. -/
theorem ext {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {a : 𝔏 → 𝔏 → V →L[ℝ] V} {S S' : ℝ} (hA : Rep A a S) (hB : Rep B a S') : A = B := by
  ext y e
  rw [hA.apply, hB.apply]

end YMFlow.Lib.Resolvent.Rep

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}

/-- The identity is represented by the diagonal kernel. -/
theorem rep_id [DecidableEq 𝔏] :
    Rep (ContinuousLinearMap.id ℝ (lp (fun _ : 𝔏 => V) ∞))
      (fun e e' => if e = e' then ContinuousLinearMap.id ℝ V else 0) 1 := by
  refine ⟨fun e => ?_, fun e => ?_, fun y e => ?_⟩
  · exact summable_of_ne_finset_zero (s := {e}) fun e' he' => by
      rw [Finset.mem_singleton] at he'
      rw [if_neg (Ne.symm he'), norm_zero]
  · rw [tsum_eq_single e fun e' h => by rw [if_neg (Ne.symm h), norm_zero], if_pos rfl]
    exact ContinuousLinearMap.norm_id_le
  · rw [tsum_eq_single e fun e' h => by simp [if_neg (Ne.symm h)], if_pos rfl]
    rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.DN

open scoped ENNReal NNReal
variable {N : ℕ}

theorem card_pi_shiftLinks_le (l : ℕ) (x : Pt ℤ) (X : Finset (Link ℤ)) :
    ((Fintype.piFinset (fun _ : Fin l => shiftLinks x X)).card : ℝ≥0∞) ≤ (X.card : ℝ≥0∞) ^ l := by
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : (shiftLinks x X).card ≤ X.card := Finset.card_image_le
  exact_mod_cast Nat.pow_le_pow_left this l

end YMFlow.Lib.Resolvent.DN

namespace YMFlow.Lib.Resolvent

open YMFlow Matrix

theorem ewave_unit (k : Dir → ℝ) (c : Dir) : ewave k (unit c) = Complex.exp ((k c : ℂ) * Complex.I) := by
  unfold ewave kdot
  congr 2
  rw [Finset.sum_eq_single c]
  · simp [unit]
  · intro a _ ha; simp [unit, ha]
  · simp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
variable {N : ℕ}

theorem summable_of_ne_top {l : ℕ} (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (es : Fin l → Link ℤ) (h : ∑' t, fterm a l t es ≠ ⊤) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖ := by
  have h1 := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  exact (NNReal.summable_coe.2 h1).congr fun _ => coe_nnnorm _

theorem nnnorm_coverForm_le {l : ℕ} (hl : 1 ≤ l) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (es : Fin l → Link ℤ)
    (hs : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖) :
    (‖coverForm a l hl es‖₊ : ℝ≥0∞) ≤ ∑' t, fterm a l t es := by
  have h1 : ‖∑' t : Pt ℤ × Finset (Link ℤ),
        derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖ ≤
      ∑' t : Pt ℤ × Finset (Link ℤ),
      ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖ :=
    norm_tsum_le_tsum_norm (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es) hs
  have hs' : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖₊ :=
    NNReal.summable_coe.1 (hs.congr fun t => (coe_nnnorm
      (derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es)).symm)
  change (‖∑' t : Pt ℤ × Finset (Link ℤ),
        derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖₊ : ℝ≥0∞) ≤ _
  unfold fterm
  rw [← ENNReal.coe_tsum hs']
  refine ENNReal.coe_le_coe.2 ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_tsum]
  exact h1

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem stepKernel_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (U : Field (Torus (F.side m)) (SU N)) :
    F.stepKernel m hm1 U =
      ((noiseField N (F.side (m + 1)) (F.βs m)).prod (omegaLaw (F.side (m + 1)))).map
        fun p => p.1 * K.Q (F.side_succ hm1) U p.2 := rfl

theorem measurable_Q (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (U : Field (Torus (F.side m)) (SU N)) :
    Measurable fun ω : Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) U ω :=
  (K.Q_meas (F.side_succ hm1)).comp measurable_prodMk_left

theorem stepKernel_sym (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Θ : Sym (Torus (F.side (m + 1))))
    (U : Field (Torus (F.side m)) (SU N)) :
    F.stepKernel m hm1 ((Θ.lift (F.side_succ hm1)).pull U) =
      (F.stepKernel m hm1 U).map Θ.pull := by
  haveI := isProbabilityMeasure_noiseLaw (N := N) (F.βs m)
  haveI : IsProbabilityMeasure (omegaLaw (F.side (m + 1))) := by
    unfold omegaLaw; infer_instance
  rw [stepKernel_eq, stepKernel_eq]
  symm
  refine map_mul_equivariant _ _ Θ.pull (measurable_pull Θ) (cSym Θ) (measurable_cSym Θ)
    (fun X => cSym_map hl hr hi _ Θ X) (fun X ζ => pull_mul Θ X ζ) _ _ (measurable_Q F m hm1 U)
    (measurable_Q F m hm1 _) ?_
  exact (K.Q_sym (F.side_succ hm1) Θ U).symm

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow

theorem curlSq_nonneg (A : Link ℤ →₀ ℝ) : 0 ≤ curlSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter

/-- A pseudo-distance. -/
structure PDist {𝔏 : Type} (d : 𝔏 → 𝔏 → ℝ) : Prop where
  nonneg : ∀ e e', 0 ≤ d e e'
  self : ∀ e, d e e = 0
  symm : ∀ e e', d e e' = d e' e
  tri : ∀ e e' e'', d e e'' ≤ d e e' + d e' e''

theorem abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
  · have h1 : Real.exp t < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht
    rw [abs_of_neg ht, abs_of_nonpos (by linarith)]
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

theorem exp_sub_one_le_of_le {l ν d : ℝ} (hl : 0 ≤ l) (hlν : l ≤ ν) (hν : 0 < ν) :
    Real.exp (l * d) - 1 ≤ l / ν * Real.exp (ν * d) := by
  have ha : 0 ≤ l / ν := div_nonneg hl hν.le
  have hb : 0 ≤ 1 - l / ν := by rw [sub_nonneg, div_le_one hν]; exact hlν
  have := convexOn_exp.2 (Set.mem_univ (ν * d)) (Set.mem_univ 0) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
  have h2 : l / ν * (ν * d) = l * d := by field_simp
  rw [h2] at this
  nlinarith [Real.exp_pos (ν * d)]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {𝔏 : Type}
  [DecidableEq 𝔏]

/-- The diagonal kernel of a bounded weight. -/
def diagK (w : 𝔏 → ℝ) (e e' : 𝔏) : V →L[ℝ] V :=
  if e = e' then w e • ContinuousLinearMap.id ℝ V else 0

omit [CompleteSpace V] in
theorem diagK_rowSum {w : 𝔏 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ e, |w e| ≤ M) :
    RowSum (diagK (V := V) w) M := by
  refine ⟨hM, fun e => summable_of_ne_finset_zero (s := {e}) fun e' he' => ?_, fun e => ?_⟩
  · rw [Finset.mem_singleton] at he'
    rw [diagK, if_neg (Ne.symm he'), norm_zero]
  · rw [tsum_eq_single e fun e' h => by rw [diagK, if_neg (Ne.symm h), norm_zero], diagK, if_pos rfl]
    refine (norm_smul_le (w e) (ContinuousLinearMap.id ℝ V)).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_mul (hw e) ContinuousLinearMap.norm_id_le (norm_nonneg _) hM).trans
      (by rw [mul_one])

theorem kop_diagK_apply {w : 𝔏 → ℝ} {M : ℝ} (h : RowSum (diagK (V := V) w) M)
    (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) : h.kop y e = w e • y e := by
  rw [h.kop_apply, tsum_eq_single e fun e' h' => by
    simp [diagK, if_neg (Ne.symm h')], diagK, if_pos rfl]
  rfl

/-- **Combes–Thomas.** -/
theorem combesThomas {d : 𝔏 → 𝔏 → ℝ} (hd : PDist d)
    {H K : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞} {h : 𝔏 → 𝔏 → V →L[ℝ] V} {S : ℝ}
    (hH : Rep H h S) {ν Sν : ℝ} (hν : 0 < ν)
    (hws : ∀ e, Summable fun e' => ‖h e e'‖ * Real.exp (ν * d e e'))
    (hwS : ∀ e, ∑' e', ‖h e e'‖ * Real.exp (ν * d e e') ≤ Sν)
    (hK1 : K.comp H = ContinuousLinearMap.id ℝ _) (hK2 : H.comp K = ContinuousLinearMap.id ℝ _)
    {κ : ℝ} (hκ : ‖K‖ ≤ κ) {l : ℝ} (hl : 0 ≤ l) (hlν : l ≤ ν) (hsmall : κ * (l / ν * Sν) ≤ 1 / 2)
    (e e₀ : 𝔏) : ‖ent K e e₀‖ ≤ 2 * κ * Real.exp (-(l * d e e₀)) := by
  set R := d e e₀
  have hR : 0 ≤ R := hd.nonneg e e₀
  set m : 𝔏 → ℝ := fun x => min (d x e₀) R
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min (hd.nonneg x e₀) hR
  have hmR : ∀ x, m x ≤ R := fun x => min_le_right _ _
  set w : 𝔏 → ℝ := fun x => Real.exp (l * m x)
  set wi : 𝔏 → ℝ := fun x => Real.exp (-(l * m x))
  have hw : ∀ x, |w x| ≤ Real.exp (l * R) := fun x => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hmR x) hl
  have hwi : ∀ x, |wi x| ≤ 1 := fun x => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hl (hm0 x)
  have hW := diagK_rowSum (V := V) (Real.exp_pos (l * R)).le hw
  have hWi := diagK_rowSum (V := V) zero_le_one hwi
  set W := hW.kop
  set Wi := hWi.kop
  have hwwi : ∀ x, w x * wi x = 1 := fun x => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hWWi : W.comp Wi = ContinuousLinearMap.id ℝ _ := by
    ext y x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [kop_diagK_apply, kop_diagK_apply, smul_smul, hwwi, one_smul]
  have hWiW : Wi.comp W = ContinuousLinearMap.id ℝ _ := by
    ext y x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [kop_diagK_apply, kop_diagK_apply, smul_smul, mul_comm, hwwi, one_smul]
  set HW := W.comp (H.comp Wi)
  set KW := W.comp (K.comp Wi)
  -- the weights change `H` by little
  have hδ : ∀ x x', |w x * wi x' - 1| ≤ l / ν * Real.exp (ν * d x x') := fun x x' => by
    have h1 : w x * wi x' = Real.exp (l * (m x - m x')) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : |m x - m x'| ≤ d x x' := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      rw [abs_sub_le_iff]
      constructor
      · linarith [hd.tri x x' e₀]
      · linarith [hd.tri x' x e₀, hd.symm x' x]
    rw [h1]
    refine (abs_exp_sub_one_le _).trans ?_
    refine le_trans ?_ (exp_sub_one_le_of_le hl hlν hν)
    gcongr
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left h2 hl
  set δ : 𝔏 → 𝔏 → V →L[ℝ] V := fun x x' => (w x * wi x' - 1) • h x x'
  have hδn : ∀ x x', ‖δ x x'‖ ≤ l / ν * (‖h x x'‖ * Real.exp (ν * d x x')) := fun x x' => by
    refine (norm_smul_le (w x * wi x' - 1) (h x x')).trans ?_
    rw [Real.norm_eq_abs]
    calc |w x * wi x' - 1| * ‖h x x'‖ ≤ l / ν * Real.exp (ν * d x x') * ‖h x x'‖ :=
          mul_le_mul_of_nonneg_right (hδ x x') (norm_nonneg _)
      _ = _ := by ring
  have hHW : ∀ y x, HW y x = ∑' x', (w x * wi x') • h x x' (y x') := fun y x => by
    simp only [HW, ContinuousLinearMap.comp_apply]
    rw [kop_diagK_apply, hH.apply, ← Summable.tsum_const_smul _ (hH.summable_apply' _ x)]
    refine tsum_congr fun x' => ?_
    rw [kop_diagK_apply, map_smul, smul_smul]
  have hΔ : Rep (HW - H) δ (l / ν * Sν) := by
    refine ⟨fun x => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hδn x)
      ((hws x).mul_left _), fun x => ?_, fun y x => ?_⟩
    · refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hδn x)
        ((hws x).mul_left _)).tsum_le_tsum (hδn x) ((hws x).mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hwS x) (div_nonneg hl hν.le)
    · have hs1 : Summable fun x' => (w x * wi x') • h x x' (y x') :=
        ((hH.summable_apply y x).mul_left (Real.exp (l * R) * 1)).of_norm_bounded fun x' => by
          refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw x) (hwi x') (abs_nonneg _) (Real.exp_pos _).le
      show (HW y - H y) x = _
      rw [lp.coeFn_sub, Pi.sub_apply, hHW, hH.apply,
        ← hs1.tsum_sub (hH.summable_apply' y x)]
      refine tsum_congr fun x' => ?_
      simp only [δ, sub_smul, one_smul]
      rfl
  have hSν0 : 0 ≤ l / ν * Sν := by
    have := (tsum_nonneg fun x' => mul_nonneg (norm_nonneg (h e x')) (Real.exp_pos _).le).trans
      (hwS e)
    exact mul_nonneg (div_nonneg hl hν.le) this
  have hΔn : ‖HW - H‖ ≤ l / ν * Sν := hΔ.norm_le' hSν0
  -- the conjugated inverse
  have hKW : HW.comp KW = ContinuousLinearMap.id ℝ _ := by
    simp only [HW, KW]
    ext y x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have e1 : Wi (W (K (Wi y))) = K (Wi y) := by
      rw [← ContinuousLinearMap.comp_apply Wi W, hWiW, ContinuousLinearMap.id_apply]
    have e2 : H (K (Wi y)) = Wi y := by
      rw [← ContinuousLinearMap.comp_apply H K, hK2, ContinuousLinearMap.id_apply]
    have e3 : W (Wi y) = y := by
      rw [← ContinuousLinearMap.comp_apply W Wi, hWWi, ContinuousLinearMap.id_apply]
    rw [e1, e2, e3]
  have hKWeq : KW = K - K.comp ((HW - H).comp KW) := by
    have : H.comp KW = ContinuousLinearMap.id ℝ _ - (HW - H).comp KW := by
      rw [ContinuousLinearMap.sub_comp, hKW]; abel
    calc KW = (K.comp H).comp KW := by rw [hK1]; rfl
      _ = K.comp (H.comp KW) := rfl
      _ = K - K.comp ((HW - H).comp KW) := by
          rw [this, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hKWn : ‖KW‖ ≤ 2 * κ := by
    have h1 : ‖KW‖ ≤ κ + κ * (l / ν * Sν) * ‖KW‖ := by
      calc ‖KW‖ = ‖K - K.comp ((HW - H).comp KW)‖ := by rw [← hKWeq]
        _ ≤ ‖K‖ + ‖K‖ * (‖HW - H‖ * ‖KW‖) := (norm_sub_le _ _).trans (add_le_add le_rfl
            ((K.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
              ((HW - H).opNorm_comp_le _) (norm_nonneg _))))
        _ ≤ κ + κ * (l / ν * Sν * ‖KW‖) := add_le_add hκ (mul_le_mul hκ
            (mul_le_mul_of_nonneg_right hΔn (norm_nonneg _)) (by positivity) hκ0)
        _ = κ + κ * (l / ν * Sν) * ‖KW‖ := by ring
    nlinarith [norm_nonneg KW]
  -- the entry
  have hwe : w e = Real.exp (l * R) := by simp only [w, m, R, min_self]
  have hwi0 : wi e₀ = 1 := by
    simp only [wi, m, hd.self, min_eq_left hR, mul_zero, neg_zero, Real.exp_zero]
  have hent : ∀ X : V, ent KW e e₀ X = Real.exp (l * R) • ent K e e₀ X := fun X => by
    rw [ent_apply, ent_apply]
    simp only [KW, ContinuousLinearMap.comp_apply]
    rw [kop_diagK_apply, hwe]
    congr 2
    have : Wi (sg e₀ X) = sg e₀ X := by
      ext x
      rw [kop_diagK_apply, sg_apply_apply]
      by_cases hx : x = e₀
      · simp only [if_pos hx]
        rw [hx, hwi0, one_smul]
      · simp only [if_neg hx, smul_zero]
    rw [this]
  have hentn : ‖ent KW e e₀‖ ≤ ‖KW‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X => ?_
    rw [ent_apply]
    refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ e).trans ((KW.le_opNorm _).trans ?_)
    rw [sg_apply, lp.norm_single (by norm_num)]
  have h3 : Real.exp (l * R) * ‖ent K e e₀‖ ≤ 2 * κ := by
    have : ent KW e e₀ = Real.exp (l * R) • ent K e e₀ := ContinuousLinearMap.ext hent
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hentn
    exact hentn.trans hKWn
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h3

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.Rep

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {𝔏 : Type}
  [DecidableEq 𝔏]

omit [CompleteSpace V] in
/-- The kernel of a product, applied to a vector. -/
theorem comp_sg_apply {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {a b : 𝔏 → 𝔏 → V →L[ℝ] V} {S S' : ℝ} (hA : Rep A a S) (hB : Rep B b S') (e e'' : 𝔏) (X : V) :
    A (B (sg e'' X)) e = ∑' e', a e e' (b e' e'' X) := by
  rw [hA.apply]
  refine tsum_congr fun e' => ?_
  rw [hB.apply, tsum_single_eq]

omit [CompleteSpace V] in
/-- **The kernel identity** of `AB = 1`: `Σ_{e'} a(e,e') b(e',e'') X = δ_{e e''} X`. -/
theorem kernel_id {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {a b : 𝔏 → 𝔏 → V →L[ℝ] V} {S S' : ℝ} (hA : Rep A a S) (hB : Rep B b S')
    (hAB : A.comp B = ContinuousLinearMap.id ℝ _) (e e'' : 𝔏) (X : V) :
    ∑' e', a e e' (b e' e'' X) = if e = e'' then X else 0 := by
  rw [← hA.comp_sg_apply hB, ← ContinuousLinearMap.comp_apply, hAB, ContinuousLinearMap.id_apply,
    sg_apply_apply]

end YMFlow.Lib.Resolvent.Rep

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {𝔏 : Type}
  [DecidableEq 𝔏]

omit [CompleteSpace V] in
/-- Exponentially decaying entries are row-summable. -/
theorem rowSum_of_decay {K : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞} {w : 𝔏 → 𝔏 → ℝ}
    {C Nc : ℝ} (hC : 0 ≤ C) (hNc : 0 ≤ Nc) (hK : ∀ e e', ‖ent K e e'‖ ≤ C * w e e')
    (hw : ∀ e, Summable (w e)) (hN : ∀ e, ∑' e', w e e' ≤ Nc) : RowSum (ent K) (C * Nc) := by
  refine ⟨mul_nonneg hC hNc, fun e => ?_, fun e => ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hK e) ((hw e).mul_left C)
  · calc ∑' e', ‖ent K e e'‖ ≤ ∑' e', C * w e e' :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hK e) ((hw e).mul_left C)).tsum_le_tsum
            (hK e) ((hw e).mul_left C)
      _ = C * ∑' e', w e e' := tsum_mul_left
      _ ≤ C * Nc := mul_le_mul_of_nonneg_left (hN e) hC

/-- **A two-sided inverse with row-summable entries is represented by its entries.** -/
theorem rep_inv {H K : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {h : 𝔏 → 𝔏 → V →L[ℝ] V} {S S' : ℝ} (hH : Rep H h S)
    (hHK : H.comp K = ContinuousLinearMap.id ℝ _) (hKH : K.comp H = ContinuousLinearMap.id ℝ _)
    (hk : RowSum (ent K) S') : Rep K (ent K) S' := by
  have hsg : ∀ e'' X, hk.kop (sg e'' X) = K (sg e'' X) := fun e'' X => by
    ext e'
    rw [hk.kop_apply, tsum_single_eq, ent_apply]
  have hc := Rep.comp hH hk.rep hk.nonneg
  have he : (fun e e'' => ∑' e', (h e e').comp (ent K e' e'')) =
      fun e e' => if e = e' then ContinuousLinearMap.id ℝ V else 0 := by
    rw [← hc.ent_eq, ← (rep_id (V := V) (𝔏 := 𝔏)).ent_eq]
    funext e e''
    ext X
    rw [ent_apply, ent_apply, ContinuousLinearMap.comp_apply, hsg, ← ContinuousLinearMap.comp_apply,
      hHK]
  rw [he] at hc
  have h1 : H.comp hk.kop = ContinuousLinearMap.id ℝ _ := hc.ext rep_id
  have h2 : hk.kop = K := by
    calc hk.kop = (K.comp H).comp hk.kop := by rw [hKH]; rfl
      _ = K.comp (H.comp hk.kop) := rfl
      _ = K := by rw [h1]; rfl
  have h3 := hk.rep
  rw [h2] at h3
  exact h3

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝔏 : Type} [DecidableEq 𝔏]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The entries of a smooth family of operators are smooth.** -/
theorem contDiffOn_inner_ent {A : P → lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞} {s : Set P}
    {n : WithTop ℕ∞} (hA : ContDiffOn ℝ n A s) (e e' : 𝔏) (X X' : V) :
    ContDiffOn ℝ n (fun y => inner ℝ (ent (A y) e e' X) X') s := by
  have h1 : ContDiffOn ℝ n (fun y => A y (sg e' X)) s := hA.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ n (fun y => ent (A y) e e' X) s :=
    (ev (V := V) e).contDiff.comp_contDiffOn h1
  exact h2.inner ℝ contDiffOn_const

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory Matrix
open YMFlow

theorem comp_idK (K : Kern) : K.comp Kern.idK = K := by
  funext e f
  unfold Kern.comp Kern.idK
  rw [tsum_eq_single f]
  · simp
  · intro g hg
    simp [hg]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

instance  instIsMarkovKernelCoarseProdFineΩSideHAddNatOfNatCondKer (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) : IsMarkovKernel (YMFlow.Lib.Misc.condKer F m hm1) :=
  ⟨fun V => YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow

/-- The coarse links `f` with `T̄(f,e)` possibly nonzero. -/
def colSet (p : BlockParams) (e : Link ℤ) : Finset (Link ℤ) :=
  (Fintype.piFinset fun l : Dir =>
    Finset.Icc (YMFlow.Lib.Misc.cellOf p.b e.1 l - (RT p + p.b : ℕ)) (YMFlow.Lib.Misc.cellOf p.b e.1 l + (RT p + p.b : ℕ))) ×ˢ
    Finset.univ

theorem mem_colSet (p : BlockParams) (hb : 1 ≤ p.b) {f e : Link ℤ} (h : p.TbKern f e ≠ 0) :
    f ∈ colSet p e := by
  have hd := TbKern_ne_zero_dist p h
  refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => ?_, Finset.mem_univ _⟩
  have h1 := YMFlow.Lib.LatticeSym.abs_le_of_pdist_le hd l
  have hb' : (0 : ℤ) < p.b := by exact_mod_cast hb
  have h3 := Int.emod_def (e.1 l) (p.b : ℤ)
  have h4 := Int.emod_nonneg (e.1 l) hb'.ne'
  have h5 := Int.emod_lt_of_pos (e.1 l) hb'
  simp only [coarseZ] at h1
  rw [abs_le] at h1
  simp only [YMFlow.Lib.Misc.cellOf]
  set q := e.1 l / (p.b : ℤ)
  set y := f.1 l
  have key : |q - y| ≤ |(p.b : ℤ) * (q - y)| := by
    rw [abs_mul, abs_of_pos hb']
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hb)
  have key2 : |(p.b : ℤ) * (q - y)| ≤ (RT p + p.b : ℕ) := by
    rw [abs_le]; push_cast; constructor <;> nlinarith
  rw [Finset.mem_Icc]
  have := key.trans key2
  rw [abs_le] at this
  constructor <;> linarith

theorem TbKern_col_zero (p : BlockParams) (hb : 1 ≤ p.b) (e : Link ℤ) :
    ∀ f ∉ colSet p e, p.TbKern f e = 0 := fun f hf => by
  by_contra h
  exact hf (mem_colSet p hb h)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow Matrix MeasureTheory

theorem volume_kbox : (volume (kbox : Set (Dir → ℝ))).toReal = (2 * Real.pi) ^ 4 := by
  unfold kbox
  rw [Real.volume_Icc_pi]
  simp only [sub_neg_eq_add]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi + Real.pi)]
  simp
  ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology ComplexConjugate
open Filter
variable {α : Type} [Fintype α]

/-- Schur's test for a nonnegative symmetric kernel. -/
theorem schur_fin {g : α → α → ℝ} (h0 : ∀ p q, 0 ≤ g p q) (hs : ∀ p q, g p q = g q p) {S : ℝ}
    (hS : ∀ p, ∑ q, g p q ≤ S) (u : α → ℝ) : ∑ p, ∑ q, g p q * (u p * u q) ≤ S * ∑ p, u p ^ 2 := by
  have h1 : ∑ p, ∑ q, g p q * (u p * u q) ≤ ∑ p, ∑ q, (g p q * u p ^ 2 / 2 + g q p * u q ^ 2 / 2) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
      rw [hs q p]
      nlinarith [mul_nonneg (h0 p q) (sq_nonneg (u p - u q))]
  refine h1.trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => g q p * u q ^ 2 / 2), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_div, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right (hS p) (sq_nonneg (u p))
  linarith

/-- The form of a real symmetric matrix at a complex vector is real. -/
theorem form_real {H : α → α → ℝ} (hs : ∀ p q, H p q = H q p) (v : α → ℂ) :
    ∑ p, ∑ q, conj (v p) * ((H p q : ℂ) * v q) =
      ((∑ p, ∑ q, (v p).re * H p q * (v q).re + ∑ p, ∑ q, (v p).im * H p q * (v q).im : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    ring
  · rw [Complex.ofReal_im, Complex.im_sum]
    have h1 : ∑ p, (∑ q, conj (v p) * ((H p q : ℂ) * v q)).im =
        ∑ p, ∑ q, (H p q * ((v p).re * (v q).im)) - ∑ p, ∑ q, (H p q * ((v q).re * (v p).im)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.im_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
      ring
    rw [h1, Finset.sum_comm (f := fun p q => H p q * ((v q).re * (v p).im)), sub_eq_zero]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hs]

/-- The lower bound of the weighted form. -/
theorem form_weight {H d : α → α → ℝ} (hd : PDist d) (hs : ∀ p q, H p q = H q p) {cH c₁ l : ℝ} (hl : 0 ≤ l)
    (hlow : ∀ x : α → ℝ, cH * ∑ p, x p ^ 2 ≤ ∑ p, ∑ q, x p * H p q * x q) (hup : ∀ p, ∑ q, |H p q| ≤ c₁)
    (hpert : ∀ p, ∑ q, |H p q| * (Real.exp (l * d p q) - 1) ≤ cH / 4) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖)
    {a : α → ℝ} (ha : ∀ p q, |a p - a q| ≤ l * d p q) (v : α → ℂ) :
    cH / 4 * ∑ p, ‖v p‖ ^ 2 ≤ ‖∑ p, conj (v p) * ∑ q, zH H z p q * ((Real.exp (a p - a q) : ℝ) * v q)‖ := by
  classical
  set n := ∑ p, ‖v p‖ ^ 2
  set h := ∑ p, ∑ q, (v p).re * H p q * (v q).re + ∑ p, ∑ q, (v p).im * H p q * (v q).im
  set E := ∑ p, ∑ q, conj (v p) * ((H p q : ℂ) * (((Real.exp (a p - a q) - 1 : ℝ) : ℂ) * v q))
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : n = ∑ p, (v p).re ^ 2 + ∑ p, (v p).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have e1 : ∑ p, conj (v p) * ∑ q, zH H z p q * ((Real.exp (a p - a q) : ℝ) * v q) = (z * n - h) - E := by
    have e2 : z * (n : ℂ) = ∑ p, conj (v p) * (z * v p) := by
      simp only [n]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := Complex.conj_mul' (v p)
      rw [← this]; ring
    rw [e2, ← form_real hs v, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub]
    congr 1
    have e3 : ∑ q, zH H z p q * ((Real.exp (a p - a q) : ℝ) * v q) = ∑ q, ((if p = q then z else 0) * v q -
        ((H p q : ℂ) * v q + (H p q : ℂ) * (((Real.exp (a p - a q) - 1 : ℝ) : ℂ) * v q))) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold zH
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl, sub_self, Real.exp_zero]; push_cast; ring
      · rw [if_neg hpq]; push_cast; ring
    rw [e3, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hE : ‖E‖ ≤ cH / 4 * n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => norm_sum_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_)
      (schur_fin (g := fun p q => |H p q| * (Real.exp (l * d p q) - 1)) (fun p q => mul_nonneg (abs_nonneg _)
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hl (hd.nonneg p q))))) (fun p q => by rw [hs, hd.symm]) hpert
        fun p => ‖v p‖)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have : |Real.exp (a p - a q) - 1| ≤ Real.exp (l * d p q) - 1 :=
      (abs_exp_sub_one_le _).trans (sub_le_sub_right (Real.exp_le_exp.2 (ha p q)) 1)
    calc ‖v p‖ * (|H p q| * (|Real.exp (a p - a q) - 1| * ‖v q‖))
        ≤ ‖v p‖ * (|H p q| * ((Real.exp (l * d p q) - 1) * ‖v q‖)) := by gcongr
      _ = _ := by ring
  have h1 : cH * n ≤ h := by
    rw [hsq, mul_add]; exact add_le_add (hlow _) (hlow _)
  have hS : ∀ x : α → ℝ, ∑ p, ∑ q, x p * H p q * x q ≤ c₁ * ∑ p, x p ^ 2 := fun x => by
    have := schur_fin (g := fun p q => |H p q|) (fun _ _ => abs_nonneg _) (fun p q => by rw [hs]) hup fun p => |x p|
    simp only [sq_abs] at this
    refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_) this
    rw [← abs_mul, ← abs_mul]
    exact (le_abs_self _).trans (le_of_eq (by ring_nf))
  have h2 : h ≤ c₁ * n := by
    rw [hsq, mul_add]; exact add_le_add (hS _) (hS _)
  have h3 : cH / 2 * n ≤ ‖z * n - h‖ := by
    have e : z * (n : ℂ) - h = (z - c₁) * n + ((c₁ * n - h : ℝ) : ℂ) := by push_cast; ring
    have h4 : ‖(z - c₁) * (n : ℂ)‖ = ‖z - c₁‖ * n := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
    have h5 : ‖((c₁ * n - h : ℝ) : ℂ)‖ = c₁ * n - h := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h6 := norm_sub_le_norm_add ((z - c₁) * (n : ℂ)) ((c₁ * n - h : ℝ) : ℂ)
    rw [e]
    have h7 := mul_le_mul_of_nonneg_right hz hn
    linarith
  rw [e1]
  have h8 := norm_sub_norm_le (z * (n : ℂ) - h) E
  linarith

/-- **The inverse on a finite set**, with the decay. -/
theorem fin_inv {H d : α → α → ℝ} (hd : PDist d) (hs : ∀ p q, H p q = H q p) {cH c₁ l : ℝ} (hc : 0 < cH) (hl : 0 ≤ l)
    (hlow : ∀ x : α → ℝ, cH * ∑ p, x p ^ 2 ≤ ∑ p, ∑ q, x p * H p q * x q) (hup : ∀ p, ∑ q, |H p q| ≤ c₁)
    (hpert : ∀ p, ∑ q, |H p q| * (Real.exp (l * d p q) - 1) ≤ cH / 4) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) :
    ∃ R : α → α → ℂ, (∀ p q, ∑ a, zH H z p a * R a q = open Classical in if p = q then 1 else 0) ∧
      (∀ p q, ∑ a, R p a * zH H z a q = open Classical in if p = q then 1 else 0) ∧
      ∀ p q, ‖R p q‖ ≤ 4 / cH * Real.exp (-(l * d p q)) := by
  classical
  let M : Matrix α α ℂ := Matrix.of (zH H z)
  have hinj : Function.Injective M.mulVec := by
    refine (injective_iff_map_eq_zero M.mulVecLin).2 fun v hv => ?_
    have h1 := form_weight hd hs hl hlow hup hpert hz (a := fun _ => 0)
      (fun p q => by rw [sub_self, abs_zero]; exact mul_nonneg hl (hd.nonneg p q)) v
    have h2 : ∀ p, ∑ q, zH H z p q * ((Real.exp ((0 : ℝ) - 0) : ℝ) * v q) = 0 := fun p => by
      have := congrFun hv p
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa using this
    simp only [h2, mul_zero, Finset.sum_const_zero, norm_zero] at h1
    have h3 : ∑ p, ‖v p‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext p
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 p (Finset.mem_univ p)
    simpa using this
  have hU : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det M).1 hU
  have m1 := Matrix.mul_nonsing_inv M hdet
  have m2 := Matrix.nonsing_inv_mul M hdet
  have k1 : ∀ p q, ∑ a, zH H z p a * M⁻¹ a q = if p = q then 1 else 0 := fun p q => by
    have := congrFun (congrFun m1 p) q
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  refine ⟨(M⁻¹ : Matrix α α ℂ), k1, fun p q => ?_, fun p q => ?_⟩
  · have := congrFun (congrFun m2 p) q
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  · set a : α → ℝ := fun p => l * d p q
    set v : α → ℂ := fun p => (Real.exp (a p) : ℝ) * M⁻¹ p q
    have ha : ∀ p p', |a p - a p'| ≤ l * d p p' := fun p p' => by
      have t1 := hd.tri p p' q
      have t2 := hd.tri p' p q
      rw [hd.symm p' p] at t2
      rw [← mul_sub, abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hl
    have h1 := form_weight hd hs hl hlow hup hpert hz ha v
    have h2 : ∀ p, ∑ p', zH H z p p' * ((Real.exp (a p - a p') : ℝ) * v p') = if p = q then 1 else 0 := fun p => by
      have : ∀ p', zH H z p p' * ((Real.exp (a p - a p') : ℝ) * v p') =
          (Real.exp (a p) : ℝ) * (zH H z p p' * M⁻¹ p' q) := fun p' => by
        have e : ((Real.exp (a p - a p') : ℝ) : ℂ) * (Real.exp (a p') : ℝ) = (Real.exp (a p) : ℝ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
        calc _ = zH H z p p' * ((((Real.exp (a p - a p') : ℝ) : ℂ) * (Real.exp (a p') : ℝ)) * M⁻¹ p' q) := by
              simp only [v]; ring
          _ = _ := by rw [e]; ring
      rw [Finset.sum_congr rfl fun p' _ => this p', ← Finset.mul_sum, k1]
      by_cases hpq : p = q
      · rw [if_pos hpq, hpq]; simp [a, hd.self]
      · rw [if_neg hpq, mul_zero]
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, RCLike.norm_conj] at h1
    set n := ∑ p, ‖v p‖ ^ 2
    have h3 : ∀ p, ‖v p‖ ^ 2 ≤ n := fun p =>
      Finset.single_le_sum (f := fun p => ‖v p‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have h4 : cH / 4 * ‖v q‖ ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have hpos : 0 < ‖v q‖ := by
        rcases (norm_nonneg (v q)).eq_or_lt with h0 | h0
        · rw [← h0] at hcon; norm_num at hcon
        · exact h0
      have := mul_le_mul_of_nonneg_left (h3 q) (by linarith : 0 ≤ cH / 4)
      nlinarith
    have h5 : ‖v p‖ ≤ 4 / cH := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h6 : ‖v q‖ ≤ 4 / cH := by rw [le_div_iff₀ hc]; linarith
      have h7 : n ≤ 4 / cH * ‖v q‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      calc ‖v p‖ ^ 2 ≤ n := h3 p
        _ ≤ 4 / cH * ‖v q‖ := h7
        _ ≤ 4 / cH * (4 / cH) := by gcongr
        _ = _ := by ring
    have h8 : ‖v p‖ = Real.exp (a p) * ‖M⁻¹ p q‖ := by
      simp only [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h8] at h5
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h5

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {N : ℕ} {L : ℕ+}

/-- `U_{[k]}`: `U` on the links internal to the cube `k`, `1` elsewhere. -/
def restrictK (R : ℕ) (k : CubeIdx (L : ℕ) R) (U : Field (Torus L) (SU N)) :
    Field (Torus L) (SU N) := by
  classical
  exact fun e => if InternalK R k e then U e else 1

/-- The image link of `f` under `Θ`, as a positively oriented link. -/
def symLink (Θ : Sym (Torus L)) (f : Link (Torus L)) : Link (Torus L) := (Θ.applyLink f).1

theorem symLink_snd {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) (f : Link (Torus L)) :
    (symLink Θ f).2 = f.2 := by
  obtain ⟨x, α⟩ := f
  cases hf : Θ.flip α <;> simp [symLink, Sym.applyLink, hΘ, hf]

theorem pull_symLink {G : Type} [Group G] {Θ : Sym (Torus L)} (U : Link (Torus L) → G)
    (f : Link (Torus L)) :
    Θ.pull U f = if (Θ.applyLink f).2 then U (symLink Θ f) else (U (symLink Θ f))⁻¹ := rfl

theorem cubeSym_perm (R : ℕ) (k : CubeIdx (L : ℕ) R) : (cubeSym R k).perm = 1 := rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

/-- A symmetric kernel with exponential decay, bounded below by `cH`, with row sums at most `c₁`. -/
structure HData (d : ι → ι → ℝ) (Sd : ℝ → ℝ) (H : ι → ι → ℝ) (M ν cH c₁ : ℝ) : Prop where
  hd : PDist d
  hS : ERows d Sd
  symm : ∀ p q, H p q = H q p
  hM : 0 ≤ M
  hν : 0 < ν
  dec : ∀ p q, |H p q| ≤ M * Real.exp (-(2 * ν * d p q))
  hc : 0 < cH
  low : ∀ (s : Finset ι) (x : ι → ℝ), cH * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ q ∈ s, x p * H p q * x q
  up : M * Sd (2 * ν) ≤ c₁
  hcc : cH ≤ c₁

/-- The rate of the resolvents. -/
def rrate (Sd : ℝ → ℝ) (M ν cH : ℝ) : ℝ := min ν (ν * (cH / (4 * (M * Sd ν + 1))))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.HData

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H : ι → ι → ℝ} {M ν cH c₁ : ℝ}

theorem rrate_pos (h : HData d Sd H M ν cH c₁) : 0 < rrate Sd M ν cH := by
  have h1 := h.hν
  have h2 := h.hc
  have h3 := mul_nonneg h.hM (h.hS ν h1).1
  exact lt_min h1 (by positivity)

theorem rrate_le (_h : HData d Sd H M ν cH c₁) : rrate Sd M ν cH ≤ ν := min_le_left _ _

theorem kdec (h : HData d Sd H M ν cH c₁) : KDec d (fun p q => (H p q : ℂ)) M (2 * ν) := fun p q => by
  rw [Complex.norm_real]; exact h.dec p q

theorem rs (h : HData d Sd H M ν cH c₁) : RS (fun p q => (H p q : ℂ)) (M * Sd (2 * ν)) :=
  h.kdec.rs h.hS h.hM (by linarith [h.hν])

theorem sum_le (h : HData d Sd H M ν cH c₁) (s : Finset ι) (p : ι) : ∑ q ∈ s, |H p q| ≤ c₁ := by
  have h1 := h.rs
  have h2 : ∀ q, ‖(H p q : ℂ)‖ = |H p q| := fun q => Complex.norm_real _
  have h3 := (h1.summ p).sum_le_tsum s fun _ _ => norm_nonneg _
  simp only [h2] at h3
  exact h3.trans ((le_of_eq (tsum_congr fun q => (h2 q).symm)).trans ((h1.rows p).trans h.up))

theorem pert_le (h : HData d Sd H M ν cH c₁) (s : Finset ι) (p : ι) :
    ∑ q ∈ s, |H p q| * (Real.exp (rrate Sd M ν cH * d p q) - 1) ≤ cH / 4 := by
  have hν := h.hν
  set l := rrate Sd M ν cH
  obtain ⟨s0, s1⟩ := h.hS ν hν
  have hl := h.rrate_pos
  have h1 : ∀ q, |H p q| * (Real.exp (l * d p q) - 1) ≤ l / ν * M * Real.exp (-(ν * d p q)) := fun q => by
    have e1 := exp_sub_one_le_of_le (d := d p q) hl.le h.rrate_le hν
    have e0 : 0 ≤ Real.exp (l * d p q) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hl.le (h.hd.nonneg _ _)))
    calc _ ≤ M * Real.exp (-(2 * ν * d p q)) * (l / ν * Real.exp (ν * d p q)) :=
          mul_le_mul (h.dec p q) e1 e0 (mul_nonneg h.hM (Real.exp_pos _).le)
      _ = l / ν * M * (Real.exp (-(2 * ν * d p q)) * Real.exp (ν * d p q)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ q ∈ s, Real.exp (-(ν * d p q)) ≤ Sd ν :=
    ((s1 p).1.sum_le_tsum s fun _ _ => (Real.exp_pos _).le).trans (s1 p).2
  have h3 : 0 ≤ l / ν * M := mul_nonneg (div_nonneg hl.le hν.le) h.hM
  refine (mul_le_mul_of_nonneg_left h2 h3).trans ?_
  have h4 : l ≤ ν * (cH / (4 * (M * Sd ν + 1))) := min_le_right _ _
  have h5 : l / ν ≤ cH / (4 * (M * Sd ν + 1)) := by
    rw [div_le_iff₀ hν]; linarith
  have h6 : 0 ≤ M * Sd ν := mul_nonneg h.hM s0
  have hc := h.hc
  calc l / ν * M * Sd ν = l / ν * (M * Sd ν) := by ring
    _ ≤ cH / (4 * (M * Sd ν + 1)) * (M * Sd ν) := by gcongr
    _ ≤ cH / (4 * (M * Sd ν + 1)) * (M * Sd ν + 1) := by gcongr; linarith
    _ = cH / 4 := by field_simp

end YMFlow.Lib.Resolvent.HData
