module

public import SigmaModel.Statements.Excess.Sides
public import SigmaModel.Proofs.Excess.Sides.TVLimit
public import SigmaModel.Proofs.Excess.Sides.SquareContainment
public import SigmaModel.Proofs.Reflection.Limits.Convergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! `CountSidesLimit`, L7307: sum the comparable-side errors and identify the
TV limits of the finite restrictions with a dyadic weak limit. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel
namespace CountSidesLimit

private theorem exp_tail_sum {C c r : ℝ} (hC : 0 < C) (hc : 0 < c) (hr : 0 < r)
    {R : ℕ} (hR : C * r ≤ R) :
    C * Real.exp (-(c * R / r)) +
      (C / (1 - Real.exp (-(c * C)))) * Real.exp (-(c * (2 * R) / r)) ≤
      (C / (1 - Real.exp (-(c * C)))) * Real.exp (-(c * R / r)) := by
  let q := Real.exp (-(c * C))
  let x := Real.exp (-(c * (R : ℝ) / r))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hC))
  have hden : 0 < 1 - q := sub_pos.mpr hq
  have hx : x ≤ q := by
    apply Real.exp_le_exp.mpr
    have hh := (le_div_iff₀ hr).mpr hR
    rw [mul_div_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hh hc.le)
  have hxx : Real.exp (-(c * (2 * (R : ℝ)) / r)) = x * x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hxx]
  change C * x + C / (1 - q) * (x * x) ≤ C / (1 - q) * x
  have hf : C / (1 - q) * (1 - q) = C := div_mul_cancel₀ _ hden.ne'
  have hmul : C / (1 - q) * (x * x) ≤ C / (1 - q) * (q * x) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)) (by positivity)
  nlinarith only [hmul, congrArg (fun a : ℝ => a * x) hf]

private theorem tail_tendsto {C c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun R : ℕ =>
      ENNReal.ofReal ((C / (1 - Real.exp (-(c * C)))) * Real.exp (-(c * R / r))))
      atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℕ => (c / r) * (R : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hc hr)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul
    (C / (1 - Real.exp (-(c * C))))
  have he' := ENNReal.tendsto_ofReal he
  simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero, mul_div_right_comm] using he'

private theorem lifted_marginal {n : ℕ} (hn : 0 < n) (β : ℝ) (R : ℕ)
    (A : Finset (Site 0 0)) :
    ((liftedSquareLaw hn β R).map A.restrict : Measure (Config A n)) =
      countRectMarginal (n := n) (t := R + 3) (w := R + 3) β A := by
  rw [ProbabilityMeasure.toMeasure_map]
  change (Measure.map unfold (torusLaw β (R + 3) (R + 3) n)).map A.restrict = _
  have hu : Measurable (unfold : Config (Site (R + 3) (R + 3)) n → Config (Site 0 0) n) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.map_map (A.continuous_restrict (A := fun _ => Sph n)).measurable hu]
  rfl

private theorem lifted_marginal_at {n : ℕ} (hn : 0 < n) (β : ℝ) (R : ℕ)
    [NeZero R] (hR : 3 ≤ R) (A : Finset (Site 0 0)) :
    ((liftedSquareLaw hn β (R - 3)).map A.restrict : Measure (Config A n)) =
      countRectMarginal (n := n) (t := R) (w := R) β A := by
  have h := lifted_marginal hn β (R - 3) A
  convert h using 1
  simp [Nat.sub_add_cancel hR]

private theorem restrict_integral {n : ℕ} (hn : 0 < n) (β : ℝ) (R : ℕ)
    (A : Finset (Site 0 0)) (f : C(Config A n, ℝ)) :
    (∫ q, f q ∂((liftedSquareLaw hn β R).map A.restrict : Measure (Config A n))) =
      ∫ q, f (fun x : A => q (toTorus (R + 3) x)) ∂torusLaw β (R + 3) (R + 3) n := by
  rw [lifted_marginal hn β R A]
  unfold countRectMarginal
  exact integral_map (Measurable.of_eval (fun _ => measurable_pi_apply _)).aemeasurable
    f.continuous.aestronglyMeasurable

private theorem square_limit {n : ℕ} (hn : 0 < n) (β C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)) (hμ : IsDyadicPlaneLimit hn β μ)
    (o : Site 0 0) (s : ℕ)
    (hcomp : ∀ (R U : ℕ) [NeZero R] [NeZero U], 12 ≤ R → C * rBeta n β ≤ R →
      R ≤ U → U ≤ 2 * R → 3 * s ≤ R →
      Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
        (countRectMarginal (n := n) (t := U) (w := U) β (square o s)) ≤
        ENNReal.ofReal (C * Real.exp (-(c * R / rBeta n β)))) :
    Tendsto (fun R : ℕ => (liftedSquareLaw hn β R).map (square o s).restrict)
      atTop (𝓝 (μ.map (square o s).restrict)) ∧
      ∀ (R : ℕ) [NeZero R], 12 ≤ R → C * rBeta n β ≤ R → 3 * s ≤ R →
        Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
          (μ.map (square o s).restrict : Measure (Config (square o s) n)) ≤
          ENNReal.ofReal ((C / (1 - Real.exp (-(c * C)))) *
            Real.exp (-(c * R / rBeta n β))) := by
  let A := square o s
  let m (R : ℕ) := (liftedSquareLaw hn β (R - 3)).map A.restrict
  let r := rBeta n β
  have hr : 0 < r := Real.exp_pos _
  let P (R : ℕ) := 12 ≤ R ∧ C * r ≤ R ∧ 3 * s ≤ R
  let e (R : ℕ) := ENNReal.ofReal (C * Real.exp (-(c * R / r)))
  let F (R : ℕ) := ENNReal.ofReal ((C / (1 - Real.exp (-(c * C)))) *
    Real.exp (-(c * R / r)))
  have hP {R U : ℕ} (hRU : R ≤ U) (hR : P R) : P U :=
    ⟨hR.1.trans hRU, hR.2.1.trans (by exact_mod_cast hRU), hR.2.2.trans hRU⟩
  have hstep (R U : ℕ) (hR : P R) (hRU : R ≤ U) (hUR : U ≤ 2 * R) :
      Bg.tv (m R : Measure (Config A n)) (m U) ≤ e R := by
    have hR' := hR.1
    have : NeZero R := ⟨by omega⟩
    have : NeZero U := ⟨by omega⟩
    rw [show (m R : Measure (Config A n)) = _ from
      lifted_marginal_at hn β R (by omega) A,
      show (m U : Measure (Config A n)) = _ from
        lifted_marginal_at hn β U (by omega) A]
    exact hcomp R U hR.1 hR.2.1 hRU hUR hR.2.2
  have hsum (R : ℕ) (hR : P R) : e R + F (2 * R) ≤ F R := by
    dsimp [e, F]
    have hden : 0 < 1 - Real.exp (-(c * C)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hC)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact exp_tail_sum hC hc hr hR.2.1
  have htail := doubling_tv_bound (fun R => (m R : Measure (Config A n))) P
    hP (fun R hR => by have := hR.1; omega) e F hstep hsum
  obtain ⟨N, hN⟩ := exists_nat_ge (C * r)
  have hPev : ∀ᶠ R in atTop, P R := eventually_atTop.mpr
    ⟨max 12 (max N (3 * s)), fun R hR => by
      have hNR : N ≤ R := by omega
      exact ⟨by omega, hN.trans (by exact_mod_cast hNR), by omega⟩⟩
  obtain ⟨ν, ht, hbound⟩ := tv_limit_of_tail m P hPev F (tail_tendsto hc hr) htail
  obtain ⟨K, hK, _, hlim⟩ := hμ
  have htweak := tv_tendsto_weak ht
  have hsub : Tendsto (fun j => K j + 3) atTop atTop :=
    tendsto_atTop_mono (fun j => show K j ≤ K j + 3 by omega) hK.tendsto_atTop
  have hl : Tendsto (fun j => m (K j + 3)) atTop (𝓝 (μ.map A.restrict)) := by
    simpa [m] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      _ μ hlim (A.continuous_restrict (A := fun _ => Sph n))
  have heq := tendsto_nhds_unique (htweak.comp hsub) hl
  subst ν
  refine ⟨?_, fun R _ hR hCR hs => ?_⟩
  · simpa [m, A, Function.comp_def] using htweak.comp (tendsto_add_atTop_nat 3)
  · rw [← lifted_marginal_at hn β R (by omega) A]
    exact hbound R ⟨hR, hCR, hs⟩

private theorem plane_of_square_limits {n : ℕ} (hn : 0 < n) (β : ℝ)
    (μ : ProbabilityMeasure (Config (Site 0 0) n))
    (hlim : ∀ (o : Site 0 0) (s : ℕ),
      Tendsto (fun R : ℕ => (liftedSquareLaw hn β R).map (square o s).restrict)
        atTop (𝓝 (μ.map (square o s).restrict))) : IsPlaneLimit β μ.1 := by
  intro A f
  obtain ⟨o, s, hA⟩ := finite_subset_square A
  let B := square o s
  let g : C(Config B n, ℝ) := f.comp
    ⟨Finset.restrict₂ (π := fun _ => Sph n) hA,
      Finset.continuous_restrict₂ (A := fun _ => Sph n) hA⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim o s)
    (BoundedContinuousFunction.mkOfCompact g)
  simp only [BoundedContinuousFunction.mkOfCompact_apply] at ht
  have he : (∫ q, g q ∂(μ.map B.restrict : Measure (Config B n))) =
      ∫ q, f (fun x : A => q x) ∂μ.1 := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (B.continuous_restrict (A := fun _ => Sph n)).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    rfl
  rw [he] at ht
  refine ht.congr fun R => ?_
  change (∫ q, g q ∂((liftedSquareLaw hn β R).map B.restrict :
    Measure (Config B n))) = _
  rw [restrict_integral hn β R B g]
  rfl

private theorem squareTV_of_bound {n R : ℕ} [NeZero R] (hn : 0 < n) (β d : ℝ)
    (hR : 3 ≤ R) (hd : 0 ≤ d) (μ : ProbabilityMeasure (Config (Site 0 0) n))
    (o : Site 0 0) (s : ℕ)
    (h : Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
      (μ.map (square o s).restrict : Measure (Config (square o s) n)) ≤ ENNReal.ofReal d) :
    SquareTVLe β R μ.1 o s d := by
  let A := square o s
  let ν := (liftedSquareLaw hn β (R - 3)).map A.restrict
  have he : (ν : Measure (Config A n)) =
      countRectMarginal (n := n) (t := R) (w := R) β A :=
    lifted_marginal_at hn β R hR A
  have hv : Bg.tv (ν : Measure (Config A n)) (μ.map A.restrict) ≤ ENNReal.ofReal d := by
    rw [he]
    exact h
  have hreal := (Bg.TotalVariationReal.proof.{0, 0} (Config A n) ν (μ.map A.restrict) d hd).1.mp hv
  intro S hS
  have hS' := hreal S hS
  rw [he, ProbabilityMeasure.toMeasure_map] at hS'
  unfold countRectMarginal Measure.real at hS'
  have hf : Measurable (fun (q : Config (Site R R) n) (x : A) =>
      q (Bg.reduceSite R R ![coordInt x.val.1, coordInt x.val.2])) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.map_apply hf hS,
    Measure.map_apply (A.continuous_restrict (A := fun _ => Sph n)).measurable hS] at hS'
  exact hS'

end CountSidesLimit

open CountSidesLimit in
theorem CountSidesLimit.proof : CountSidesLimit.Stmt := by
  intro n hn β C c hβ hC hc hcomp
  have hn' : 0 < n := by omega
  obtain ⟨μ, hμ⟩ := DyadicPlaneCompact.proof n hn' β hβ
  have hsquare (o : Site 0 0) (s : ℕ) :=
    square_limit hn' β C c hC hc μ hμ o s
      (fun R U _ _ hR hCR hRU hUR hs => hcomp R U hR hCR hRU hUR o s hs)
  refine ⟨μ, plane_of_square_limits hn' β μ (fun o s => (hsquare o s).1), ?_⟩
  intro R _ hR hCR o s hs
  have hd : 0 ≤ C / (1 - Real.exp (-(c * C))) * Real.exp (-(c * R / rBeta n β)) := by
    have hden : 0 < 1 - Real.exp (-(c * C)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hC)))
    positivity
  exact squareTV_of_bound hn' β _ (by omega) hd μ o s ((hsquare o s).2 R hR hCR hs)

end SigmaModel
