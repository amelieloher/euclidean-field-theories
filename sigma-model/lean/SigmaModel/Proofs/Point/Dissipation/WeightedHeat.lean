module

public import SigmaModel.Proofs.Point.Dissipation.WeightedError
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatSemigroup
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Weighted Hodge heat and the integrating factor estimate, L7468–L7488. -/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace SigmaModel.RangeDissipationTools

open FormCalc Bg

/-- A positive-time differential inequality for a nonnegative continuous function gives the
exponential bound also from time zero. -/
theorem exponential_bound {E : ℝ → ℝ} {K : ℝ} (hE : Continuous E)
    (hder : ∀ t, 0 < t → ∃ d, HasDerivAt E d t ∧ d ≤ K * E t)
    {t : ℝ} (ht : 0 ≤ t) : E t ≤ Real.exp (K * t) * E 0 := by
  let F (t : ℝ) := Real.exp (-K * t) * E t
  have hF : Continuous F := by unfold F; fun_prop
  have hd (t : ℝ) (ht : t ∈ interior (Set.Ici (0 : ℝ))) :=
    hder t (by simpa using ht)
  have hFder (t : ℝ) (ht : t ∈ interior (Set.Ici (0 : ℝ))) :
      ∃ d, HasDerivAt F d t ∧ d ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := hd t ht
    have h := (((hasDerivAt_id t).const_mul (-K)).exp).mul hd
    refine ⟨_, h, ?_⟩
    have he := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-K * t)).le
    simp only [id_eq, mul_one]
    linarith only [he]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hF.continuousOn
    (fun t ht => (hFder t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hFder t ht).choose_spec.1.deriv]
      exact (hFder t ht).choose_spec.2)
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  change Real.exp (-K * t) * E t ≤ Real.exp (-K * 0) * E 0 at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (K * t)).le
  simpa only [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
    one_mul, mul_zero] using hh

variable {ι : Type} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private theorem one_perm (w : ι → ℝ) (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) :
    w ((l ∘ σ) 0) = w (l 0) := by
  simp [show σ 0 = 0 from Subsingleton.elim _ _]

private theorem generator_pair_bound (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (a : ℝ) (hc : ∀ x y, c x y = c y x)
    (w : ι → ℝ) :
    let μ := expLaw (fun u => pairPotential β c g u + a)
    ∀ (V h : FormSp ℂ μ 1),
      Spectrum.IsGenerator (hodgeGraph ℂ μ (fun _ => 1) 0) V h →
      -(⟪weightMap w V, weightMap w h⟫_ℂ).re ≤
        cutoffError β c (fun _ => 1) (fun l => w (l 0)) V := by
  intro μ V h hg
  obtain ⟨D, hD, hAdj⟩ := hg
  change GraphAdjoint (extGraph ℂ μ (fun _ => 1) 0) V D.fst ∧
    WithLp.toLp 2 (V, D.snd) ∈ extGraph ℂ μ (fun _ => 1) 1 at hD
  obtain ⟨f₁, f₂, T₁, T₂, _, _, hf₂, hT₂, he⟩ :=
    LocalisationPair.proof ℂ ι n 0 hn β c g (fun _ => a) ∅ hc
      contDiff_const (fun _ _ _ => rfl) (fun _ => 1) (fun _ => one_ne_zero)
      (fun l => w (l 0)) (one_perm w) (by simp)
      V (weightMap w V) (weightMap (fun x => w x ^ 2) V) D.fst D.snd
      hD.1 hD.2 (weightMap_ae w V) (weightMap_ae (fun x => w x ^ 2) V)
  let Q := WithLp.toLp 2 (weightMap (fun x => w x ^ 2) V, WithLp.toLp 2 (f₂, T₂))
  have hQ : Q ∈ hodgeGraph ℂ μ (fun _ => 1) 0 := ⟨hf₂, hT₂⟩
  have hp := hAdj Q hQ
  change ⟪h, weightMap (fun x => w x ^ 2) V⟫_ℂ =
    ⟪D, WithLp.toLp 2 (f₂, T₂)⟫_ℂ at hp
  rw [WithLp.prod_inner_apply] at hp
  have hr := congrArg Complex.re hp
  change RCLike.re ⟪h, weightMap (fun x => w x ^ 2) V⟫_ℂ =
    RCLike.re ⟪D.fst, f₂⟫_ℂ + RCLike.re ⟪D.snd, T₂⟫_ℂ at hr
  rw [inner_re_symm h, weightMap_inner,
    inner_re_symm D.fst, inner_re_symm D.snd] at hr
  change -RCLike.re ⟪weightMap w V, weightMap w h⟫_ℂ ≤ _
  linarith only [hr, he, sq_nonneg ‖f₁‖, sq_nonneg ‖T₁‖]

/-- A bounded linear multiplier with a generator energy bound satisfies the weighted
heat estimate. Only positive-time differentiability is needed. -/
theorem weighted_semigroup {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (hP : Spectrum.IsFormCalculus G P) (M : E →L[ℂ] E) (K : ℝ)
    (hgen : ∀ v h, Spectrum.IsGenerator G v h →
      -RCLike.re ⟪M v, M h⟫_ℂ ≤ K * ‖M v‖ ^ 2)
    (v : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖M (Spectrum.heat P t v)‖ ≤ Real.exp (K * t) * ‖M v‖ := by
  let e (s : ℝ) := ‖M (Spectrum.heat P s v)‖ ^ 2
  have hcont := (SpectrumHeatSemigroup.proof _ _ _ P hP).1 v
  have he : Continuous e := (M.continuous.comp hcont).norm.pow 2
  have hder (s : ℝ) (hs : 0 < s) : ∃ d, HasDerivAt e d s ∧ d ≤ (2 * K) * e s := by
    obtain ⟨_, _, _, _, hg, hd⟩ := SpectrumSmoothing.proof _ _ _ P hP s v hs
    let h := P (fun r => (r : ℂ) * Spectrum.heatSymbol s r) v
    change HasDerivAt (fun u => Spectrum.heat P u v) (-h) s at hd
    have hd' := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd
    change HasDerivAt (fun u => M (Spectrum.heat P u v)) (M (-h)) s at hd'
    let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    have hsq := hd'.norm_sq
    rw [map_neg, real_inner_eq_re_inner, inner_neg_right, map_neg] at hsq
    refine ⟨_, hsq, ?_⟩
    have hp := hgen _ h hg
    change _ ≤ (2 * K) * ‖M (Spectrum.heat P s v)‖ ^ 2
    linarith only [hp]
  have hb := exponential_bound he hder ht
  have hzero : Spectrum.heat P 0 = 1 := by
    rw [Spectrum.heat, show Spectrum.heatSymbol 0 = fun _ => 1 by
      funext r; simp [Spectrum.heatSymbol], hP.calculus.one]
  change ‖M (Spectrum.heat P t v)‖ ^ 2 ≤
    Real.exp (2 * K * t) * ‖M (Spectrum.heat P 0 v)‖ ^ 2 at hb
  rw [hzero, one_apply_eq_self] at hb
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← Real.exp_nat_mul]
  convert hb using 2
  ring

/-- The weighted Hodge semigroup on a finite pair law obeys L7480 for any weights
with the stated relative bond increments. -/
theorem weighted_hodge_heat (hn : 2 ≤ n) (β k : ℝ) (hβ : 0 ≤ β) (c : ι → ι → ℝ)
    (g : ι → Amb n) (a : ℝ) (w : ι → ℝ)
    (hc : ∀ x y, c x y = c y x) (hc0 : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4)
    (hw : ∀ x y, c x y ≠ 0 → (w x - w y) ^ 2 ≤ k ^ 2 * w x ^ 2) :
    let μ := expLaw (fun u => pairPotential β c g u + a)
    ∀ (P : (ℝ≥0 → ℂ) → FormSp ℂ μ 1 →L[ℂ] FormSp ℂ μ 1),
      Spectrum.IsFormCalculus (hodgeGraph ℂ μ (fun _ => 1) 0) P →
      ∀ (v : FormSp ℂ μ 1) (t : ℝ), 0 ≤ t →
        ‖weightMap w (Spectrum.heat P t v)‖ ≤
          Real.exp (2 * β * k ^ 2 * t) * ‖weightMap w v‖ := by
  intro μ P hP v t ht
  have hp (V h : FormSp ℂ μ 1)
      (hg : Spectrum.IsGenerator (hodgeGraph ℂ μ (fun _ => 1) 0) V h) :
      -RCLike.re ⟪weightMap w V, weightMap w h⟫_ℂ ≤ 2 * β * k ^ 2 * ‖weightMap w V‖ ^ 2 :=
    (generator_pair_bound hn β c g a hc w V h hg).trans
      (weighted_cutoffError β k hβ c w hc hc0 hrow hw V)
  exact weighted_semigroup _ P hP (weightMap w) (2 * β * k ^ 2) hp v t ht

end SigmaModel.RangeDissipationTools
