module

public import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
public import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Polynomial approximation of the bounded wave symbols (L7407, L7423)

The polynomial calculation adapts Bg/Oper/Uniqueness/Cfc.lean.
-/

public section

open Filter
open scoped NNReal Topology

namespace SigmaModel.ConditionalWave

open Bg Spectrum

/-- The coordinate of the unit resolvent in the nonnegative spectral parameter. -/
@[expose] noncomputable def resolventCoordinate (r : ℝ≥0) : ℝ := (1 + (r : ℝ))⁻¹

theorem resolventCoordinate_mem (r : ℝ≥0) : resolventCoordinate r ∈ Set.Icc 0 1 := by
  unfold resolventCoordinate
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by have := r.2; simp)⟩

private theorem continuous_coordinate : Continuous resolventCoordinate :=
  (continuous_const.add continuous_subtype_val).inv₀ fun r =>
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one r.property)

private theorem pullbackSymbol {h : ℝ → ℝ} (hh : Continuous h) :
    IsSymbol (fun r => (h (resolventCoordinate r) : ℂ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn (s := Set.Icc 0 1))
  exact ⟨Complex.measurable_ofReal.comp (hh.comp continuous_coordinate).measurable,
    C, fun r => by simpa only [Complex.norm_real] using hC _ (resolventCoordinate_mem r)⟩

private theorem resolventSymbol_eq :
    resolventSymbol 1 = fun r => (resolventCoordinate r : ℂ) := by
  funext r
  simp [resolventSymbol, resolventCoordinate]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private theorem pullbackPower (hP : IsCalculus P) (n : ℕ) :
    P (fun r => (resolventCoordinate r : ℂ) ^ n) = P (resolventSymbol 1) ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using hP.one
  | succ n ih =>
    rw [pow_succ, show (fun r => (resolventCoordinate r : ℂ) ^ (n + 1)) =
      (fun r => (resolventCoordinate r : ℂ) ^ n * (resolventCoordinate r : ℂ)) by
        simp only [pow_succ]]
    have hn : IsSymbol (fun r => (resolventCoordinate r : ℂ) ^ n) := by
      simpa only [Complex.ofReal_pow] using
        (pullbackSymbol (h := fun x : ℝ => x ^ n) (continuous_id.pow n))
    have hR : IsSymbol (fun r => (resolventCoordinate r : ℂ)) := pullbackSymbol continuous_id
    rw [hP.mul _ _ hn hR, ih, ← resolventSymbol_eq]

/-- A real polynomial in the unit resolvent is its spectral multiplier. -/
theorem polynomial_symbol (hP : IsCalculus P) (q : Polynomial ℝ) :
    P (fun r => Complex.ofReal (q.eval (resolventCoordinate r))) =
      Polynomial.aeval (P (resolventSymbol 1)) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Complex.ofReal_add, map_add]
    rw [hP.add _ _ (pullbackSymbol p.continuous) (pullbackSymbol q.continuous), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
    have hn : IsSymbol (fun r => (resolventCoordinate r : ℂ) ^ n) := by
      simpa only [Complex.ofReal_pow] using
        (pullbackSymbol (h := fun x : ℝ => x ^ n) (continuous_id.pow n))
    rw [hP.smul _ _ hn, pullbackPower hP, Polynomial.aeval_monomial, Algebra.smul_def]
    rfl

/-- The calculus's unit resolvent is the compression of the graph projection. -/
theorem calculus_resolvent {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {G : Submodule ℂ (WithLp 2 (E × F))} [G.HasOrthogonalProjection]
    (hP : IsFormCalculus G P) : P (resolventSymbol 1) = graphResolvent G := by
  ext1 f
  obtain ⟨v, ⟨hv, he⟩, _⟩ := hP.resolvent 1 one_pos f
  have hm := HilbertMiddle.minPair_solves G f
  have hv' := solvesGraphForm_unique one_pos hv hm
  rw [← he, hv']
  rfl

/-- Uniformly bounded continuous spectral symbols are pointwise limits of real polynomials
in the resolvent coordinate, even if the symbol has no limit at infinite frequency. -/
theorem exists_symbol_polynomials (m : ℝ≥0 → ℝ) (hm : Continuous m)
    (C : ℝ) (hC : ∀ r, |m r| ≤ C) :
    ∃ p : ℕ → Polynomial ℝ,
      (∀ j r, |(p j).eval (resolventCoordinate r)| ≤ C + 1) ∧
      ∀ r, Tendsto (fun j => (p j).eval (resolventCoordinate r)) atTop (𝓝 (m r)) := by
  let δ (j : ℕ) : ℝ := 1 / (j + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  let g (j : ℕ) (s : ℝ) : ℝ≥0 :=
    ⟨max ((max s (δ j))⁻¹ - 1) 0, le_max_right _ _⟩
  have hg (j : ℕ) : Continuous (g j) := by
    apply Continuous.subtype_mk
    exact (((continuous_id.max continuous_const).inv₀
      (fun s => ne_of_gt ((hδ j).trans_le (le_max_right s _)))).sub
      continuous_const).max continuous_const
  have hpol (j : ℕ) : ∃ p : Polynomial ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |p.eval s - m (g j s)| < δ j :=
    exists_polynomial_near_of_continuousOn 0 1 _ (hm.comp (hg j)).continuousOn _ (hδ j)
  choose p hp using hpol
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨p, fun j r => ?_, fun r => ?_⟩
  · have h₁ := abs_sub_abs_le_abs_sub ((p j).eval (resolventCoordinate r))
      (m (g j (resolventCoordinate r)))
    linarith [hp j _ (resolventCoordinate_mem r), hC (g j (resolventCoordinate r)), hδ₁ j]
  · have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : 0 < resolventCoordinate r := by unfold resolventCoordinate; positivity
    have he : ∀ᶠ j in atTop, g j (resolventCoordinate r) = r := by
      filter_upwards [hd.eventually (gt_mem_nhds hr)] with j hj
      apply Subtype.ext
      change max ((max (resolventCoordinate r) (δ j))⁻¹ - 1) 0 = (r : ℝ)
      rw [max_eq_left hj.le]
      simp [resolventCoordinate]
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards [he] with j hj
    rw [Real.dist_eq]
    simpa only [hj] using (hp j _ (resolventCoordinate_mem r)).le

/-- Strong polynomial approximation of a bounded continuous symbol. -/
theorem polynomial_tendsto (hP : IsCalculus P) (m : ℝ≥0 → ℝ) (hm : Continuous m)
    (C : ℝ) (hC : ∀ r, |m r| ≤ C) (p : ℕ → Polynomial ℝ)
    (hp : ∀ j r, |(p j).eval (resolventCoordinate r)| ≤ C + 1)
    (ht : ∀ r, Tendsto (fun j => (p j).eval (resolventCoordinate r)) atTop (𝓝 (m r)))
    (f : E) :
    Tendsto (fun j => Polynomial.aeval (P (resolventSymbol 1)) (p j) f) atTop
      (𝓝 (P (fun r => (m r : ℂ)) f)) := by
  simp_rw [← polynomial_symbol hP]
  exact hP.strong_limit _ _ (C + 1)
    (fun j => pullbackSymbol (p j).continuous)
    ⟨Complex.measurable_ofReal.comp hm.measurable, C, fun r => by
      change ‖(m r : ℂ)‖ ≤ C
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r⟩
    (fun j r => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hp j r)
    (fun r => (Complex.continuous_ofReal.tendsto _).comp (ht r)) f

end SigmaModel.ConditionalWave
