module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
public import SigmaModel.Proofs.Gap.DirectInfluence.Influence
public import SigmaModel.Proofs.Gap.DirectInfluence.BoundarySum
public import SigmaModel.Proofs.Gap.RatioPolynomial.EventEntropy
public import SigmaModel.Proofs.Gap.RatioPolynomial.Bayes
public import SigmaModel.Proofs.Gap.RatioPolynomial.Halving
public import SigmaModel.Proofs.Gap.RatioPolynomial.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The polynomial density ratio

Target: `GapRatioPolynomial` (P2:L6028–6038): central entropy at exponent `α` gives a
polynomial all-point upper bound for the density ratio. The only open input is the rare
mass contraction `GapRareHalving` (P2:L5980–6026).
-/

public section

open MeasureTheory Filter Real
open scoped ENNReal

namespace SigmaModel

open Gap GapRatioPolynomial

namespace GapRatioPolynomial

/-- All the thresholds on the radius used in the large range. -/
private theorem eventually_large (rh re : ℕ) {η A₀ A α C' c' : ℝ} (hη : 0 < η)
    (hA₀ : 0 < A₀) (hc' : 0 < c') :
    ∀ᶠ r : ℕ in atTop, rh ≤ r ∧ re ≤ r ∧ 8 ≤ r ∧ 8 * log 2 ≤ η * r ∧ 1 ≤ A₀ * log r ∧
      C' * ((A + 2) * (r : ℝ) ^ α) ^ 2 * exp (-c' * ((r / 4 : ℕ) : ℝ)) ≤ 1 := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : ∀ᶠ r : ℕ in atTop, 8 * log 2 ≤ η * r :=
    (hcast.const_mul_atTop hη).eventually_ge_atTop _
  have h2 : ∀ᶠ r : ℕ in atTop, 1 ≤ A₀ * log r :=
    ((tendsto_log_atTop.comp hcast).const_mul_atTop hA₀).eventually_ge_atTop 1
  have h3 : ∀ᶠ r : ℕ in atTop,
      (|C'| * (A + 2) ^ 2 * exp c') * ((r : ℝ) ^ (2 * α) * exp (-(c' / 4) * r)) ≤ 1 := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * α) (c' / 4)
      (by positivity)).comp hcast).const_mul (|C'| * (A + 2) ^ 2 * exp c')
    rw [mul_zero] at ht
    exact ht.eventually_le_const zero_lt_one
  filter_upwards [eventually_ge_atTop rh, eventually_ge_atTop re, eventually_ge_atTop 8,
    h1, h2, h3] with r a b c d e f
  refine ⟨a, b, c, d, e, le_trans ?_ f⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hsq : ((r : ℝ) ^ α) ^ 2 = (r : ℝ) ^ (2 * α) := by
    rw [← rpow_natCast, ← rpow_mul hr0, mul_comm α]
    norm_num
  have hfloor : (r : ℝ) / 4 - 1 ≤ ((r / 4 : ℕ) : ℝ) := by
    have h : r ≤ 4 * (r / 4) + 4 := by omega
    have h' : (r : ℝ) ≤ 4 * ((r / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h
    linarith
  have hexp : exp (-c' * ((r / 4 : ℕ) : ℝ)) ≤ exp c' * exp (-(c' / 4) * r) := by
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hfloor hc'.le]
  calc C' * ((A + 2) * (r : ℝ) ^ α) ^ 2 * exp (-c' * ((r / 4 : ℕ) : ℝ))
      ≤ |C'| * ((A + 2) * (r : ℝ) ^ α) ^ 2 * (exp c' * exp (-(c' / 4) * r)) := by
        gcongr
        exact le_abs_self _
    _ = _ := by
        rw [mul_pow, hsq]
        ring

/-- The bounded range: the one-site bound on the coordinates in `S` (P2:L6054). -/
private theorem exp_logRatio_le_card {X : Type} [MeasurableSpace X] (v : VertexLaw X)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hinc : v.increments C c) {S T : v.Sites}
    (hST : Disjoint S T) (q : v.Array) :
    exp (v.logRatio S T q) ≤ exp (2 * C * S.card) := by
  obtain ⟨hmass, -, hdens⟩ := GapConditionalDensity.proof X v C c hC hc hinc
  have hpos : ∀ U : v.Sites, 0 < v.mass U q := fun U => (hmass U).2 q
  have h1 := ((hdens S T hST).2 q).2.1 q
  have h2 := ((hdens S ∅ (Finset.disjoint_empty_right _)).2 q).2.1 q
  have hcd : ∀ U : v.Sites, 0 < v.conditionalDensity S U q :=
    fun U => div_pos (hpos _) (hpos _)
  have heq : v.logRatio S T q =
      log (v.conditionalDensity S T q) - log (v.conditionalDensity S ∅ q) := by
    rw [← log_div (hcd T).ne' (hcd ∅).ne']
    unfold VertexLaw.logRatio VertexLaw.density VertexLaw.conditionalDensity
    rw [Finset.union_empty]
    have h0 := (hpos ∅).ne'
    have hS := (hpos S).ne'
    have hT := (hpos T).ne'
    congr 1
    field_simp
  rw [exp_le_exp, heq]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

end GapRatioPolynomial

theorem GapRatioPolynomial.proof_of (halving : GapRareHalving.Stmt) :
    GapRatioPolynomial.Stmt := by
  intro X _ _ F hF α hα hent A hA
  have hF' := hF
  obtain ⟨C₀, c₀, hC₀, hc₀, hreg⟩ := hF'
  obtain ⟨B, A₀, ε, hB, hA₀, hε, rh, -, hhalf⟩ := halving X F hF A α hA hα
  obtain ⟨η, hη0, hηε, hηB, hη9⟩ : ∃ η : ℝ, 0 < η ∧ 9 * η ≤ ε ∧ 576 * B * η ≤ 1 ∧
      9 * η ≤ 1 := by
    refine ⟨min (ε / 9) (min (1 / (576 * B)) (1 / 9)),
      lt_min (by positivity) (lt_min (by positivity) (by norm_num)), ?_, ?_, ?_⟩
    · have := min_le_left (ε / 9) (min (1 / (576 * B)) (1 / 9))
      linarith
    · have h := (min_le_right (ε / 9) _).trans (min_le_left (1 / (576 * B)) (1 / 9))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    · have := (min_le_right (ε / 9) _).trans (min_le_right (1 / (576 * B)) (1 / 9))
      linarith
  obtain ⟨re, -, hent'⟩ := hent A hA η hη0
  obtain ⟨C', c', hC', hc', hsum⟩ := GapBoundarySum.proof C₀ c₀ hC₀ hc₀
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
    (eventually_large rh re (A := A) (α := α) (C' := C') hη0 hA₀ hc')
  refine ⟨max (2 * exp 2) (exp (2 * C₀ * (A * (r₁ : ℝ) ^ α) ^ 2)), 2 * A₀,
    lt_max_of_lt_left (by positivity), by positivity, ?_⟩
  intro j r hr D hD hfit hlen S T hS hT q
  obtain ⟨hw, hinc, -⟩ := hreg j
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (2 * A₀) := one_le_rpow hr1 (by positivity)
  have hST : Disjoint S T :=
    (hT.mono_right (hS.trans (sites_subset_expand D r))).symm
  by_cases hsmall : r < r₁
  · have hlong : (D.longest : ℝ) ≤ A * (r₁ : ℝ) ^ α :=
      hlen.trans (by gcongr)
    have hcard : S.card ≤ D.longest ^ 2 := by
      refine (Finset.card_le_card hS).trans ((sites_card_le D).trans ?_)
      rw [sq]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have hcard' : (S.card : ℝ) ≤ (A * (r₁ : ℝ) ^ α) ^ 2 :=
      (by exact_mod_cast hcard : (S.card : ℝ) ≤ (D.longest : ℝ) ^ 2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hlong 2)
    refine (exp_logRatio_le_card (F j) hC₀ hc₀ hinc hST q).trans ?_
    refine le_trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hcard' (by positivity))) ?_
    exact (le_max_right _ _).trans
      (le_mul_of_one_le_right (le_max_of_le_right (exp_pos _).le) hpow)
  obtain ⟨hrh, hre, hr8, hlog2, hσ, hbig⟩ := hr₁ r (le_of_not_gt hsmall)
  -- the starting level of the rare mass on the central annulus
  set σ : ℝ := A₀ * log r with hσdef
  set s₀ : ℝ := 8 * (η * r + log 2) with hs₀
  set μ := (F j).given (S ∪ T) q with hμ
  have hcd := GapConditionalDensity.proof X (F j) C₀ c₀ hC₀ hc₀ hinc
  have : IsProbabilityMeasure μ :=
    ((hcd.2.2 ∅ (S ∪ T) (Finset.disjoint_empty_left _)).2 q).1
  have : IsProbabilityMeasure (F j).law := hcd.2.1
  have hlog : 0 ≤ log 2 := log_nonneg one_le_two
  have hηr : 0 ≤ η * r := mul_nonneg hη0.le (Nat.cast_nonneg _)
  have hs₀pos : 0 < s₀ := by
    have : 0 < log 2 := log_pos one_lt_two
    linarith
  have hstart : rareBound μ (F j).law (D.central r) s₀ (ENNReal.ofReal (1 / 8)) := by
    intro E hE hρ
    have : IsProbabilityMeasure (marginal μ (D.central r)) := by
      unfold marginal
      infer_instance
    have : IsProbabilityMeasure (marginal (F j).law (D.central r)) := by
      unfold marginal
      infer_instance
    have h := mul_measureReal_le_klDiv_add_log_two (marginal μ (D.central r))
      (marginal (F j).law (D.central r)) hE hηr
      (hent' j r hre D hD hfit hlen S T hS hT q) hρ
    rw [← ofReal_measureReal (measure_ne_top (marginal μ (D.central r)) E)]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ hs₀pos)
    linarith
  -- halve until the logarithmic level
  have hs9 : s₀ ≤ 9 * (η * r) := by linarith
  have hsε : s₀ ≤ ε * r := by
    have := mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg (α := ℝ) r)
    linarith
  have hsr : s₀ ≤ r := by
    have := mul_le_mul_of_nonneg_right hη9 (Nat.cast_nonneg (α := ℝ) r)
    linarith
  have hroom : ((r / 4 : ℕ) : ℝ) + 8 * B * s₀ ≤ ((3 * r / 4 - r / 4 : ℕ) : ℝ) := by
    have h8 : r ≤ 8 * (r / 4) := by omega
    have h2 : r / 4 + r / 4 ≤ 3 * r / 4 - r / 4 := by omega
    have h8' : (r : ℝ) ≤ 8 * ((r / 4 : ℕ) : ℝ) := by exact_mod_cast h8
    have h2' : ((r / 4 : ℕ) : ℝ) + ((r / 4 : ℕ) : ℝ) ≤ ((3 * r / 4 - r / 4 : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h1 := mul_le_mul_of_nonneg_left hs9 (show 0 ≤ 8 * B by positivity)
    have h3 := mul_le_mul_of_nonneg_right hηB (Nat.cast_nonneg (α := ℝ) r)
    linarith
  have hlevels : s₀ ≤ 2 ^ r * σ := by
    have h : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    exact (hsr.trans h).trans (le_mul_of_one_le_right (by positivity) hσ)
  obtain ⟨l, b, hl, hlb, hb, hrare⟩ := rareBound_iterate μ (F j).law
    (fun l b => D.ring l b) (lo := r / 4) (hi := 3 * r / 4) (B := B) (σ := σ)
    (top := ε * r) (δ := ENNReal.ofReal ((r : ℝ) ^ (-2 : ℝ))) hB hσ
    (fun l b h1 h2 h3 s h4 h5 =>
      hhalf j r hrh D hD hfit hlen S T hS hT q l b h1 h2 h3 s h4 h5)
    r (r / 4) (3 * r / 4 - r / 4) s₀ (ENNReal.ofReal (1 / 8)) le_rfl (by omega)
    hs₀pos.le hsε hroom hlevels hstart
  have hp : ENNReal.ofReal (1 / 8) + r * ENNReal.ofReal ((r : ℝ) ^ (-2 : ℝ)) ≤ 1 / 4 := by
    have h8 : (8 : ℝ) ≤ r := by exact_mod_cast hr8
    have herr : (r : ℝ) * (r : ℝ) ^ (-2 : ℝ) ≤ 1 / 8 := by
      have h : (r : ℝ) * (r : ℝ) ^ (-2 : ℝ) = 1 / r := by
        rw [rpow_neg (Nat.cast_nonneg _), rpow_two]
        field_simp
      rw [h]
      exact one_div_le_one_div_of_le (by norm_num) h8
    have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 + 1 / 8) := by
      rw [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h4, ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_natCast r,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal herr)
  -- the separating annulus
  have hquarter : 2 ≤ r / 4 := by omega
  set Ain : (F j).Sites := (D.expand (l - 1)).sites with hAin
  set out : (F j).Sites := (D.expand (l + b - 1)).sites with hout
  have hring : D.ring l b = out \ Ain := rfl
  have hinner : Ain ⊆ out := expand_sites_mono D (by omega)
  have houter : out ⊆ (D.expand r).sites := expand_sites_mono D (by omega)
  have hunion : Ain ∪ D.ring l b = out := by
    rw [hring, Finset.union_sdiff_of_subset hinner]
  have hK : interaction C₀ c₀ Ain (Finset.univ \ (Ain ∪ D.ring l b)) ≤ 1 := by
    rw [hunion]
    have hdis : Disjoint Ain (Finset.univ \ out) :=
      Finset.disjoint_of_subset_left hinner Finset.disjoint_sdiff
    refine (hsum (F j).w hw Ain _ hdis b fun x hx y hy => ?_).trans (le_trans ?_ hbig)
    · exact le_siteDist_of_expand D (s := l - 1) (t := l + b - 1) (by omega) hx
        (Finset.mem_sdiff.mp hy).2
    have hcard : (boundary Ain).card ≤ (D.longest + 2 * r) ^ 2 := by
      have hsub : boundary Ain ⊆ Ain := by
        intro x hx
        simp only [boundary, Finset.mem_filter] at hx
        exact hx.1
      refine (Finset.card_le_card hsub).trans ((sites_card_le _).trans ?_)
      rw [sq]
      have hw' : D.width ≤ D.longest := le_max_left _ _
      have hh' : D.height ≤ D.longest := le_max_right _ _
      exact Nat.mul_le_mul (show D.width + 2 * (l - 1) ≤ _ by omega)
        (show D.height + 2 * (l - 1) ≤ _ by omega)
    have hside : (D.longest : ℝ) + 2 * r ≤ (A + 2) * (r : ℝ) ^ α := by
      have h : (r : ℝ) ≤ (r : ℝ) ^ α := by
        simpa using rpow_le_rpow_of_exponent_le hr1 hα
      linarith
    have hcard' : ((boundary Ain).card : ℝ) ≤ ((A + 2) * (r : ℝ) ^ α) ^ 2 := by
      refine (by exact_mod_cast hcard :
        ((boundary Ain).card : ℝ) ≤ ((D.longest : ℝ) + 2 * r) ^ 2).trans ?_
      exact pow_le_pow_left₀ (by positivity) hside 2
    have hexp : exp (-c' * b) ≤ exp (-c' * ((r / 4 : ℕ) : ℝ)) := by
      rw [exp_le_exp]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hb) (neg_nonpos.mpr hc'.le)
    gcongr
  have hfinal := exp_logRatio_le GapConditionalDensity.proof GapDirectInfluence.proof (F j)
    hC₀ hc₀ hinc (A := Ain) (S := S) (T := T) (Z := D.ring l b)
    (hS.trans (sites_subset_expand D _))
    (by rw [hring]; exact Finset.sdiff_disjoint)
    (hT.mono_right (hinner.trans houter))
    (hT.mono_right (by rw [hring]; exact Finset.sdiff_subset.trans houter))
    q hK hp hrare
  have hexp : 2 * exp (2 * 1 + 2 * σ) = 2 * exp 2 * (r : ℝ) ^ (2 * A₀) := by
    rw [mul_one, exp_add, rpow_def_of_pos (lt_of_lt_of_le one_pos hr1), hσdef, mul_assoc]
    congr 3
    ring
  rw [hexp] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end SigmaModel
