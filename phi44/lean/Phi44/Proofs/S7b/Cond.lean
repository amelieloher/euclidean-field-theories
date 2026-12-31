module

public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Cond.BlockCov
import Phi44.Proofs.S7b.Cond.Covariance
import Phi44.Proofs.S7b.Cond.Coarse
import Phi44.Proofs.S7b.Cond.Multiplier
import Phi44.Proofs.S7b.Cond.Origin
import Phi44.Proofs.S7b.Cond.Screened
import Phi44.Proofs.S7b.Cond.Setup
import Phi44.Proofs.S7b.Cond.Third
import Phi44.Proofs.S7b.Cond.Variance
import Phi44.Proofs.S7b.Shift.Coercive

/-! Proposition 7.9, the conditional law, paper lines 1242–1278. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs

/-- The probability, covariance, fluctuation, and mean bounds for the
conditional law of an admissible mixture. -/
public theorem conditionalLawBounds_of (h1 : Phi44.MixtureCoercivity.Stmt) (h2 : Phi44.TorusSobolevHardy.Stmt)
    (h3 : Phi44.GibbsLaw.ExpMoments.Stmt) (h4 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h5 : Phi44.HelfferSjostrand.Covariance.Stmt) (h6 : Phi44.BrascampLieb.Stmt)
    (h7 : Phi44.SubGaussian.ofTiltedVariance.Stmt) (h8 : Phi44.JointCumulant.DerivCoarse.Stmt)
    (_h9 : Phi44.BoundsAtEveryField.Stmt) : Phi44.ConditionalLawBounds.Stmt := by
  classical
  obtain ⟨c, hc, hMix⟩ := h1
  obtain ⟨S, hSob⟩ := h2
  let S' := max 1 S
  let K := S' / c
  have hS' : 0 < S' := zero_lt_one.trans_le (le_max_left _ _)
  have hK : 0 < K := div_pos hS' hc
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [hMix, hpos] with c₀ hMix hc₀
  filter_upwards [hMix] with ϱ hMix
  filter_upwards [hMix] with κ hMix
  filter_upwards [hMix] with δ hMix
  filter_upwards [hMix] with Λ hMix
  filter_upwards [hMix, Ioo_mem_nhdsGT zero_lt_one] with ζ hMix hζ
  filter_upwards [hMix, hpos] with ϱ' hMix hϱ'
  let Q := K * ((20000 : ℝ) ^ (3 / 4 : ℝ) * Real.exp c₀)
  let C := max (K ^ 2) (max K Q)
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : Q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hK.trans_le hKC, ?_⟩
  filter_upwards [hMix, eventually_ge_atTop (1 : ℕ)] with b hMix hb₁
  have hb : (0 : ℝ) < b := by exact_mod_cast hb₁
  let a := c * ((b : ℝ) ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  let R := coerciveExpMass ϱ' ^ 3
  let D := coerciveExpMass (c₀ / b) ^ (3 / 4 : ℝ)
  let B := K * K * R * D
  have hR : 0 < R := by dsimp [R]; exact pow_pos (coerciveExpMass_pos hϱ') _
  have hD : 0 < D := Real.rpow_pos_of_pos (coerciveExpMass_pos (div_pos hc₀ hb)) _
  have hB : 0 < B := by dsimp [B]; positivity
  filter_upwards [hMix, Ioo_mem_nhdsGT (inv_pos.mpr hB)] with ε₀ hMix hε
  intro θ hθ Λ' ς hbNZ hOdd n hnNZ hEven m V hV p
  obtain ⟨hVs, hCo⟩ := hMix θ hθ Λ' ς hOdd n hEven m V hV
  let W (q : TorusField n) := conditionalPotential b V q
  let μ (q : TorusField n) := conditionalLaw b V q
  have hw (q : TorusField n) : HasBoundedHigherDerivs (W q) := shift_conditional_bounded hVs q
  have hOne : IsMultiplier b c₀ ζ (1 : TorusField (b * n)) :=
    cond_one_multiplier hc₀.le hζ.1.le
  have hH (q : TorusField n) : HessianGE a (W q) :=
    shift_conditional_hessianGE (hVs.contDiff.of_le (by simp)) hc q
      (fun z v => by simpa only [Pi.one_apply, one_mul, div_one] using hCo 1 hOne z v)
  have hData (q : TorusField n) := h3 (TorusSite (b * n)) (W q) a ha
    ((hw q).contDiff.of_le (by simp)) (hH q)
  have hSob' (v : TorusField (b * n)) : condNormFour v ^ 2 ≤ S' * coerciveEnergy b v := by
    have h := hSob b (b * n) hb₁ (Nat.le_mul_of_pos_right _ (NeZero.pos n)) v 0
    rw [condNormFour_sq]
    refine (le_add_of_nonneg_right (coercive_hardy_nonneg 0 v)).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (coercive_energy_nonneg b v)
  have hForm (q : TorusField n) (ρ : TorusField (b * n)) (hρ : IsMultiplier b c₀ ζ ρ) (z v : TorusField (b * n)) :
      condNormFour (fun i => (ρ i)⁻¹ * v i) ^ 2 ≤ K *
        ∑ i, ((ρ i)⁻¹ ^ 2 * v i) * ∑ j, sitePartial i (sitePartial j (W q)) z * v j :=
    cond_weighted_form hc hVs.contDiff q ρ (fun i => (cond_multiplier_pos hρ i).ne')
      hSob' hS'.le (hCo ρ hρ) z v
  have hPlain (q : TorusField n) (z v : TorusField (b * n)) :
      √(∑ y, v y ^ 4) ≤ K * ∑ i, v i * ∑ j, sitePartial i (sitePartial j (W q)) z * v j := by
    simpa only [Pi.one_apply, inv_one, one_pow, one_mul, condNormFour_sq] using hForm q 1 hOne z v
  obtain ⟨hpD, hpP, hpExp⟩ := hData p
  refine ⟨hpD, hpP, hpExp, ?_, ?_, ?_⟩
  · intro ρ hρ F₁ F₂ hF₁ hF₂
    obtain ⟨hl₁, hl₂, hi₁, hi₂, hc₁⟩ := cond_covariance h4 h5 ha hK (hw p) (hH p) hpP
      hpExp ρ (fun i => (cond_multiplier_pos hρ i).ne') (hForm p ρ hρ) F₁ F₂ hF₁ hF₂
    simp only [condNormDual_torus_sq] at hi₁ hi₂ hc₁
    exact ⟨hl₁, hl₂, hi₁, hi₂, hc₁.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (integral_nonneg fun z => by unfold sqNormFourThirds; positivity))
        (integral_nonneg fun z => by unfold sqNormFourThirds; positivity))⟩
  · intro x s
    obtain ⟨hi, h⟩ := cond_coordinate_exp h6 h7 ha hK ((hw p).contDiff.of_le (by simp))
      (hH p) hpD hpExp (hPlain p) x s
    exact ⟨hi, h.trans (Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right hKC (sq_nonneg s)
      nlinarith only [hh, mul_nonneg hK.le (sq_nonneg s)]))⟩
  · intro hV₀ x
    have hCBlock (q : TorusField n) (i : TorusSite (b * n)) (y : TorusSite n) :=
      cond_cov_block h4 h5 q ha hK hc₀.le hζ.1.le hζ.2.le hOdd (hw q) (hH q)
        (hData q).2.1 (hData q).2.2 (hForm q) i y
    have hDrift := cond_mean_drift h8 ha hVs hH
      (fun q i y => ⟨(hCBlock q i y).1, (hCBlock q i y).2.1⟩)
      (fun q i y => (hCBlock q i y).2.2) p x
    have hVar (i : TorusSite (b * n)) :=
      cond_coordinate_variance h6 ha hK ((hw 0).contDiff.of_le (by simp)) (hH 0) (hPlain 0) i 0
    let m₀ (i : TorusSite (b * n)) := ∫ z, z i ∂μ 0
    have hForce (i : TorusSite (b * n)) : |sitePartial i (W 0) m₀| ≤ ε₀ * K * R := by
      have hv (j : TorusSite (b * n)) := hVar j
      simp only [sub_zero] at hv
      exact cond_force_at_mean hε.1.le hϱ' hK.le (hw 0) (hData 0).1
        (by simpa only [one_mul] using (hData 0).2.2 1) (fun j => (hv j).1) (fun j => (hv j).2)
        (cond_potential_third hε.1.le hVs.contDiff hV 0) i
    let w (i : TorusSite (b * n)) := Real.exp (-(c₀ / b) * torusDist x i)
    let ρ := condRadial b c₀ 0 x
    have hρ : IsMultiplier b c₀ ζ ρ :=
      condRadial_multiplier (by rw [abs_of_nonneg hc₀.le]) le_rfl hζ.1.le x
    have hρw : (fun i => (ρ i)⁻¹) = w := by
      funext i
      rw [show ρ i = condRadial b c₀ 0 x i from rfl, condRadial_exp, ← Real.exp_neg]
      dsimp [w]
      rw [coercive_dist_comm i x]
      congr 1
      ring
    have hMean := cond_screened_force (hw 0).contDiff hK
      (cond_at_zero (hVs.contDiff.differentiable (by simp)) hV₀) w x
      (by simp only [w, coercive_dist_self, mul_zero, Real.exp_zero]) m₀
      (fun z v => by simpa only [congrFun hρw] using hForm 0 ρ hρ z v)
    have hSize : |m₀ x| ≤ 1 := by
      have hh := hMean.trans (mul_le_mul_of_nonneg_left
        (cond_force_weight_norm (div_pos hc₀ hb) (mul_nonneg (mul_nonneg hε.1.le hK.le) hR.le)
          _ hForce x) hK.le)
      change |m₀ x| ≤ K * ((ε₀ * K * R) * D) at hh
      have hcut : ε₀ * B ≤ 1 := (le_div_iff₀ hB).mp (by simpa only [one_div] using hε.2.le)
      exact hh.trans (by dsimp [B] at hcut; linarith only [hcut,
        show K * ((ε₀ * K * R) * D) = ε₀ * (K * K * R * D) by ring])
    have hn : 0 ≤ (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |p y| :=
      mul_nonneg (Real.rpow_nonneg hb.le _) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    calc
      _ = |((∫ z, z x ∂μ p) - m₀ x) + m₀ x| := by rw [sub_add_cancel]
      _ ≤ |(∫ z, z x ∂μ p) - m₀ x| + |m₀ x| := abs_add_le _ _
      _ ≤ _ := by
        have h := add_le_add hDrift hSize
        rw [add_comm _ (1 : ℝ)] at h
        refine h.trans (add_le_add_right ?_ 1)
        change Q * (b : ℝ) ^ (-ζ) * _ ≤ C * (b : ℝ) ^ (-ζ) * _
        rw [mul_assoc Q, mul_assoc C]
        exact mul_le_mul_of_nonneg_right hQC hn

end Phi44.Proofs
