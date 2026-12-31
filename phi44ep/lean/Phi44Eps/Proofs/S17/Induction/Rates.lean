module

public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The minimum of the logarithmic mobility profile, paper lines 7507–7520. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Induction

theorem alpha_bounds {M : ObsModel} (hM : M.IsAdmissible) : 1 ≤ M.α ∧ M.α ≤ 2 := by
  have h₁ := hM.ε_nonneg
  have h₂ := hM.ε_le
  unfold ObsModel.α alphaExp
  constructor <;> linarith

/-- The derivative at a minimum approached from smaller lengths gives the good slope. -/
theorem slope_at_min {M : ObsModel} (hM : M.IsAdmissible) {T l u δ : ℝ}
    (hT : 4 * M.s₀ ≤ T) (hδ : 0 ≤ δ) (hlu : l < u)
    (hL : (Icc l u) ⊆ Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal T) 0] ^ (1 / M.α)))
    (hmin : ∀ s ∈ Icc l u, Real.log (M.invMobAt (.ofReal T) u) - δ * Real.log u ≤
      Real.log (M.invMobAt (.ofReal T) s) - δ * Real.log s) :
    M.slope (.ofReal T) (M.rateAt (.ofReal T) u) ≤ δ := by
  let R := ENNReal.ofReal T
  have hR : ENNReal.ofReal (4 * M.s₀) ≤ R := ENNReal.ofReal_le_ofReal hT
  obtain ⟨_, ha, hi, hr, _, _, _⟩ := lengthBijection M hM R hR
  obtain ⟨hkl, hl'⟩ := hr l (hL ⟨le_rfl, hlu.le⟩)
  obtain ⟨hku, hu'⟩ := hr u (hL ⟨hlu.le, le_rfl⟩)
  have hrate : M.rateAt R u < M.rateAt R l := by
    by_contra! h
    have H := ha.antitoneOn hkl hku h
    rw [hl', hu'] at H
    exact (not_le_of_gt hlu) H
  let a := Real.log (1 / M.rateAt R l)
  let b := Real.log (1 / M.rateAt R u)
  have hab : a < b := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hku hrate)
  have he (κ : ℝ) (hκ : 0 < κ) : Real.exp (-Real.log (1 / κ)) = κ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    simp
  have hea : Real.exp (-a) = M.rateAt R l := he _ hkl
  have heb : Real.exp (-b) = M.rateAt R u := he _ hku
  let f := fun t : ℝ => Real.log (M.invMob R (Real.exp (-t))) - δ * Real.log (M.length R (Real.exp (-t)))
  have hm : IsMinOn f (Icc a b) b := by
    intro t ht
    have ht' : 0 < Real.exp (-t) := Real.exp_pos _
    have h₁ : M.rateAt R u ≤ Real.exp (-t) := by
      rw [← heb]
      exact Real.exp_le_exp.mpr (neg_le_neg ht.2)
    have h₂ : Real.exp (-t) ≤ M.rateAt R l := by
      rw [← hea]
      exact Real.exp_le_exp.mpr (neg_le_neg ht.1)
    have h₃ : l ≤ M.length R (Real.exp (-t)) := by
      rw [← hl']
      exact ha.antitoneOn ht' hkl h₂
    have h₄ : M.length R (Real.exp (-t)) ≤ u := by
      rw [← hu']
      exact ha.antitoneOn hku ht' h₁
    have H := hmin _ ⟨h₃, h₄⟩
    change Real.log (M.invMobAt R u) - δ * Real.log u ≤ Real.log (M.invMobAt R (M.length R (Real.exp (-t)))) - δ * Real.log (M.length R (Real.exp (-t))) at H
    rw [← hu'] at H
    simp only [ObsModel.invMobAt, hi _ hku, hi _ ht'] at H
    change f b ≤ f t
    simpa only [f, heb, hu'] using H
  obtain ⟨_, _, _, _, _, hs, hlt, hd₁, hd₂, _, _⟩ := lengthSlopes M hM R hR _ hku
  have hα : 0 < M.α := by linarith [(alpha_bounds hM).1]
  have hd : HasDerivAt f (M.slope R (M.rateAt R u) - δ * ((1 - M.slope R (M.rateAt R u)) / M.α)) b := by
    have hd₃ := hd₂.const_mul M.α⁻¹
    have hd₄ : HasDerivAt (fun t => Real.log (M.length R (Real.exp (-t)))) ((1 - M.slope R (M.rateAt R u)) / M.α) b := by
      convert hd₃ using 1
      · ext t
        field_simp
      · ring
    exact hd₁.sub (hd₄.const_mul δ)
  have htangent : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hab.le])
  have H := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt htangent
  change 0 ≤ (a - b) * (M.slope R (M.rateAt R u) - δ * ((1 - M.slope R (M.rateAt R u)) / M.α)) at H
  have hD : M.slope R (M.rateAt R u) - δ * ((1 - M.slope R (M.rateAt R u)) / M.α) ≤ 0 :=
    nonpos_of_mul_nonneg_right H (sub_neg.mpr hab)
  have hdiv : (1 - M.slope R (M.rateAt R u)) / M.α ≤ 1 := by
    rw [div_le_iff₀ hα]
    linarith [(alpha_bounds hM).1]
  exact (sub_nonpos.mp hD).trans (by simpa using mul_le_mul_of_nonneg_left hdiv hδ)

end Phi44Eps.Proofs.Induction
