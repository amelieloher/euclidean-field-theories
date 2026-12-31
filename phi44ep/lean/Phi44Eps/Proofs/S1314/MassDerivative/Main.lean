module

public import Phi44Eps.Statements.S1314.Exits
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1314.MassDerivative.Free
import Phi44Eps.Proofs.S1314.MassDerivative.Start
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S7.Mass.Proof
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Bonds.Bounds
import Phi44Eps.Proofs.S8.Mass.Average
import Phi44Eps.Proofs.S8.Mass.Finite
import Phi44Eps.Proofs.S8.Mass.Ising
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Replica.FreeWords
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The derivative in the mass

Paper `paper/phi44eps.tex`, lines 4865–4937, Lemma 13.4 (`l.magn.mass`). The lower bound and, for bounded `g`, the upper bound are Lemma 8.2. For large `g` the upper bound is e.magn.large (`total_ge`): `λ̄ ≤ C - c g` by
e.flow.mass at the length `R_*`, and `χ_R + ∑_i J_R(i) 𝒯(i) ≤ C χ_R (θ_{R_*,R} + ∫ θ_{r,R} dr/r)` by e.crit.kernels.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace MassDerivative

open InsertionMass

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `∑ J_R 𝒯 ≤ C θ_{R_*,R} χ_R + χ_R ∫ θ_{r,R} dr/r`: the second bound of e.crit.kernels, summed against `𝒯`. For the Ising model this is in `S8/Mass/Ising.lean`. -/
private theorem exists_bond_sum_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → R₀ ≤ R → cutSusceptibility ε g lam R < ⊤ → 0 < cutChi ε g lam R →
    ∑' i, bondKernel ε R i * pairSum ε g lam R i ≤ (A * response ε g lam R R₀ + ∫ r in R₀..R, response ε g lam R r / r) * cutChi ε g lam R := by
  obtain ⟨c, hc, D, hd⟩ := exists_cutMass_bounds hR₀
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  obtain ⟨C, hC⟩ := bondKernelBounds R₀ hR0
  refine ⟨|C| / c, by positivity, fun ε g lam R hp hR hχ hX => ?_⟩
  have hR1 := hR0.trans_le hR
  have hε := range hp
  have hT := pairSum_nonneg hp hR1 hχ
  have hJ := isInteractionKernel_bondKernel hε hR1
  obtain ⟨hJT, -⟩ := insertedChi_eq_sum hp hR1 hχ (bondKernel_nonneg hε hR1) hJ.1 hJ.2.2
  have h1 := ((hasSum_response hp hR0 hR1 hχ hX).mul_left (|C| / c)).add (response_average hp hR₀ hR hχ hX).2
  refine (hasSum_le (fun i => ?_) hJT.hasSum h1).trans_eq (by ring)
  rw [← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hT i)
  by_cases hi : i = 0
  · rw [hi, bondKernel_zero]
    exact add_nonneg (mul_nonneg (by positivity) (FlowSeries.flowKernel_nonneg hε hR0 0))
      (intervalIntegral.integral_nonneg hR fun r hr => div_nonneg (FlowSeries.flowKernel_nonneg hε (hR0.trans_le hr.1) 0) (hR0.trans_le hr.1).le)
  · have hk : 0 ≤ smoothingKernel R₀ i := Kernels.heatKernel_nonneg (sq_nonneg R₀) i
    have h2 : C * smoothingKernel R₀ i ≤ |C| / c * flowKernel ε R₀ i := by
      have h3 : c ≤ alphaExp ε * cutMass ε R₀ :=
        (hd ε hε).1.trans (le_mul_of_one_le_left (cutMass_nonneg hε hR0) (by unfold alphaExp; linarith only [hε.1]))
      calc C * smoothingKernel R₀ i ≤ |C| * smoothingKernel R₀ i := mul_le_mul_of_nonneg_right (le_abs_self C) hk
        _ = |C| / c * (c * smoothingKernel R₀ i) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hk) (by positivity)
    exact ((hC ε hε R i hi).2 hR).2.trans (add_le_add h2 le_rfl)

/-- "In the Ising model `G_R(0) = b`" (line 4876). -/
private theorem twoPoint_zero_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hl : lam < 0) (hR : 0 < R) : twoPoint (cutLaw ε ⊤ lam R 0) 0 = -lam := by
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hl⟩
  have hP : IsProbabilityMeasure (cutLaw ε ⊤ lam R 0) := (ReplicaWords.hasExpMoments_free hgb (FlowSeries.isInteractionKernel_cutKernel hε lam hR)).1
  have hae := ((secondMomentBound ε hε ⊤ lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR)).1 rfl).2
  rw [cutLawTop_ofReal ε ⊤ lam hR] at hae
  calc twoPoint (cutLaw ε ⊤ lam R 0) 0 = ∫ _, -lam ∂cutLaw ε ⊤ lam R 0 := integral_congr_ae (hae.mono fun φ hφ => (pow_two (φ 0)).symm.trans (hφ 0))
    _ = -lam := by simp

open Classical in
private theorem hasDerivAt_mass (ε : ℝ) (g : ℝ≥0∞) (t : ℝ) : HasDerivAt (nearCriticalMass ε g) (if g = ⊤ then 1 else 1 + g.toReal) t := by
  have h := ((hasDerivAt_id' t).const_mul (if g = ⊤ then 1 else 1 + g.toReal)).const_add (criticalMass ε g)
  rw [mul_one] at h
  exact h

/-- The upper bound for large `g`: `(1+g) 𝒯(0) ≤ C (χ_R + ∑ J_R 𝒯)` (e.magn.large). -/
private theorem exists_large {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {c : ℝ} (hc : 0 < c) : ∃ g₁ : ℝ, 0 ≤ g₁ ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → g < ⊤ → R₀ ≤ R →
    cutSusceptibility ε g lam R₀ < ⊤ → cutSusceptibility ε g lam R < ⊤ → c ≤ twoPoint (cutLaw ε g lam R₀ 0) 0 → c ≤ cutChi ε g lam R₀ → g₁ ≤ g.toReal →
      (1 + g.toReal) * pairSum ε g lam R 0 ≤ 800 / c * (cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i) := by
  obtain ⟨a, ha, A, hA⟩ := kineticKernelBounds
  have hA0 : 0 < A := ha.trans_le ((hA 0 ⟨le_rfl, by norm_num⟩).2.1.trans (hA 0 ⟨le_rfl, by norm_num⟩).2.2.1)
  refine ⟨1 + 2 * (1 / c + A) / c, by positivity, fun ε g lam R hp hg hR hχ₀ hχ hG hX hgl => ?_⟩
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  have hR1 := hR0.trans_le hR
  have hε := range hp
  obtain ⟨-, -, h1, -⟩ := massComparison ε g lam R₀ hp hg hR0 hχ₀
  have h2 := (cutKernel_zero_bounds hε hR1).2
  have h3 := cutMass_anti hε hR0 hR
  have h4 := (hA ε hε).2.2.1
  have h5 : 1 / cutChi ε g lam R₀ ≤ 1 / c := one_div_le_one_div_of_le hc hX
  have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have h6 := mul_le_mul_of_nonneg_left hG hg0
  have h7 : 2 * (1 / c + A) / c ≤ g.toReal := by linarith only [hgl]
  rw [div_le_iff₀ hc] at h7
  have hl : lam + kineticKernel ε 0 + cutKernel ε R 0 ≤ -(g.toReal * c / 2) := by linarith only [h1, h2, h3, h4, h5, h6, h7]
  have hg1 : 1 ≤ g.toReal := by
    have : 0 ≤ 2 * (1 / c + A) / c := by positivity
    linarith only [this, hgl]
  have hgc : 0 < g.toReal * c := mul_pos (one_pos.trans_le hg1) hc
  have h8 := total_ge hp hg hR1 hχ (by linarith only [hl, hgc])
  have hT := pairSum_nonneg hp hR1 hχ 0
  have h9 : g.toReal * c / 400 * pairSum ε g lam R 0 ≤ cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i :=
    (mul_le_mul_of_nonneg_right (by linarith only [hl]) hT).trans h8
  calc (1 + g.toReal) * pairSum ε g lam R 0 ≤ 2 * g.toReal * pairSum ε g lam R 0 := mul_le_mul_of_nonneg_right (by linarith only [hg1]) hT
    _ = 800 / c * (g.toReal * c / 400 * pairSum ε g lam R 0) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)

end MassDerivative

open InsertionMass Phi44Eps.Proofs.MassDerivative

/-- **Lemma 13.4, The derivative in the mass** (`l.magn.mass`, line 4865). -/
theorem massDerivative : Phi44Eps.MassDerivative.Stmt := by
  filter_upwards [responseLowerBound, insertionAndMassQuartic, insertionAndMassIsing] with Cw ⟨cr, hcr, Cr, hθ⟩ hquartic hising
  refine (((hθ.and hquartic).and hising).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨⟨ε₁, hε₁, h1⟩, c₁, hc₁, C₁, ε₂, hε₂, h2⟩, c₂, hc₂, C₂, ε₃, hε₃, h3⟩, ⟨_, hδ⟩, _, hK⟩ => ?_
  obtain ⟨c₀, hc₀, C₀, hC₀, h0⟩ := exists_spin_bounds hK K.Cw
  obtain ⟨g₁, hg₁, h4⟩ := exists_large hK hc₀
  obtain ⟨A, hA, h5⟩ := exists_bond_sum_le hK
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  refine ⟨min c₁ (c₂ / C₀), |C₂| / c₀ * (1 / cr + 1) + 800 / c₀ * (1 / cr + A + 1) + (1 + g₁) * |C₁|, lt_min hc₁ (by positivity),
    min (min ε₁ ε₂) (min ε₃ (1 / 10)), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (by norm_num)), fun ε he hε g hg t R hR hw => ?_⟩
  set lam := nearCriticalMass ε g t with hlam
  have e1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ 1 / 10 := (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have w0 := hw K.Rstar ⟨le_rfl, hR⟩
  have w1 := hw R ⟨hR, le_rfl⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => by
    subst h
    exact neg_pos.2 (neg_of_strip (hδ.trans_lt (by norm_num)) w0.mass)⟩
  have hp : IsFlowParam ε g lam := ⟨he.le, e4, hgb⟩
  have hR0 := hK0.trans_le hR
  obtain ⟨hI, -, -, hlow, -⟩ := h1 ε he.le e1 g lam hgb K.Rstar R le_rfl hR hw
  have hX := hI.chi_pos
  have hint := (response_average hp hK hR w1.chi_lt_top hX).1
  have hpos (r : ℝ) (hr : 0 < r) : 0 ≤ response ε g lam R r :=
    div_nonneg (insertionDerivatives ε ⟨he.le, e4⟩ g lam hgb r R hr hR0 w1.chi_lt_top).2.1.le hX.le
  have hIn : 0 ≤ ∫ r in K.Rstar..R, response ε g lam R r / r :=
    intervalIntegral.integral_nonneg hR fun r hr => div_nonneg (hpos r (hK0.trans_le hr.1)) (hK0.trans_le hr.1).le
  have hθ1 : cr ≤ response ε g lam R K.Rstar := le_trans (le_mul_of_one_le_right hcr.le ((one_le_div hK0).2 hR)) hlow
  have hone : 1 ≤ 1 / cr * response ε g lam R K.Rstar := by
    rw [one_div, inv_mul_eq_div]
    exact (one_le_div hcr).2 hθ1
  have hθ0 := hcr.le.trans hθ1
  obtain ⟨b1, b2, b3⟩ := h0 ε g lam hp w0.chi_lt_top (w0.mass.trans hδ) w0.bounds.profile
  refine ⟨hint, ?_⟩
  have h6 := h5 ε g lam R hp hR w1.chi_lt_top hX
  set θ := response ε g lam R K.Rstar
  set I := ∫ r in K.Rstar..R, response ε g lam R r / r
  have hS : 0 ≤ θ + I := add_nonneg hθ0 hIn
  have p1 : 0 ≤ |C₂| / c₀ * (1 / cr + 1) * (θ + I) := by positivity
  have p2 : 0 ≤ 800 / c₀ * (1 / cr + A + 1) * (θ + I) := by positivity
  have p3 : 0 ≤ (1 + g₁) * |C₁| * (θ + I) := by positivity
  have hcrI : 0 ≤ 1 / cr * I := by positivity
  by_cases ht : g = ⊤
  · -- the Ising model
    subst ht
    have hl : lam < 0 := neg_pos.1 (hgb.2 rfl)
    obtain ⟨-, hd, -, hlo, hup⟩ := h3 ε he.le e3 lam hl R hR hw
    rw [twoPoint_zero_ising (range hp) hl hK0] at b1 b2
    have hd1 := (hd.log hX.ne').hasDerivAt
    have hd2 : HasDerivAt (nearCriticalMass ε ⊤) 1 t := by
      simpa only [ite_true] using hasDerivAt_mass ε ⊤ t
    have hd3 := HasDerivAt.comp t hd1 hd2
    generalize deriv (fun l => Real.log (cutChi ε ⊤ l R)) lam = d at hlo hup hd3
    refine ⟨-d, hd3.congr_deriv (by ring), ?_, ?_⟩
    · have a1 : c₂ / C₀ * θ ≤ -d := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC₀]
        have hd0 : 0 ≤ -d := by
          have q0 : 0 ≤ -lam * -d := by
            have := mul_nonneg hc₂.le hθ0
            linarith only [this, hlo]
          exact nonneg_of_mul_nonneg_right q0 (neg_pos.2 hl)
        have := mul_le_mul_of_nonneg_right b2 hd0
        linarith only [this, hlo]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hθ0).trans a1
    · have a2 : -d ≤ |C₂| / c₀ * (1 / cr + 1) * (θ + I) := by
        have q1 : 1 + θ + I ≤ (1 / cr + 1) * (θ + I) := by linarith only [hone, hcrI]
        have q2 : -lam * -d ≤ |C₂| * ((1 / cr + 1) * (θ + I)) := by
          have q3 : C₂ * (1 + θ + I) ≤ |C₂| * (1 + θ + I) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hS])
          have q4 := mul_le_mul_of_nonneg_left q1 (abs_nonneg C₂)
          linarith only [hup, q3, q4]
        rcases le_or_gt 0 (-d) with hd0 | hd0
        · have q5 := (mul_le_mul_of_nonneg_right b1 hd0).trans q2
          have q6 : |C₂| / c₀ * (1 / cr + 1) * (θ + I) = |C₂| * ((1 / cr + 1) * (θ + I)) / c₀ := by ring
          rw [q6, le_div_iff₀ hc₀]
          linarith only [q5]
        · exact hd0.le.trans p1
      linarith only [a2, p2, p3]
  · -- finite coupling
    have hgt : g < ⊤ := lt_top_iff_ne_top.2 ht
    have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
    obtain ⟨-, -, hlo, hup⟩ := h2 ε he.le e2 g lam hgb hgt R hR hw
    have hd : HasDerivAt (fun l => cutChi ε g l R) (-pairSum ε g lam R 0) lam := (replicaDerivatives ε (range hp) g lam R hgb hR0 w1.chi_lt_top).2.2.2.2.2.1 hgt
    have hd1 := hd.log hX.ne'
    rw [hd1.deriv, neg_div, neg_neg] at hlo hup
    have hd2 : HasDerivAt (nearCriticalMass ε g) (1 + g.toReal) t := by
      simpa only [ht, ite_false] using hasDerivAt_mass ε g t
    have hd3 := HasDerivAt.comp t hd1 hd2
    have hG1 : 0 < 1 + g.toReal := by linarith only [hg0]
    refine ⟨(1 + g.toReal) * (pairSum ε g lam R 0 / cutChi ε g lam R), hd3.congr_deriv (by ring), ?_, ?_⟩
    · have a1 := mul_le_mul_of_nonneg_left hlo hG1.le
      have a2 : (1 + g.toReal) * (c₁ * (1 + g.toReal)⁻¹ * θ) = c₁ * θ := by field_simp
      rw [a2] at a1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hθ0).trans a1
    · rcases le_or_gt g₁ g.toReal with hgl | hgl
      · have a1 := h4 ε g lam R hp hgt hR w0.chi_lt_top w1.chi_lt_top b1 b3 hgl
        have a2 : (1 + g.toReal) * (pairSum ε g lam R 0 / cutChi ε g lam R) ≤ 800 / c₀ * (1 / cr + A + 1) * (θ + I) := by
          rw [← mul_div_assoc, div_le_iff₀ hX]
          refine a1.trans ?_
          rw [mul_assoc (800 / c₀), mul_assoc (800 / c₀)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have q1 : 1 + (A * θ + I) ≤ (1 / cr + A + 1) * (θ + I) := by
            have := mul_nonneg hA hIn
            linarith only [this, hone, hcrI, hθ0]
          have q2 := mul_le_mul_of_nonneg_right q1 hX.le
          linarith only [q2, h6]
        linarith only [a2, p1, p3]
      · have a2 : (1 + g.toReal) * (pairSum ε g lam R 0 / cutChi ε g lam R) ≤ (1 + g₁) * |C₁| * (θ + I) := by
          have hT := div_nonneg (pairSum_nonneg hp hR0 w1.chi_lt_top 0) hX.le
          rw [mul_assoc]
          refine mul_le_mul (by linarith only [hgl]) (hup.trans ?_) hT (by linarith only [hg₁])
          exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right hIn) hθ0 (abs_nonneg _)
        linarith only [a2, p1, p2]

end Phi44Eps.Proofs
