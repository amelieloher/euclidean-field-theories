module

public import KPZ.Statements.SHF.JunctionStarts
import KPZ.Proofs.SHF.Junction
import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Corollary 3.3(i) of the SHF paper: removals with deterministic ends

Proof of `KPZ.SHF.Starts.partDeterministic.Stmt` (`paper-shf/sections/03-junction.tex`,
Corollary 3.3(i)): Theorem 3.1 for `J = [s - ς/2, s + 3ς/2]`, whose middle half is
`J₀ = [s, s + ς]`, with `F_J` the noise outside `J`. (R1) holds since the law of ends is
deterministic, and (R2) since the mass has mean one.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- A deterministic law of ends has a mass of mean one, so finite almost surely ((R2)). -/
public theorem junction_mass_const_ne_top {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ω₀ : Measure (Plane × Plane)) [IsProbabilityMeasure ω₀] :
    ∀ᵐ ω ∂P, mass η d v ξ I s t (Kernel.const Ω ω₀) ω ≠ ⊤ := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  rw [mass_eq_pathMass]
  have hm := Foundations.Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry hI s t
    (Kernel.const Ω ω₀) (G := 1) measurable_const
  have h1 := Foundations.Measurability.lintegral_pathMass_const η hd hv hdl hξ hI s t ω₀
    (G := 1) measurable_const
  simp only [Pi.one_apply, lintegral_const, measure_univ, mul_one] at h1
  refine (ae_lt_top hm ?_).mono fun _ h => h.ne
  rw [h1]
  exact ENNReal.one_ne_top

/-- **Corollary 3.3(i)**, the bounds. -/
public theorem junction_starts_partDeterministic : Starts.partDeterministic.Stmt := by
  intro η V' hV p hp
  obtain ⟨C₁, hC₁, hco⟩ := junction_partCoarse η V' hV
  obtain ⟨C₂, hC₂, hinv⟩ := junction_partInverse η V' hV p hp
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro d v hw l hl hdl Ω _ P _ ξ hξ ς r s t hς hς2 hrs hst I hI hIb ω₀ hω₀ Ξ B hB
  have := hω₀
  have hmid : middleHalf (s - ς / 2) (s + 3 * ς / 2) = Set.Icc s (s + ς) := by
    unfold middleHalf
    congr 1 <;> ring
  have hlog : 4 / (s + 3 * ς / 2 - (s - ς / 2)) = 2 / ς := by
    rw [show s + 3 * ς / 2 - (s - ς / 2) = 2 * ς by ring]
    field_simp
    norm_num
  have hrt : r < t := by linarith
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ _} :=
    ⟨noiseSigma ξ ((Set.Icc (s - ς / 2) (s + 3 * ς / 2))ᶜ ×ˢ Set.univ),
      Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise⟩
  have hνH : Measurable[𝓗.1] (fun ω => (Kernel.const Ω ω₀) ω) := measurable_const
  have hInd := indep_noiseSigma_compl hξ.toIsWhiteNoise (Set.Icc (s - ς / 2) (s + 3 * ς / 2))
  have hmass := junction_mass_const_ne_top hξ.toIsWhiteNoise η hw.d_pos hw.v_pos.le hdl hI r t ω₀
  have hra : r ≤ s - ς / 2 := by linarith
  have hab : s - ς / 2 < s + 3 * ς / 2 := by linarith
  have hb4 : s + 3 * ς / 2 - (s - ς / 2) ≤ 4 := by linarith
  have h1 := hco d v hw l hl hdl Ω P ξ hξ I r t hrt hI hIb (Kernel.const Ω ω₀) inferInstance
    (s - ς / 2) (s + 3 * ς / 2) hra hab hst hb4 𝓗 hνH le_rfl hInd hmass B hB
  have h2 := hinv d v hw l hl hdl Ω P ξ hξ I r t hrt hI hIb (Kernel.const Ω ω₀) inferInstance
    (s - ς / 2) (s + 3 * ς / 2) hra hab hst hb4 𝓗 hνH le_rfl hInd hmass B hB
  rw [hmid, hlog] at h1
  rw [hmid] at h2
  have hL : 0 < 1 + Real.log (2 / ς) := by
    have : 0 ≤ Real.log (2 / ς) := Real.log_nonneg ((one_le_div hς).2 hς2)
    linarith
  refine ⟨h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _),
    h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)⟩
  exact div_le_div_of_nonneg_right (by linarith) hL.le

end KPZ.SHF
