module

public import KPZ.Statements.SHF.JunctionStationary
import KPZ.Proofs.SHF.Junction
import KPZ.Proofs.SHF.Junction.StationaryEnds
import KPZ.Proofs.SHF.Junction.StationaryFlow
import KPZ.Proofs.SHF.Junction.StationaryIdent
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Corollary 3.3(ii) of the SHF paper: a removal after a stationary start

Proof of `KPZ.SHF.Starts.partStationary.Stmt` (`paper-shf/sections/03-junction.tex:157–175`,
Corollary 3.3(ii)). With `u = s - ς/2`, `I = [u, t]`, `J = [u, s + 3ς/2]` and its middle half
`J₀ = [s, s+ς]`, write `H_u = φ + c` with `φ = H_u - ⟨H_u⟩` the centred height. The law of ends
is `ν = β⁻¹ e^{φ(x)} g(y) p_{t-u}(y-x) dx dy` (`statEnds`), measurable for `F_J = 𝓗`. Almost
surely (`stat_num_eq`, `stat_den_eq`, `stat_mass_ends`):

* the numerator of `Ξ` is `e^c β e^{G^I[ν]}` (flow representation of `H_t = flow u t H_u`);
* the denominator is `e^c β e^{G^{I∖J₀}[ν]}` (flow representation of `H_s`, the split with no
  weight on `[s, s+ς]`, Chapman–Kolmogorov at `s`);

so `Ξ` is the ratio of the removal of `J₀` (the constant `e^c β ∈ (0, ∞)` cancels), and (R2) holds
since `H_t` is bounded. Theorem 3.1 (`junction_partCoarse`, `junction_partInverse`) with `𝓗` gives
the two bounds.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The centring of the initial height comes out of the kernel integral as `e^{⟨h⟩}`. -/
private theorem stat_lintegral_center (l : ℝ≥0∞) (h₀ : Height) (g : Plane → ℝ≥0∞)
    (K : Plane × Plane → ℝ≥0∞) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (h₀ z.1)) * g z.2 * K z =
      ENNReal.ofReal (Real.exp (cellMean l h₀)) *
        ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (center l h₀ z.1)) * g z.2 * K z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have h : h₀ z.1 = cellMean l h₀ + center l h₀ z.1 := by
    simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    ring
  rw [h, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- `x = β (β⁻¹ x)` for `β ∈ (0, ∞)`. -/
private theorem stat_mul_inv_mul {β x : ℝ≥0∞} (h0 : β ≠ 0) (ht : β ≠ ⊤) : x = β * (β⁻¹ * x) := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **Corollary 3.3(ii)**, the stationary start. -/
public theorem junction_starts_partStationary : Starts.partStationary.Stmt := by
  intro η V' hV p hp
  obtain ⟨C₁, hC₁, hco⟩ := junction_partCoarse η V' hV
  obtain ⟨C₂, hC₂, hinv⟩ := junction_partInverse η V' hV p hp
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ H hH ς s t hς hς2 hst g hg hgint 𝓗 hφ𝓗 hg𝓗 hout hind
    Ξ B hB
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hmid : middleHalf (s - ς / 2) (s + 3 * ς / 2) = Set.Icc s (s + ς) := by
    unfold middleHalf
    congr 1 <;> ring
  have hlog : 4 / (s + 3 * ς / 2 - (s - ς / 2)) = 2 / ς := by
    rw [show s + 3 * ς / 2 - (s - ς / 2) = 2 * ς by ring]
    field_simp
    norm_num
  have hus : s - ς / 2 < s := by linarith
  have hsς : s + ς < t := by linarith
  have hut : s - ς / 2 < t := by linarith
  have hab : s - ς / 2 < s + 3 * ς / 2 := by linarith
  have hb4 : s + 3 * ς / 2 - (s - ς / 2) ≤ 4 := by linarith
  have hbt : s + 3 * ς / 2 ≤ t := by linarith
  have hst' : s < t := by linarith
  -- the law of ends
  set φ : Ω → Height := fun ω => center l (H (s - ς / 2) ω) with hφ
  have hgω : ∀ ω, Measurable (g ω) := fun ω => hg.of_uncurry_left
  have hν𝓗 : Measurable[𝓗.1] (statEnds φ g (t - (s - ς / 2))) :=
    stat_measurable_ends (m := 𝓗.1) hφ𝓗 hg𝓗 _
  have hν : Measurable (statEnds φ g (t - (s - ς / 2))) := hν𝓗.mono 𝓗.2 le_rfl
  set ν := statKernel φ g (t - (s - ς / 2)) hν with hνdef
  have hνH : Measurable[𝓗.1] (fun ω => ν ω) := hν𝓗
  set I' := Set.Icc (s - ς / 2) t \ Set.Icc s (s + ς) with hI'
  -- the almost sure identities
  have hlt' : l < ⊤ := hlt
  have hT : 0 < t - (s - ς / 2) := by linarith
  have key : ∀ᵐ ω ∂P, Ξ ω = mass η d v ξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t ν ω /
      mass η d v ξ I' (s - ς / 2) t ν ω ∧
      mass η d v ξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t ν ω ≠ ⊤ := by
    filter_upwards [stat_ae_periodic hH (s - ς / 2), hH.flow _ _ hut, hH.flow _ _ hus,
      stat_ae_flow_exp (η := η) Foundations.flowBasic hd hv hdl hlt hξ hut,
      stat_ae_flow_exp (η := η) Foundations.flowBasic hd hv hdl hlt hξ hus,
      stat_ae_chapman η hξ.toIsWhiteNoise hd hv hdl (measurableSet_Icc.diff measurableSet_Icc)
        hus hst' (I := I'), hgint]
      with ω hper hft hfs hexpt hexps hCK hgi
    set h₀ := H (s - ς / 2) ω with hh₀
    have hp₀ : IsPeriodic l h₀ := hper _ le_rfl
    -- bounds on `φ` and `β`
    have hpc : IsPeriodic l (center l h₀) := by
      intro a ha x
      change h₀ (x + a) - cellMean l h₀ = h₀ x - cellMean l h₀
      rw [hp₀ a ha]
    obtain ⟨M, hM⟩ := Foundations.Tools.bounded_of_periodic hl hlt hpc
    have hβ0 : statMass φ g (t - (s - ς / 2)) ω ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (stat_ends_univ_ge hgω hT (M := M) (ω := ω)
        fun x => (abs_le.1 (hM x)).1)).ne'
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hgi.1.ne'
    have hβt : statMass φ g (t - (s - ς / 2)) ω ≠ ⊤ :=
      (lt_of_le_of_lt (stat_ends_univ_le hgω hT (M := M) (ω := ω)
        fun x => (abs_le.1 (hM x)).2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgi.2)).ne
    have hβ : statMass φ g (t - (s - ς / 2)) ω ≠ 0 ∧ statMass φ g (t - (s - ς / 2)) ω ≠ ⊤ :=
      ⟨hβ0, hβt⟩
    -- the numerator and the denominator
    have hnum := stat_num_eq η hd hv hl hm (hgω ω) (F := fun y => H t ω y) (h₀ := h₀) (ω := ω)
      (by rw [hft]; exact hexpt h₀ hp₀)
    have hden := stat_den_eq η hd hv hl hm hus hς hsς (hgω ω) (h₀ := h₀) (h₁ := H s ω)
      (by rw [hfs]; exact hexps h₀ hp₀) hCK
    rw [stat_lintegral_center l] at hnum hden
    have hmI := stat_mass_ends η hd hv hl hm (measurableSet_Icc (a := s - ς / 2) (b := t)) hgω hν hβ
    have hmI' := stat_mass_ends η hd hv hl hm (measurableSet_Icc.diff measurableSet_Icc
      (s₁ := Set.Icc (s - ς / 2) t) (s₂ := Set.Icc s (s + ς))) hgω hν hβ
    rw [stat_mul_inv_mul hβ0 hβt (x := ∫⁻ z : Plane × Plane, _), ← hmI] at hnum
    rw [stat_mul_inv_mul hβ0 hβt (x := ∫⁻ z : Plane × Plane, _), ← hmI'] at hden
    have hc0 : ENNReal.ofReal (Real.exp (cellMean l h₀)) * statMass φ g (t - (s - ς / 2)) ω ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hβ0
    have hct : ENNReal.ofReal (Real.exp (cellMean l h₀)) * statMass φ g (t - (s - ς / 2)) ω ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hβt
    -- (R2): the numerator is finite
    obtain ⟨Mt, hMt⟩ := Foundations.Tools.bounded_of_periodic hl hlt (hper t hut.le)
    have hNfin : ∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * g ω y ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun y => ?_ : _ ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp Mt) * g ω y) ?_).ne
      · gcongr
        exact (abs_le.1 (hMt y)).2
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgi.2
    refine ⟨?_, ?_⟩
    · change (∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * g ω y) /
          ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
            ENNReal.ofReal (heatKernel ς (x' - x)) *
            transitionKernel η d v ξ (Set.Icc (s + ς) t) (s + ς) t x' y ω) * g ω y = _
      rw [hnum, hden, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_mul_left _ _ hc0 hct]
    · intro htop
      rw [hnum, ← mul_assoc, htop, ENNReal.mul_top hc0] at hNfin
      exact hNfin rfl
  have hR2 : ∀ᵐ ω ∂P, mass η d v ξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t ν ω ≠ ⊤ :=
    key.mono fun _ h => h.2
  have h1 := hco d v hw l hl8 hdl Ω P ξ hξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t hut
    measurableSet_Icc (Metric.isBounded_Icc _ _) ν inferInstance
    (s - ς / 2) (s + 3 * ς / 2) le_rfl hab hbt hb4 𝓗 hνH hout hind hR2 B hB
  have h2 := hinv d v hw l hl8 hdl Ω P ξ hξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t hut
    measurableSet_Icc (Metric.isBounded_Icc _ _) ν inferInstance
    (s - ς / 2) (s + 3 * ς / 2) le_rfl hab hbt hb4 𝓗 hνH hout hind hR2 B hB
  rw [hmid, hlog] at h1
  rw [hmid] at h2
  have hL : 0 < 1 + Real.log (2 / ς) := by
    have : 0 ≤ Real.log (2 / ς) := Real.log_nonneg ((one_le_div hς).2 hς2)
    linarith
  have hΞ : ∀ᵐ ω ∂P.restrict B, Ξ ω = mass η d v ξ (Set.Icc (s - ς / 2) t) (s - ς / 2) t ν ω /
      mass η d v ξ I' (s - ς / 2) t ν ω := ae_restrict_of_ae (key.mono fun _ h => h.1)
  refine ⟨?_, ?_⟩
  · rw [lintegral_congr_ae (hΞ.mono fun ω h => by rw [h])]
    refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  · rw [lintegral_congr_ae (hΞ.mono fun ω h => by rw [h])]
    exact h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

end KPZ.SHF
