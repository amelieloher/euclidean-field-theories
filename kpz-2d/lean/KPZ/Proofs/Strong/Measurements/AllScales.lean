module

public import KPZ.Statements.Strong.MeasurementsAllScales
import KPZ.Statements.Strong.Measurements
import KPZ.Statements.Strong.TheoremB
import KPZ.Proofs.Strong.Measurements.RadiiOfOrderOne
import KPZ.Proofs.Strong.TheoremB
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Weak.TheoremA
import KPZ.Proofs.DiskProblem

/-!
# Paper 2, Corollary 1.3: the coupling at all scales

The proof of `c.allscales` (`paper-strong/sections/07-measurements.tex:696–710`). With
`R_* = ε e^{2π/v}` and `x = 1/v − (2π)⁻¹ log(R/ε) = (2π)⁻¹ log(R_*/R)`, three ranges of radii.
* `R ≥ R_*` (large radii): `x ≤ 0`, and `1/g_R ≤ C` by Theorem B (`theoremB`), applied in units
  of `R_*` at the radius `R/R_*`.
* `v ≤ v₁` and `x ≥ 1/u⋆ + C_d` (weak coupling): the running coupling `u_R` of paper 1 satisfies
  `x − C_d ≤ 1/u_R ≤ x` (Proposition 5.4 of paper 1, `KPZ.diskProblem`: `v ≤ u_ε ≤ v + C_d v²`), so
  `0 < u_R ≤ u⋆`, and paper 1's Theorem A(ii) (`KPZ.Weak.theoremA`) is the claim, since `x > 0`.
  The paper takes `v ≤ c_0` and `ε ≤ R ≤ c_0` in units of `R_*`; this is the same condition with
  `c_0 = e^{-2π(1/u⋆ + C_d)}`.
* The remaining radii, `R < R_*`: then `0 ≤ x ≤ max(1/u⋆ + C_d, 1/v₁)`, so in units of `R` the
  pair `(ε/R, v)` is in the two-sided window (e.window) with `V' = max(V, 1, 1/u⋆ + C_d, 1/v₁)`, and
  Lemma 7.11 (`radiiOfOrderOne`, `T_0 = 1`) at the radius one gives `N_R ≤ C`, `Q_R ≥ c`, hence
  `c/C³ ≤ g_R`; both `1/g_R` and `x` lie in `[0, C]`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

private theorem log_starRadius {v ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    1 / v - (2 * Real.pi)⁻¹ * Real.log (R / ε) =
      (2 * Real.pi)⁻¹ * Real.log (starRadius v ε / R) := by
  unfold starRadius
  rw [Real.log_div (by positivity) hR.ne', Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div hR.ne' hε.ne']
  field_simp
  ring

/-- **Corollary 1.3 of paper 2** (the coupling at all scales), for the single-time measurements of
Definition 1.2 and every `0 < v ≤ V`. -/
public theorem AllScales.proof : AllScales.Stmt := by
  intro η V hV
  obtain ⟨uW, θW, CW, huW, -, -, -, hCW, weak⟩ := KPZ.Weak.TheoremA.proof η
  obtain ⟨v₁, Cd, hv₁, hCd, -, -, -, hbare, -⟩ := KPZ.diskProblem η
  obtain ⟨CB, hCB, strong⟩ := TheoremB.proof η V hV
  let X₀ := 1 / uW + Cd
  let X₁ := max X₀ (1 / v₁)
  let V' := max (max V 1) X₁
  have hV' : 1 ≤ V' := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨C₃, c₃, hC₃, hc₃, short⟩ := radiiOfOrderOne η V' 1 hV' le_rfl
  let C := max (max CW CB) (max C₃ (C₃ ^ 3 / c₃ + X₁))
  have hCW' : CW ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCB' : CB ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃' : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCX : C₃ ^ 3 / c₃ + X₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := hC₃.trans hC₃'
  refine ⟨C, hC1, ?_⟩
  intro Ω _ P _ ξ hξ l Ωl _ Pl _ ξl hξl v ε R L hv hvV hε hεR hl Rs hsmall hlarge μ hμ g
  have hR : 0 < R := hε.trans_le hεR
  have hRs : 0 < Rs := by unfold Rs starRadius; positivity
  have hx := log_starRadius (v := v) hε hR
  set x := 1 / v - (2 * Real.pi)⁻¹ * Real.log (R / ε) with hxdef
  have hp : 0 < 2 * Real.pi := by positivity
  by_cases hRR : Rs ≤ R
  · -- large radii: Theorem B in units of `R_*`
    have hR' : 1 ≤ R / Rs := (one_le_div hRs).2 hRR
    have hd : starCutoff v / (R / Rs) = ε / R := by
      rw [← starCutoff_eq_div (v := v) hε]
      change ε / Rs / (R / Rs) = ε / R
      field_simp
    have hl' : l = ENNReal.ofReal (L / Rs / (R / Rs)) := by
      rw [hl]
      congr 1
      field_simp
    have hper : CB * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) ≤ L / Rs := by
      rw [le_div_iff₀ hRs]
      calc
        _ = CB * Rs * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) := by ring
        _ ≤ C * Rs * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) := by gcongr
        _ ≤ L := hlarge hRR
    have hμ' : IsStationaryLaw η (starCutoff v / (R / Rs)) v l μ := by rwa [hd]
    have h := (strong Ω P ξ hξ l Ωl Pl ξl hξl v (R / Rs) (L / Rs) hv hvV hR' hl' hper μ hμ').2.2.2
    rw [hd] at h
    change g ∈ Icc CB⁻¹ CB at h
    have hg0 : 0 < g := (inv_pos.mpr (zero_lt_one.trans_le hCB)).trans_le h.1
    have hx0 : x ≤ 0 := by
      rw [hx]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) ((div_le_one hR).2 hRR))
    have hginv : g⁻¹ ≤ CB := by
      have := inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le hCB)) h.1
      rwa [inv_inv] at this
    refine ⟨hg0, ?_⟩
    rw [max_eq_right hx0, sub_zero, abs_of_pos (inv_pos.mpr hg0)]
    exact hginv.trans hCB'
  have hRlt : R < Rs := lt_of_not_ge hRR
  have hCR : C * R ≤ L := hsmall hRlt.le
  have hRL : R ≤ L := (le_mul_of_one_le_left hR.le hC1).trans hCR
  have hL0 : 0 ≤ L := hR.le.trans hRL
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hR).2 hRlt.le))
  subst hl
  by_cases hweak : v ≤ v₁ ∧ X₀ ≤ x
  · -- weak coupling: Theorem A of paper 1
    obtain ⟨hb₁, hb₂⟩ := hbare v ⟨hv.le, hweak.1⟩
    have hu0 := hv.trans_le hb₁
    have hrec : 1 / v - 1 / cutoffCoupling η v ≤ Cd := by
      rw [div_sub_div _ _ hv.ne' hu0.ne', div_le_iff₀ (mul_pos hv hu0)]
      nlinarith [mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hCd hv.le)]
    have hrec' : 1 / cutoffCoupling η v ≤ 1 / v := one_div_le_one_div_of_le hv hb₁
    let y := 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε)
    have hy : 1 / uW ≤ y := by
      have := hweak.2
      dsimp only [X₀] at this
      dsimp only [y]
      linarith only [this, hrec, hxdef]
    have hy0 : 0 < y := (one_div_pos.mpr huW).trans_le hy
    have hrun : Weak.runningCoupling η v ε R = y⁻¹ := rfl
    have hrun0 : 0 < Weak.runningCoupling η v ε R := by rw [hrun]; exact inv_pos.mpr hy0
    have hrunle : Weak.runningCoupling η v ε R ≤ uW := by
      rw [hrun]
      exact inv_le_of_inv_le₀ huW (by simpa only [one_div] using hy)
    obtain ⟨hg0, -, -, -, hgerr⟩ :=
      (weak Ωl Pl v ε R L hv hε hεR hRL hrun0 hrunle).1 μ hμ ξl hξl
    refine ⟨hg0, ?_⟩
    rw [max_eq_left hx0, hxdef, one_div]
    exact hgerr.trans hCW'
  · -- the remaining radii: Lemma 7.11 in units of `R`
    have hxX₁ : x ≤ X₁ := by
      rcases not_and_or.mp hweak with hv' | hx'
      · refine le_trans ?_ (le_max_right _ _)
        have hlog : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε).2 hεR)
        have h1 : x ≤ 1 / v := by
          rw [hxdef]
          linarith only [mul_nonneg (inv_nonneg.mpr hp.le) hlog]
        exact h1.trans (one_div_le_one_div_of_le hv₁ (le_of_not_ge hv'))
      · exact (le_of_not_ge hx').trans (le_max_left _ _)
    have hd1 : ε / R ≤ 1 := (div_le_one hR).2 hεR
    have habs : |1 / v - (2 * Real.pi)⁻¹ * Real.log (1 / (ε / R))| ≤ V' := by
      have he : 1 / (ε / R) = R / ε := one_div_div ε R
      rw [he, ← hxdef, abs_of_nonneg hx0]
      exact hxX₁.trans (le_max_right _ _)
    have hw : TwoSidedWindow V' (ε / R) v :=
      ⟨div_pos hε hR, hd1, hv, hvV.trans ((le_max_left _ _).trans (le_max_left _ _)), habs⟩
    have hl' : ENNReal.ofReal (L / R) = ENNReal.ofReal (L / R / 1) := by rw [div_one]
    have hCL : C₃ ≤ L / R := by
      rw [le_div_iff₀ hR]
      exact (mul_le_mul_of_nonneg_right hC₃' hR.le).trans hCR
    have hμ' : IsStationaryLaw η (ε / R / 1) v (ENNReal.ofReal (L / R)) μ := by rwa [div_one]
    have h := short (ENNReal.ofReal (L / R)) Ωl Pl ξl hξl (ε / R) v hw 1 (L / R) le_rfl
      (by rw [Real.sqrt_one]) hl' hCL μ hμ'
    simp only [div_one] at h
    obtain ⟨hN, -, hQ⟩ := h
    have hN0 : 0 < spread μ := zero_lt_one.trans_le hN.1
    have hg : g = Weak.measuredNoise η (ε / R) v μ Pl ξl / spread μ ^ 3 := rfl
    have hglow : c₃ / C₃ ^ 3 ≤ g := by
      rw [hg]
      exact div_le_div₀ (hc₃.le.trans hQ.1) hQ.1 (by positivity)
        (pow_le_pow_left₀ hN0.le hN.2 3)
    have hg0 : 0 < g := (div_pos hc₃ (by positivity)).trans_le hglow
    have hginv : g⁻¹ ≤ C₃ ^ 3 / c₃ := by
      have := inv_anti₀ (div_pos hc₃ (by positivity)) hglow
      rwa [inv_div] at this
    refine ⟨hg0, ?_⟩
    rw [max_eq_left hx0, abs_le]
    have hX₁ : 0 ≤ X₁ := hx0.trans hxX₁
    have hgi0 : 0 ≤ g⁻¹ := (inv_pos.mpr hg0).le
    have hc3 : 0 ≤ C₃ ^ 3 / c₃ := by positivity
    constructor <;> linarith only [hginv, hxX₁, hX₁, hgi0, hx0, hc3, hCX]

end KPZ.Strong
