module

public import YMFlow.M2.Proofs.CritCoeff.Inst.Low
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Critical.Critical09
import YMFlow.Lib.Misc.Misc14

/-!
# x.critcoeff: the coefficients of `log U_*`, `𝒞⁻¹`, `𝒞` and `log 𝒞`

As functions of the logarithm of the coarse field the four functions are `C^∞` with bounded derivatives, decay in the
distance of the two fine links, and depend little on the coarse field far away (`Ob`, on an abstract pair of
lattices). Interpolation gives the exponentially decaying coefficients (`coeff_bound`), and the covering of a torus by
`ℤ⁴` the comparison (`cmp_bound`). Here the constants are chosen. Of x.critfield only the lower bounds of the second
derivative at `V = 1`, `U = 1` are used.
-/

public section

namespace YMFlow.M2.Proofs.CritCoeff

/-- The lower bounds of the flat form. -/
theorem flat_low {N : ℕ} {ε : ℝ} {K : Construction N ε} (hcf : _root_.YMFlow.M2.CritField.Stmt N ε K) {c₁ : ℝ}
    (h : Lib.Critical.SUFacts N c₁) (D : Lib.Critical.JetC K h) {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) :
    ∃ cH : ℝ, 0 < cH ∧ FlatLow K (Fd.Winf 0).toLocalTerms D (Lib.Critical.LZ K) cH ∧
      ∀ (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc), FlatLow K (Fd.Winf 0).toLocalTerms D (Lib.Critical.LT K Lc Lf hL) cH := by
  obtain ⟨c₀, hc, -, h1⟩ := hcf q hq Fd
  obtain ⟨s, hs, h2⟩ := h1 c₀ hc le_rfl
  obtain ⟨cH, hcH, hZ, -, hT, -, -⟩ := h2 s hs le_rfl
  refine ⟨cH, hcH, low_Z ?_, fun Lc Lf hL => low_T hL ?_⟩
  · exact (hZ 1 fun f => (absSU_one_le h f).trans hs.le).2.2.1 1 (region_one_Z hc.le h)
  · exact ((hT Lc Lf hL).1 1 fun f => (absSU_one_le h f).trans hs.le).2.2.1 1 (region_one_T hc.le h)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.CritField.Stmt N ε K) →
    (_root_.YMFlow.M2.Covariant.Stmt) → (_root_.YMFlow.M2.TaylorRules.Stmt N) →
    _root_.YMFlow.M2.CritCoeff.Stmt N ε K := by
  intro N ε K hcf _ _ q hq Fd
  obtain ⟨c₁, h⟩ := exists_SUFacts K.two_le_N
  obtain ⟨D⟩ := Lib.Critical.exists_jetC K h
  obtain ⟨cH, hcH, hlZ, hlT⟩ := flat_low hcf h D hq Fd
  obtain ⟨Γ, F1, F2⟩ := exists_flat (Lib.Critical.LZ K) (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K)) hcH hlZ
  obtain ⟨c₀, h1, h2, h3⟩ := exists_rad K (Fd.Winf 0).toLocalTerms D F1.G_nonneg hcH
  refine ⟨c₀, h1, h2, fun r hr hrc => ?_⟩
  obtain ⟨ρB, hrad⟩ := h3 r hr hrc
  obtain ⟨δ, Kb, hδ, hc⟩ := exists_chart h hrad.ρB_pos
  have hc₁ := h.c₁_pos
  have hδ' : δ < c₁ := by linarith
  refine ⟨min δ (ρB / 4), lt_min hc.pos (by linarith [hrad.ρB_pos]), fun r' hr0 hrs => ?_⟩
  have h4 : r' ≤ δ := hrs.trans (min_le_left _ _)
  have h5 : 4 * r' ≤ ρB := by linarith [hrs.trans (min_le_right _ _)]
  have PZ0 := Pack.mk F1 (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K)) hcH hrad (Lib.Critical.phiOf_Z (Fd.Winf 0) D)
  have PT0 : ∀ (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc), ∃ Γ', PT K (Fd.Winf 0) D _ cH r ρB Lc Lf hL Γ' ∧
      FlatW (Lib.Critical.LT K Lc Lf hL) _ _ Γ' := fun Lc Lf hL => by
    obtain ⟨Γ', F1', F2'⟩ := exists_flat (Lib.Critical.LT K Lc Lf hL) (Lib.Critical.latT_rows K.b Lc Lf hL) hcH (hlT Lc Lf hL)
    exact ⟨Γ', Pack.mk F1' (Lib.Critical.latT_rows K.b Lc Lf hL) hcH hrad (Lib.Critical.phiOf_T (Fd.Winf 0) D hL), F2'⟩
  have hl := Pack.lO_pos (A := AZ _ cH r ρB _) PZ0 F2
  refine ⟨fun V hV U hU => log_exists_Z PZ0 hr0.le h5 hV hU,
    fun n => ⟨_, _, by positivity, boundZ_of PZ0 F2 hc hδ' hr0.le h4 h5 n, fun Lc Lf hL => ?_⟩,
    fun n => ⟨_, lt_of_lt_of_le (by positivity) (le_max_right _ _), compare_of PZ0 F2 PT0 hc hr0 h5 n⟩,
    smoothLog_Z PZ0 F2 h5⟩
  obtain ⟨Γ', P', F'⟩ := PT0 Lc Lf hL
  exact boundT_of P' F' hc hδ' hr0.le h4 h5 n

end YMFlow.M2.Proofs.CritCoeff
