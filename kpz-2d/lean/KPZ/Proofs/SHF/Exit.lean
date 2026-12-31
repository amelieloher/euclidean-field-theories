module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Exit.Local
import KPZ.Proofs.SHF.Exit.Core
import KPZ.Proofs.SHF.Exit.Modulus
import KPZ.Proofs.SHF.Exit.Moments
import KPZ.Proofs.Strong.TheoremA
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units

/-!
# Proposition 7.2 of the SHF paper (Exit)

`paper-shf/sections/07-polymer.tex:76–121` (`p.exit`): there are `c > 0` and `T₀`, depending only
on `ρ`, such that for the equation on the plane in units of `R_*`, `0 < v ≤ 1` and `T ≥ T₀`, the
path `Y` of `K^1_{0,T}(0,0)` satisfies `P_*[sup_{1≤t≤T-1} |Y_t| ≥ c 𝔯_v(T)] ≥ c`
(`KPZ.SHF.exit : KPZ.SHF.Exit.Stmt`).

Route, as printed with two changes:
* Step 1 (`Exit/Modulus.lean`, `Exit/Torus.lean`): `‖G(z) - G(0)‖₂ ≤ C₁ λ^{δ/4} A` for
  `|z| ≤ 3λ𝔯`, `T ≥ T₁(λ)`.
* Step 2 (`Exit/Local.lean`): the gain at `x` is approximated by a function of the noise over the
  disk `B̄(x, λ𝔯 + d/8)` with error `(2/L²) E U⁴ + 8(1 + L²) φ`, `φ` the probability that the path
  leaves the disk during `[1, T-1]`; this replaces the resampling lemma (ALstrong Lemma 4.9). The
  probability `φ` does not depend on the point (`Exit/Invariance.lean`).
* Step 3 (`Exit/Algebra.lean`, assembled with Step 2 in `Exit/Core.lean`): with `‖U‖₄ ≤ C₄ A`
  (`Exit/Moments.lean`, from Corollary 7.3 of paper 2) and `A ≥ 4` (Theorem A of paper 2), `φ` is
  bounded below (`exitProb_ge`).
* Step 4 is not needed: the disk constraint is on the active times `[1, T-1]` already.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF

namespace ExitProof

/-- `A_v(T) ≥ 4` for `T ≥ (4C)^{1/δ}` (Theorem A of paper 2, with `S = 1`). -/
private theorem four_le_size {η : Mollifier} {δA CA : ℝ} (hδA : 0 < δA) (hCA : 1 ≤ CA)
    (hthA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P → ∀ v : ℝ, 0 < v → v ≤ 1 →
      ∀ S T : ℝ, 1 ≤ S → S ≤ T →
        CA⁻¹ * (T / S) ^ δA ≤ Strong.size η v P ξ T / Strong.size η v P ξ S ∧
        Strong.size η v P ξ T / Strong.size η v P ξ S ≤ CA * (T / S) ^ (1 / 2 - δA))
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT2 : 2 ≤ T) (hTA : (4 * CA) ^ (1 / δA) ≤ T) :
    4 ≤ twoEndedGrowthSize η (refCutoff v) v P ξ T := by
  have h := (hthA Ω P ξ hξ v hv hv1 1 T le_rfl (by linarith)).1
  have hs1 : Strong.size η v P ξ 1 = 1 := by simp [Strong.size]
  rw [hs1, div_one, div_one, Strong.size_eq_twoEndedGrowthSize hξ] at h
  have hpow : 4 * CA ≤ T ^ δA := by
    calc 4 * CA = ((4 * CA) ^ (1 / δA)) ^ δA := by
          rw [← Real.rpow_mul (by positivity), show 1 / δA * δA = 1 by field_simp,
            Real.rpow_one]
      _ ≤ T ^ δA := Real.rpow_le_rpow (by positivity) hTA hδA.le
  have : 4 ≤ CA⁻¹ * T ^ δA := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  exact this.trans h

/-- `λ 𝔯 ≥ 1` for `T ≥ 1/λ²`. -/
private theorem one_le_radius {lam T A : ℝ} (hlam : 0 < lam) (hA1 : 1 ≤ A)
    (hTl : 1 / lam ^ 2 ≤ T) : 1 ≤ lam * Real.sqrt (T * A) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hTl
  have hr : Real.sqrt T ≤ Real.sqrt (T * A) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hT0 hA1)
  have h1 : 1 / lam ≤ Real.sqrt T := by
    rw [show 1 / lam = Real.sqrt ((1 / lam) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rwa [div_pow, one_pow])
  have := mul_le_mul_of_nonneg_left (h1.trans hr) hlam.le
  rwa [mul_one_div_cancel hlam.ne'] at this

/-- **Steps 1–3 of the proof of Proposition 7.2: the exit probability is bounded below.** There
are `c_φ > 0`, `λ ∈ (0, 1/12]` and `T₀` such that for `0 < v ≤ 1`, every regular white noise and
`T ≥ T₀`, the path of `K_{0,T}(0,0)` leaves the disk of radius `λ 𝔯_v(T)` during `[1, T-1]` with
probability at least `c_φ`. -/
public theorem exitProb_ge (η : Mollifier) : ∃ cφ lam T₀ : ℝ, 0 < cφ ∧ 0 < lam ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, T₀ ≤ T →
      ENNReal.ofReal cφ ≤
        exitProb η (refCutoff v) v P ξ T 0 (lam * growthRadius η (refCutoff v) v P ξ T) := by
  obtain ⟨δ, C₁, hδ, hC₁, hmod⟩ := gain_modulus η
  obtain ⟨C₄, hC₄, hfour⟩ := fourth_moment η
  obtain ⟨δA, CA, hδA, -, hCA, hthA⟩ := Strong.TheoremA.proof η 1 one_pos
  set lam := min (1 / 12) ((1 / (4 * C₁)) ^ (4 / δ)) with hlamdef
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam12 : lam ≤ 1 / 12 := min_le_left _ _
  have hlamC : C₁ * lam ^ (δ / 4) ≤ 1 / 4 := by
    have h1 : lam ^ (δ / 4) ≤ ((1 / (4 * C₁)) ^ (4 / δ)) ^ (δ / 4) :=
      Real.rpow_le_rpow hlam0.le (min_le_right _ _) (by positivity)
    rw [← Real.rpow_mul (by positivity), show 4 / δ * (δ / 4) = 1 by field_simp,
      Real.rpow_one] at h1
    calc C₁ * lam ^ (δ / 4) ≤ C₁ * (1 / (4 * C₁)) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨T₁, hT₁2, hT₁⟩ := hmod lam hlam0 hlam12
  set k := 20 * C₄ ^ 2 + 1 with hkdef
  have hk : 0 < k := by positivity
  have hk2 : 400 * C₄ ^ 4 ≤ k ^ 2 := by
    rw [hkdef]
    nlinarith [sq_nonneg C₄, pow_pos hC₄ 2]
  refine ⟨1 / (1600 * (1 + k ^ 2)), lam, max T₁ (max ((4 * CA) ^ (1 / δA)) (1 / lam ^ 2)),
    by positivity, hlam0, fun v hv hv1 Ω _ P _ ξ hξ T hT => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT2 : 2 ≤ T := hT₁2.trans hT1
  have hTA : (4 * CA) ^ (1 / δA) ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTl : 1 / lam ^ 2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hd : 0 < refCutoff v := Strong.starCutoff_pos v
  have hA4 := four_le_size hδA hCA hthA hv hv1 hξ.toIsWhiteNoise hT2 hTA
  have hq1 := one_le_radius hlam0 (by linarith : (1 : ℝ) ≤ _) hTl
  set r := growthRadius η (refCutoff v) v P ξ T with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨z, hz⟩ := exists_norm_eq (E := Plane) (show 0 ≤ 3 * (lam * r) by positivity)
  have hgap := hT₁ v hv hv1 Ω P ξ hξ T hT1 z (by rw [hz]; exact le_of_eq (by ring))
  have hgap' : eLpNorm (heightGap η (refCutoff v) v ξ T z 1) 2 P ≤
      ENNReal.ofReal (twoEndedGrowthSize η (refCutoff v) v P ξ T / 4) := by
    refine hgap.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA0 : 0 ≤ twoEndedGrowthSize η (refCutoff v) v P ξ T := by linarith
    nlinarith
  have h4₀ := (hfour v hv hv1 Ω P ξ hξ.toIsWhiteNoise T hT2 0 (by
    rw [norm_zero]; positivity)).2
  have h4z := (hfour v hv hv1 Ω P ξ hξ.toIsWhiteNoise T hT2 z (by
    rw [hz]; nlinarith)).2
  have hcore := exit_core (η := η) hd (Strong.starCutoff_le_one hv) hv.le hξ hT2 hk hC₄ hk2 hq1
    hz hA4 h4₀ h4z hgap'
  exact ENNReal.ofReal_le_of_le_toReal hcore

end ExitProof

open ExitProof in
/-- **Proposition 7.2 of the SHF paper (Exit).** -/
public theorem exit : Exit.Stmt := by
  intro η
  obtain ⟨cφ, lam, T₀, hcφ, hlam, hmain⟩ := exitProb_ge η
  refine ⟨min cφ lam, T₀, lt_min hcφ hlam, fun v hv hv1 Ω _ P _ ξ hξ T hT => ?_⟩
  refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
    ((hmain v hv hv1 Ω P ξ hξ T hT).trans (measure_mono ?_))
  rintro ⟨ω, X⟩ hX
  simp only [mem_preimage, mem_compl_iff, DisjointPaths.diskPaths, mem_ofPred_eq, not_forall,
    Metric.mem_closedBall, dist_zero_right, not_le, exists_prop] at hX
  obtain ⟨s, hs, hXs⟩ := hX
  refine ⟨s, ⟨by simpa using hs.1.1, hs.1.2⟩, ?_⟩
  have hr : 0 ≤ Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T) := Real.sqrt_nonneg _
  calc min cφ lam * Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T)
      ≤ lam * Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hr
    _ ≤ ‖X s‖ := hXs.le

end KPZ.SHF
