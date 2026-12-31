module

public import KPZ.Statements.SHF.Fluctuations
public import KPZ.Proofs.SHF.Fluctuations.Removal.OneStep
import KPZ.Proofs.SHF.FreeEnergy.Mollified.EndRemoval
import KPZ.Proofs.SHF.Fluctuations.Removal.Ends
import KPZ.Proofs.Common.Autocorrelation

/-!
# From the noise during `[0, S]` to the noise during `[1, S-1]` (Theorem 6.3, Steps 2-3)

Source: `paper-shf/sections/06-fluctuations.tex:250-252` (Steps 2 and 3 of the proof of
Theorem 6.3 `t.moll`, (e.E.start)).

For a deterministic law of ends `μ`, `S ≥ 2`, the smoothing length `d < 1` and `(d, v)` in the
window (e.window.one), the gain with the noise during `[0, S]` and the gain with the noise during
`[1, S - 1]` differ in `L^p` by at most `2p(1 + e^{V' ρ(0)}) + 2C(p)(1 + log(1/d²))`. The four
removals are `[0, d²]` and `[S - d², S]` (Step 2, `MollifiedEnds.end_step`: `w(0) d² = v ρ(0)`),
and `(d², 1)` and `(S - 1, S - d²)` (Step 3, Lemma 6.1 as proved in
`KPZ.SHF.RemovalChain.left_small`, `right_small`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {μ : Measure (Plane × Plane)}
  [IsProbabilityMeasure μ]

/-- `w(0) |J| ≤ V' ρ(0)` for a set of times `J` in an interval of length `d²`. -/
theorem pairPotential_mul_volume_le (hW : Window V' d v) {J : Set ℝ} {a : ℝ}
    (hJ : J ⊆ Icc a (a + d ^ 2)) :
    pairPotential η d v 0 * (volume J).toReal ≤ V' * η.autocorr 0 := by
  have hd := hW.d_pos
  have hρ := autocorr_zero_pos η
  have hvol : (volume J).toReal ≤ d ^ 2 := by
    have h := measure_mono (μ := volume) hJ
    rw [Real.volume_Icc, add_sub_cancel_left] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hpp : pairPotential η d v 0 = v * (d ^ 2)⁻¹ * η.autocorr 0 := by
    simp only [pairPotential, rescale, smul_zero, mul_assoc]
  rw [hpp]
  calc v * (d ^ 2)⁻¹ * η.autocorr 0 * (volume J).toReal
      ≤ v * (d ^ 2)⁻¹ * η.autocorr 0 * d ^ 2 := by
        gcongr
        exact mul_nonneg (mul_nonneg hW.v_pos.le (by positivity)) hρ.le
    _ = v * η.autocorr 0 := by field_simp
    _ ≤ V' * η.autocorr 0 := by gcongr; exact hW.v_le

omit [IsProbabilityMeasure P] in
/-- The triangle inequality for four differences. -/
theorem eLpNorm_sub_le_four {f₀ f₁ f₂ f₃ f₄ : Ω → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {a₁ a₂ a₃ a₄ : ℝ≥0∞} (h₁ : eLpNorm (fun ω => f₀ ω - f₁ ω) q P ≤ a₁)
    (h₂ : eLpNorm (fun ω => f₁ ω - f₂ ω) q P ≤ a₂) (h₃ : eLpNorm (fun ω => f₂ ω - f₃ ω) q P ≤ a₃)
    (h₄ : eLpNorm (fun ω => f₃ ω - f₄ ω) q P ≤ a₄) :
    eLpNorm (fun ω => f₀ ω - f₄ ω) q P ≤ a₁ + a₂ + a₃ + a₄ := by
  have hs : (fun ω => f₀ ω - f₄ ω) = (fun ω => f₀ ω - f₁ ω) + (fun ω => f₁ ω - f₂ ω) +
      (fun ω => f₂ ω - f₃ ω) + (fun ω => f₃ ω - f₄ ω) := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hs]
  refine (eLpNorm_add_le hq).trans (add_le_add ?_ h₄)
  refine (eLpNorm_add_le hq).trans (add_le_add ?_ h₃)
  exact (eLpNorm_add_le hq).trans (add_le_add h₁ h₂)

/-- **Steps 2 and 3**: the four removals at the ends. -/
theorem chain (hV' : 1 ≤ V') (hW : Window V' d v) (hd1 : d < 1) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {S : ℝ} (hS : 2 ≤ S) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ (Icc 0 S) 0 S μ ω -
        gainOf η d v ξ (Icc 1 (S - 1)) 0 S μ ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * (p * (1 + Real.exp (V' * η.autocorr 0))) +
        2 * (RemovalChain.oneConst η V' p * (1 + Real.log (1 / d ^ 2)))) := by
  have hd := hW.d_pos
  set b := d ^ 2 with hbdef
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by nlinarith
  have hS0 : (0 : ℝ) < S := by linarith
  have e1 : Icc 0 S \ Icc 0 b = Ioc b S := by
    ext x; simp only [mem_sdiff, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨lt_of_not_ge fun h => h3 ⟨h1, h⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩
  have e2 : Ioc b S \ Ioo (0 + b) (0 + 1) = Icc 1 S := by
    ext x; simp only [mem_sdiff, mem_Ioc, mem_Ioo, mem_Icc, zero_add]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨le_of_not_gt fun h => h3 ⟨h1, h⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩
  have e3 : Icc 1 S \ Icc (S - b) S = Ico 1 (S - b) := by
    ext x; simp only [mem_sdiff, mem_Icc, mem_Ico]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, lt_of_not_ge fun h => h3 ⟨h, h2⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, fun h => by linarith [h.1]⟩
  have e4 : Ico 1 (S - b) \ Ioo (S - 1) (S - b) = Icc 1 (S - 1) := by
    ext x; simp only [mem_sdiff, mem_Ico, mem_Ioo, mem_Icc]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_of_not_gt fun h => h3 ⟨h, h2⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, fun h => by linarith [h.1]⟩
  have K1 : pairPotential η d v 0 * (volume ((Icc 0 S ∩ Icc 0 b) ∩ Icc 0 S)).toReal ≤
      V' * η.autocorr 0 :=
    pairPotential_mul_volume_le hW (a := 0) (fun x hx => ⟨hx.1.2.1, by linarith [hx.1.2.2]⟩)
  have K3 : pairPotential η d v 0 * (volume ((Icc 1 S ∩ Icc (S - b) S) ∩ Icc 0 S)).toReal ≤
      V' * η.autocorr 0 :=
    pairPotential_mul_volume_le hW (a := S - b) (fun x hx => ⟨hx.1.2.1, by linarith [hx.1.2.2]⟩)
  have h1 := end_step (μ := μ) (η := η) hW hξ (I := Icc 0 S) (R := Icc 0 b) measurableSet_Icc
    measurableSet_Icc hS0 K1 hp
  have h2 := RemovalChain.left_small (μ := μ) (η := η) hV' hW hξ (I := Ioc b S)
    measurableSet_Ioc (Metric.isBounded_Ioc _ _) (s := 0) (t := S) (by linarith) hb0 hb1 hp
  have h3 := end_step (μ := μ) (η := η) hW hξ (I := Icc 1 S) (R := Icc (S - b) S)
    measurableSet_Icc measurableSet_Icc hS0 K3 hp
  have h4 := RemovalChain.right_small (μ := μ) (η := η) hV' hW hξ (I := Ico 1 (S - b))
    measurableSet_Ico (Metric.isBounded_Ico _ _) (s := 0) (t := S) (by linarith) hb0 hb1 hp
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have hE : 0 ≤ p * (1 + Real.exp (V' * η.autocorr 0)) := by positivity
  have hR : 0 ≤ RemovalChain.oneConst η V' p * (1 + Real.log (1 / b)) := by
    have := RemovalChain.oneConst_pos η V' p
    have hl : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)
    positivity
  refine (eLpNorm_sub_le_four (ENNReal.one_le_ofReal.2 hp) h1 h2 h3 h4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hE hR, ← ENNReal.ofReal_add (by positivity) hE,
    ← ENNReal.ofReal_add (by positivity) hR]
  congr 1
  ring

end KPZ.SHF.MollifiedEnds
