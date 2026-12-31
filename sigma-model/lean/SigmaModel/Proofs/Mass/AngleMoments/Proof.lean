module

public import SigmaModel.Proofs.Mass.AngleMoments.Bounds
public import SigmaModel.Proofs.Excess.Slope.Grid

/-! MassAngleMoments, L6288–L6292 and L6342–L6347.
The size condition also follows directly from the grid equation at L256–L269. -/

public section

namespace SigmaModel.MassAngleMoments

open MeasureTheory FormCalc Filter
open scoped ENNReal

private theorem size_threshold {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (β r b R : ℝ), IsRemaining n β r b →
      B₀ ≤ b → a * rBeta n β ≤ R → 6 * r ≤ R := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_rBeta hn).eventually_ge_atTop (6 / a))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro β r b R hr hb hR
  have hB := hT b ((le_max_right _ _).trans hb)
  have hrpos : 0 < r := by linarith [hr.1]
  have he : rBeta n β = rBeta n b * r := by
    unfold rBeta
    rw [← Real.exp_log hrpos, ← Real.exp_add, hr.2.2.2, sub_add_cancel]
  rw [he, ← mul_assoc] at hR
  have haB : 6 ≤ a * rBeta n b := by
    simpa [mul_comm] using (div_le_iff₀ ha).mp hB
  exact (mul_le_mul_of_nonneg_right haB hrpos.le).trans hR

private theorem alpha_chord_product {b h k : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hk : 0 ≤ k) :
    Real.sqrt (b / h) * Real.sqrt (k / b) = Real.sqrt k / Real.sqrt h := by
  rw [Real.sqrt_div hb.le, Real.sqrt_div hk]
  field_simp [Real.sqrt_ne_zero'.mpr hb, Real.sqrt_ne_zero'.mpr hh]

private theorem alpha_gradient_product {b h β l C : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hβ : 0 < β) (hl : 0 < l) :
    Real.sqrt (b / h) * (C / (l * Real.sqrt (b / β))) =
      C * Real.sqrt β / (l * Real.sqrt h) := by
  rw [Real.sqrt_div hb.le, Real.sqrt_div hb.le]
  field_simp [Real.sqrt_ne_zero'.mpr hb, Real.sqrt_ne_zero'.mpr hh,
    Real.sqrt_ne_zero'.mpr hβ, hl.ne']

private theorem scaled_long_bound {h : ℕ} (hh : 1 ≤ h) :
    Real.sqrt (1 + (h : ℝ)) / Real.sqrt h ≤ 2 := by
  have h' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hs : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hs]
  have h₁ := Real.sq_sqrt (show 0 ≤ 1 + (h : ℝ) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (h : ℝ) by positivity)
  nlinarith [Real.sqrt_nonneg (1 + (h : ℝ))]

variable {n R l : ℕ} [NeZero R]
variable {y : (MobOffset l → Amb n) → Amb n}
variable {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]

private theorem assemble_norms
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hR : 6 * l ≤ R) (hl : 0 < l) {h : ℕ} (hh : 1 ≤ h)
    {b β D : ℝ} (hb : 0 < b) (hβ : 0 < β) (hD : 0 < D)
    (o v : Site R R)
    (hjac : ∀ a : Site R R, lpNorm (cellJacNorm y a) 2 μ ≤
      D / (l * Real.sqrt (b / β)))
    (hlong : ∀ a : Site R R, lpNorm (fun q => y (ambient (mobCellSpins a q)) -
      y (ambient (mobCellSpins (a + v) q))) 2 μ ≤ D * Real.sqrt ((1 + h) / b))
    (hcross : ∀ a : Site R R, lpNorm (fun q => y (ambient (mobCellSpins a q)) -
      y (ambient (mobCellSpins (a + massAngleAcross l) q))) 2 μ ≤
      D * Real.sqrt (1 / b)) :
    let α := Real.sqrt (b / h)
    let F := massAngleCentred μ y α o v
    let G := massAngleCentred μ y α (o + massAngleAcross l) v
    ‖funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))‖ ≤ 4 + 8 * D ∧
    (∀ a : Site R R,
      ‖cls (𝕜 := ℝ) μ (massDifferential (massAngleCentred μ y α a v))‖ ≤
       (4 + 8 * D) * Real.sqrt β / (l * Real.sqrt h)) ∧
    ‖funCls (𝕜 := ℂ) μ (fun q => (G (ambient q) : ℂ)) -
      funCls μ (fun q => (F (ambient q) : ℂ))‖ ≤ (4 + 8 * D) / Real.sqrt h := by
  dsimp only
  let α := Real.sqrt (b / h)
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hh' : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hscale : α * Real.sqrt ((1 + h) / b) ≤ 2 := by
    rw [show α * Real.sqrt ((1 + h) / b) = _ from
      alpha_chord_product hb hh' (by positivity)]
    exact scaled_long_bound hh
  have hscale' : α * Real.sqrt (1 / b) = 1 / Real.sqrt h := by
    rw [show α * Real.sqrt (1 / b) = _ from
      alpha_chord_product hb hh' (by norm_num), Real.sqrt_one]
  have hgrad : α * (D / (l * Real.sqrt (b / β))) =
      D * Real.sqrt β / (l * Real.sqrt h) :=
    alpha_gradient_product hb hh' hβ hl'
  refine ⟨?_, ?_, ?_⟩
  · refine (centred_norm_bound hy α hα o v).trans ?_
    have hh := mul_le_mul_of_nonneg_left (hlong o) hα
    have hh₂ := mul_le_mul_of_nonneg_left hscale hD.le
    nlinarith
  · intro a
    refine (centred_gradient_bound hy (by omega) α hα a v).trans ?_
    calc
      _ ≤ 2 * α * (D / (l * Real.sqrt (b / β)) + D / (l * Real.sqrt (b / β))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hjac a) (hjac (a + v))) (by positivity)
      _ = 4 * (α * (D / (l * Real.sqrt (b / β)))) := by ring
      _ ≤ _ := by
        rw [hgrad]
        have hnum := mul_le_mul_of_nonneg_right
          (show 4 * D ≤ 4 + 8 * D by linarith) (Real.sqrt_nonneg β)
        apply (le_div_iff₀ (show 0 < (l : ℝ) * Real.sqrt h by positivity)).2
        field_simp
        nlinarith [hnum]
  · refine (centred_difference_bound hy α hα o (o + massAngleAcross l) v).trans ?_
    have hcross' := hcross (o + v)
    rw [show o + v + massAngleAcross l = o + massAngleAcross l + v by abel] at hcross'
    calc
      _ ≤ 2 * α * (D * Real.sqrt (1 / b) + D * Real.sqrt (1 / b)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcross o) hcross') (by positivity)
      _ = 4 * D * (α * Real.sqrt (1 / b)) := by ring
      _ ≤ _ := by
        rw [hscale']
        have hs : 0 < Real.sqrt (h : ℝ) := by positivity
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem proof : MassAngleMoments.Stmt := by
  intro n L _ hn hL _ H mStar ρ smoothing a C₀ hH _ ha _ hd
  obtain ⟨D, hD, hd⟩ := hd 2 le_rfl
  obtain ⟨T, hT, hsize⟩ := size_threshold hn a ha
  refine ⟨4 + 8 * D, by positivity, ?_⟩
  intro h hh
  obtain ⟨S, hS, hd⟩ := hd h hh
  refine ⟨max T S, hT.trans (le_max_left _ _), ?_⟩
  intro β B j R _ hg hb hR o
  let l := L ^ j
  let μ := torusLaw β R R n
  let y : (MobOffset l → Amb n) → Amb n := mobDirection ρ smoothing B j
  let α := Real.sqrt (B j / h)
  let v := massAngleLong (R := R) l (L ^ h)
  let o' := o + massAngleAcross l
  have hβ : 0 < β := by linarith [hg.1]
  have hb' : 0 < B j := by linarith [hT.trans ((le_max_left T S).trans hb)]
  have hl : 0 < l := pow_pos (by omega) _
  have hlR : 6 * l ≤ R := by
    have hs := hsize β ((L : ℝ) ^ j) (B j) R (hg.2.2 j hg.2.1)
      ((le_max_left T S).trans hb) hR.2.1
    exact_mod_cast hs
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨hy, he, _, hd⟩ := hd β B j R ((by exact hg) : MassGridData n L H β B j)
    ((le_max_right T S).trans hb) hR
  change ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y at hy
  have hjac (p : Site R R) : lpNorm (cellJacNorm y p) 2 μ ≤
      D / (l * Real.sqrt (B j / β)) := by
    apply lpNorm_le_of_eLpNorm_le _ (by positivity)
    change eLpNorm (fun q => cellJacNorm y p q) 2 μ ≤ _
    simpa only [cellJacNorm, y, l, μ, ENNReal.ofReal_ofNat] using (hd p).2.1
  have hlong (p : Site R R) : lpNorm (fun q => y (ambient (mobCellSpins p q)) -
      y (ambient (mobCellSpins (p + v) q))) 2 μ ≤ D * Real.sqrt ((1 + h) / B j) := by
    apply lpNorm_le_of_eLpNorm_le _ (by positivity)
    have ht := (hd p).2.2 h le_rfl (L ^ h : ℕ) 0 (by simp; omega)
    simpa [v, massAngleLong, l, mul_comm] using ht
  have hcross (p : Site R R) : lpNorm (fun q => y (ambient (mobCellSpins p q)) -
      y (ambient (mobCellSpins (p + massAngleAcross l) q))) 2 μ ≤
      D * Real.sqrt (1 / B j) := by
    apply lpNorm_le_of_eLpNorm_le _ (by positivity)
    have ht := (hd p).2.2 0 (Nat.zero_le _) 0 2 (by simp)
    simpa [massAngleAcross, l, mul_comm] using ht
  obtain ⟨hF, hgrad, hdiff⟩ := assemble_norms hy hlR hl hh hb' hβ hD o v
    hjac hlong hcross
  change MassAngleNorms β (4 + 8 * D) l h o v
    (massAngleCentred μ y α o v) (massAngleCentred μ y α o' v)
  refine ⟨smooth_centred hy α o v μ, smooth_centred hy α o' v μ, ?_, ?_, ?_, ?_, ?_, ?_,
    hF, hgrad o, hgrad o', hdiff⟩
  · intro A q
    exact ⟨centred_invariant he α o v A q, centred_invariant he α o' v A q⟩
  · exact centred_mean_zero hy α o v
  · exact centred_mean_zero hy α o' v
  · exact centred_dependsOn y α o v
  · exact centred_dependsOn y α o' v
  · intro x hx z hz
    exact support_separated o v rfl hlR hx hz

end SigmaModel.MassAngleMoments
