module

public import SigmaModel.Proofs.Count.TransferCover.RestoreJoin
public import SigmaModel.Proofs.Count.TransferCover.RegularNorm
public import SigmaModel.Statements.Count.NearParts

/-! Reading the restored and raw cover bounds for the fixed-depth transfer. -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {G : Type} [AddCommGroup G]

theorem WeightFamily.IsRegular.empty_support {T : Periods G} {M : ℕ} {u p B : ℝ}
    {K : WeightFamily ℂ n G} (h : K.IsRegular T M u p B) (P : Finset G)
    (J : Finset (EdgeOf G)) (V : Config G n) (hP : P = ∅) : K P J V = 0 := by
  classical
  by_contra hn
  obtain ⟨he, hs, _⟩ := h.active P J V hn
  obtain ⟨e, he⟩ := he
  have hmem := hs (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  simp [hP] at hmem

theorem regular_cover_value {T : Periods G} {M : ℕ} {u p B A : ℝ}
    {K : WeightFamily ℂ n G} (h : K.IsRegular T M u p B)
    (hA : 0 ≤ A) (hBA : B ≤ A) (hp : 0 ≤ p) (P : Finset G)
    (J : Finset (EdgeOf G)) (V : Config G n) : ‖K P J V‖ ≤ A := by
  by_cases hP : P.Nonempty
  · exact CountRemainder.value_le_coverNorm K hp hA
      ((regular_coverNorm_le h le_rfl).trans (ENNReal.ofReal_le_ofReal hBA)) P hP J V
  · rw [WeightFamily.IsRegular.empty_support h P J V
      (Finset.not_nonempty_iff_eq_empty.mp hP), norm_zero]
    exact hA

theorem RestorationRowDifferences.mono {R S : Restoration ℂ n} {t t' : ℝ}
    (h : RestorationRowDifferences R S t) (hle : t ≤ t') :
    RestorationRowDifferences R S t' where
  val Y := ⟨(h.val Y).1, (h.val Y).2.trans hle⟩
  slope μ Y := ⟨(h.slope μ Y).1, (h.slope μ Y).2.trans hle⟩
  energy Y V := ⟨(h.energy Y V).1, (h.energy Y V).2.trans hle⟩
  energySlope μ Y := ⟨(h.energySlope μ Y).1, (h.energySlope μ Y).2.trans hle⟩
  energyChange Y V := ⟨(h.energyChange Y V).1, (h.energyChange Y V).2.trans hle⟩
  poly Y V := ⟨(h.poly Y V).1, (h.poly Y V).2.trans hle⟩
  shift := h.shift.trans hle

theorem restoredDistance_le {e v : Amb n} (h : IsFrame e v)
    {G' : Type} [AddCommGroup G'] (X Y : StepData)
    (U : Periods G) (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G)
    (ε : ℝ) (hε : 0 ≤ ε) (hω : 0 < s.ω (i + 1))
    (hb : CountRemainder.coverNorm Periods.plane (s.M (i + 1)) 32
      ((X.nextBulk a.bulk h).cover - (Y.nextBulk a.bulk h).cover) ≤
        ENNReal.ofReal (ε * s.ω (i + 1)))
    (ht : CountRemainder.coverNorm U' (s.M (i + 1)) 32
      ((X.restoration a.bulk h).coverOn U' (X.onTorus U U' a.smooth a.cover).smoothOut
        (X.onTorus U U' a.smooth a.cover).coverOut -
        (Y.restoration a.bulk h).coverOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut
        (Y.onTorus U U' a.smooth a.cover).coverOut) ≤ ENNReal.ofReal (ε * s.ω (i + 1))) :
    countRestoredDistance true h X Y U U' s i a ≤ ENNReal.ofReal ε := by
  unfold countRestoredDistance CountRemainder.atLevel CountRemainder.norm
  simp only [CountRemainder.part, smoothNorm_zero, max_self]
  change max (0 / ENNReal.ofReal (s.δ (i + 1)))
    (max (CountRemainder.coverNorm Periods.plane (s.M (i + 1)) 32
      ((X.nextBulk a.bulk h).cover - (Y.nextBulk a.bulk h).cover))
      (max (CountRemainder.coverNorm U' (s.M (i + 1)) 32
        (0 - 0 : WeightFamily ℂ n G')) (CountRemainder.coverNorm U' (s.M (i + 1)) 32
        ((X.restoration a.bulk h).coverOn U' (X.onTorus U U' a.smooth a.cover).smoothOut
          (X.onTorus U U' a.smooth a.cover).coverOut -
         (Y.restoration a.bulk h).coverOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut
          (Y.onTorus U U' a.smooth a.cover).coverOut))) / ENNReal.ofReal (s.ω (i + 1))) ≤ _
  simp only [ENNReal.zero_div, sub_self, coverNorm_zero, zero_le, max_eq_right]
  rw [ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω)) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hε]
  exact max_le hb ht

end SigmaModel.CountTransferCover

