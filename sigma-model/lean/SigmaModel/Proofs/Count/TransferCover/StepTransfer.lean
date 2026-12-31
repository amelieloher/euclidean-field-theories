module

public import SigmaModel.Proofs.Count.TransferCover.StepAbsolute
public import SigmaModel.Proofs.Count.TransferCover.RowsDiff

/-! The two cover norms at fixed depth (L7028, L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem step_transfer (U' : Periods G') (M : ℕ) (u A ε : ℝ)
    (hM : 1 ≤ M) (hu : 0 < u) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ t > 0, ∀ (U : Periods G) (X Y : StepData) (a : CountRemainder n G)
      {e v : Amb n} (h : IsFrame e v) (σ : ℕ → ℕ → ℝ),
      X.M' = M → Y.M' = M → X.u' = u → Y.u' = u →
      AbsoluteStep X U U' a h σ A → AbsoluteStep Y U U' a h σ A →
      RowPairInputs (X.restoration a.bulk h) (Y.restoration a.bulk h) σ t →
      CountRemainder.smoothNorm U' 7 M u 32
        ((X.onTorus U U' a.smooth a.cover).smoothOut -
          (Y.onTorus U U' a.smooth a.cover).smoothOut) ≤ ENNReal.ofReal t →
      CountRemainder.coverNorm Periods.plane M 32
        ((X.onPlane a.bulk).coverOut - (Y.onPlane a.bulk).coverOut) ≤ ENNReal.ofReal t →
      CountRemainder.coverNorm U' M 32
        ((X.onTorus U U' a.smooth a.cover).coverOut -
          (Y.onTorus U U' a.smooth a.cover).coverOut) ≤ ENNReal.ofReal t →
      CountRemainder.coverNorm Periods.plane M 32
        ((X.nextBulk a.bulk h).cover - (Y.nextBulk a.bulk h).cover) ≤ ENNReal.ofReal ε ∧
      CountRemainder.coverNorm U' M 32
        ((X.restoration a.bulk h).coverOn U' (X.onTorus U U' a.smooth a.cover).smoothOut
          (X.onTorus U U' a.smooth a.cover).coverOut -
          (Y.restoration a.bulk h).coverOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut
          (Y.onTorus U U' a.smooth a.cover).coverOut) ≤ ENNReal.ofReal ε := by
  let B := 100 * A ^ 4
  have hA0 : 0 ≤ A := by linarith
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ hA (n := 4)]
  have hAB : A ≤ B := by
    dsimp [B]
    have hh : A ≤ A ^ 4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hA (show 1 ≤ 4 by decide))
    nlinarith
  have h2AB : A + A ≤ B := by
    dsimp [B]
    have hh : A ≤ A ^ 4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hA (show 1 ≤ 4 by decide))
    nlinarith
  have hEB : ENNReal.ofReal A + ENNReal.ofReal A ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_add hA0 hA0]
    exact ENNReal.ofReal_le_ofReal h2AB
  obtain ⟨tP, htP, hp⟩ := restore_join_transfer (n := n) Periods.plane M u B ε hM hu
    (by linarith) hε
  obtain ⟨tT, htT, ht⟩ := restore_join_transfer (n := n) U' M u B ε hM hu
    (by linarith) hε
  let t := min tP tT / B
  have ht0 : 0 < t := div_pos (lt_min htP htT) (by linarith)
  have htd : B * t = min tP tT := by
    dsimp [t]
    field_simp
  have htP' : t ≤ tP := by
    refine (div_le_self (le_of_lt (lt_min htP htT)) hB).trans (min_le_left _ _)
  have htT' : t ≤ tT := by
    refine (div_le_self (le_of_lt (lt_min htP htT)) hB).trans (min_le_right _ _)
  refine ⟨t, ht0, ?_⟩
  intro U X Y a e v h σ hXM hYM hXu hYu hX hY hd hsm hcp hct
  let R := X.restoration a.bulk h
  let S := Y.restoration a.bulk h
  have hR := hX.rows.rows hA
  have hS := hY.rows.rows hA
  have hD := hd.rows hX.rows hY.rows hA ht0.le
  have hDP : RestorationRowDifferences R S tP :=
    hD.mono (by change B * t ≤ tP; rw [htd]; exact min_le_left _ _)
  have hDT : RestorationRowDifferences R S tT :=
    hD.mono (by change B * t ≤ tT; rw [htd]; exact min_le_right _ _)
  have hrawP := hd.raw
  change CountRemainder.smoothNorm Periods.plane 7 X.M' X.u' 32
    ((X.onPlane a.bulk).smoothOut - (Y.onPlane a.bulk).smoothOut) ≤ _ at hrawP
  rw [hXM, hXu] at hrawP
  constructor
  · apply hp R S (X.onPlane a.bulk).smoothOut (Y.onPlane a.bulk).smoothOut
      (X.onPlane a.bulk).coverOut (Y.onPlane a.bulk).coverOut
      hXM hYM hXu hYu hd.sym hR hS hDP
      (hrawP.trans (ENNReal.ofReal_le_ofReal htP')) (hcp.trans (ENNReal.ofReal_le_ofReal htP'))
      (fun P J V => ⟨(hX.rawPlane P J V).trans hAB, (hY.rawPlane P J V).trans hAB⟩)
      (fun P J V hP => ⟨hX.emptyPlane P J V hP, hY.emptyPlane P J V hP⟩)
      (fun P V => ⟨(hX.changePlane P V).trans hAB, (hY.changePlane P V).trans hAB⟩)
    · have hcX := hX.coverPlane
      have hcY := hY.coverPlane
      rw [hXM] at hcX
      rw [hYM] at hcY
      exact (CountRemainder.coverNorm_sub_le _ _ _ _ _).trans
        ((add_le_add hcX hcY).trans hEB)
    · intro P J V hne
      by_cases he : R.coverOn Periods.plane (X.onPlane a.bulk).smoothOut
          (X.onPlane a.bulk).coverOut P J V = 0
      · apply hY.supportPlane P J V
        intro he'
        change S.coverOn Periods.plane (Y.onPlane a.bulk).smoothOut
          (Y.onPlane a.bulk).coverOut P J V = 0 at he'
        exact hne (by simp only [Pi.sub_apply, he, he', sub_self])
      · exact hX.supportPlane P J V he
  · apply ht R S (X.onTorus U U' a.smooth a.cover).smoothOut
      (Y.onTorus U U' a.smooth a.cover).smoothOut (X.onTorus U U' a.smooth a.cover).coverOut
      (Y.onTorus U U' a.smooth a.cover).coverOut hXM hYM hXu hYu hd.sym hR hS hDT
      (hsm.trans (ENNReal.ofReal_le_ofReal htT')) (hct.trans (ENNReal.ofReal_le_ofReal htT'))
      (fun P J V => ⟨(hX.rawTorus P J V).trans hAB, (hY.rawTorus P J V).trans hAB⟩)
      (fun P J V hP => ⟨hX.emptyTorus P J V hP, hY.emptyTorus P J V hP⟩)
      (fun P V => ⟨(hX.changeTorus P V).trans hAB, (hY.changeTorus P V).trans hAB⟩)
    · have hcX := hX.coverTorus
      have hcY := hY.coverTorus
      rw [hXM] at hcX
      rw [hYM] at hcY
      exact (CountRemainder.coverNorm_sub_le _ _ _ _ _).trans
        ((add_le_add hcX hcY).trans hEB)
    · intro P J V hne
      by_cases he : R.coverOn U' (X.onTorus U U' a.smooth a.cover).smoothOut
          (X.onTorus U U' a.smooth a.cover).coverOut P J V = 0
      · apply hY.supportTorus P J V
        intro he'
        change S.coverOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut
          (Y.onTorus U U' a.smooth a.cover).coverOut P J V = 0 at he'
        exact hne (by simp only [Pi.sub_apply, he, he', sub_self])
      · exact hX.supportTorus P J V he

end SigmaModel.CountTransferCover




