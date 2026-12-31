module

public import SigmaModel.Statements.Mass.Local
public import SigmaModel.Proofs.Mass.LocalPeriod.Period
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Mass.Sides.Transfer
public import SigmaModel.Proofs.Mass.LocalDirection.Read

/-! Comparison period and common cell test norm transfer (L6257–L6261, L6269). -/

public section

namespace SigmaModel.MassLocalDirection

open MeasureTheory
open scoped ENNReal

private theorem window_of_margin {L N j P : ℕ} (hL : 2 ≤ L) (hP : 3 ≤ P)
    {b Q : ℝ} (h : LocMargin L N j P P b Q) :
    MobRectWindow L N j P P b Q := by
  obtain ⟨J, hj, hJ, hd, hd', hb⟩ := h
  have hsize : 2 * L ^ j ≤ P := calc
    _ ≤ L ^ (j + 1) := by rw [pow_succ, mul_comm 2]; gcongr
    _ ≤ L ^ J := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ P := Nat.le_of_dvd (by omega) hd
  exact ⟨by omega, hP, hP, hsize, by omega, J, hj, hJ, hd, hd', hb⟩

/-- A comparison period suffices for every scalar observable of a single cell,
with a common constant and a fourfold increase of the moment. -/
theorem comparison {n L mStar : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hdy : IsDyadic L)
    {H a C₀ Q p : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ mStar)
    (ha : 0 < a) (hC : 0 ≤ C₀) (hQ : 0 < Q) (hp : 2 ≤ p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ h : ℕ, 1 ≤ h → ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
      B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
      ∃ P : ℕ, ∃ _ : NeZero P,
        MobRectWindow L (gridTop n L H β) j P P (B j) Q ∧ L ^ j ≤ R ∧
        ∀ (F : Config (MobOffset (L ^ j)) n → ℝ), Measurable F →
        ∀ D : ℝ, 0 ≤ D →
        (∀ o : Site P P, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal (4 * p))
          (torusLaw β P P n) ≤ ENNReal.ofReal D) →
        ∀ o : Site R R, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
          (torusLaw β R R n) ≤ ENNReal.ofReal (K * D) := by
  obtain ⟨K₀, hK₀, hsides⟩ := MassSides.proof C₀ hC
  let K := max 1 K₀
  obtain ⟨B₁, hB₁, hfull⟩ := LocFullPeriodMargin.proof n L hn hL H hH mStar hm Q hQ
  refine ⟨K, le_max_left _ _, fun h hh => ?_⟩
  obtain ⟨B₂, hB₂, hperiod⟩ := MassLocalPeriod.proof n L hn hL hdy H hH mStar hm
    a C₀ ha hC h hh Q hQ
  refine ⟨max B₁ B₂, by linarith [le_max_left B₁ B₂], ?_⟩
  intro β B j R _ hgrid hlarge hR
  obtain ⟨_, _, _, hfit, P, hP, hnear, hmargin⟩ :=
    hperiod β B j R hgrid ((le_max_right _ _).trans hlarge) hR
  have hℓ : L ^ j ≤ R := by
    have hpow : 1 ≤ L ^ h := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hβ : 0 < β := by linarith [hgrid.1]
  have transfer_self (F : Config (MobOffset (L ^ j)) n → ℝ)
      (D : ℝ) (hD : 0 ≤ D)
      (hbound : ∀ o : Site R R, eLpNorm (fun q => F (mobCellSpins o q))
        (ENNReal.ofReal (4 * p)) (torusLaw β R R n) ≤ ENNReal.ofReal D)
      (o : Site R R) :
      eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal (K * D) := by
    let := isProbabilityMeasure_torusLaw (n := n) (by omega) β R R
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans
      ((hbound o).trans (ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left hD (le_max_left _ _))))
  rcases hR.2.2 with hfullR | ⟨pressure, hpressure, hwindow⟩
  · have hmar := hfull β hgrid.1 j hgrid.2.1 (B j) (hgrid.2.2 j hgrid.2.1)
      ((le_max_left _ _).trans hlarge) R R hfullR hfullR
    exact ⟨R, inferInstance, window_of_margin hL hR.1 ⟨_, hmar⟩, hℓ,
      fun F _ => transfer_self F⟩
  · rcases hnear with heq | ⟨hdyP, hloP, hhiP⟩
    · subst P
      exact ⟨R, inferInstance, window_of_margin hL hR.1 (hmargin j (by omega)), hℓ,
        fun F _ => transfer_self F⟩
    · let : NeZero P := ⟨by omega⟩
      refine ⟨P, inferInstance, window_of_margin hL hP (hmargin j (by omega)), hℓ, ?_⟩
      intro F hF D hD hbound o
      have hfit' : 4 * L ^ j ≤ R := by
        have hpow : 1 ≤ L ^ h := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have h := cell_transfer (R := R) (P := P) (β := β) (p := p) (K := K₀)
        (fun a G hG => (hsides n hn β pressure hβ hpressure R P hR.1 hP hdyP hloP hhiP
          hwindow a (L ^ j) hfit' G hG p (by linarith)).1) F hF o
      refine h.trans ?_
      calc
        _ ≤ ENNReal.ofReal K₀ * ENNReal.ofReal D := by gcongr; exact hbound _
        _ = ENNReal.ofReal (K₀ * D) := (ENNReal.ofReal_mul hK₀.le).symm
        _ ≤ ENNReal.ofReal (K * D) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)

end SigmaModel.MassLocalDirection
