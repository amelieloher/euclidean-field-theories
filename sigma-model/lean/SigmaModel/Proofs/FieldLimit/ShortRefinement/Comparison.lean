module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Regular
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Selection
public import SigmaModel.Proofs.FieldLimit.Patch.Patch

/-! FieldShortRefinement, L8116–L8131. Obtain a common comparison period
and transfer the radial and Gram estimates to the original torus. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal

private theorem window_of_margin {L N i J P : ℕ} (hL : 2 ≤ L) (hP : 3 ≤ P)
    {b Q : ℝ} (h : LocMarginAt L N i J P P b Q) :
    MobRectWindow L N i P P b Q := by
  obtain ⟨hi, hJ, hd, hd', hb⟩ := h
  have hsize : 2 * L^i ≤ P := calc
    _ ≤ L^(i+1) := by rw [pow_succ, mul_comm 2]; gcongr
    _ ≤ L^J := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ P := Nat.le_of_dvd (by omega) hd
  exact ⟨by omega, hP, hP, hsize, by omega, J, hi, hJ, hd, hd', hb⟩

/-- Scalar transfer with a fixed budget applies to all measurable tests
on embedded cells of either the fine or the ancestor scale. -/
@[expose] def TransferAt (n R : ℕ) [NeZero R] (β p U : ℝ) : Prop :=
  ∀ (T : ℕ) [NeZero T], 3 ≤ T → IsDyadic T →
    (R : ℝ)/Real.sqrt 2 ≤ T → (T : ℝ) ≤ Real.sqrt 2*R →
    ∀ ℓ : ℕ, 4*ℓ ≤ R → ∀ (a : Site 0 0) (F : Config (square a ℓ) n → ℝ),
      Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal U *
      eLpNorm (massRead (t := T) (w := T) Subtype.val F) (ENNReal.ofReal (4*p))
        (torusLaw β T T n)

/-- Cell bounds on the target period, with the coefficient and direction
provided by the regular-grid estimates. -/
theorem choose_comparison {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 4 ≤ L)
    (hdy : IsDyadic L) {H a Q : ℝ} (hH : 2 ≤ H) (ha : 0 < a) (hQ : 1 ≤ Q) :
    ∃ M : ℝ, H ≤ M ∧
      ∀ {β r B δ p Mgrid gap c U Cm Cc Cr Cg : ℝ} {ρ : ℝ → ℝ} {S α : ℕ → ℝ}
      {R i j k : ℕ} [NeZero R],
      0 < β → 1 ≤ B → M ≤ B → Mgrid ≤ B →
      3 ≤ R → a * rBeta n β ≤ R → IsRemaining n β r B →
      2 ≤ p → 0 ≤ U → 0 ≤ Cm → 0 ≤ Cc → 0 ≤ Cr → 0 ≤ Cg →
      (sc : SelectedScale n L β r B δ S i j k) →
      k ≤ gridTop n L H β → gap * Real.log (S i) ≤ (j-i : ℕ) →
      GridMoments n L H β (4*p) Q Mgrid gap c ρ S α Cm Cc Cr Cg →
      TransferAt n R β p U →
      let y := mobDirection (n := n) (L := L) ρ c S i
      1/2 ≤ α i ∧ ContDiff ℝ (⊤ : ℕ∞) y ∧
      CellBounds n R (L^i) (L^(j-i)) β p (S i) (mobAmplitude n β (S i))
        (α i) y (U*(Cm+3)) (2*U*(Cc+Cr)) (U*((n : ℝ)*(1+Cg))) := by
  obtain ⟨M,hM,hpatch⟩ := FieldPatch.proof n L hn hL hdy H a Q hH ha hQ
  refine ⟨M,hM,?_⟩
  intro β r B δ p Mgrid gap c U Cm Cc Cr Cg ρ S α R i j k _ hβ hB hBM hBg hR hRa
    hrem hp hU hCm hCc hCr hCg sc hkN hgap' hdata htransfer
  have hL₂ : 2 ≤ L := by omega
  have hik := sc.first.trans sc.second
  have hanti (l : ℕ) (hl : l ≤ k) := sc.strength_lower hn hL₂ l hl
  obtain ⟨T,hT,hdyT,hlo,hhi,J,_,_,hjJ,_,hmargin,_,_,hRfit,_,_⟩ :=
    hpatch β r B hBM hrem R hR hRa
  let : NeZero T := ⟨by omega⟩
  have hkJ : k < J := by rw [sc.grid]; omega
  have hwin (l : ℕ) (hl : l ≤ k) : MobRectWindow L (gridTop n L H β) l T T (S l) Q :=
    window_of_margin hL₂ hT
      (hmargin l (by rw [sc.grid] at hl; omega) (S l) (sc.remaining l hl))
  have hMi : Mgrid ≤ S i := hBg.trans (hanti i hik)
  have hMj : Mgrid ≤ S j := hBg.trans (hanti j sc.second)
  obtain ⟨hαhalf,hrad'⟩ := hdata.radial i j T sc.first hMj (hwin j sc.second) hgap'
  obtain ⟨hy,hy₀⟩ := hdata.smooth i (hik.trans hkN) hMi
  have hclose' := hdata.close i T hMi (hwin i hik)
  have hgram' := hdata.gram i T hMi (hwin i hik)
  have hmean' := hdata.mean i T hMi (hwin i hik)
  have hfit' : 4*(L^i * L^(j-i)) ≤ R := by
    rw [← pow_add, Nat.add_sub_of_le sc.first]
    have hpow := Nat.pow_le_pow_right (show 0 < L by omega) (sc.second.trans hkJ.le)
    omega
  refine ⟨hαhalf,hy,?_⟩
  exact cell_bounds (n := n) (R := R) (P := T) (s := L^i) (d := L^(j-i))
    hn hβ hp (hB.trans (hanti i hik)) hαhalf hU hCm hCc hCr hCg
    (by have h := (hwin i hik).2.2.2.2.1; omega) hfit' hy hy₀
    (htransfer T hT hdyT hlo hhi) hmean' hclose' hrad' hgram'

end SigmaModel.FieldShortRefinementAux
