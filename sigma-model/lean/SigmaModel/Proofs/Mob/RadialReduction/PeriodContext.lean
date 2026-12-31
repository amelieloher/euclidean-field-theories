module

public import SigmaModel.Proofs.Mob.RadialReduction.Admission
public import SigmaModel.Proofs.Mob.RadialReduction.GroupStage

/-! L5237–L5240. The family of admissible rectangles used in the reduction. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory

/-- A final rectangle and an averaging cell satisfying the common thresholds. -/
@[expose] def reductionPeriods (L N j : ℕ) [NeZero L] (B : ℕ → ℝ)
    (bmin gap bstar Pper : ℝ) : Set TuplePeriod := {t |
  j ≤ t.k ∧ bmin ≤ B t.k ∧ gap*Real.log bstar ≤ ((t.k-j:ℕ):ℝ) ∧
    ∃ (t₀ w₀ : ℕ) (ht : NeZero t₀) (hw : NeZero w₀),
      letI := ht
      letI := hw
      t.X = rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k) ∧
      MobRectWindow L N t.k (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B t.k) Pper ∧
      ∃ a, t.cells = spinDescendants (L^(t.k-j)) a none}

/-- Every final rectangle gives an admitted prefix at each earlier depth. -/
theorem period_context {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {A P D M₀ H Pper : ℝ} (hM₀ : 0 < M₀) (hH : 2 ≤ H) (hPper : 5 ≤ Pper) :
    ∃ bmin > (1:ℝ), ∀ {β : ℝ} (_hβ : H ≤ β) {b B : ℕ → ℝ}
      (_hsc : ∀ u ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^u) (B u) ∧ |b u-B u| ≤ M₀)
      {Ag : ℕ → ℝ} {φ : ℝ → ℝ} (_hreg : (ordinaryGrid φ L).IsRegular Ag)
      {j : ℕ} {bmin' gap bstar : ℝ} (_hmin : bmin ≤ bmin')
      (_hbig : 2*M₀+4 ≤ bmin'),
      let s : StepScales n := ⟨L,H,P,D,gridTop n L H β⟩
      let periods := reductionPeriods L s.N j B bmin' gap bstar Pper
      ∀ t ∈ periods, j ≤ t.k ∧ t.k ≤ s.N ∧
        t.X.IsAdmitted (fun _ => ordinaryGrid φ L) s A t.k ∧
        (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
        (∀ u ≤ t.k, bmin' ≤ B u) ∧
        ∃ (t₀ w₀ : ℕ) (ht : NeZero t₀) (hw : NeZero w₀),
          letI := ht
          letI := hw
          t.X = rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k) ∧
          MobRectWindow L s.N t.k (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0)
            (B t.k) Pper ∧
          (∀ u ≤ t.k, t.X.IsAdmitted (fun _ => ordinaryGrid φ L) s A u ∧
            LocMargin L s.N u (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B u) Pper) ∧
          ∃ a, t.cells = spinDescendants (L^(t.k-j)) a none := by
  obtain ⟨bmin,hbmin,hadmit⟩ := reduction_admission hn hL A P D M₀ H Pper hM₀ hH hPper
  refine ⟨bmin,hbmin,?_⟩
  intro β hβ b B hsc Ag φ hreg j bmin' gap bstar hmin hbig s periods t ht
  rcases ht with ⟨hjk,hBk,hgap,t₀,w₀,hT,hW,hX,hwindow,a,ha⟩
  let _ := hT
  let _ := hW
  have hk := hwindow.1
  obtain ⟨had,hprefix⟩ := hadmit β b B t.k hβ hsc (hmin.trans hBk) t₀ w₀ φ hwindow
  have hanti (u : ℕ) (hu : u ≤ t.k) : bmin' ≤ B u :=
    hBk.trans (SpinPredictionBounds.remaining_anti hn hL (hsc u (hu.trans hk)).1
      (hsc t.k hk).1 hu)
  have had' : t.X.IsAdmitted (fun _ => ordinaryGrid φ L) s A t.k := by
    rw [hX]
    exact had
  refine ⟨hjk,hk,had',fun u hu => ⟨hreg,?_⟩,hanti,
    t₀,w₀,hT,hW,hX,hwindow,?_,a,ha⟩
  · have hh := abs_le.mp (hsc u (hu.le.trans hk)).2
    linarith only [hh.1,hbig,hanti u hu.le,hM₀]
  · rw [hX]
    exact hprefix

end SigmaModel.MobRadialReduction
