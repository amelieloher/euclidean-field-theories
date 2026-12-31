module

public import SigmaModel.Proofs.Count.RawKept.PatternFrame
public import SigmaModel.Proofs.Count.RawKept.CoverNorm
public import SigmaModel.Proofs.Count.RawTail.Grouping

/-! Cover part of CountRuleRawKeptNear, L7080–L7092. -/

public section

namespace SigmaModel.CountRawKept

open scoped ENNReal Classical

/-- The fixed joined-cover comparison of L7080–L7092. -/
theorem cover_case (p : ℝ) (hp : 32 ≤ p) (hw : WeightContinuity.Stmt)
    (ht : WeightTranslation.Stmt) (hS : LargeStep.Stmt)
    (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    CountRuleRawKeptNear.At p true := by
  intro hfull
  have hnear : CountRuleRawNearPart.At false p := hfull rfl
  have hp' : 0 ≤ p := (by norm_num : 0 ≤ (32 : ℝ)).trans hp
  apply CountContinuityFrame.map (CountContinuityFrame.and geometry_frame
    (CountContinuityFrame.and (pattern_frame hw ht)
      (CountContinuityFrame.and (memberBounds_frame hS hL hB)
        (CountContinuityFrame.and (full_smooth_frame hS hL hB) hnear))))
  intro n e v hf T V Cl φ L H P D W K C hTs hVs hAll
  obtain ⟨⟨hn, hL₂, hH, hg⟩, hPat, hBnd, hFull, hNear⟩ := hAll
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' A ε hε
  obtain ⟨Np, Nt, hpat⟩ := hPat j hj G G' U U' w w' hc hl hl' hww hm hm' A
  have hbnd := hBnd.2.2.2 j hj G G' U U' w w' hc hl hl' hww hm hm'
  let M := stepM n L H (j - 1)
  have hM : 1 ≤ M := stepM_positive hn hL₂ hH _
  obtain ⟨Kp, hKp, hnormp⟩ := cover_norm_near (n := n) (G := Lattice) (G' := Lattice)
    M A Np hM p hp'
  obtain ⟨Kt, hKt, hnormt⟩ := cover_norm_near (n := n) (G := G) (G' := G')
    M A Nt hM p hp'
  obtain ⟨hδ, hω⟩ := CountRawTail.normalizers_pos (P := P) (D := D) hn hL₂ hH j
  let τ := ε * stepW n L H P (j - 1) / max Kp Kt
  have hτ : 0 < τ := div_pos (mul_pos hε hω) (hKp.trans_le (le_max_left _ _))
  obtain ⟨i₀, hi₀⟩ := hpat τ hτ
  obtain ⟨i₁, hi₁⟩ := hNear j hj G G' U U' w w' hc hl hl' hww hm hm'
    (τ / stepDelta n L H D (j - 1)) (div_pos hτ hδ)
  refine ⟨max i₀ i₁, ?_⟩
  intro i hi hi' s b hb a ha X Y
  let Xp := X.onPlane a.bulk
  let Yp := Y.onPlane a.bulk
  let Xt := X.onTorus U U' a.smooth a.cover
  let Yt := Y.onTorus U U' a.smooth a.cover
  obtain ⟨hXp, hXt⟩ := hbnd i hi' b hb a ha T (.inl rfl)
  obtain ⟨hYp, hYt⟩ := hbnd i hi' b hb a ha V (.inr rfl)
  have hgeom : X.g = Y.g := (hg i hi').1.trans (hg i hi').2.symm
  have hM' : s.M (i + 1) = M := by
    change stepM n L H (i + j - (i + 1)) = _
    congr 1; omega
  have hsp : Yp.selections = {Xp.selections with weight := Yp.selections.weight} :=
    selections_geometry_eq (X := Xp) (Y := Yp) hgeom rfl rfl rfl
  have hst : Yt.selections = {Xt.selections with weight := Yt.selections.weight} :=
    selections_geometry_eq (X := Xt) (Y := Yt) hgeom rfl rfl rfl
  obtain ⟨hPp, hPt⟩ := hi₀ i ((le_max_left _ _).trans hi) hi' b hb a ha
  rw [hM'] at hPp hPt
  have he : s.N - (i + 1) = j - 1 := by change i + j - (i + 1) = _; omega
  have hd : s.δ (i + 1) = stepDelta n L H D (j - 1) := by
    change stepDelta n L H D (s.N - (i + 1)) = _
    rw [he]
  have hωeq : s.ω (i + 1) = stepW n L H P (j - 1) := by
    change stepW n L H P (s.N - (i + 1)) = _
    rw [he]
  have hδ' : 0 < s.δ (i + 1) := by rw [hd]; exact hδ
  have hω' : 0 < s.ω (i + 1) := by rw [hωeq]; exact hω
  have hraw := hi₁ i ((le_max_right _ _).trans hi) hi' b hb a ha
  rw [← hd] at hraw
  obtain ⟨hrawp, hrawt⟩ := raw_smooth_values X Y U U' a s i p τ hp' hτ.le
    hδ' hXp.1 rfl hraw
  obtain ⟨hFullXp, hFullXt⟩ := hFull.2.2.2 j hj G G' U U' w w' hc hl hl' hww hm hm'
    i hi' b hb a ha T (.inl rfl)
  obtain ⟨hFullYp, hFullYt⟩ := hFull.2.2.2 j hj G G' U U' w w' hc hl hl' hww hm hm'
    i hi' b hb a ha V (.inr rfl)
  have hpn := hnormp Xp Yp hsp rfl rfl hXp hYp hM' hM' τ hτ.le
    (fun o => by
      obtain ⟨ls, hn, hh⟩ := hPp o
      refine ⟨ls, hn, fun P ho hl => ⟨fun C hC hsub => (hh P ho hl).1 C hC.2.1 hsub, ?_⟩⟩
      intro C hC hsub
      exact ((hh P ho hl).2 C hC.2.1 hsub).2)
    (fun o P E q hq => ⟨Tools.jetLe_value (hFullXp o P E) hXp.1 q
      (fun e he => (hq e he).trans_lt
        (show Xp.u' < 4 * Xp.u' by linarith only [hXp.1])),
      Tools.jetLe_value (hFullYp o P E) hYp.1 q
        (fun e he => (hq e he).trans_lt
          (show Yp.u' < 4 * Yp.u' by linarith only [hYp.1])),
      hrawp o P E q hq⟩)
  have htn := hnormt Xt Yt hst rfl rfl hXt hYt hM' hM' τ hτ.le
    (fun o => by
      obtain ⟨ls, hn, hh⟩ := hPt o
      refine ⟨ls, hn, fun P ho hl => ⟨fun C hC hsub => (hh P ho hl).1 C hC.2.1 hsub, ?_⟩⟩
      intro C hC hsub
      exact ((hh P ho hl).2 C hC.2.1 hsub).2)
    (fun o P E q hq => ⟨Tools.jetLe_value (hFullXt o P E) hXt.1 q
      (fun e he => (hq e he).trans_lt
        (show Xt.u' < 4 * Xt.u' by linarith only [hXt.1])),
      Tools.jetLe_value (hFullYt o P E) hYt.1 q
        (fun e he => (hq e he).trans_lt
          (show Yt.u' < 4 * Yt.u' by linarith only [hYt.1])),
      hrawt o P E q hq⟩)
  have hτp : Kp * τ ≤ ε * s.ω (i + 1) := by
    rw [hωeq]
    calc
      _ ≤ max Kp Kt * τ := mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le
      _ = _ := by
        change max Kp Kt * (ε * stepW n L H P (j - 1) / max Kp Kt) = _
        field_simp [ne_of_gt (hKp.trans_le (le_max_left Kp Kt))]
  have hτt : Kt * τ ≤ ε * s.ω (i + 1) := by
    rw [hωeq]
    calc
      _ ≤ max Kp Kt * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le
      _ = _ := by
        change max Kp Kt * (ε * stepW n L H P (j - 1) / max Kp Kt) = _
        field_simp [ne_of_gt (hKt.trans_le (le_max_right Kp Kt))]
  change max
    (max (CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1)) (s.u (i + 1)) p
        ((0 : TermFamily ℂ n Lattice) - 0))
      (max (CountRemainder.smoothNorm U' 7 (s.M (i + 1)) (s.u (i + 1)) p
          ((0 : TermFamily ℂ n G') - 0))
        (CountRemainder.smoothNorm U' 7 (s.M (i + 1)) (s.u (i + 1)) p
          ((0 : TermFamily ℂ n G') - 0))) /
      ENNReal.ofReal (s.δ (i + 1)))
    (max (CountRemainder.coverNorm Periods.plane (s.M (i + 1)) p
        (countRawCoverTrunc Xp A - countRawCoverTrunc Yp A))
      (max (CountRemainder.coverNorm U' (s.M (i + 1)) p ((0 : WeightFamily ℂ n G') - 0))
        (CountRemainder.coverNorm U' (s.M (i + 1)) p
          (countRawCoverTrunc Xt A - countRawCoverTrunc Yt A))) /
      ENNReal.ofReal (s.ω (i + 1))) ≤ _
  simp only [sub_self, smoothNorm_zero, coverNorm_zero, ENNReal.zero_div,
    zero_max, max_zero]
  rw [ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω')) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hε.le, hM']
  exact max_le (hpn.trans (ENNReal.ofReal_le_ofReal hτp))
    (htn.trans (ENNReal.ofReal_le_ofReal hτt))

end SigmaModel.CountRawKept


