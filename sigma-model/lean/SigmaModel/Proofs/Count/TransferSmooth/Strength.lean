module

public import SigmaModel.Proofs.Count.TransferSmooth.Affine
public import SigmaModel.Proofs.Count.RawTail.Frame
public import SigmaModel.Proofs.Count.TransferSmooth.Inputs

/-! # CountTransferStrength (L7005–L7019, L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

namespace CountTransfer

private abbrev RawRegular {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℂ n G G') : Prop :=
  ∃ N : ℝ, X.smoothOut.IsRegular X.T' 8 X.M' X.u' 32 N

private theorem regular_frame (hlog : ExpLogDisk.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P D W K C =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      CountDepthDomain n φ L H C fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, D, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W K
          RawRegular (X.onPlane a.bulk) ∧ RawRegular (X.onTorus U U' a.smooth a.cover) := by
  apply CountRawTail.frame_of_steps RawRegular
  intro n Cl hn hCl
  refine Uniformly.mono (by omega : 2 ≤ n) (hlog n Cl 32 hn hCl (by norm_num)) ?_
  intro m K X₀ _ _ h G G' _ _ X δ κ he hr
  exact ⟨_, (h ℂ G G' X 8 δ κ he hr).1⟩

end CountTransfer

theorem CountTransferStrength.proof : CountTransferStrength.Stmt := by
  have hlog := CountTransfer.expLogInput
  refine ⟨32, le_rfl, ?_⟩
  apply CountContinuityFrame.map (CountTransfer.regular_frame hlog)
  intro n e v h T V Cl φ L H P D W K C _ _ hreg
  obtain ⟨hn, hL, hH, hreg⟩ := hreg
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' ε hε
  let u := stepU n L H P (j - 1)
  let δ := stepDelta n L H D (j - 1)
  have hu : 0 < u := stepU_pos (by omega) (by omega) hH _ _
  have hδ : 0 < δ := (CountRawTail.normalizers_pos (P := P) (D := D) hn hL hH j).1
  let η := ε * u ^ 2 / δ
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, 0, ?_⟩
  intro i _ hi s b hb a ha X Y hd
  have hdepth : s.N - (i + 1) = j - 1 := by change i + j - (i + 1) = j - 1; omega
  have hue : s.u (i + 1) = u := by unfold StepScales.u u; rw [hdepth]
  have hde : s.δ (i + 1) = δ := by unfold StepScales.δ δ; rw [hdepth]
  obtain ⟨⟨A, hA⟩, _⟩ := hreg j hj G G' U U' w w' hc hl hl' hww hm hm' i hi b hb a ha T (.inl rfl)
  obtain ⟨⟨B, hB⟩, _⟩ := hreg j hj G G' U U' w w' hc hl hl' hww hm hm' i hi b hb a ha V (.inr rfl)
  let F := (X.onPlane a.bulk).smoothOut
  let G₁ := (Y.onPlane a.bulk).smoothOut
  have hF : F.IsRegular Periods.plane 8 (s.M (i + 1)) u 32 A := by
    rw [← hue]; exact hA
  have hG : G₁.IsRegular Periods.plane 8 (s.M (i + 1)) u 32 B := by
    rw [← hue]; exact hB
  have hs := CountTransfer.affine_sum_sub_le h (r' := 7) (by omega) (by omega)
    hu (by norm_num) hF hG 0 0
  have hshift : ENNReal.ofReal (u ^ 2 *
      ‖(X.restoration a.bulk h).strength - (Y.restoration a.bulk h).strength‖) ≤
      CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1)) u 32 (F - G₁) := by
    have he : (X.restoration a.bulk h).strength - (Y.restoration a.bulk h).strength =
        (X.restoration a.bulk h).shift - (Y.restoration a.bulk h).shift := by
      change ((b : ℂ) + _) - ((b : ℂ) + _) = _
      abel
    rw [he]
    exact hs
  have hraw : CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1)) u 32 (F - G₁) /
      ENNReal.ofReal δ ≤ ENNReal.ofReal η := by
    rw [← hde, ← hue]
    let d := (countRawLists X U U' a - countRawLists Y U U' a).part false
    change d.norm U' 7 (s.M (i + 1)) (s.u (i + 1)) 32 (s.δ (i + 1)) (s.ω (i + 1)) ≤
      ENNReal.ofReal η at hd
    unfold CountRemainder.norm at hd
    have hm := (le_max_left _ _).trans hd
    exact (ENNReal.div_le_div_right
      (le_max_left (CountRemainder.smoothNorm Periods.plane 7
        (s.M (i + 1)) (s.u (i + 1)) 32 d.bulkSmooth) _) _).trans hm
  have hraw' := (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top).mp hraw
  have hprod : ENNReal.ofReal η * ENNReal.ofReal δ = ENNReal.ofReal (ε * u ^ 2) := by
    rw [← ENNReal.ofReal_mul hη.le]
    congr 1
    dsimp [η]
    field_simp
  rw [hprod] at hraw'
  have hbound := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ ε * u ^ 2)).mp (hshift.trans hraw')
  apply ENNReal.ofReal_le_ofReal
  by_contra! hbad
  have hlt := mul_lt_mul_of_pos_left hbad (sq_pos_of_pos hu)
  exact (not_lt_of_ge hbound) (by simpa only [mul_comm ε] using hlt)

end SigmaModel

