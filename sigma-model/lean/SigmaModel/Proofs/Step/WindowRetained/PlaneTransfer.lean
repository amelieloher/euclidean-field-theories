module

public import SigmaModel.Proofs.Step.WindowRetained.WindowSetup
public import SigmaModel.Proofs.Step.WindowRetained.PathToSmooth

/-! The ordinary retained real estimate applies to every admitted scalar field
and both derivative orders, LowWindowRetainedBound, L2008–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical

theorem plane_transfer {n : ℕ} (X₀ : StepData) (Y : Lattice)
    (hn : 0 < n) (hu : 0 < X₀.u') (K N : ℝ) (H : RetainedData n X₀ K)
    (L : Finset (StepLabel Lattice Lattice)) (S : WindowSetup (n := n) X₀ Y L)
    (hreal : LowWindowRetained (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) 8 Y
      (lowMomentWindow X₀ Y) N)
    (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ)
    (hA : X₀.Admits r δ κ D true) :
    LowWindowRetained (X₀.onPlane D) r Y (lowMomentWindow X₀ Y) N := by
  let X := X₀.onPlane D
  let XR := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  let B := paddedRegion XR Y
  let P := Periods.plane.ball X₀.M' Y
  let E := Periods.plane.bondsIn P
  have hLaw := H.laws 𝕜 D r δ κ hA
  have hr : r ≤ 8 := by rcases hA.order with rfl | rfl <;> decide
  unfold LowWindowRetained at hreal ⊢
  have h := smoothLe_ofReal (𝕜 := 𝕜) (smoothLe_restrict_order hr hu.le hreal)
  apply Tools.smoothLe_congr_test hu h
  intro V hV
  have hPB : P ⊆ B := gather_subset_padding X₀ Y
  have hx : CommonRegion X P B V := ⟨hn,hPB,hV,fun C hC hS => hLaw.region C B V hC hS⟩
  have hxR : CommonRegion XR P B V := ⟨hn,hPB,hV,fun C hC hS => S.region.region C B V hC hS⟩
  have hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P := S.labels
  have he := gathered_ordinary_ofReal X₀ D Y B V hx hxR L hL
  have he' : TermFamily.gather Periods.plane X₀.M' (X.lowOut-X.smoothSingles) Y P E V =
      (TermFamily.gather Periods.plane X₀.M' (XR.lowOut-XR.smoothSingles) Y P E V : ℝ) := he
  change ((TermFamily.gather Periods.plane X₀.M' (XR.lowOut-XR.smoothSingles) Y P E V -
      shortWindowValue XR Y (lowMomentWindow X₀ Y) V : ℝ) : 𝕜) =
      TermFamily.gather Periods.plane X₀.M' (X.lowOut-X.smoothSingles) Y P E V -
      shortWindowValue X Y (lowMomentWindow X₀ Y) V
  rw [he',RCLike.ofReal_sub]
  rfl

end SigmaModel.WindowRetained

