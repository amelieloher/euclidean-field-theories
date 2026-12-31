module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalCounts
public import SigmaModel.Proofs.Step.WindowRetained.UniformBasic

/-! Uniform quadratic volume estimates for the common Gaussian window,
LowWindowRetainedBound, L2028–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical

theorem regional_volume {n : ℕ} (X₀ : StepData) {K J : ℝ} {s : ℕ}
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hX : X₀.IsLarge s J) (h : RetainedBasic n X₀ K)
    (Y : Lattice) :
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    RegionalCounts X (paddedRegion X Y) (1125*(20*K+1)^2*X₀.big^2) := by
  intro X
  obtain ⟨A,hA⟩ := h.plane.grid
  have hM : 1 ≤ X₀.M := by exact_mod_cast hJ.trans hX.range.1
  have hMbig : (X₀.M:ℝ) ≤ X₀.big := by unfold StepData.big; linarith [hX.one_le_p]
  have hbig := hX.normal.big
  have hc := regional_counts X rfl hA.lawful hM hX.ratioM.1 X₀.g.side (Or.inl rfl) Y
  refine RegionalCounts.mono X hc ?_
  calc
    _ ≤ 5*(20*K+1)^2*(15*X₀.big)^2 := by
      have h₁ : 20*(X₀.g.side:ℝ)+1 ≤ 20*K+1 := by linarith [h.plane.sideUpper]
      have h₂ : 14*(X₀.M:ℝ)+1 ≤ 15*X₀.big := by linarith
      gcongr
      exact h₂
    _ = _ := by ring

theorem regional_noise_card {n : ℕ} (X₀ : StepData) {K J : ℝ} {s : ℕ}
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hX : X₀.IsLarge s J) (h : RetainedBasic n X₀ K)
    (Y : Lattice) :
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    let B := paddedRegion X Y
    1+(Fintype.card (X.free B ∅ × Fin n):ℝ) ≤
      (1+(n:ℝ)*1125*(20*K+1)^2)*X₀.big^4 := by
  intro X B
  have hV := (regional_volume X₀ hK hJ hX h Y).free
  have hb := hX.normal.big
  have h₁ : 1 ≤ X₀.big^4 := one_le_pow₀ hb
  have h₂ : X₀.big^2 ≤ X₀.big^4 := pow_le_pow_right₀ hb (by decide)
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]
  calc
    _ ≤ 1+1125*(20*K+1)^2*X₀.big^2*(n:ℝ) := by gcongr
    _ ≤ X₀.big^4+1125*(20*K+1)^2*X₀.big^4*(n:ℝ) := by gcongr
    _ = _ := by ring

end SigmaModel.WindowRetained
