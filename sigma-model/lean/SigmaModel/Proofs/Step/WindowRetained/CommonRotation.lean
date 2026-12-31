module

public import SigmaModel.Proofs.Step.LowExpansion.ProxyJets
public import SigmaModel.Proofs.Step.WindowRetained.CommonEndpoint
public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.LowExpansion.RotationComparison
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! The actual retained pair comparison in the common-pole path, L2036–L2048.
Generalizes this repository's SigmaModel.Proofs.Step.LowExpansion.RotationComparison. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical Filter LiftFlatScore LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {K J : ℝ} {k : ℕ}
  (P : PlaneInputs n X₀ K) (hK : 1 ≤ K) (hX : X₀.IsLarge k J)
  (hJ : 1000*(K+2) ≤ J) (hk : 9 ≤ k)
  (Y : Lattice) (B : Finset Lattice)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) (hZ : Z ∈ (X₀.onPlane
    (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K)
  (hB : Periods.plane.ball X₀.M' Y ⊆ B)

variable (o₀ : Lattice)
  (ho : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y)

variable (R₀ : ℝ) (hRK : K ≤ R₀)
  (hR₀ : (4*((3:ℝ)^8+8)+1)*X₀.big^9 ≤ R₀)
  (hsmall : X₀.eps*R₀^6 ≤ 1/100)

include P hK hX hJ hk hZ hB hRK hR₀ hsmall ho in
theorem rotation_comparison (V : Config Lattice n)
    (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y),
      ‖Periods.plane.diff V e‖ < 4*X₀.u')
    (m : ℕ) (A : Fin m → Lattice → Skew n) (R : ℝ) (hR : K ≤ R)
    (hC : @ParameterCompositions (ℝ × (Fin m → ℝ)) _ _ n 16 R)
    (hφ : ∀ a, LiftFlatScore.JetAt 16
      (fun z : Fin m → ℝ => readLegs X₀ Y (rotateSpins A z V) (B := B) Z a) 0 R) :
    let e := (X₀.eps^2)⁻¹ * (3*Real.exp (-K⁻¹*(X₀.M/1000))*K) * R^18000050
    LiftFlatScore.JetAt 8 (fun z : Fin m → ℝ =>
      commonFactor Y B Z o₀ 0 (rotateSpins A z V) + commonFactor Y B Z o₀ 1 (rotateSpins A z V) -
        commonCutValue Y B Z o₀ (rotateSpins A z V)) 0
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*X₀.eps^6)+e) ∧
    LiftFlatScore.JetAt 8 (fun z : Fin m → ℝ => commonFactor Y B Z o₀ 1 (rotateSpins A z V)) 0
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*X₀.eps^4)+e) := by
  let D := setup_context P hK hX hJ hk Z V hB hV
  let S := commonTailTemplates Z D P.sym
  let φ := fun z : Fin m → ℝ => readLegs X₀ Y (rotateSpins A z V) (B := B) Z
  have hg := large_eps_pos hX
  have hg₁ := large_eps_le_one hX
  have he (z : Fin m → ℝ) : inner ℝ (φ z Leg.pole) (φ z Leg.pole) = 1 := by
    have hh := (actual_leg_conditions X₀ Y (rotateSpins A z V) ((X).noiseField B Z)).1
    rw [real_inner_self_eq_norm_sq]
    have hnorm : ‖φ z Leg.pole‖ = 1 := hh
    rw [hnorm,one_pow]
  have ht (z : Fin m → ℝ) (y : Lattice) : inner ℝ (φ z Leg.pole) (φ z (Leg.out y)) = 0 :=
    (actual_leg_conditions X₀ Y (rotateSpins A z V) ((X).noiseField B Z)).2 y
  have hv : ∀ t ∈ Set.Icc 0 X₀.eps, FormalInput.PathValues I (φ 0) t := by
    simpa only [φ,IntegralBase.rotate_zero,readLegs] using
      setup_values P hK hX Z V hZ hV R₀ hRK hR₀ hsmall
  have hs : ∀ p ∈ polyOrders, ∀ o, ∀ r ∈ S p o, X₀.M/1000 ≤ LocNear.polyLength r :=
    fun p _ o r hr => commonTailTemplates_length Z D P.sym p o r hr
  have hh := proxy_remainders P φ 0 R o₀ hK hR hC hφ he ht hg hg₁ hv S hs
  have hgood := LogSmooth.rotate_good (hX.ratioU.1.trans_le hX.ratioU.2.1) V hV m A
  dsimp only
  constructor
  · apply hh.1.congr
    filter_upwards [hgood] with z hz
    let D' := setup_context P hK hX hJ hk Z (rotateSpins A z V) hB hz
    have H := setup_values P hK hX Z (rotateSpins A z V) hZ hz R₀ hRK hR₀ hsmall
      X₀.eps ⟨hg.le,le_rfl⟩
    have hE := endpoint_total_numerator Z D' H P.sym hX.ratioU.1
      (setup_short P hX hJ Z (rotateSpins A z V) hZ hB hz)
      ho (setup_range hK hX hJ) P.stencil
      (zero_lt_one.trans_le hX.normal.strength)
    rw [← commonTailTemplates_independent Z D D' P.sym] at hE
    unfold commonFactor commonCutValue
    rw [← hE]
    field_simp [hg.ne']
    rfl
  · apply hh.2.congr
    filter_upwards [hgood] with z hz
    let D' := setup_context P hK hX hJ hk Z (rotateSpins A z V) hB hz
    have H := setup_values P hK hX Z (rotateSpins A z V) hZ hz R₀ hRK hR₀ hsmall
      X₀.eps ⟨hg.le,le_rfl⟩
    have hE := endpoint_high_numerator Z D' H P.sym hX.ratioU.1
      (setup_short P hX hJ Z (rotateSpins A z V) hZ hB hz)
      ho (setup_range hK hX hJ)
      (zero_lt_one.trans_le hX.normal.strength)
    rw [← commonTailTemplates_independent Z D D' P.sym] at hE
    unfold commonFactor
    rw [← hE]
    field_simp [hg.ne']

end SigmaModel.WindowRetained.CommonRead
