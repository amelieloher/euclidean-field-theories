module

public import KPZ.Proofs.Sec05.Kernel.BridgeGeometry
public import KPZ.Proofs.Sec05.Kernel.GaussianEnergy
import KPZ.Proofs.Sec05.Kernel.MovingDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The ratio equation in Gaussian bridge coordinates

The scalar kernel ratio solves the equation supplied by Feynman–Kac regularity. At
the moving centre and width of Step 1 of the proof of Proposition 5.6, the chain rule gives the
Ornstein–Uhlenbeck operator of the rescaled bridge.
-/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

namespace KPZ.Kernel

@[expose] public noncomputable def bridgePoint {n : ℕ} (T : ℝ) (Z X : Fin n → Plane)
    (s : ℝ) (y : Fin n → Plane) : Fin n → Plane :=
  centre T Z X s + width T s • y

@[expose] public noncomputable def bridgeRatio {n : ℕ} (κ : ℝ → (Fin n → Plane) → ℝ)
    (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) (y : Fin n → Plane) : ℝ :=
  κ s (bridgePoint T Z X s y)

@[expose] public noncomputable def particleLaplacian {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (y : Fin n → Plane) : ℝ :=
  ∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)

private theorem continuous_bridgePoint {n : ℕ} (T : ℝ) (Z X : Fin n → Plane)
    (y : Fin n → Plane) : Continuous (fun s => bridgePoint T Z X s y) :=
  (continuous_centre T Z X).add ((continuous_width T).smul continuous_const)

public theorem continuousOn_bridgeRatio_time {n : ℕ} {κ : ℝ → (Fin n → Plane) → ℝ}
    (hκ : ContinuousOn (fun p : ℝ × (Fin n → Plane) => κ p.1 p.2) (Ici 0 ×ˢ univ))
    (T : ℝ) (Z X y : Fin n → Plane) :
    ContinuousOn (fun s => bridgeRatio κ T Z X s y) (Ici 0) :=
  hκ.comp ((continuous_id.prodMk (continuous_bridgePoint T Z X y)).continuousOn)
    (fun _ hs => ⟨hs, mem_univ _⟩)

public theorem contDiff_bridgeRatio_space {n : ℕ} {κ : ℝ → (Fin n → Plane) → ℝ}
    {k : ℕ∞ω} (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) (hκ : ContDiff ℝ k (κ s)) :
    ContDiff ℝ k (bridgeRatio κ T Z X s) :=
  hκ.comp (contDiff_const.add (contDiff_const_smul _))

public theorem fderiv_bridgeRatio_space {n : ℕ} (κ : ℝ → (Fin n → Plane) → ℝ)
    (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) (y : Fin n → Plane) :
    fderiv ℝ (bridgeRatio κ T Z X s) y =
      width T s • fderiv ℝ (κ s) (bridgePoint T Z X s y) := by
  let f (z : Fin n → Plane) := κ s (centre T Z X s + z)
  change fderiv ℝ (fun z => f (width T s • z)) y = _
  rw [fderiv_comp_smul]
  unfold f bridgePoint
  rw [fderiv_comp_add_left]

private theorem laplacian_bridgeRatio_space {n : ℕ} {κ : ℝ → (Fin n → Plane) → ℝ}
    (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) (y : Fin n → Plane)
    (hκ : ContDiff ℝ 2 (κ s)) :
    particleLaplacian (bridgeRatio κ T Z X s) y =
      width T s ^ 2 * particleLaplacian (κ s) (bridgePoint T Z X s y) := by
  let R := width T s
  let A := R • ContinuousLinearMap.id ℝ (Fin n → Plane)
  unfold particleLaplacian
  simp_rw [particle_laplacian_eq (contDiff_bridgeRatio_space T Z X s hκ), particle_laplacian_eq hκ]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let v := particleAxis i j
  change iteratedFDeriv ℝ 2 (fun z => κ s (centre T Z X s + A z)) y ![v, v] = _
  rw [iteratedFDeriv_affine hκ A]
  change iteratedFDeriv ℝ 2 (κ s) (bridgePoint T Z X s y) (fun j => R • (![v, v] : Fin 2 → _) j) =
    R ^ 2 * iteratedFDeriv ℝ 2 (κ s) (bridgePoint T Z X s y) ![v, v]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

private theorem centre_drift {n : ℕ} {T s : ℝ} (hs : 0 < s) (hsT : s < T)
    (Z X y : Fin n → Plane) :
    (T⁻¹ • (X - Z) + ((1 - 2 * s / T) / (2 * width T s)) • y) -
      s⁻¹ • (bridgePoint T Z X s y - Z) =
        (-1 / (2 * width T s)) • y := by
  have hT := hs.trans hsT
  have he : bridgePoint T Z X s y - Z = (s / T) • (X - Z) + width T s • y := by
    unfold bridgePoint centre
    abel
  rw [he, smul_add, smul_smul, smul_smul,
    show s⁻¹ * (s / T) = T⁻¹ by field_simp [hs.ne', hT.ne'],
    add_sub_add_left_eq_sub, ← sub_smul,
    show s⁻¹ * width T s = width T s / s by ring, width_deriv_sub hs hsT]

/-- The equation in Step 1 of the proof of Proposition 5.6, in physical time. The argument uses the given time derivative only at the
fixed spatial point, together with the spatial bounds on a neighbourhood. -/
public theorem hasDerivAt_bridgeRatio {n : ℕ} {κ : ℝ → (Fin n → Plane) → ℝ}
    (V : (Fin n → Plane) → ℝ) {T s : ℝ} (hs : 0 < s) (hsT : s < T)
    (Z X y : Fin n → Plane)
    (hc : ContinuousOn (fun p : ℝ × (Fin n → Plane) => κ p.1 p.2) (Ici 0 ×ˢ univ))
    (hf : ∀ τ ∈ Ioo 0 T, ContDiff ℝ 2 (κ τ)) {B₁ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (h₁ : ∀ τ ∈ Ioo 0 T, ∀ p, ‖fderiv ℝ (κ τ) p‖ ≤ B₁)
    (h₂ : ∀ τ ∈ Ioo 0 T, ∀ p, ‖iteratedFDeriv ℝ 2 (κ τ) p‖ ≤ B₂)
    (hPDE : ∀ p, HasDerivAt (fun τ => κ τ p)
      (particleLaplacian (κ s) p / 2 - s⁻¹ * fderiv ℝ (κ s) p (p - Z) + V p * κ s p) s) :
    HasDerivAt (fun τ => bridgeRatio κ T Z X τ y)
      ((particleLaplacian (bridgeRatio κ T Z X s) y -
          fderiv ℝ (bridgeRatio κ T Z X s) y y) / (2 * width T s ^ 2) +
        V (bridgePoint T Z X s y) * bridgeRatio κ T Z X s y) s := by
  let r := width T s
  let p := bridgePoint T Z X s y
  let g := bridgeRatio κ T Z X s
  let L := fderiv ℝ (κ s) p
  let v := T⁻¹ • (X - Z) + ((1 - 2 * s / T) / (2 * r)) • y
  have hp : HasDerivAt (fun τ => bridgePoint T Z X τ y) v s :=
    (hasDerivAt_centre T s Z X).add ((hasDerivAt_width hs hsT).smul_const y)
  have hc' (x : Fin n → Plane) : ContinuousAt (fun τ => κ τ x) s := by
    apply ContinuousOn.continuousAt _ (Ici_mem_nhds hs)
    exact hc.comp ((continuous_id.prodMk continuous_const).continuousOn)
      fun τ hτ => ⟨hτ, mem_univ _⟩
  have h₂' (τ : ℝ) (hτ : τ ∈ Ioo 0 T) (x : Fin n → Plane) :
      ‖fderiv ℝ (fderiv ℝ (κ τ)) x‖ ≤ B₂ := (fderiv_fderiv_norm_le _ _).trans (h₂ τ hτ x)
  have hd := hasDerivAt_moving (I := Ioo 0 T) (Ioo_mem_nhds hs hsT) ⟨hs, hsT⟩
    hc' hf hB₂ h₁ h₂' (hPDE p) hp
  change HasDerivAt (fun τ => κ τ (bridgePoint T Z X τ y)) _ s
  apply hd.congr_deriv
  symm
  change (particleLaplacian g y - fderiv ℝ g y y) / (2 * r ^ 2) + V p * g y =
    particleLaplacian (κ s) p / 2 - s⁻¹ * L (p - Z) + V p * κ s p + L v
  have hL : L v - s⁻¹ * L (p - Z) = (-1 / (2 * r)) * L y := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub, centre_drift hs hsT Z X y, map_smul, smul_eq_mul]
  have hr := width_pos hs hsT
  rw [show particleLaplacian g y = r ^ 2 * particleLaplacian (κ s) p from
      laplacian_bridgeRatio_space T Z X s y (hf s ⟨hs, hsT⟩),
    show fderiv ℝ g y y = r * L y by rw [fderiv_bridgeRatio_space]; rfl]
  change _ + V p * κ s p = _
  rw [show particleLaplacian (κ s) p / 2 - s⁻¹ * L (p - Z) + V p * κ s p + L v =
    particleLaplacian (κ s) p / 2 + (L v - s⁻¹ * L (p - Z)) + V p * κ s p by ring, hL]
  have hr' : r ≠ 0 := hr.ne'
  field_simp [hr']
  ring

end KPZ.Kernel
