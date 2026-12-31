module

public import KPZ.Statements.Sec07.Matrix
import KPZ.Proofs.Sec07.Measurements.Coefficients
import KPZ.Proofs.Sec07.Measurements.Uniform

/-! Proposition 7.5, the directional measurements at weak radii. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ
open Measurements

private theorem rate_equivalence {η : Mollifier} {ψ : MatrixBump} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {d v τ u a b : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hA : a = covarianceDeficit τ (directionalCovariance η ψ d l) 1)
    (hB : b = directionalCovariance η ψ d l 0)
    (n : ℝ) :
    let Φ := directionalHeightTest η ψ d l 0
    let D := covarianceDeficit τ (directionalCovariance η ψ d l)
    let q := energyPairing η d v τ μ P ξ Φ Φ / u * a⁻¹
    let y := variance Φ μ / u * b⁻¹
    IsDirectionalRate η ψ d v τ μ P ξ n ↔
      0 < n ∧ D n = D 1 + D 1 * (q * y⁻¹ - 1) := by
  intro Φ D q y
  unfold IsDirectionalRate
  apply and_congr_right
  intro hn
  change energyPairing η d v τ μ P ξ Φ Φ / variance Φ μ =
      linearDirectionalEnergy η ψ d τ l n / (directionalCovariance η ψ d l 0 / n) ↔ _
  rw [linearEnergy_eq_deficit, ← hB]
  change _ = (D n / n) / (b / n) ↔ _
  have he : (D n / n) / (b / n) = D n / b := by
    field_simp [hn.ne', hb.ne']
  have hr : D 1 + D 1 * (q * y⁻¹ - 1) =
      b * (energyPairing η d v τ μ P ξ Φ Φ / variance Φ μ) := by
    rw [← show a = D 1 from hA]
    unfold q y
    field_simp [hu.ne', ha.ne', hb.ne']
    ring
  rw [he, hr, eq_div_iff hb.ne']
  constructor <;> intro H <;> linarith only [H]

private theorem convert_measurements {η : Mollifier} {ψ : MatrixBump} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {d v τ u a s n K c₀ c₁ δ : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hs : 0 < s) (hn : 0 < n)
    (hA : a = linearDirectionalEnergy η ψ d τ l 1)
    {q z : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hqeq : q = energyPairing η d v τ μ P ξ (directionalHeightTest η ψ d l 0)
      (directionalHeightTest η ψ d l 0) / u * a⁻¹)
    (hzeq : z = directionalSkew η ψ d v τ μ P ξ / u^2 * s⁻¹)
    (hQ : |q - 1| ≤ K * u)
    (hNΛ : |n - 1| + |z / q^2 - 1| ≤ K * u)
    (hG : |n^3 * q^3 / z^2 - 1 - c₀ * u - c₁ * u^2| ≤ K * u * δ) :
    let g := directionalCoupling η ψ d v τ μ P ξ s n
    0 < g ∧ |directionalNoise η ψ d v τ μ P ξ - u| ≤ K * u^2 ∧
      |n - 1| + |directionalNonlinearity η ψ d v τ μ P ξ s - 1| ≤ K * u ∧
      |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤ K * δ := by
  intro g
  have heqQ : directionalNoise η ψ d v τ μ P ξ = u * q := by
    unfold directionalNoise
    rw [hqeq, ← hA]
    field_simp [hu.ne', ha.ne']
  have heqΛ : directionalNonlinearity η ψ d v τ μ P ξ s = z / q^2 := by
    unfold directionalNonlinearity
    rw [heqQ, hzeq]
    field_simp [hu.ne', hs.ne', hq.ne']
  have hΛp : 0 < z / q^2 := div_pos hz (sq_pos_of_pos hq)
  have heqg : g = (z / q^2)^2 * (u * q) / (2 * Real.pi * n^3) := by
    dsimp only [g, directionalCoupling]
    rw [heqΛ, heqQ]
  have hgp : 0 < g := by rw [heqg]; positivity
  have heqG : u * (2 * Real.pi * g)⁻¹ = n^3 * q^3 / z^2 := by
    rw [heqg]
    field_simp [hu.ne', hq.ne', hz.ne', hn.ne', Real.pi_ne_zero]
  refine ⟨hgp, ?_, by rwa [heqΛ], ?_⟩
  · rw [heqQ, show u*q - u = u * (q-1) by ring, abs_mul, abs_of_pos hu]
    calc
      _ ≤ u * (K * u) := mul_le_mul_of_nonneg_left hQ hu.le
      _ = _ := by ring
  · have hh : u * ((2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u) =
        n^3 * q^3 / z^2 - 1 - c₀ * u - c₁ * u^2 := by
      rw [mul_sub, mul_sub, mul_sub, heqG, mul_inv_cancel₀ hu.ne']
      ring
    rw [← hh, abs_mul, abs_of_pos hu, show K * u * δ = u * (K * δ) by ring] at hG
    exact le_of_mul_le_mul_left hG hu

public theorem weakDirectionalMeasurements_of (h1 : MatrixEntriesExpansion.Stmt) : WeakDirectionalMeasurements.Stmt := by
  intro η ψ τ c C s hτ hτ₁ hc _ hs
  have hτ' : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ, hτ₁⟩
  obtain ⟨u₁, θ, J, hu₁, hθ, hJ, a, aLim, ha, herror⟩ := h1 η ψ 2 τ hτ hτ₁
  obtain ⟨r, θ', K, c₀, c₁, hr, hθ', hK, hU⟩ := uniform_estimates η ψ hτ' hJ hc hθ a aLim ha
  refine ⟨min u₁ r, θ', K, c₀, c₁, lt_min hu₁ hr, hθ', hK.le, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u
  let Φ := directionalHeightTest η ψ d l 0
  have hu : 0 < u := hw.coupling_pos
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
  have hw' : WeakCoupling η u₁ d v :=
    {hw with coupling_le := hw.coupling_le.trans (min_le_left _ _)}
  obtain ⟨hsn, hslo, _⟩ := hs Ω P l ξ hξ hl hlt d hd
  obtain ⟨ha₀, ha₁, ha₂⟩ := leading_entries hτ' hu₁ hJ.le hl hlt hξ hd hsn (fun i => a i d l)
    (fun v hv μ hμ => herror Ω P l ξ hξ hl hlt d v hv μ hμ)
  let p : EntrySample η ψ τ J c a :=
    ⟨d, l, hd, hl, hlt, u,
      ![energyPairing η d v τ μ P ξ Φ Φ / u, variance Φ μ / u,
        directionalSkew η ψ d v τ μ P ξ / u^2],
      herror Ω P l ξ hξ hl hlt d v hw' μ hμ,
      by rw [ha₀, linearEnergy_eq_deficit, div_one],
      ha₁, ha₂ ▸ hslo⟩
  obtain ⟨ha, hb, hspos, hq, hy, hz, hR, hQ, hG⟩ :=
    hU p hu (hw.coupling_le.trans (min_le_right _ _))
  have hspos' : 0 < s d l := ha₂ ▸ hspos
  have evar : 0 < variance Φ μ := by
    change 0 < variance Φ μ / u * (a 1 d l 0)⁻¹ at hy
    exact (div_pos_iff_of_pos_right hu).mp (pos_of_mul_pos_left hy (inv_nonneg.mpr hb.le))
  have he (n : ℝ) := rate_equivalence (η := η) (ψ := ψ) (P := P) (ξ := ξ) (μ := μ)
    (v := v) hu ha hb (by rw [ha₀, linearEnergy_eq_deficit, div_one]) ha₁ n
  refine ⟨evar, ?_, ?_⟩
  · obtain ⟨n, hn, huniq⟩ := hR
    exact ⟨n, (he n).mpr hn, fun m hm => huniq m ((he m).mp hm)⟩
  · intro n hn
    obtain ⟨hNΛ, hInv⟩ := hG n ((he n).mp hn)
    exact convert_measurements hu ha hspos' hn.1 ha₀ hq hz rfl
      (by rw [← ha₂]; rfl) hQ hNΛ hInv

end KPZ
