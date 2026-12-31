module

public import KPZ.Statements.Weak.DynamicObservation
import KPZ.Proofs.Observation.Dynamic.Coefficients
import KPZ.Proofs.Observation.Dynamic.Uniform
import KPZ.Proofs.Observation.Dynamic.Entries
import KPZ.Proofs.Observation.Dynamic.Sample

/-!
# Proposition 7.5 of the original paper at a general law of observation times

Copied from `KPZ/Proofs/Sec07/Measurements.lean` (original paper, law β_τ), with β_τ replaced by a law
ν on (0, τ], τ ≤ 1. Paper 1 (Prop 7.5, `paper-weak/sections/07-dynamics.tex:488-497`) is the
instance ν = δ_τ (`KPZ.Proofs.Weak.Dynamic`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Observation
open DynamicProof

private theorem rate_equivalence {η : Mollifier} {ψ : MatrixBump} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {d v u a b : ℝ} {ν : Measure ℝ}
    (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hA : a = covarianceDeficit ν (directionalCovariance η ψ d l) 1)
    (hB : b = directionalCovariance η ψ d l 0)
    (n : ℝ) :
    let Φ := directionalHeightTest η ψ d l 0
    let D := covarianceDeficit ν (directionalCovariance η ψ d l)
    let q := energyPairing ν η d v μ P ξ Φ Φ / u * a⁻¹
    let y := variance Φ μ / u * b⁻¹
    IsDirectionalRate ν η ψ d v μ P ξ n ↔
      0 < n ∧ D n = D 1 + D 1 * (q * y⁻¹ - 1) := by
  intro Φ D q y
  unfold IsDirectionalRate
  apply and_congr_right
  intro hn
  change energyPairing ν η d v μ P ξ Φ Φ / variance Φ μ =
      linearDirectionalEnergy ν η ψ d l n / (directionalCovariance η ψ d l 0 / n) ↔ _
  rw [linearEnergyAt_eq_deficit ν, ← hB]
  change _ = (D n / n) / (b / n) ↔ _
  have he : (D n / n) / (b / n) = D n / b := by
    field_simp [hn.ne', hb.ne']
  have hr : D 1 + D 1 * (q * y⁻¹ - 1) =
      b * (energyPairing ν η d v μ P ξ Φ Φ / variance Φ μ) := by
    rw [← show a = D 1 from hA]
    unfold q y
    field_simp [hu.ne', ha.ne', hb.ne']
    ring
  rw [he, hr, eq_div_iff hb.ne']
  constructor <;> intro H <;> linarith only [H]

private theorem convert_measurements {η : Mollifier} {ψ : MatrixBump} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {d v u a s n K c₀ c₁ δ : ℝ} {ν : Measure ℝ}
    (hu : 0 < u) (ha : 0 < a) (hs : 0 < s) (hn : 0 < n)
    (hA : a = linearDirectionalEnergy ν η ψ d l 1)
    {q z : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hqeq : q = energyPairing ν η d v μ P ξ (directionalHeightTest η ψ d l 0)
      (directionalHeightTest η ψ d l 0) / u * a⁻¹)
    (hzeq : z = directionalSkew ν η ψ d v μ P ξ / u^2 * s⁻¹)
    (hQ : |q - 1| ≤ K * u)
    (hNΛ : |n - 1| + |z / q^2 - 1| ≤ K * u)
    (hG : |n^3 * q^3 / z^2 - 1 - c₀ * u - c₁ * u^2| ≤ K * u * δ) :
    let g := directionalCoupling ν η ψ d v μ P ξ s n
    0 < g ∧ |directionalNoise ν η ψ d v μ P ξ - u| ≤ K * u^2 ∧
      |n - 1| + |directionalNonlinearity ν η ψ d v μ P ξ s - 1| ≤ K * u ∧
      |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤ K * δ := by
  intro g
  have heqQ : directionalNoise ν η ψ d v μ P ξ = u * q := by
    unfold directionalNoise
    rw [hqeq, ← hA]
    field_simp [hu.ne', ha.ne']
  have heqΛ : directionalNonlinearity ν η ψ d v μ P ξ s = z / q^2 := by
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

/-- Draft-4 Prop 7.5 at every law ν on (0, τ], τ ≤ 1 (paper 1 Prop 7.5 at ν = δ_τ, up to 2π). -/
public theorem weakDirectionalMeasurements : WeakDirectionalMeasurements.Stmt := by
  intro η ψ τ ν c C s hτ hτ₁ hν hc _ hs
  obtain ⟨u₁, θ, J, hu₁, hθ, hJ, hrest⟩ := matrixEntriesExpansion η ψ 2
  obtain ⟨a, aLim, ha, herror⟩ := hrest ν (IsObservationLaw.mono hν hτ₁)
  obtain ⟨r, θ', K, c₀, c₁, hr, hθ', hK, hU⟩ := uniform_estimates η ψ hν hτ₁ hJ hc hθ a aLim ha
  refine ⟨min u₁ r, θ', K, c₀, c₁, lt_min hu₁ hr, hθ', hK.le, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u
  let Φ := directionalHeightTest η ψ d l 0
  have hu : 0 < u := hw.coupling_pos
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
  have hw' : WeakCoupling η u₁ d v :=
    {hw with coupling_le := hw.coupling_le.trans (min_le_left _ _)}
  obtain ⟨hsn, hslo, _⟩ := hs Ω P l ξ hξ hl hlt d hd
  obtain ⟨ha₀, ha₁, ha₂⟩ := leading_entries hν hu₁ hJ.le hl hlt hξ hd hsn (fun i => a i d l)
    (fun v hv μ hμ => herror Ω P l ξ hξ hl hlt d v hv μ hμ)
  let p : EntrySampleAt ν η ψ J c a :=
    ⟨d, l, hd, hl, hlt, u,
      ![energyPairing ν η d v μ P ξ Φ Φ / u, variance Φ μ / u,
        directionalSkew ν η ψ d v μ P ξ / u^2],
      herror Ω P l ξ hξ hl hlt d v hw' μ hμ,
      by rw [ha₀, linearEnergyAt_eq_deficit ν, div_one],
      ha₁, ha₂ ▸ hslo⟩
  obtain ⟨ha, hb, hspos, hq, hy, hz, hR, hQ, hG⟩ :=
    hU p hu (hw.coupling_le.trans (min_le_right _ _))
  have hspos' : 0 < s d l := ha₂ ▸ hspos
  have evar : 0 < variance Φ μ := by
    change 0 < variance Φ μ / u * (a 1 d l 0)⁻¹ at hy
    exact (div_pos_iff_of_pos_right hu).mp (pos_of_mul_pos_left hy (inv_nonneg.mpr hb.le))
  have he (n : ℝ) := rate_equivalence (η := η) (ψ := ψ) (P := P) (ξ := ξ) (μ := μ)
    (v := v) hu ha hb (by rw [ha₀, linearEnergyAt_eq_deficit ν, div_one]) ha₁ n
  refine ⟨evar, ?_, ?_⟩
  · obtain ⟨n, hn, huniq⟩ := hR
    exact ⟨n, (he n).mpr hn, fun m hm => huniq m ((he m).mp hm)⟩
  · intro n hn
    obtain ⟨hNΛ, hInv⟩ := hG n ((he n).mp hn)
    exact convert_measurements hu ha hspos' hn.1 ha₀ hq hz rfl
      (by rw [← ha₂]; rfl) hQ hNΛ hInv

end KPZ.Observation
