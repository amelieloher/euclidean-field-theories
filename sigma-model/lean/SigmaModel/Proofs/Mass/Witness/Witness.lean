module

public import SigmaModel.Proofs.Mass.Witness.Scale
public import SigmaModel.Proofs.Mass.Witness.Torus
public import SigmaModel.Proofs.Mass.Witness.Limit
public import SigmaModel.Proofs.Mass.Witness.Placement

/-! MassPlaneAngleWitness, L6625–L6631. -/

public section

open Filter MeasureTheory ProbabilityTheory SigmaModel.FormCalc
open scoped Topology

namespace SigmaModel

open MassPlaneWitness

theorem MassPlaneAngleWitness.proof : MassPlaneAngleWitness.Stmt := by
  intro hangles hnormalizer hfull hspatial n hn
  obtain ⟨ρ, hρ⟩ := hnormalizer.1
  obtain ⟨L₀, hL₀, hangle⟩ := hangles n hn ρ hρ
  let L := 2 ^ L₀
  have hL : L₀ ≤ L := (Nat.lt_two_pow_self (n := L₀)).le
  have hL2 : 2 ≤ L := hL₀.trans hL
  let : NeZero L := ⟨by omega⟩
  have hdyadic : IsDyadic L := ⟨L₀, rfl⟩
  obtain ⟨H, hH, hangle⟩ := hangle L hL hdyadic
  obtain ⟨smoothing, _, hangle⟩ := hangle H le_rfl
  obtain ⟨C, η, h, hC, hη, hh, hangle⟩ :=
    hangle 1 le_rfl 1 0 zero_lt_one le_rfl
  obtain ⟨B₀, _, hangle⟩ := hangle h le_rfl
  obtain ⟨d, β₀, hd, hβ₀, hgrid⟩ := grid_choice hn hL2 (B₀ := B₀) hH
  refine ⟨d, η, max η (2 * C ^ 2), β₀, hd, hη, le_max_left _ _, hβ₀, ?_⟩
  intro β hβ μ hμ
  obtain ⟨B, j, hBgrid, hB₀, hℓ⟩ := hgrid β hβ
  let ℓ := L ^ j
  have hℓpos : 1 ≤ ℓ := Nat.one_le_pow _ _ (by omega)
  have hβpos : 0 < β := by linarith [hBgrid.1]
  obtain ⟨R, hR, hRfull, hlim⟩ :=
    (hfull n (by omega) L hdyadic H 1 ⟨0, rfl⟩ β μ).mp hμ
  let y := mobDirection (n := n) (L := L) ρ smoothing B j
  let α := Real.sqrt (B j / h)
  have hdata : ∀ᶠ k in atTop,
      let U := rawTest (R := R k + 3) y α (L ^ h) 0
      let V := rawTest (R := R k + 3) y α (L ^ h) (2 * ℓ)
      let ν := torusLaw β (R k + 3) (R k + 3) n
      Continuous U ∧ Continuous V ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, U (rotConfig g q) = U q) ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, V (rotConfig g q) = V q) ∧
      η ≤ covariance U V ν ∧ variance U ν ≤ C ^ 2 ∧ variance V ν ≤ (2 * C) ^ 2 := by
    filter_upwards [hR.tendsto_atTop.eventually_ge_atTop ⌈rBeta n β⌉₊] with k hk
    have hr : rBeta n β ≤ ((R k + 3 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈rBeta n β⌉₊ ≤ R k + 3 by omega))
    have ha : MassAdmittedSide n L 1 H 1 0 β (R k + 3) :=
      ⟨by omega, by simpa using hr, Or.inl (hRfull k).2⟩
    have ht := hangle β B j (R k + 3) hBgrid hB₀ ha 0
    exact torus_data (by omega) ρ smoothing β B j h hC hh
      ⟨ht.1, ht.2 0 le_rfl (by positivity)⟩
  obtain ⟨hU, hV, hiU, hcov, hvarU, hvarV⟩ := limit_data hR hlim hdata
  have hs : MeasurePreserving (fun (q : Config (Site 0 0) n) (x : Site 0 0) =>
      q (x.2 - (ℓ : ZMod 0), x.1)) μ.1 μ.1 := by
    simpa [sqMap, sub_eq_add_neg, add_comm] using
      hspatial n (by omega) β μ hμ (-(ℓ : ZMod 0), 0) (true, false, false)
  obtain ⟨F, G, hF, hG, hFI, hGI, hcov', hvarF, hvarG⟩ :=
    place_tests hU hV hiU hs
  refine ⟨ℓ, F, G, hℓpos, hℓ, hF, hG, hFI, hGI, hcov' ▸ hcov, ?_⟩
  rw [hvarF, hvarG]
  calc
    _ ≤ Real.sqrt (C ^ 2 * (2 * C) ^ 2) := Real.sqrt_le_sqrt
      (mul_le_mul hvarU hvarV (variance_nonneg _ _) (sq_nonneg C))
    _ = 2 * C ^ 2 := by rw [← mul_pow, Real.sqrt_sq (by positivity)]; ring
    _ ≤ max η (2 * C ^ 2) := le_max_right _ _

end SigmaModel
