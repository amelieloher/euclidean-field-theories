module

public import SigmaModel.Proofs.Obs.EnergyLower.Local
public import SigmaModel.Proofs.Obs.EnergyLower.Scales

/-!
# EnergyLower

Energy near large differences, L1253–L1297 and L6861–L6865.
The constant for the gain precedes the choice of the side and the block threshold.
-/

public section

namespace SigmaModel

open ObsEnergyLower EnergyLowerAt in
theorem EnergyLower.proof : EnergyLower.Stmt := by
  classical
  intro A F c₀ c b d R n hd hdlt hc₀ hc hb hR
  have hc₀pos : 0 < c₀ := by linarith
  have hsqrt : (1 : ℝ) ≤ √2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  have hRpos : 0 < R := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le hn
    linarith
  have hrate : 2 / R ≤ c := (div_le_iff₀ hRpos).mpr (by linarith)
  let B := max 1 (Real.exp c * b)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : Real.exp c * b ≤ B := le_max_right _ _
  have hB₀ : 0 ≤ B := by linarith
  let K := 8 * B * Real.exp (2 / R)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, hC, hmean⟩ := sampled_mean_bound A
  obtain ⟨Cmask, hCmask, hmask⟩ := edge_exp_budget (1 / R) (by positivity)
  obtain ⟨J, hJ, hdist⟩ := TorusSiteDist.proof
  let N := 72 * J
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let t := min (c₀ / 128) (d / 4)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht₁ : t ≤ min (c₀ / 128) (d / 4) := le_rfl
  have ht₂ : t ≤ 1 / 2 := by
    have h := min_le_left (c₀ / 128) (d / 4)
    dsimp [t]
    linarith
  have ht₃ : t ≤ c₀ / 2 - d := by
    have h := min_le_left (c₀ / 128) (d / 4)
    dsimp [t]
    linarith
  obtain ⟨ℓ₀, hℓ₀, hsides⟩ := side_constants (B := B) (K := K) (C := C)
    (Cmask := Cmask) hc₀pos hd
  refine ⟨t / 2, ℓ₀, by positivity, fun ℓ hℓ => ?_⟩
  have hℓpos : 0 < ℓ := by omega
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓpos
  obtain ⟨ha, had, hloss⟩ := hsides ℓ hℓ
  let D : ℝ := 4 * B * ((ℓ : ℝ) + 1)
  have hD : 1 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hB₀ hℓ'.le]
  let E : ℝ := K * N * ((16 * D ^ 2 + 8 * D ^ 3) + 512 * B * (ℓ : ℝ) ^ 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨B * K + 1, by positivity, fun W hW => ?_⟩
  obtain ⟨θ, hθ, hscale⟩ := scale_constants hc hRpos ht hE ℓ hℓpos
  refine ⟨θ, hθ, ?_⟩
  intro O g κ C₀ ε ε' hreg hside G G' _ _ _ _ T T' M u u' hcoarse _hLong
    hu hu' hu'' hM huM htail hlog clip q V mh m hdir hmark
  obtain ⟨hMside, hradius, herr⟩ := hscale M u hu hM huM htail hlog
  subst ℓ
  let X : Data G G' n := ⟨g, T, T', O, c₀, d, R, u, u', W, M, clip, q, V, mh, m⟩
  have hv : Valid X A :=
    ⟨hreg.grid, hcoarse, hc₀pos, hc₀.le, hd, hdlt, hRpos, hu, hu', hu'',
      hMside, hradius, hdir, hmark⟩
  have hbudget : GainBudget B K C Cmask t X :=
    ⟨ht.le, ht₁, ht₂, ht₃, ha, had, hW, hloss⟩
  let τ := Real.exp (-(c / g.side) * cutRange M)
  have hτ : 0 ≤ τ := Real.exp_nonneg _
  have hbounds : Bounds X c B D τ :=
    step_bounds X hreg hcoarse hc hb hB hB' le_rfl
  have hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u :=
    local_zeta hv hbounds hc.le hrate hB
  exact local_energy hv hbounds hbudget hc.le hB hD hτ hK.le hC.le hz
    (local_mean_bound hv hmean) (hmask G T X.fine)
    (coarse_count hv hJ.le (hdist G T)) herr

end SigmaModel
