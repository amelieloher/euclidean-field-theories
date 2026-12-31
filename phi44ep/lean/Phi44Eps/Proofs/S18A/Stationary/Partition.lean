module

public import Phi44Eps.Proofs.S18A.Stationary.Window
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Topology.PartitionOfUnity

/-!
# Finitely many points of space, and the partition of unity

Paper `paper/phi44eps.tex`, lines 7799–7806 (Step 4): there the fields are compared on a compact set and outside of it. Here a field on the torus is replaced by its interpolation between finitely many sites `r u(z)`. The functions `β z` have
their supports in small balls around the points `u z`, their sum is at most `1`, and it is `1` in a large ball (`exists_partition`). On the torus the sites that belong to `x` are close to `x` (`Cells.near`).
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- A partition of unity: supports in balls of radius `τ`, sum `1` in the ball of radius `T`. -/
structure Cells {Z : Type} [Fintype Z] (τ T : ℝ) (u : Z → Space) (β : Z → Space → ℝ) : Prop where
  cc : ∀ z, IsCc (β z)
  nonneg : ∀ z v, 0 ≤ β z v
  sum_le : ∀ v, ∑ z, β z v ≤ 1
  sum_eq : ∀ v, ‖v‖ ≤ T → ∑ z, β z v = 1
  close : ∀ z v, β z v ≠ 0 → ‖v - u z‖ ≤ τ

theorem exists_partition {τ : ℝ} (hτ : 0 < τ) (T : ℝ) : ∃ (m : ℕ) (u : Fin m → Space) (β : Fin m → Space → ℝ), Cells τ T u β := by
  have hK : IsCompact (Metric.closedBall (0 : Space) T) := isCompact_closedBall _ _
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun u => Metric.ball u (τ / 2)) fun u _ => Metric.ball_mem_nhds u (half_pos hτ)
  let e := s.equivFin.symm
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_continuous_sum_one_of_isOpen_isCompact (s := fun i : Fin s.card => Metric.ball (e i : Space) (τ / 2)) (fun i => Metric.isOpen_ball) hK fun v hv => by
    obtain ⟨u, hu, hv⟩ := Set.mem_iUnion₂.1 (hs hv)
    exact Set.mem_iUnion.2 ⟨e.symm ⟨u, hu⟩, by simpa using hv⟩
  -- the sum is at most one after division by its maximum with one
  let g : Space → ℝ := fun v => max 1 (∑ i, f i v)
  have hg (v : Space) : 1 ≤ g v := le_max_left _ _
  have hgc : Continuous g := continuous_const.max (continuous_finsetSum _ fun i _ => (f i).continuous)
  refine ⟨s.card, fun i => e i, fun i v => f i v / g v, fun i => ⟨(f i).continuous.div hgc fun v => (one_pos.trans_le (hg v)).ne', ?_⟩, fun i v => div_nonneg (h3 i v).1 (zero_le_one.trans (hg v)), fun v => ?_, fun v hv => ?_, fun i v hv => ?_⟩
  · simp only [div_eq_mul_inv]
    exact HasCompactSupport.mul_right (h4 i)
  · rw [← sum_div, div_le_one (one_pos.trans_le (hg v))]
    exact le_max_right _ _
  · have h5 : ∑ i, f i v = 1 := by simpa using h2 (mem_closedBall_zero_iff.2 hv)
    rw [← sum_div, h5]
    simp only [g, h5, max_self, div_one]
  · have h5 : f i v ≠ 0 := fun h => hv (by rw [h, zero_div])
    have h6 := h1 i (subset_tsupport _ h5)
    rw [Metric.mem_ball, dist_eq_norm] at h6
    linarith only [h6, hτ]

namespace Cells

variable {Z : Type} [Fintype Z] {τ T : ℝ} {u : Z → Space} {β : Z → Space → ℝ}

/-- The functions on the torus. -/
@[expose] noncomputable def _root_.Phi44Eps.Proofs.FrozenLimit.cell (β : Z → Space → ℝ) (r : ℝ) (n : ℕ+) (x : TorusSite n) (z : Z) : ℝ := β z (scaledSite r (torusRep x))

/-- The weight at the length `r`. -/
@[expose] noncomputable def _root_.Phi44Eps.Proofs.FrozenLimit.weightAt (r : ℝ) (n : ℕ+) (x : TorusSite n) : ℝ := 1 + torusNorm x / r

theorem _root_.Phi44Eps.Proofs.FrozenLimit.norm_scaledSite {r : ℝ} (hr : 0 < r) (w : Site) : ‖scaledSite r w‖ = siteNorm w / r := by
  rw [scaledSite, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), siteNorm, inv_mul_eq_div]

/-- The sites that belong to `x` are close to `x`. -/
theorem near (h : Cells τ T u β) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (hr' : 2 / τ ≤ r) (n : ℕ+) (x : TorusSite n) (z : Z) (hz : cell β r n x z ≠ 0) : torusNorm (x - spot u r n z) ≤ 2 * τ * r := by
  have h1 := h.close z _ hz
  have h2 := norm_scaledSite_grid_sub_le hr (u z)
  have h3 : 2 / r ≤ τ := by
    rw [div_le_iff₀ hr]
    rwa [div_le_iff₀ hτ, mul_comm] at hr'
  have h4 : ‖scaledSite r (torusRep x - grid r (u z))‖ ≤ 2 * τ := by
    rw [scaledSite_sub]
    calc _ ≤ ‖scaledSite r (torusRep x) - u z‖ + ‖u z - scaledSite r (grid r (u z))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ τ + 2 / r := add_le_add h1 (by rwa [norm_sub_rev])
      _ ≤ _ := by linarith only [h3]
  rw [norm_scaledSite hr, div_le_iff₀ hr] at h4
  have e : x - spot u r n z = torusProj n (torusRep x - grid r (u z)) := by rw [FiniteSet.torusProj_sub, torusProj_rep, spot]
  rw [e]
  exact (FiniteSet.torusNorm_torusProj_le _).trans h4

theorem one_le_weightAt {r : ℝ} (hr : 0 < r) (n : ℕ+) (x : TorusSite n) : 1 ≤ weightAt r n x := le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg x) hr.le)

/-- The weights at two sites. -/
theorem weightAt_le {r : ℝ} (hr : 0 < r) (n : ℕ+) (x y : TorusSite n) : weightAt r n y ≤ weightAt r n x * (1 + torusNorm (y - x) / r) := by
  have h1 := FiniteSet.torusNorm_add_le x (y - x)
  rw [add_sub_cancel] at h1
  have hx := FiniteSet.torusNorm_nonneg x
  have hy := FiniteSet.torusNorm_nonneg (y - x)
  have h2 : torusNorm y / r ≤ torusNorm x / r + torusNorm (y - x) / r := by rw [← add_div]; exact div_le_div_of_nonneg_right h1 hr.le
  have h3 : 0 ≤ torusNorm x / r * (torusNorm (y - x) / r) := by positivity
  rw [weightAt, weightAt]
  linarith only [h2, h3]

/-- The interpolation keeps the weight. -/
theorem sum_weightAt_le (h : Cells τ T u β) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (hr' : 2 / τ ≤ r) (n : ℕ+) (x : TorusSite n) : ∑ z, cell β r n x z * weightAt r n (spot u r n z) ≤ (1 + 2 * τ) * weightAt r n x := by
  have hx := one_le_weightAt hr n x
  calc ∑ z, cell β r n x z * weightAt r n (spot u r n z) ≤ ∑ z, cell β r n x z * ((1 + 2 * τ) * weightAt r n x) := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : cell β r n x z = 0
        · rw [hz, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (h.nonneg z _)
          refine (weightAt_le hr n x _).trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hx])
          rw [← neg_sub, ObsSize.torusNorm_neg]
          exact add_le_add le_rfl ((div_le_iff₀ hr).2 (h.near hτ hr hr' n x z hz))
    _ = (∑ z, cell β r n x z) * ((1 + 2 * τ) * weightAt r n x) := (sum_mul _ _ _).symm
    _ ≤ 1 * ((1 + 2 * τ) * weightAt r n x) := mul_le_mul_of_nonneg_right (h.sum_le _) (by positivity)
    _ = _ := one_mul _

/-- A site in the ball, or a site with a large weight. -/
theorem sum_eq_or (h : Cells τ T u β) {r : ℝ} (hr : 0 < r) (n : ℕ+) (x : TorusSite n) : ∑ z, cell β r n x z = 1 ∨ T ≤ weightAt r n x := by
  rcases le_total ‖scaledSite r (torusRep x)‖ T with h1 | h1
  · exact .inl (h.sum_eq _ h1)
  · rw [norm_scaledSite hr] at h1
    exact .inr (h1.trans (le_add_of_nonneg_left zero_le_one))

/-- The function on `ℝ³` that belongs to the values `κ`. -/
@[expose] noncomputable def _root_.Phi44Eps.Proofs.FrozenLimit.blend (β : Z → Space → ℝ) (κ : Z → ℝ) : Space → ℝ := fun v => ∑ z, β z v * κ z

theorem isCc_blend (h : Cells τ T u β) (κ : Z → ℝ) : IsCc (blend β κ) := by
  refine ⟨continuous_finsetSum _ fun z _ => (h.cc z).1.mul continuous_const, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun z => (h.cc z).2) fun v hv => ?_
  obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero hv
  exact Set.mem_iUnion.2 ⟨z, subset_tsupport _ (left_ne_zero_of_mul hz)⟩

/-- The field with the values `κ` is a source of compact support. -/
theorem _root_.Phi44Eps.Proofs.FrozenLimit.fill_cell {ε r : ℝ} (hr : 0 < r) (n : ℕ+) (κ : Z → ℝ) : fill (cell β r n) (rho ε r) κ = src ε r n (blend β κ) := by
  funext x
  rw [src_eq hr]
  rfl

/-- The values of `β` at the points of the torus converge. -/
theorem tendsto_cell_spot (h : Cells τ T u β) (ε : ℝ) (z z' : Z) : Tendsto (fun i : Data => cell β i.2.1 i.2.2.2 (spot u i.2.1 i.2.2.2 z) z') (crit ε) (𝓝 (β z' (u z))) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hg : Tendsto (fun r => scaledSite r (grid r (u z))) atTop (𝓝 (u z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun r hr => norm_scaledSite_grid_sub_le hr (u z)) ?_
    exact tendsto_const_nhds.div_atTop tendsto_id
  have h1 := Metric.tendsto_nhds.1 (((h.cc z').1.tendsto _).comp hg) η hη
  refine eventually_crit_of_side (P := fun r n => dist (cell β r n (spot u r n z) z') (β z' (u z)) < η) ?_
  filter_upwards [h1] with r h1
  filter_upwards [CorrelationLimit.eventually_cube {grid r (u z)}] with n hn
  have h2 : torusRep (torusProj n (grid r (u z))) = grid r (u z) := hn _ (mem_singleton_self _)
  rw [cell, spot, h2]
  exact h1

end Cells

end Phi44Eps.Proofs.FrozenLimit
