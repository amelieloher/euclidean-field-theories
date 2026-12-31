module

public import Phi44Eps.Proofs.S18A.Stationary.Approx
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The correlations of the recursion converge

Paper `paper/phi44eps.tex`, line 7812 (the end of Step 4). Along `crit ε` the values of the field at finitely many sites, the drift at these sites and the observable of an interpolated field converge; so the correlations of the
interpolated recursion converge (`exists_tendsto_corr`). By `exists_corr_sub_le` the correlations of the block converge as well (`exists_tendsto_block`), and the limit is that along `crit ε`, so it is the same for all couplings.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

variable {ε ℓ A C : ℝ}

/-- The functionals `W_{rℓ}` converge at sources of compact support. -/
@[expose] def Limits (ε ℓ : ℝ) : Prop :=
  ∀ q : Space → ℝ, IsCc q → ∃ w : ℝ, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (src ε i.2.1 i.2.2.2 q)) (crit ε) (𝓝 w)

theorem Corr.rows_one {i : Data} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) : Rows ε 1 C i := by
  refine ⟨h.far.param, h.far.one_le, fun x => ?_⟩
  rw [mul_one]
  exact (sum_le_sum fun z _ => le_mul_of_one_le_right (h.pair_nonneg hε x z) (le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg _) h.pos.le))).trans (h.row x)

/-- The pairings with the mean `m_r` converge. -/
private theorem tendsto_pair_mean (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) (hc : ∀ᶠ i in crit ε, Corr ε ℓ C i) (hW : Limits ε 1) {a : (i : Data) → TorusField i.2.2.2} (ha : Approximable ε a) {k : Space → ℝ} (hk : IsCc k) :
    ∃ w, Tendsto (fun i : Data => ∑ x, a i x * mean ε i (src ε i.2.1 i.2.2.2 k) x) (crit ε) (𝓝 w) := by
  obtain ⟨w, hw⟩ := exists_tendsto_mean hε le_rfl hC (hc.mono fun i h => h.rows_one hε) hW ha hk
  refine ⟨w, hw.congr fun i => ?_⟩
  rw [pairMean, mul_one]
  rfl

variable {Z : Type} [Fintype Z] {τ T : ℝ} {u : Z → Space} {β : Z → Space → ℝ}

/-- The map of the recursion in the coordinates converges. -/
private theorem tendsto_coordMap (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hc : ∀ᶠ i in crit ε, Corr ε ℓ C i) (hW : Limits ε 1) (hβ : Cells τ T u β) (σ : ℝ) (κ : Z → ℝ) :
    ∃ a, Tendsto (fun i : Data => coordMap (drift ε ℓ i) σ (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) κ) (crit ε) (𝓝 a) := by
  classical
  have h1 (z : Z) := tendsto_pair_mean hε hC hc hW (approximable_pull hε hℓ u (Pi.single z 1)) (hβ.isCc_blend κ)
  choose w hw using h1
  refine ⟨fun z => Real.exp (-σ) * ∑ z', β z' (u z) * κ z' + (1 - Real.exp (-σ)) * w z, tendsto_pi_nhds.2 fun z => ?_⟩
  have h2 := (tendsto_finsetSum univ fun z' _ => (hβ.tendsto_cell_spot ε z z').mul_const (κ z')).const_mul (Real.exp (-σ))
  refine (h2.add ((hw z).const_mul (1 - Real.exp (-σ)))).congr' ?_
  filter_upwards [eventually_crit_of_length (eventually_gt_atTop 0)] with i hr
  have hρ := (rho_pos ε hr).ne'
  rw [coordMap, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  · rw [look, fill, mul_inv_cancel_left₀ hρ]
  · rw [fill_cell hr, look, drift_apply, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e : pull (blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ)) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) (Pi.single z 1) x = rho ε i.2.1 * win ε ℓ i (spot u i.2.1 i.2.2.2 z) x := by
      rw [pull, sum_eq_single z (fun z' _ hz => by rw [Pi.single_eq_of_ne hz, zero_mul]) fun hz => absurd (mem_univ z) hz, Pi.single_eq_same, one_mul]
      rfl
    rw [e, mul_assoc]

/-- The observable of an interpolated field converges. -/
private theorem tendsto_coord_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hc : ∀ᶠ i in crit ε, Corr ε ℓ C i) (hW : Limits ε 1) (hβ : Cells τ T u β) (σ : ℝ) (κ : Z → ℝ) :
    ∃ a, Tendsto (fun i : Data => coord (drift ε ℓ i) (win ε ℓ i) σ (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) (obs ε ℓ i) 0 κ) (crit ε) (𝓝 a) := by
  obtain ⟨w, hw⟩ := tendsto_pair_mean hε hC hc hW (approximable_wave ε hℓ) (hβ.isCc_blend κ)
  refine ⟨w, hw.congr' ?_⟩
  filter_upwards [eventually_crit_of_length (eventually_gt_atTop 0)] with i hr
  rw [coord_zero, fill_cell hr, obs_eq]

/-! ### The recursion in the coordinates -/

/-- The map of the recursion in the coordinates. -/
private noncomputable def maps (ε ℓ σ : ℝ) (u : Z → Space) (β : Z → Space → ℝ) (i : Data) : (Z → ℝ) → Z → ℝ := coordMap (drift ε ℓ i) σ (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) (rho ε i.2.1)

/-- The functions of the recursion in the coordinates. -/
private noncomputable def funs (ε ℓ σ : ℝ) (u : Z → Space) (β : Z → Space → ℝ) (i : Data) : ℕ → (Z → ℝ) → ℝ :=
  coord (drift ε ℓ i) (win ε ℓ i) σ (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) (obs ε ℓ i)

private theorem continuous_funs (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hA : 0 ≤ A) (hC : 0 ≤ C) {i : Data} (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (hτ : 0 < τ) (hβ : Cells τ T u β) (hr : 2 / τ ≤ i.2.1) {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) :
    Continuous (funs ε ℓ σ u β i m) := by
  obtain ⟨w, hw, -⟩ := h.exists_hasWeight_obs hε hC hK
  have hω (x : TorusSite i.2.2.2) : 0 ≤ weightAt i.2.1 i.2.2.2 x := zero_le_one.trans (Cells.one_le_weightAt h.pos _ x)
  have hb (x : TorusSite i.2.2.2) (z : Z) : 0 ≤ cell β i.2.1 i.2.2.2 x z := hβ.nonneg z _
  have hr1 := h.sum_driftKernel_le hε hC hK
  have hr2 := hβ.sum_weightAt_le hτ h.pos hr i.2.2.2
  have hd := h.drift_sub_le hε
  have hn (x : TorusSite i.2.2.2) := h.resp_nonneg hε (win ε ℓ i x)
  exact continuous_coord (σ := σ) hn hω (mul_nonneg hA hC) hσ hr1 hd (fun hF => hasWeight_interpolate hb hr2 hF) hw m

private theorem maps_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hA : 0 ≤ A) (hC : 0 ≤ C) {i : Data} (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (hβ : Cells τ T u β) {σ : ℝ} (hσ : 0 ≤ σ) (x y : Z → ℝ) :
    ‖maps ε ℓ σ u β i x - maps ε ℓ σ u β i y‖ ≤ (1 + A * C) * ‖x - y‖ := by
  have hb (x : TorusSite i.2.2.2) (z : Z) : 0 ≤ cell β i.2.1 i.2.2.2 x z := hβ.nonneg z _
  have hb1 (x : TorusSite i.2.2.2) : ∑ z, cell β i.2.1 i.2.2.2 x z ≤ 1 := hβ.sum_le _
  have hr1 := h.sum_driftKernel_le' hε hC hK
  have hd := h.drift_sub_le hε
  have hn (x : TorusSite i.2.2.2) := h.resp_nonneg hε (win ε ℓ i x)
  exact norm_coordMap_sub_le hb hb1 (rho_pos ε h.pos) hσ hn (mul_nonneg hA hC) hr1 hd x y

private theorem funs_zero_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) {i : Data} (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (hβ : Cells τ T u β) {σ : ℝ} (x y : Z → ℝ) :
    |funs ε ℓ σ u β i 0 x - funs ε ℓ σ u β i 0 y| ≤ (1 + A * C) * ‖x - y‖ := by
  obtain ⟨w, hw, hw'⟩ := h.exists_hasWeight_obs hε hC hK
  have hb (x : TorusSite i.2.2.2) (z : Z) : 0 ≤ cell β i.2.1 i.2.2.2 x z := hβ.nonneg z _
  have hb1 (x : TorusSite i.2.2.2) : ∑ z, cell β i.2.1 i.2.2.2 x z ≤ 1 := hβ.sum_le _
  have h1 : ∑ x, w x ≤ (1 + A * C) * rho ε i.2.1 := by
    refine (sum_le_sum fun x _ => le_mul_of_one_le_right (hw.nonneg x) (Cells.one_le_weightAt h.pos _ x)).trans (hw'.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rho_pos ε h.pos).le
  exact abs_coord_zero_sub_le hb hb1 (rho_pos ε h.pos) hw h1 x y

/-- The correlations of the interpolated recursion converge. -/
private theorem tendsto_interp (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : ∀ᶠ i in crit ε, Corr ε ℓ C i) (hK : ∀ᶠ i in crit ε, Ker ε ℓ A i) (hW : Limits ε 1) (hWℓ : Limits ε ℓ)
    (hβ : Cells τ T u β) {σ : ℝ} (hσ : 0 ≤ σ) (hcont : ∀ᶠ i in crit ε, ∀ m, Continuous (funs ε ℓ σ u β i m)) (j : ℕ) :
    ∃ a, Tendsto (fun i : Data => ∫ κ, funs ε ℓ σ u β i 0 κ * funs ε ℓ σ u β i j κ ∂(obsLaw ε ℓ i).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1))) (crit ε) (𝓝 a) := by
  have h1 : (1 : ℝ) - Real.exp (-2 * σ) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hL : 0 ≤ 1 + A * C := by positivity
  have e1 : LaplaceConverges (crit ε) fun i => (obsLaw ε ℓ i).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1)) := laplaceConverges_block hε hℓ hC (hc.mono fun i h => h.far) hWℓ u
  have e2 : LaplaceConverges (crit ε) fun i => (centredGaussian (win ε ℓ i)).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1)) := laplaceConverges_noise hε hℓ u
  have e3 : ∀ᶠ i in crit ε, ∀ x y, ‖maps ε ℓ σ u β i x - maps ε ℓ σ u β i y‖ ≤ (1 + A * C) * ‖x - y‖ := (hc.and hK).mono fun i h => maps_sub_le hε hA hC h.1 h.2 hβ hσ
  have e4 : ∀ᶠ i in crit ε, ∀ x y, |funs ε ℓ σ u β i 0 x - funs ε ℓ σ u β i 0 y| ≤ (1 + A * C) * ‖x - y‖ := (hc.and hK).mono fun i h => funs_zero_sub_le hε hC h.1 h.2 hβ
  have e5 : ∀ᶠ i in crit ε, ∀ m x, funs ε ℓ σ u β i (m + 1) x = ∫ y, funs ε ℓ σ u β i m (maps ε ℓ σ u β i x + √(1 - Real.exp (-2 * σ)) • y) ∂(centredGaussian (win ε ℓ i)).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1)) :=
    (hc.and hcont).mono fun i h m x => coord_succ (rho_pos ε h.1.pos).ne' h.2 m x
  have e6 := tendsto_coordMap (u := u) hε hℓ hC hc hW hβ σ
  have e7 := tendsto_coord_zero (u := u) hε hℓ hC hc hW hβ σ
  exact exists_tendsto_corr e1 e2 (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 h1) hL e3 e6 e4 e7 e5 j

/-- **The correlations of the block converge** along `crit ε`. -/
theorem exists_tendsto_block (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hc : ∀ᶠ i in crit ε, Corr ε ℓ C i) (hW : Limits ε 1) (hWℓ : Limits ε ℓ) {σ : ℝ} (hσ : 0 ≤ σ) (j : ℕ) :
    ∃ a, Tendsto (fun i : Data => ∫ h, obs ε ℓ i h * (step (drift ε ℓ i) (win ε ℓ i) σ)^[j] (obs ε ℓ i) h ∂obsLaw ε ℓ i) (crit ε) (𝓝 a) := by
  obtain ⟨A, hA, hK⟩ := exists_ker hε hℓ
  obtain ⟨Q, hQ, H⟩ := exists_corr_sub_le hε hℓ hA.le hC hσ j
  refine exists_tendsto_of_approx fun η hη => ?_
  obtain ⟨κ, hκ, hκ1, hκη⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ Q * κ ≤ η := by
    refine ⟨min 1 (η / (Q + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hη]
  obtain ⟨δ, hδ, hS⟩ := exists_shift hε hℓ (show 0 < κ ^ 2 / (C + 2) by positivity)
  have hτ : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  obtain ⟨m, u, β, hβ⟩ := exists_partition hτ (2 / κ)
  have hcont : ∀ᶠ i in crit ε, ∀ m, Continuous (funs ε ℓ σ u β i m) := by
    filter_upwards [hc, hK, eventually_crit_of_length (eventually_ge_atTop (2 / min 1 (δ / 2)))] with i h hK hr m
    exact continuous_funs hε hA.le hC h hK hτ hβ hr hσ m
  refine ⟨_, tendsto_interp hε hℓ hA.le hC hc hK hW hWℓ hβ hσ hcont j, ?_⟩
  filter_upwards [hc, hK, hS, hcont, eventually_crit_of_length (eventually_ge_atTop (2 / min 1 (δ / 2)))] with i h hK hS hU hr
  have e := integral_coord (S := win ε ℓ i) (F := obs ε ℓ i) (rho_pos ε h.pos).ne' hU (obsLaw ε ℓ i) j
  have h1 := H i κ δ _ (Fin m) u β hκ hκ1 hτ (min_le_left _ _) ?_ h hK hS hβ hr
  · rw [e] at h1
    exact h1.trans hκη
  linarith only [min_le_right 1 (δ / 2)]

end Phi44Eps.Proofs.FrozenLimit
