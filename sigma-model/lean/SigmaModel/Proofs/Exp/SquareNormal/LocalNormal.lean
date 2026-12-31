module

public import SigmaModel.Proofs.Exp.SquareNormal.Rows
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Normalised means and affine coordinates (L1365–L1368, L1374)

The mean is a convex combination of the physical spins. The fixed-site cutoff is
locally constant at a site that contributes to a selected affine row.
-/

public section

namespace SigmaModel.SquareNormal

open Filter
open scoped Topology Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

private theorem weight_sum {A : ℕ → ℝ} (hg : X.g.IsRegular A) :
    ∑ k ∈ X.g.block, X.g.weight k = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div]
  exact div_self hg.mass_pos.ne'

private theorem mean_chord {A : ℕ → ℝ} (hg : X.g.IsRegular A) (e : Sph n)
    (Q : Config G n) (o : G') {d : ℝ}
    (h : ∀ k ∈ X.g.block, ‖(Q (X.T.siteOf X.g X.T' o k) : Amb n) - e‖ ≤ d) :
    ‖X.g.mean (fun k => (Q (X.T.siteOf X.g X.T' o k) : Amb n)) - e‖ ≤ d := by
  have he : X.g.mean (fun k => (Q (X.T.siteOf X.g X.T' o k) : Amb n)) - e =
      ∑ k ∈ X.g.block, X.g.weight k • ((Q (X.T.siteOf X.g X.T' o k) : Amb n) - e) := by
    rw [StepGrid.mean]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, weight_sum X hg, one_smul]
  rw [he]
  calc
    _ ≤ ∑ k ∈ X.g.block,
        ‖X.g.weight k • ((Q (X.T.siteOf X.g X.T' o k) : Amb n) - e)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ X.g.block, X.g.weight k * d := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (h k hk) (ObsEnergy.grid_weight_nonneg hg k)
    _ = d := by rw [← Finset.sum_mul, weight_sum X hg, one_mul]

private theorem normalized_unit {a : Amb n} (ha : 0 < ‖a‖) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_cancel₀ ha.ne']

private theorem normalized_dist (e : Sph n) {a : Amb n} (ha : 0 < ‖a‖) :
    ‖‖a‖⁻¹ • a - e‖ ≤ 2 * ‖a - e‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hdiff : ‖‖a‖⁻¹ • a - a‖ = |1 - ‖a‖| := by
    rw [show ‖a‖⁻¹ • a - a = (‖a‖⁻¹ - 1) • a by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha,
      sub_mul, inv_mul_cancel₀ ha.ne', one_mul]
  have h := abs_norm_sub_norm_le (e : Amb n) a
  rw [he, norm_sub_rev] at h
  linarith [norm_sub_le_norm_sub_add_norm_sub (‖a‖⁻¹ • a) a (e : Amb n)]

theorem chosen_near {A : ℕ → ℝ} (hg : X.g.IsRegular A) (e : Sph n)
    (Q : Config G n) (o : G') {d : ℝ} (hd : d < 1)
    (h : ∀ k ∈ X.g.block, ‖(Q (X.T.siteOf X.g X.T' o k) : Amb n) - e‖ ≤ d) :
    ∃ v : Sph n, (v : Amb n) = X.chosen (fun _ => none) Q o ∧
      ‖(v : Amb n) - e‖ ≤ 2 * d := by
  let a := X.g.mean (fun k => (Q (X.T.siteOf X.g X.T' o k) : Amb n))
  have hdist := mean_chord X hg e Q o h
  have ha : 0 < ‖a‖ := by
    have hrev := norm_sub_norm_le (e : Amb n) a
    rw [show ‖(e : Amb n)‖ = 1 by simp, norm_sub_rev] at hrev
    change ‖a - e‖ ≤ d at hdist
    linarith
  refine ⟨⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (normalized_unit ha)⟩, rfl, ?_⟩
  exact (normalized_dist e ha).trans (by linarith)

theorem chosen_parent {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (V : Config G' n) (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = V Y := by
  have he : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) = V Y := by
    unfold StepGrid.mean
    rw [show (∑ k ∈ X.g.block, X.g.weight k •
      (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) =
        ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) by
      apply Finset.sum_congr rfl
      intro k hk
      rw [StepOn.parent, LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk]]
    rw [← Finset.sum_smul, weight_sum X hg, one_smul]
  simp only [StepOn.chosen, he]
  simp

theorem site_mem_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {s : StepState n G G'} {x : G} (hx : X.T.blockOf X.g X.T' x ∈ s.B) :
    x ∈ X.sites s.B := by
  classical
  obtain ⟨⟨Y, k⟩, rfl⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply,
    LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property] at hx
  apply Finset.mem_biUnion.mpr
  exact ⟨Y, hx, Finset.mem_image.mpr ⟨k, k.property,
    (ObsEnergy.blockSiteEquiv_apply hg hc (Y, k)).symm⟩⟩

theorem local_input_chord {s : StepState n G G'} {o : G'} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hs : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hf : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (hKu : 0 ≤ X.Kc * X.u)
    {x : G} (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
    ‖(s.q x : Amb n) - X.parent s.V x‖ ≤ 3 * X.Kc * X.u := by
  classical
  have hw := parent_mem_wide X hg hc hM hx
  have hsite := site_mem_region X hg hc (hB hw)
  by_cases hn : X.Near s.m 3 (X.T.sitePlace x)
  · have ht := (hf x (Finset.mem_filter.mpr ⟨hsite, hn⟩) hw).le
    change ‖(s.q x : Amb n) - X.parent s.V x‖ ^ 2 ≤ _ at ht
    have hle := (sq_le_sq₀ (norm_nonneg _) hKu).mp ht
    linarith
  · have ht := hs x (Finset.mem_filter.mpr ⟨hsite, hn⟩) hw
    change ‖(s.q x : Amb n) - X.parent s.V x‖ ^ 2 ≤ _ at ht
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 3 * X.Kc * X.u)).mp ht

private theorem cutA_one {t : ℝ} (hKu : 0 < X.Kc * X.u) (ht : t ≤ (X.Kc * X.u) ^ 2) :
    X.cutA t = 1 := by
  have hba : 0 < (2 * X.Kc * X.u) ^ 2 - (X.Kc * X.u) ^ 2 := by
    nlinarith [sq_pos_of_pos hKu]
  simp [StepOn.cutA, Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le)]

theorem fixed_coord_jet {s : StepState n G G'} {o : G'} {x : G} {E : ℝ}
    (hKu : 0 < X.Kc * X.u) (ht : X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (hj : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.coord V s.q x)) s.V E) :
    JetAt 8 X.u' (fun V => X.cutA (X.turnSq V s.q x) *
      inner ℝ (s.V o : Amb n) (X.coord V s.q x)) s.V E := by
  apply jet_nhds_congr hj
  intro m A
  let f := fun z : Fin m → ℝ => X.turnSq (rotateSpins A z s.V) s.q x
  have hcont : Continuous f := by
    change Continuous (fun z : Fin m → ℝ =>
      ‖(s.q x : Amb n) - (rotateSpins A z s.V (X.T.blockOf X.g X.T' x) : Amb n)‖ ^ 2)
    exact ((continuous_const.sub (rotation_spin_smooth (r := 0) A s.V
      (X.T.blockOf X.g X.T' x)).continuous).norm.pow 2)
  have h0 : f 0 = X.turnSq s.V s.q x := by
    let Y := X.T.blockOf X.g X.T' x
    have hrot : (rotateSpins A 0 s.V Y : Amb n) = s.V Y := by
      rw [ObsJets.rotateSpins_ambient]
      have hz : (∑ i : Fin m, (0 : ℝ) • ObsJets.matrixEnd n (A i Y)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact zero_smul ℝ (ObsJets.matrixEnd n (A i Y))
      rw [show (∑ i : Fin m, (0 : Fin m → ℝ) i • ObsJets.matrixEnd n (A i Y)) = 0 from hz,
        NormedSpace.exp_zero, one_apply_eq_self]
    change ‖(s.q x : Amb n) - (rotateSpins A 0 s.V Y : Amb n)‖ ^ 2 =
      ‖(s.q x : Amb n) - s.V Y‖ ^ 2
    rw [hrot]
  have hlt : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), f z < (X.Kc * X.u) ^ 2 := by
    apply hcont.continuousAt.eventually_lt continuousAt_const
    rwa [h0]
  filter_upwards [hlt] with z hz
  rw [cutA_one X hKu hz.le, one_mul]

end SigmaModel.SquareNormal
