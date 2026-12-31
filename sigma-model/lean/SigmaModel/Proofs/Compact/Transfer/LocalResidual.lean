module

public import SigmaModel.Proofs.Compact.Transfer.Retraction
public import SigmaModel.Proofs.Compact.Transfer.BlockPaths

/-! Uniform residual control on the centre patches, P2:L1471–1475. -/

public section

namespace SigmaModel.CompactTransfer

open Compact Bg.PathGeometry

private theorem normalize_unit {n : ℕ} (a : Amb n) (v : Sph n) :
    ‖hat a - (v : Amb n)‖ ≤ 4 * ‖a - v‖ := by
  by_cases h : a = 0
  · simp [h, hat]
  · have hnorm := normalize_distance (v : Amb n) a (by simp; norm_num) (norm_pos_iff.mpr h)
    rw [norm_sub_rev, norm_sub_rev (v : Amb n)] at hnorm
    simpa [hat] using hnorm

private theorem mass_small {R n : ℕ} [NeZero R] (c B u : ℝ)
    (hB : ∀ z : Site R R, ∑ e : Bond R, Real.exp (-c * bondDistance z e) ≤ B)
    (hu : 0 ≤ u) (V : Config (Site R R) n) (hV : ∀ e, chord V e ≤ u)
    (z : Site R R) : edgeMass c V z ≤ B * u := by
  unfold edgeMass
  calc
    _ ≤ ∑ e : Bond R, Real.exp (-c * bondDistance z e) * u :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hV e) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB z) hu

private theorem near_bond_ends {R : ℕ} (z : Site R R) (a : Bond R)
    (h : bondDistance z a ≤ 1) : siteDist a.1 z ≤ 2 ∧ siteDist a.tip z ≤ 2 := by
  have hs : siteDist a.1 a.tip ≤ 1 := dist_step_le a
  have h₁ := dist_triangle z a.1 a.tip
  have h₂ := dist_triangle z a.tip a.1
  rw [dist_comm a.tip a.1] at h₂
  rw [dist_comm a.1 z, dist_comm a.tip z]
  unfold bondDistance at h
  omega

theorem local_residual_bound {c C D η : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hη : 0 < η) (L : ℕ) :
    ∃ F : ℝ, 0 < F ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ), g.Legal → g.L = L →
      g.PredictionBound φ K c C → (∀ x, ∑ Y, g.P φ K x Y = 1) →
    ∀ (n j : ℕ) (τ δ : ℝ), 0 < τ → τ < 1 → 0 < δ → δ ≤ 1 →
      4 * j ≤ g.coarse →
    ∀ S : Config g.Y n → Config g.X n, g.LocalCentres τ j S →
      (∀ V ∈ chart (4 * τ), ∀ x,
        ‖(S V x : Amb n) - g.T φ K V x‖ ≤
          D * (τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)) →
    ∀ (q : Config g.X n) (V : Config g.Y n), V ∈ chart (τ / 4) →
    ∀ patch : Finset g.Y,
      let near := fun Y => ∃ Z ∈ patch, siteDist Y Z ≤ 2
      (∀ x, near (g.index x) →
        ‖(q x : Amb n) - V (g.index x)‖ ≤ (10 * ((L : ℝ) + 1) + 1) * (2 * δ)) →
      (∀ e : Bond g.coarse, near e.1 → near e.tip →
        chord V e ≤ (17 * ((L : ℝ) + 1) + 2) * (2 * δ)) →
      ∀ x, ball (g.index x) j ⊆ patch → residualChord q (S V) x ≤ F * δ := by
  obtain ⟨A,hA,hpred⟩ := prediction_weighted hc hC
  obtain ⟨M,hM,hM'⟩ := bond_exp_mass (half_pos hc)
  obtain ⟨N,hN,hN'⟩ := bond_exp_mass hη
  let U := 2 * (10 * ((L : ℝ) + 1) + 1)
  let J := 2 * (17 * ((L : ℝ) + 1) + 2)
  let F := U + 4 * A * M * J + D * (N * J + (N * J) ^ 2)
  refine ⟨F, by positivity, ?_⟩
  intro g φ K hg hgL hP hs n j τ δ hτ hτ1 hδ hδ1 hj S hS hclose q V hV patch near hf hn x hx
  let z := g.index x
  obtain ⟨f,hmem,hfix,hstep,_⟩ := CompactBoxRetraction.proof g.coarse hg.1 z j (Or.inl hj)
  let W : Config g.Y n := fun y => V (f y)
  have hW : W ∈ chart (4 * τ) := by
    apply retract_preserves_chart (by positivity) V (fun e => ?_) f hstep
    exact (hV e).trans (by linarith)
  have hcentre : S W x = S V x := hS.2.1 W V x (fun y hy => by simp [W, hfix y hy])
  have hz : z ∈ ball z j := (ball_iff _ _ _).mpr (by simp [siteMaxDist])
  have hWz : W z = V z := by simp [W, hfix z hz]
  have hsmall (e : Bond g.coarse) : chord W e ≤ J * δ := by
    have hdist : siteDist (f e.1) (f e.tip) ≤ 1 := hstep e.1 e.2
    have hh := pathChord_bound V (f e.1) (f e.tip) (u := J * δ) (fun a ha => by
      obtain ⟨h₁,h₂⟩ := near_bond_ends (f e.1) a (ha.trans hdist)
      have ha₁ : near a.1 := ⟨f e.1, hx (hmem e.1), h₁⟩
      have ha₂ : near a.tip := ⟨f e.1, hx (hmem e.1), h₂⟩
      have hh := hn a ha₁ ha₂
      dsimp [J]
      linarith)
    have hdist' : (siteDist (f e.1) (f e.tip) : ℝ) ≤ 1 := by exact_mod_cast hdist
    have hmul := mul_le_mul_of_nonneg_right hdist' (show 0 ≤ J * δ by positivity)
    change ‖(V (f e.1) : Amb n) - V (f e.tip)‖ ≤ _
    rw [norm_sub_rev]
    linarith
  have hMbound := mass_small (c/2) M (J*δ) (hM' g.coarse) (by positivity) W hsmall z
  have hNbound := mass_small η N (J*δ) (hN' g.coarse) (by positivity) W hsmall z
  have hp := (hpred g φ K hP hs n W x 0).1
  have hnorm := normalize_unit (g.predict φ K W x) (W z)
  have hpred' : ‖g.T φ K W x - (V z : Amb n)‖ ≤ 4 * A * M * J * δ := by
    change ‖hat (g.predict φ K W x) - (W z : Amb n)‖ ≤ _ at hnorm
    rw [hWz] at hnorm
    have hp' := mul_le_mul_of_nonneg_left hMbound hA.le
    rw [hWz] at hp
    unfold Grid.T
    linarith
  have hclose' : ‖(S V x : Amb n) - g.T φ K W x‖ ≤
      D * (N * J + (N * J) ^ 2) * δ := by
    have hh := hclose W hW x
    rw [hcentre] at hh
    change ‖(S V x : Amb n) - g.T φ K W x‖ ≤
      D * (τ ^ 2 * edgeMass η W z + edgeMass η W z ^ 2) at hh
    refine hh.trans ?_
    have hn0 := edgeMass_nonneg η W z
    have hN0 : 0 ≤ N * (J * δ) := by positivity
    have ht : τ ^ 2 ≤ 1 := by nlinarith
    have ht' := mul_le_mul_of_nonneg_right ht hn0
    have hsq := pow_le_pow_left₀ hn0 hNbound 2
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have hsq' := mul_le_mul_of_nonneg_left hδsq (sq_nonneg (N * J))
    calc
      _ ≤ D * ((N * J + (N * J) ^ 2) * δ) := mul_le_mul_of_nonneg_left (by nlinarith) hD.le
      _ = _ := by ring
  have hq := hf x ⟨z,hx hz,by simp [siteDist,z]⟩
  unfold residualChord
  have hh := norm_sub_le_norm_sub_add_norm_sub (q x : Amb n) (V z : Amb n) (S V x : Amb n)
  have hh' := norm_sub_le_norm_sub_add_norm_sub (S V x : Amb n) (g.T φ K W x) (V z : Amb n)
  rw [norm_sub_rev (V z : Amb n) (S V x : Amb n)] at hh
  dsimp [F,U]
  linarith

end SigmaModel.CompactTransfer
