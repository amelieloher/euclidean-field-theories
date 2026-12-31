module

public import SigmaModel.Proofs.Compact.LocalCentres.PatchApprox

/-!
# Uniform family of patch approximants (P2:L1080–1082)

The finite list of approximants is fixed before the side, strength and
incoming energy. Each fine site receives one member of that list.
-/

public section

open SigmaModel.Compact SigmaModel.Bg

namespace SigmaModel.CompactLocalCentres

/-- A raw patch retains its value at the central block. -/
theorem rawPatch_near {g : Grid} {n j : ℕ} {τ C η D ηloc Bnear : ℝ}
    (M : MinimumMapData g n τ C η D ηloc)
    (hnear : ∀ V ∈ chart (8 * τ), ∀ x, ‖(M.S V x : Amb n) - V (g.index x)‖ ≤ Bnear * τ)
    (x : g.X) (r : PatchRetraction g x j) (hj : 8 * j < g.coarse)
    (q : Config (Patch j) n) (hq : q ∈ patchChart (8 * τ)) :
    ‖(rawPatch M x r q : Amb n) - q 0‖ ≤ Bnear * τ := by
  have ho : g.index x ∈ ball (g.index x) j := mem_ball_of_dist_le _ _ _ (by simp [siteDist])
  have he : r.read (g.index x) = 0 := by
    rw [PatchRetraction.read, r.fixes _ ho, patchProject, sub_self]
    simp [centeredSite, reduceSite, ZMod.valMinAbs_zero]
  have h := hnear _ (r.extend_chart hj q hq) x
  change ‖(rawPatch M x r q : Amb n) - q (r.read (g.index x))‖ ≤ _ at h
  simpa [he] using h

/-- The raw-map jet constant and rate are changed once, before the patch
radius is chosen. The high-jet bound is then chosen for that radius. -/
theorem uniform_patchFamily (hbox : CompactBoxRetraction.Stmt)
    (n : ℕ) (C η D ηloc Bnear : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ B : ℝ, C ≤ B ∧
      ∀ (j : ℕ) (τ ε : ℝ), 0 < τ → 0 < ε → D ≤ (j : ℝ) →
      ∃ A : ℕ → ℝ, (∀ m, 0 < A m) ∧ ∀ (g : Grid), g.Legal → 8 * j < g.coarse →
        ∀ (M : MinimumMapData g n τ C η D ηloc),
        (∀ V ∈ chart (8 * τ), ∀ x, ‖(M.S V x : Amb n) - V (g.index x)‖ ≤ Bnear * τ) →
        ∃ F : g.X → PatchMapData j n τ B (η / 12) D ηloc Bnear,
          (∀ x, ∀ (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
            ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F x).F q : Amb n)))
              (fun y => (q y : Amb n))‖ ≤ A m) ∧
          ∀ x, ∀ V ∈ chart (4 * τ),
            ‖((F x).F (V ∘ patchEmbed (j := j) (g.index x)) : Amb n) - M.S V x‖ ≤
              D * Real.exp (-ηloc * j) + ε := by
  obtain ⟨B, hB, hraw⟩ := rawPatch_jet_uniform hη
  refine ⟨C * B, le_mul_of_one_le_right hC.le hB, ?_⟩
  intro j τ ε hτ hε hjD
  obtain ⟨S, hS⟩ := exists_finite_patch_maps (j := j) (n := n)
    (D := D) (ηloc := ηloc) (Bnear := Bnear) hτ (by positivity : 0 ≤ C * B)
    (by positivity : 0 ≤ η / 12) ε hε
  obtain ⟨A, hA, hhigh⟩ := finite_patch_high_jets hτ S
  refine ⟨A, hA, ?_⟩
  intro g hg hj M hnear
  classical
  let r (x : g.X) : PatchRetraction g x j :=
    Classical.choice (exists_patchRetraction hbox g x hg j hj)
  let F0 (x : g.X) : PatchMapData j n τ (C * B) (η / 12) D ηloc Bnear :=
    ⟨rawPatch M x (r x), rawPatch_smooth M x (r x) hj, rawPatch_equivariant M x (r x) hj,
      fun q hq => hraw g n j τ C D ηloc hC.le M x (r x) hj q hq,
      (fun q hq q' hq' => rawPatch_locality M x (r x) hj q q' hq hq'),
      rawPatch_near M hnear x (r x) hj⟩
  choose F hFmem hF using fun x => hS (F0 x)
  refine ⟨F, fun x q hq => hhigh (F x) (hFmem x) q hq, ?_⟩
  intro x V hV
  have hq : V ∘ patchEmbed (j := j) (g.index x) ∈ patchClosedChart (4 * τ) :=
    fun p p' hp => (patchRead_chart (g.index x) V hV p p' hp).le
  have hc := hF x _ hq
  have hr := rawPatch_close M x (r x) hj V hV hjD
  change ‖(rawPatch M x (r x) (V ∘ patchEmbed (g.index x)) : Amb n) -
    (F x).F (V ∘ patchEmbed (g.index x))‖ < ε at hc
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((F x).F (V ∘ patchEmbed (g.index x)) : Amb n)
    (rawPatch M x (r x) (V ∘ patchEmbed (g.index x)) : Amb n) (M.S V x : Amb n)
  rw [norm_sub_rev (rawPatch M x (r x) (V ∘ patchEmbed (g.index x)) : Amb n)] at hc
  exact ht.trans (by linarith)

end SigmaModel.CompactLocalCentres

