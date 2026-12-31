module

public import SigmaModel.Proofs.Compact.LocalCentres.RawPatch
public import SigmaModel.Proofs.Compact.LocalCentres.MatchConstruction

/-!
# Copying the field on a comparison square (P2:L1055–1058, L1080)

Use a retraction onto a square of twice the comparison radius. Every site of
the smaller transported square is then fixed by the retraction.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable {g g' : Grid} {n l s : ℕ} {x : g.X} {x' : g'.X}

/-- The full coarse field on the second grid obtained by retracting and
transporting from the first one. -/
@[expose] def copyField
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (r : PatchRetraction g' x' (2 * l)) (V : Config g.Y n) : Config g'.Y n :=
  V ∘ patchTransport (g'.index x') (g.index x) m.sign ∘ r.f

theorem copyField_chart
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (r : PatchRetraction g' x' (2 * l)) (hR : 16 * l < g.coarse)
    (hR' : 16 * l < g'.coarse) (V : Config g.Y n) {τ : ℝ} (hV : V ∈ chart τ) :
    copyField m r V ∈ chart τ := by
  apply chart_pullback_of_adjacent
    (patchTransport (g'.index x') (g.index x) m.sign ∘ r.f) _ V hV
  intro y μ
  change siteDist (patchTransport (g'.index x') (g.index x) m.sign (r.f y))
    (patchTransport (g'.index x') (g.index x) m.sign (r.f (y + step g'.coarse g'.coarse μ))) ≤ 1
  rw [patchTransport_pair_dist _ _ _ m.sign_ok (r := 4 * l) (by omega) (by omega)]
  · exact r.adjacent y μ
  · exact (siteDist_mem_ball_le _ _ (r.image_mem y) (by omega)).trans (by omega)
  · exact (siteDist_mem_ball_le _ _ (r.image_mem _) (by omega)).trans (by omega)

theorem copyField_agree
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (r : PatchRetraction g' x' (2 * l)) (hR : 16 * l < g.coarse)
    (hR' : 16 * l < g'.coarse) (V : Config g.Y n)
    (Y : neighbourhood ({g.index x} : Finset g.Y) s) (hY : (Y : g.Y) ∈ ball (g.index x) l) :
    V Y = copyField m r V (m.equiv Y) := by
  have hY' : siteDist (g.index x) Y ≤ 2 * l :=
    siteDist_mem_ball_le _ _ hY (by omega)
  have hd := patchTransport_dist (g.index x) (g'.index x') m.sign m.sign_ok
    (r := 2 * l) (by omega) hY'
  have he := match_equiv_eq_transport (g.index x) (g'.index x') m Y
  have hmem : (m.equiv Y : g'.Y) ∈ ball (g'.index x') (2 * l) := by
    apply mem_ball_of_dist_le
    rw [he, hd]
    exact hY'
  change V Y = V (patchTransport (g'.index x') (g.index x) m.sign (r.f (m.equiv Y)))
  rw [r.fixes _ hmem, he, patchTransport_inv _ _ _ m.sign_ok (r := 2 * l) (by omega) hY']

theorem copyField_read {j : ℕ} (hj : j ≤ l)
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (r : PatchRetraction g' x' (2 * l)) (hR' : 16 * l < g'.coarse)
    (V : Config g.Y n) (p : Patch j) :
    copyField m r V (patchEmbed (g'.index x') p) =
      V (g.index x + reduceSite g.coarse g.coarse (fun i => m.sign i * centeredSite p i)) := by
  have hdist : siteDist (g'.index x') (patchEmbed (g'.index x') p) ≤ 2 * l := by
    rw [patchEmbed_dist _ _ (by omega)]
    have h := patch_radius_bound p
    omega
  change V (patchTransport (g'.index x') (g.index x) m.sign
    (r.f (patchEmbed (g'.index x') p))) = _
  rw [r.fixes _ (mem_ball_of_dist_le _ _ _ hdist), patchTransport,
    centered_patchEmbed _ _ (by omega)]

end SigmaModel.CompactLocalCentres
