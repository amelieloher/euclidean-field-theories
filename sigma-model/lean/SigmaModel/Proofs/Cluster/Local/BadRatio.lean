module

public import SigmaModel.Proofs.Cluster.Local.LocalGeometry
public import SigmaModel.Proofs.Cluster.Local.RatioFactor
public import SigmaModel.Proofs.Cluster.Local.SpinAction

/-!
# ScreenBadRatio
The rotations are supported within radius two (L6153). The global and conditional
ratios agree by cancelling the same unchanged factors within each marginal (L6157).
-/

public section

namespace SigmaModel

open ScreenLocal

private theorem restricted_changed {n a b t w S : ℕ} [NeZero t] [NeZero w] (hn : 3 ≤ n)
    (o : Site t w) (X : Finset (Site t w)) (old new : ScreenLabels (Site a b))
    (q : Config (Site t w) n) :
    let G := screenGrid o S X
    G.restrict (screenChanged hn o S G old new q) =
      G.restrict (screenChanged hn o S (screenGrid o S Finset.univ) old new q) := by
  intro G
  funext x
  have hx := x.property
  have hg : (x : Site t w) ∈ screenGrid o S Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  simp [Finset.restrict, screenChanged, hx, hg]

theorem ScreenBadRatio.proof : ScreenBadRatio.Stmt := by
  intro n a b t w S _ _ _ _ hn hT β o v old new hag η q X G
  let c := screenVertex o S v
  let B := openBall c (3 * S)
  let GX := screenGrid o S X
  let r := screenChanged hn o S G old new q
  have hx (x : Site t w) (h : siteMaxDist x c ≤ 3 * S) : x ∈ X :=
    small_dist_mem_box hT.1 c x h
  have hBX : B ⊆ X := fun x hx' => hx x (mem_openBall.mp hx').le
  have hBU : B ⊆ Finset.univ := Finset.subset_univ _
  have hfar (x : Site t w) (h : x ∉ B) : r x = q x := by
    have hdist : 3 * S ≤ siteMaxDist x c := Nat.le_of_not_lt (mt mem_openBall.mpr h)
    have he := ScreenRouting.relative_eq_one_of_far hT o x v old new hag
      (show 2 * S < siteMaxDist x c by have := hT.1; omega)
    simp [r, screenChanged, he, spinAction_one]
  have hdiff : B \ GX = B \ G := by
    ext x
    by_cases hx' : x ∈ B
    · simp [GX, G, screenGrid, hx', hBX hx']
    · simp [hx']
  have hlog := activeLog_eq_of_sdiff_eq (n := n) β hdiff
  constructor
  · unfold screenLocalRatio
    dsimp only
    rw [restricted_changed hn o X old new q]
    change Real.log (screenGridDensity β X GX η (GX.restrict r)) -
        Real.log (screenGridDensity β X GX η (GX.restrict q)) =
      Real.log (screenGridDensity β Finset.univ G η (G.restrict r)) -
        Real.log (screenGridDensity β Finset.univ G η (G.restrict q))
    have h₁ := log_gridDensity_sub (by omega : 0 < n) β hBX
      (bond_endpoints_covered hT o v hx) η r q (fun x _ => hfar x)
    have h₂ := log_gridDensity_sub (by omega : 0 < n) β hBU
      (bond_endpoints_covered hT o v fun x _ => Finset.mem_univ x) η r q (fun x _ => hfar x)
    exact h₁.trans ((by rw [hlog r, hlog q] :
      activeLog β B GX r - activeLog β B GX q =
        activeLog β B G r - activeLog β B G q).trans h₂.symm)
  · exact fun x hx' => hfar x (fun h => hx' (hBX h))

end SigmaModel
