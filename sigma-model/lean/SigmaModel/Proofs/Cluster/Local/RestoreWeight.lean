module

public import SigmaModel.Proofs.Cluster.Grid.Cells
public import SigmaModel.Proofs.Cluster.Local.RatioFactor
public import SigmaModel.Proofs.Cluster.Local.RestoreGeometry

/-!
# Restoration of the log-weight difference in ScreenBadLocal
Changing a single label leaves the grid spins on and beyond the radius-S boundary fixed.
The bonds inside the boundary read only labels in the unit ball, as required by L6153.
-/

public section

namespace SigmaModel.ScreenLocal

variable {n a b t w S : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]

private theorem arc_eq_of_changeAt (hT : ScreeningTorus a b S t w)
    (o x : Site t w) (v : Site a b) (g h : ScreenLabels (Site a b))
    (hc : screenChangeAt v g h) (hx : S ≤ siteMaxDist x (screenVertex o S v))
    (hg : onScreenGrid o S x) : screenArcAt o S g x = screenArcAt o S h x := by
  rcases lt_or_eq_of_le hx with hf | he
  · have hcorn (z : Site a b) (hz : z ∈ screenCorners (screenOwner a b o S x)) :
        g z = h z := by
      apply hc
      rintro rfl
      exact (not_le.mpr hf) ((ScreenGridCells.proof a b t w S hT o).2.2.2.2 x _ hz)
    have h₀ := hcorn _ (by simp [screenCorners] :
      screenOwner a b o S x ∈ screenCorners (screenOwner a b o S x))
    have h₁ := hcorn _ (by simp [screenCorners] :
      screenOwner a b o S x + (1, 0) ∈ screenCorners (screenOwner a b o S x))
    have h₂ := hcorn _ (by simp [screenCorners] :
      screenOwner a b o S x + (0, 1) ∈ screenCorners (screenOwner a b o S x))
    simp only [screenArcAt, h₀, h₁, h₂]
  · obtain ⟨z, w', τ, _, _, hb, harc⟩ := arc_closed_ball_dependencies hT o x v hg he.ge
    rw [harc, harc, hc _ (hb he.symm).1, hc _ (hb he.symm).2]

/-- Replace the labels outside the unit ball by the specified assignment. -/
def restoreLabels (v : Site a b) (old g : ScreenLabels (Site a b)) : ScreenLabels (Site a b) :=
  fun z => if z ∈ screenUnitBall v then g z else old z

theorem restore_agrees_off (v : Site a b) (old g : ScreenLabels (Site a b)) :
    screenAgreesOff (screenUnitBall v) old (restoreLabels v old g) :=
  fun _ hz => (ite_eq_right hz).symm

private theorem arc_eq_restore (hT : ScreeningTorus a b S t w)
    (o x : Site t w) (v : Site a b) (old g : ScreenLabels (Site a b))
    (hx : siteMaxDist x (screenVertex o S v) ≤ S) (hg : onScreenGrid o S x) :
    screenArcAt o S (restoreLabels v old g) x = screenArcAt o S g x := by
  obtain ⟨z, w', τ, hz, hw, _, harc⟩ := arc_closed_ball_dependencies hT o x v hg hx
  simp only [harc, restoreLabels, ite_eq_left hz, ite_eq_left hw]

theorem logWeight_sub_restore (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w) (β : ℝ)
    (o : Site t w) (v : Site a b) (η : Config (Site t w) n)
    (σ : Config (screenGrid o S Finset.univ) n)
    (old g h : ScreenLabels (Site a b)) (hc : screenChangeAt v g h) :
    let F := screenLogWeight hn β o S η σ
    F g - F h = F (restoreLabels v old g) - F (restoreLabels v old h) := by
  let c := screenVertex o S v
  let G := screenGrid o S Finset.univ
  let B := openBall c S
  let q (g' : ScreenLabels (Site a b)) := glue G (screenRotate hn o S G g' false σ) η
  let F : ScreenLabels (Site a b) → ℝ := screenLogWeight hn β o S η σ
  change F g - F h = F (restoreLabels v old g) - F (restoreLabels v old h)
  have hedges := bond_endpoints_covered hT o v (k := 1)
    (X := Finset.univ) (fun x _ => Finset.mem_univ x)
  have hcover (i : Fin 2) (x : Site t w) (hx : x ∈ bondsMeeting B i) :
      (x ∈ B ∨ x ∈ G) ∧ (x + step t w i ∈ B ∨ x + step t w i ∈ G) := by
    simpa only [one_mul] using hedges i x (by simpa only [one_mul] using hx)
  have hq (g₁ g₂ : ScreenLabels (Site a b)) (x : Site t w) (hx : x ∈ G)
      (he : screenArcAt o S g₁ x = screenArcAt o S g₂ x) : q g₁ x = q g₂ x := by
    simp only [q, glue_of_mem _ _ hx, screenRotate, Bool.false_eq_true, ↓reduceIte, he]
  have hcancel (g₁ g₂ : ScreenLabels (Site a b)) (hc' : screenChangeAt v g₁ g₂) :
      F g₁ - F g₂ = activeLog β B G (q g₁) - activeLog β B G (q g₂) := by
    have hrestrict (p : ScreenLabels (Site a b)) :
        G.restrict (q p) = screenRotate hn o S G p false σ := by
      funext x
      exact glue_of_mem _ _ x.property
    have hf (p : ScreenLabels (Site a b)) :
        F p = Real.log (screenGridDensity β Finset.univ G η (G.restrict (q p))) := by
      rw [hrestrict]
      rfl
    rw [hf, hf]
    exact log_gridDensity_sub (by omega) β (Finset.subset_univ _) hcover η (q g₁) (q g₂)
      (fun x hx hB => hq g₁ g₂ x hx (arc_eq_of_changeAt hT o x v g₁ g₂ hc'
        (Nat.le_of_not_lt (mt mem_openBall.mpr hB)) (Finset.mem_filter.mp hx).2))
  have hrestore (p : ScreenLabels (Site a b)) :
      activeLog β B G (q (restoreLabels v old p)) = activeLog β B G (q p) := by
    apply activeLog_congr
    intro i x hx
    have he := bond_endpoints hx
    have hg := hcover i x hx
    have h_at (z : Site t w) (hz : siteMaxDist z c ≤ S) (hzg : z ∈ B ∨ z ∈ G)
        (hm : z ∉ B \ G) :
        q (restoreLabels v old p) z = q p z := by
      have hG : z ∈ G := by
        by_contra h
        exact hm (Finset.mem_sdiff.mpr ⟨hzg.resolve_right h, h⟩)
      exact hq _ _ z hG (arc_eq_restore hT o z v old p hz (Finset.mem_filter.mp hG).2)
    exact ⟨h_at _ he.1 hg.1, h_at _ he.2 hg.2⟩
  have hrestored : screenChangeAt v (restoreLabels v old g) (restoreLabels v old h) := by
    intro z hz
    simp only [restoreLabels, hc z hz]
  rw [hcancel g h hc, hcancel _ _ hrestored, hrestore g, hrestore h]

end SigmaModel.ScreenLocal
