module

public import SigmaModel.Defs.Gap.Split
public import SigmaModel.Proofs.Pred.Distance.GridDistance
public import SigmaModel.Proofs.Pred.Distance.PeriodFibres
public import SigmaModel.Proofs.Replace.Compare.Geometry

/-!
# The stage geometry on the actual grids
P2:L3685, L3719. Moving disks of fixed radius in blocks have fixed radius in fine sites.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- Fine distances are bounded by block distances: `CutGridDistance`, upper half, on the torus. -/
theorem Gap.fineDistance (g : Grid) (hg : g.Legal) (x y : g.X) :
    siteDist x y ≤ (g.L+1)*(siteDist (g.index x) (g.index y)+2) := by
  let T := Periods.square g.fine g.fine
  let u := T.lift x
  let d := Bg.centeredSite (g.index y-g.index x)
  let v₀ := T.lift y
  have hu : T.proj u = x := T.proj_lift _
  have hv₀ : T.proj v₀ = y := T.proj_lift _
  have hd : (Periods.square g.coarse g.coarse).proj d = g.index y-g.index x :=
    Bg.PathGeometry.reduce_centered _
  have hip := Pred.Distance.liftIndex_proj g u
  have hjp := Pred.Distance.liftIndex_proj g v₀
  rw [show (Periods.square g.fine g.fine).proj u = x from hu] at hip
  rw [show (Periods.square g.fine g.fine).proj v₀ = y from hv₀] at hjp
  obtain ⟨z,hz⟩ := (Pred.Distance.square_proj_eq_iff (R := g.coarse)
      (g.liftIndex v₀) (g.liftIndex u+d)).1
    (by rw [map_add,hip,hjp,hd]; abel)
  let v := v₀ + g.fine • z
  have hv : T.proj v = y := by
    rw [← hv₀]; exact (Pred.Distance.square_proj_eq_iff (R := g.fine) v₀ v).2 ⟨z,rfl⟩
  have hR : (g.fine : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g.fine
  have hlift : g.liftIndex v = g.liftIndex u + d := by
    rw [hz]
    funext i
    have e1 : v i = v₀ i + (g.fine:ℤ)*z i := by simp [v]
    have e2 : (g.liftIndex v₀ + g.coarse • z) i = g.liftIndex v₀ i + (g.coarse:ℤ)*z i := by simp
    rw [e2]
    simp only [Grid.liftIndex,Grid.liftAxis,e1]
    rw [Int.add_mul_ediv_left _ _ hR,Int.add_mul_emod_self_left]
    ring
  have h := (Pred.Distance.liftIndex_bounds g hg v u).2
  rw [hlift,add_sub_cancel_left] at h
  have h1 := Bg.PathGeometry.dist_le_of_reduce x y (v-u) (by
    change T.proj (v-u) = _
    rw [map_sub,hv,hu])
  have h2 : siteDist (g.index x) (g.index y) = stepNorm d := by
    rw [Bg.PathGeometry.dist_centered]; rfl
  have h3 : stepNorm (v-u) ≤ (g.L+1)*(stepNorm d+2) := by exact_mod_cast h
  rw [h2]
  exact h1.trans h3

/-- `StageGeometry` from a fixed moving radius in blocks and `RuleProperties.pathSpeed`. -/
theorem Gap.geometry_of {Rf Rb n : ℕ} [NeZero Rf] [NeZero Rb] {Y J : Type}
    [Fintype Y] [DecidableEq Y]
    [Fintype J] [LinearOrder J] (d : StepData (Site Rf Rf) Y (Site Rb Rb) J n)
    (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (h : RuleProperties d C P c₀ cPath) (radius A : ℕ)
    (hball : ∀ j, (d.rules j).moving ⊆ ball (d.rules j).centre radius)
    (hdist : ∀ x y, siteDist x y ≤ A*(siteDist (d.block x) (d.block y)+2)) :
    StageGeometry d (A*(4*radius+2)) C := by
  refine ⟨fun j => ?_,?_⟩
  · by_cases hx : ∃ y, d.block y ∈ (d.rules j).moving
    · obtain ⟨y,hy⟩ := hx
      refine ⟨y,fun x hx => (hdist y x).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 2))⟩
      have h1 := Replace.Compare.siteDist_of_mem_ball (hball j hy)
      have h2 := Replace.Compare.siteDist_of_mem_ball (hball j hx)
      have h3 := Bg.PathGeometry.dist_triangle (d.block y) (d.rules j).centre (d.block x)
      rw [Bg.PathGeometry.dist_comm] at h1
      omega
    · push Not at hx
      exact ⟨0,fun x h => absurd h (hx x)⟩
  · intro hp j mark z _ u hu v hv x
    have h1 := h.pathSpeed hp j mark z u v hu.1 hu.2 hv.1 hv.2 (Sum.inl x)
    rw [Subtype.dist_eq,dist_eq_norm]
    exact h1

/-- The margin of the terminal level is weaker for a smaller path chord. -/
theorem Gap.margin_mono {s : Schedule} {hs : s.Valid} {t : Tests} {a₃ a₃' : ℝ} {s₀ : ℕ}
    (h : a₃ ≤ a₃')
    (hm : TerminalMargin s hs t a₃' s₀) : TerminalMargin s hs t a₃ s₀ := by
  refine ⟨hm.1,fun ref => ⟨(hm.2 ref).1,fun q hq => (hm.2 ref).2 q fun e => (hq e).trans ?_⟩⟩
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- The clause on moving disks and incoming energies, from the history equations and inputs of the
clock. P2:L3685, L3719, L1968–1980. -/
theorem Gap.stageClause_of {n L : ℕ} (r : Del.Rules n L) {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs) (radius : ℕ)
    (hrad : r.moveRadius = (L+1)*(4*radius+2)) (hsp : r.pathSpeed = r.Cmove)
    (h1 : D.HistoryEquations r.φ r.t r.a₂ r.cut r.Cmove r.Pmove r.cDrop r.cPath)
    (h2 : D.HistoryInputs r.Cmove r.Pmove r.α r.s₀ radius)
    (hleg : ∀ i : Fin (r.schedule H β R).J, ((r.schedule H β R).grid hs false i).Legal) :
    Gap.StageClause r D := by
  obtain ⟨i1,i2,i3⟩ := h2 false
  obtain ⟨-,g1,g2,g3⟩ := h1 false
  have hone : ∀ (N : ℕ) (x y : Site N N), siteDist x y ≤ (L+1)*(siteDist x y+2) :=
      fun N x y => by nlinarith
  unfold Gap.StageClause
  rw [hrad,hsp]
  refine ⟨fun i => ?_,?_,?_⟩
  · let := (D.steps false i).order
    have hb := (g2 i).2.2.1.1
    refine ⟨Gap.geometry_of _ _ _ _ _ (g2 i).1 radius (L+1) (i2 i).radius ?_,(i2 i).incoming⟩
    intro x y
    rw [hb]
    exact Gap.fineDistance _ (hleg i) x y
  · let : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
    let := (r.schedule H β R).levelNeZero hs false 0
    let := (D.initial false).order
    have hb := g1.2.2.1.1
    refine ⟨Gap.geometry_of _ _ _ _ _ g1.1 radius (L+1) i1.radius ?_,i1.incoming⟩
    intro x y
    rw [hb]
    exact hone _ x y
  · let := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    let := (D.terminal false).order
    have hb := g3.2.2.1.1
    refine ⟨Gap.geometry_of _ _ _ _ _ g3.1 radius (L+1) i3.radius ?_,i3.incoming⟩
    intro x y
    rw [hb]
    exact hone _ x y

end SigmaModel
