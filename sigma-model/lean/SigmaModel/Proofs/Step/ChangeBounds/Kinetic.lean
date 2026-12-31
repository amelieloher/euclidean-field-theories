module

public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Step.ChangeBounds.Mask
public import SigmaModel.Proofs.Step.ChangeBounds.ChangeAssembly
public import SigmaModel.Proofs.Exp.Invariant.MeasurableEnergy
public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry

/-! # Kinetic mask-change geometry (L2075–L2079, L2133–L2137). -/

public section

namespace SigmaModel.ChangeBoundsProof
open Classical ObsTorus FormalContraction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem ball_mem (Y x : Lattice) (M : ℕ) (hx : euclNorm (x - Y) ≤ M) :
    x ∈ Periods.plane.ball M Y := by
  simpa [Periods.ball, Periods.plane] using (Tools.mem_plane_ball Y x M).mpr hx

theorem star_in_ball (Y : Lattice) (hM : 1 ≤ R.M) :
    R.star Y ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y) := by
  intro e he
  have hn : euclNorm (e.1 - Y) ≤ 1 ∧ euclNorm (Periods.plane.tip e - Y) ≤ 1 := by
    change euclNorm (e.1 - Y) ≤ 1 ∧ euclNorm (e.1 + unitStep e.2 - Y) ≤ 1
    rcases (star_mem R Y e).mp he with h | h
    · rw [h, add_sub_cancel_left, norm_units, sub_self]
      simp [euclNorm]
    · change e.1 + unitStep e.2 = Y at h
      rw [← h, sub_self, show e.1 - (e.1 + unitStep e.2) = -unitStep e.2 by abel,
        euclNorm_neg, norm_units]
      simp [euclNorm]
  have hM' : (1 : ℝ) ≤ R.M := by exact_mod_cast hM
  have hb := ball_mem Y e.1 R.M (hn.1.trans hM')
  have ht := ball_mem Y (Periods.plane.tip e) R.M (hn.2.trans hM')
  simpa [Periods.bondsIn] using And.intro hb ht

theorem turned_measurable (γ : Bool × Bool × Bool) (Y : Lattice) :
    Measurable (Restoration.turned (n := n) γ Y) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem rootPart_measurable (Y : Lattice) (e f h : EdgeOf Lattice)
    (γ : Bool × Bool × Bool) :
    Measurable (fun V => R.rootPart Y e f h (Restoration.turned γ Y V)) := by
  unfold Restoration.rootPart
  exact (ExpInvariant.measurable_inner
    (ExpInvariant.measurable_diff Periods.plane (turned_measurable γ Y) f)
    (ExpInvariant.measurable_diff Periods.plane (turned_measurable γ Y) h)).const_mul _

private theorem turned_rot (γ : Bool × Bool × Bool) (Y : Lattice)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config Lattice n) :
    Restoration.turned γ Y (rotConfig g V) = rotConfig g (Restoration.turned γ Y V) := rfl

theorem rootPart_congr (Y : Lattice) (e f h : EdgeOf Lattice)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ R.sym)
    {V W : Config Lattice n}
    (hVW : ∀ x ∈ Periods.plane.sites (R.squareGraph Y f h), V x = W x) :
    R.rootPart Y e f h (Restoration.turned γ Y V) =
      R.rootPart Y e f h (Restoration.turned γ Y W) := by
  obtain ⟨hf₁, hf₂, hh₁, hh₂⟩ := squareGraph_reads R Y f h hγ
  simp only [Restoration.rootPart, Periods.diff, Restoration.turned,
    hVW _ hf₁, hVW _ hf₂, hVW _ hh₁, hVW _ hh₂]

theorem rootPart_rot (Y : Lattice) (e f h : EdgeOf Lattice)
    (γ : Bool × Bool × Bool) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config Lattice n) :
    R.rootPart Y e f h (Restoration.turned γ Y (rotConfig g V)) =
      R.rootPart Y e f h (Restoration.turned γ Y V) := by
  simp only [Restoration.rootPart, turned_rot, ExpInvariant.diff_rot, g.inner_map_map]

private noncomputable def starChange : ChangeFamily ℝ n Lattice := fun Y P V =>
  if P = Periods.plane.ball R.M Y then ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
    (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
      Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
  else 0

private theorem starChange_supported (hM : 1 ≤ R.M) :
    (starChange R).IsSupported Periods.plane R.u := by
  classical
  constructor
  · intro Y P
    unfold starChange
    split
    · apply Finset.measurable_sum
      intro e _
      have hd := (ExpInvariant.measurable_diff Periods.plane (n := n) measurable_id e).norm
      exact ((ExpInvariant.measurable_surrogate _ _ _ hd).sub
        ((short_measurable Periods.plane R.u (R.star Y)).mul
          ((hd.pow_const 2).const_mul R.geom.c₀ |>.div_const 2))).const_mul _
    · exact measurable_const
  · intro Y P V W hVW
    unfold starChange
    split
    · rename_i he
      subst P
      apply Finset.sum_congr rfl
      intro e he
      have hb : e.1 ∈ Periods.plane.ball R.M Y ∧
          Periods.plane.tip e ∈ Periods.plane.ball R.M Y := by
        simpa [Periods.bondsIn] using star_in_ball R Y hM he
      have hd : Periods.plane.diff V e = Periods.plane.diff W e := by
        simp only [Periods.diff, hVW _ hb.1, hVW _ hb.2]
      rw [hd, short_eq_of_agree Periods.plane R.u
        (sites_subset_of_bondsIn Periods.plane (star_in_ball R Y hM)) hVW]
    · rfl
  · intro Y P g V
    simp only [starChange, ExpInvariant.diff_rot, g.norm_map, short_rot]
  · intro Y P V hn
    unfold starChange at hn
    split at hn
    · rename_i he
      rw [he]
      exact Tools.projected_ball_connected Periods.plane Y R.M
    · exact (hn rfl).elim
  · intro Y P V hs
    unfold starChange
    split
    · rename_i he
      subst P
      have hh : Periods.plane.Short R.u (R.star Y) V := fun e he => hs e (star_in_ball R Y hM he)
      apply Finset.sum_eq_zero
      intro e he
      simp only [surrogate, ite_eq_left (hh e he), Periods.short, ite_eq_left hh,
        one_mul, sub_self, mul_zero]
    · rfl

private noncomputable def rootChange (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
    ChangeFamily ℝ n Lattice := fun Y P V =>
  if Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P then
    (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
      Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
        R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)) / R.sym.card else 0

private theorem rootChange_supported (hR : 0 < R.geom.rStar) (hu : 0 < R.u)
    (hM : R.geom.rStar * Real.log (2 / R.u) + 3 ≤ R.M)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
    (rootChange R l).IsSupported Periods.plane R.u := by
  classical
  rcases l with ⟨e, f, h⟩
  constructor
  · intro Y P
    unfold rootChange
    split
    · refine (Finset.measurable_sum _ fun γ _ => ?_).div_const _
      exact ((ExpInvariant.measurable_mask Periods.plane _ _ (turned_measurable γ Y) e).sub
        (short_measurable Periods.plane _ _)).mul (rootPart_measurable R Y e f h γ)
    · exact measurable_const
  · intro Y P V W hVW
    unfold rootChange
    split
    · rename_i hP
      subst P
      congr 1
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases he : e.1 = Y ∨ Periods.plane.tip e = Y
      · have hm := (mask_turn_geometry R Y e γ hR hu hM he).1
          (x := V) (y := W) (fun x hx => hVW x (Finset.mem_union_left _ hx))
        change Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e =
          Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y W) e at hm
        dsimp only [Prod.fst, Prod.snd]
        rw [hm, short_eq_of_agree Periods.plane R.u Finset.subset_union_right hVW,
          rootPart_congr R Y e f h hγ (fun x hx => hVW x (Finset.mem_union_right _ hx))]
      · push Not at he
        simp [Restoration.rootPart, coarseEndWeight, he.1, he.2]
    · rfl
  · intro Y P g V
    simp only [rootChange, turned_rot, ExpInvariant.mask_rot, short_rot]
    split
    · congr 1
      apply Finset.sum_congr rfl
      intro γ _
      rw [← turned_rot, rootPart_rot]
    · rfl
  · intro Y P V hn
    unfold rootChange at hn
    split at hn
    · rename_i hP
      rw [← hP]
      have hs : Periods.plane.Connected (Periods.plane.sites (R.squareGraph Y f h)) :=
        graph_connected R Y _
      have ha : Y ∈ Periods.plane.sites (R.squareGraph Y f h) := graph_anchor R Y _
      have hc := LocRegionDifference.connected_union_of_common Periods.plane
        (Tools.projected_ball_connected Periods.plane Y R.M) hs
        (ball_mem Y Y R.M (by simp [euclNorm])) ha
      convert hc using 1
      ext x
      simp only [Finset.mem_union]
      rfl
    · exact (hn rfl).elim
  · intro Y P V hs
    unfold rootChange
    split
    · rename_i hP
      subst P
      have hg : Periods.plane.Short R.u (R.squareGraph Y f h) V := fun e he =>
        hs e (bondsIn_of_sites_subset Periods.plane Finset.subset_union_right he)
      have hb : Periods.plane.Short R.u (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V := by
        intro e he
        apply hs
        exact bondsIn_of_sites_subset Periods.plane
          ((sites_subset_of_bondsIn Periods.plane (Finset.Subset.refl _)).trans
            Finset.subset_union_left) he
      have hz : (∑ γ ∈ R.sym,
          (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e -
            Periods.plane.short R.u (R.squareGraph Y f h) V) *
              R.rootPart Y e f h (Restoration.turned γ Y V)) = 0 := by
        apply Finset.sum_eq_zero
        intro γ _
        by_cases he : e.1 = Y ∨ Periods.plane.tip e = Y
        · have hm := (mask_turn_geometry R Y e γ hR hu hM he).2 V hb
          change Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e = 1 at hm
          rw [hm, Periods.short, ite_eq_left hg, sub_self, zero_mul]
        · push Not at he
          simp [Restoration.rootPart, coarseEndWeight, he.1, he.2]
      rw [hz, zero_div]
    · rfl

theorem energyChange_supported (hR : 0 < R.geom.rStar) (hu : 0 < R.u)
    (hM₀ : 1 ≤ R.M) (hM : R.geom.rStar * Real.log (2 / R.u) + 3 ≤ R.M) :
    R.energyChange.IsSupported Periods.plane R.u := by
  exact ((starChange_supported R hM₀).add
    (ChangeFamily.IsSupported.tsum (rootChange_supported R hR hu hM))).ofReal

end SigmaModel.ChangeBoundsProof


