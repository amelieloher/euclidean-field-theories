module

public import SigmaModel.Proofs.Step.ChangeBounds.RootGraph
public import SigmaModel.Proofs.Exp.Energy.Masks

/-! Pointwise bound for the kinetic mask difference, L2075–L2079. -/

public section

namespace SigmaModel.ChangeBudget

open Classical EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

@[expose] noncomputable def edgeAbs (e f : EdgeOf Lattice) : ℝ :=
  |R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2|

theorem edgeAbs_nonneg (e f : EdgeOf Lattice) : 0 ≤ edgeAbs R e f := abs_nonneg _

@[expose] noncomputable def rootChange (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) (V : Config Lattice n) : ℝ :=
  (∑ g ∈ R.sym,
    (Periods.plane.mask R.geom.rStar R.u (Restoration.turned g Y V) l.1 -
      Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
      R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned g Y V)) / R.sym.card

private theorem enabled_chord (hR : 0 < R.geom.rStar) (hu : 0 ≤ R.u)
    (e f : EdgeOf Lattice) (q : Config Lattice n)
    (hm : Periods.plane.mask R.geom.rStar R.u q e = 1) :
    ‖Periods.plane.diff q f‖ ≤
      R.u * Real.exp (2 / R.geom.rStar * (euclNorm (e.1 - f.1) + 1)) := by
  refine (mask_enabled_chord Periods.plane q hu hR hm f).trans ?_
  apply mul_le_mul_of_nonneg_left _ hu
  apply Real.exp_le_exp.mpr
  have h := (place_plane_le Periods.plane (edgePlace e) (edgePlace f)).trans
    (fine_place_bound e f)
  change Periods.plane.placeDist (Periods.plane.bondPlace e) (Periods.plane.bondPlace f) ≤ _ at h
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem endWeight_nonneg (e : EdgeOf Lattice) (Y : Lattice) :
    0 ≤ coarseEndWeight Periods.plane e Y := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

private theorem rootPart_bound (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n)
    {D : ℝ} (hD : ‖Periods.plane.diff V f‖ ≤ D) :
    ‖R.rootPart Y e f h V‖ ≤ coarseEndWeight Periods.plane e Y *
      edgeAbs R e f * edgeAbs R e h * D := by
  unfold Restoration.rootPart edgeAbs
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (endWeight_nonneg e Y)]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hinner := abs_real_inner_le_norm (Periods.plane.diff V f) (Periods.plane.diff V h)
  have h2 := chord_le_two Periods.plane V h
  have hD0 := (norm_nonneg _).trans hD
  have hinner' := hinner.trans (mul_le_mul hD h2 (norm_nonneg _) hD0)
  calc
    _ ≤ coarseEndWeight Periods.plane e Y / 2 *
        (|R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2| *
          |R.geom.edge R.lvl (toPlane (h.1-e.1)) e.2 h.2|) * (D * 2) :=
      mul_le_mul_of_nonneg_left hinner'
        (mul_nonneg (div_nonneg (endWeight_nonneg e Y) (by norm_num)) (by positivity))
    _ = _ := by ring

private theorem root_single_bound (hR : 0 < R.geom.rStar) (hu : 0 ≤ R.u)
    (Y : Lattice) (e f h : EdgeOf Lattice) (g : Bool × Bool × Bool)
    (hg : g ∈ R.sym) (V : Config Lattice n) :
    ‖(Periods.plane.mask R.geom.rStar R.u (Restoration.turned g Y V) e -
        Periods.plane.short R.u (R.squareGraph Y f h) V) *
      R.rootPart Y e f h (Restoration.turned g Y V)‖ ≤
    coarseEndWeight Periods.plane e Y * edgeAbs R e f * edgeAbs R e h *
      (R.u * Real.exp (2 / R.geom.rStar * (euclNorm (e.1 - f.1) + 1))) := by
  have hu' : R.u ≤ R.u * Real.exp (2 / R.geom.rStar * (euclNorm (e.1 - f.1) + 1)) :=
    le_mul_of_one_le_right hu (Real.one_le_exp
      (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) zero_le_one)))
  have hnn : 0 ≤ coarseEndWeight Periods.plane e Y * edgeAbs R e f * edgeAbs R e h *
      (R.u * Real.exp (2 / R.geom.rStar * (euclNorm (e.1 - f.1) + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (endWeight_nonneg _ _) (abs_nonneg _)) (abs_nonneg _))
      (by positivity)
  rcases mask_binary Periods.plane (Restoration.turned g Y V) R.u R.geom.rStar e with hm | hm
  · by_cases hS : Periods.plane.Short R.u (R.squareGraph Y f h) V
    · simp only [hm, Periods.short, ite_eq_left hS, zero_sub, neg_mul, one_mul, norm_neg]
      exact rootPart_bound R Y e f h _ ((squareGraph_short_chord R Y f h g hg V hS).trans hu')
    · simpa [hm, Periods.short, hS] using hnn
  · by_cases hS : Periods.plane.Short R.u (R.squareGraph Y f h) V
    · simpa [hm, Periods.short, hS] using hnn
    · simp only [hm, Periods.short, ite_eq_right hS, sub_zero, one_mul]
      exact rootPart_bound R Y e f h _ (enabled_chord R hR hu e f _ hm)

/-- The transferred root square carries one small chord, with an exponential weight
that leaves a positive fraction of the kernel decay available for support loads. -/
theorem rootChange_bound (hR : 0 < R.geom.rStar) (hu : 0 ≤ R.u)
    (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (V : Config Lattice n) :
    ‖rootChange R Y l V‖ ≤ coarseEndWeight Periods.plane l.1 Y *
      edgeAbs R l.1 l.2.1 * edgeAbs R l.1 l.2.2 *
      (R.u * Real.exp (2 / R.geom.rStar * (euclNorm (l.1.1 - l.2.1.1) + 1))) := by
  let N := coarseEndWeight Periods.plane l.1 Y * edgeAbs R l.1 l.2.1 *
    edgeAbs R l.1 l.2.2 *
      (R.u * Real.exp (2 / R.geom.rStar * (euclNorm (l.1.1 - l.2.1.1) + 1)))
  have hN : 0 ≤ N := by
    dsimp [N, edgeAbs]
    exact mul_nonneg (mul_nonneg (mul_nonneg (endWeight_nonneg _ _) (abs_nonneg _))
      (abs_nonneg _)) (by positivity)
  by_cases h : R.sym.Nonempty
  · have hp : (0 : ℝ) < R.sym.card := by exact_mod_cast h.card_pos
    unfold rootChange
    rw [norm_div, Real.norm_of_nonneg hp.le]
    apply (div_le_iff₀ hp).mpr
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ g ∈ R.sym, N := Finset.sum_le_sum fun g hg =>
        root_single_bound R hR hu Y l.1 l.2.1 l.2.2 g hg V
      _ = N * R.sym.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [rootChange, he] using hN

end SigmaModel.ChangeBudget
