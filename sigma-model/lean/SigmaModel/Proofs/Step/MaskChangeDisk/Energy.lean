module

public import SigmaModel.Proofs.Count.TransferCover.QuadraticDifference
public import SigmaModel.Proofs.Count.TransferCover.AnchorWeight
public import SigmaModel.Proofs.Count.TransferCover.RootDifference
public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Absolute energy mask changes for RestoredMaskChangeDiskSums, L2075–L2080, L7023. -/

public section

namespace SigmaModel

open Classical

private noncomputable def rootContribution {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) (V : Config Lattice n) : ℝ :=
  (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
    Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
    R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)) / R.sym.card

private theorem rootContribution_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) (V : Config Lattice n) :
    ‖rootContribution R Y l V‖ ≤ 2 * coarseEndWeight Periods.plane l.1 Y *
      |R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
        R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2| := by
  let w := coarseEndWeight Periods.plane l.1 Y
  let A := R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
    R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2
  have hw : 0 ≤ w := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have hd (W : Config Lattice n) (g : EdgeOf Lattice) : ‖Periods.plane.diff W g‖ ≤ 2 := by
    unfold Periods.diff
    simpa [one_add_one_eq_two] using
      norm_sub_le (W (Periods.plane.tip g) : Amb n) (W g.1 : Amb n)
  have hroot (W : Config Lattice n) : |R.rootPart Y l.1 l.2.1 l.2.2 W| ≤ 2 * w * |A| := by
    have hi : |inner ℝ (Periods.plane.diff W l.2.1) (Periods.plane.diff W l.2.2)| ≤ 4 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc
        _ ≤ 2 * 2 := mul_le_mul (hd W _) (hd W _) (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    change |w / 2 * A * inner ℝ (Periods.plane.diff W l.2.1)
      (Periods.plane.diff W l.2.2)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hw (by norm_num))]
    exact (mul_le_mul_of_nonneg_left hi (mul_nonneg (by positivity) (abs_nonneg A))).trans_eq
      (by ring)
  let f (γ : Bool × Bool × Bool) :=
    (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
      (Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V : ℝ)) *
        R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)
  have hf (γ : Bool × Bool × Bool) : |f γ| ≤ 2 * w * |A| := by
    have hm : |Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
        (Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V : ℝ)| ≤ 1 := by
      unfold Periods.mask Periods.short
      split_ifs <;> norm_num
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hroot _)
  change ‖(∑ γ ∈ R.sym, f γ) / R.sym.card‖ ≤ 2 * w * |A|
  by_cases hcard : R.sym.card = 0
  · simp only [hcard, Nat.cast_zero, div_zero, norm_zero]
    positivity
  have hcard' : 0 < (R.sym.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hcard', div_le_iff₀ hcard']
  calc
    _ ≤ ∑ γ ∈ R.sym, |f γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ R.sym, 2 * w * |A| := Finset.sum_le_sum fun γ _ => hf γ
    _ = _ := by simp [mul_comm]

private theorem root_summable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n) (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ e : EdgeOf Lattice,
      Summable fun f : EdgeOf Lattice =>
        ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖)
    (hb : ∀ e : EdgeOf Lattice,
      (∑' f : EdgeOf Lattice, ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B) :
    Summable fun l => ‖rootContribution R Y l V‖ := by
  let w := fun e => 2 * coarseEndWeight Periods.plane e Y
  let a (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    ‖R.geom.edge R.lvl (toPlane (p.1.1 - e.1)) e.2 p.1.2‖ *
      ‖R.geom.edge R.lvl (toPlane (p.2.1 - e.1)) e.2 p.2.2‖
  have hw0 (e : EdgeOf Lattice) : 0 ≤ w e := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have ha0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ a e p :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha (e : EdgeOf Lattice) : Summable (a e) :=
    (hr e).mul_of_nonneg (hr e) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hab (e : EdgeOf Lattice) : (∑' p, a e p) ≤ B ^ 2 := by
    rw [(ha e).tsum_prod]
    simp only [a, (hr e).tsum_mul_left, (hr e).tsum_mul_right]
    rw [pow_two]
    exact mul_le_mul (hb e) (hb e) (tsum_nonneg fun _ => norm_nonneg _) hB
  have hw : Summable w := (coarseEndWeight_row_bound Periods.plane Y).1.mul_left 2
  obtain ⟨hs, _⟩ := tsum_weighted_rows_le w a hw hw0 ha0 ha
    (B ^ 2) (sq_nonneg _) hab
  exact hs.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun l => by
      simpa [w, a, Real.norm_eq_abs, abs_mul] using rootContribution_le R Y l V

/-- The kinetic mask changes are absolutely summable at a fixed anchor whenever
the edge kernel has a uniform absolute row bound. -/
theorem Restoration.energyChange_summable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n) (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ e : EdgeOf Lattice,
      Summable fun f : EdgeOf Lattice =>
        ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖)
    (hb : ∀ e : EdgeOf Lattice,
      (∑' f : EdgeOf Lattice, ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B) :
    Summable fun P => ‖R.energyChange Y P V‖ := by
  let key (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :=
    Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)
  let f := fun l => rootContribution R Y l V
  have hf : Summable fun l => ‖f l‖ := root_summable R Y V B hB hr hb
  let c := ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
      (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
        Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
  let d (P : Finset Lattice) : ℝ := if P = Periods.plane.ball R.M Y then c else 0
  have hd : Summable fun P => ‖d P‖ := by
    apply summable_of_ne_finset_zero (s := {Periods.plane.ball R.M Y})
    intro P hP
    simp [d, Finset.notMem_singleton.mp hP]
  let N (P : Finset Lattice) := ∑' l : {l // key l = P}, ‖f l.1‖
  have hN : Summable N := (hf.hasSum.tsum_fiberwise key).summable
  apply (hd.add hN).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro P
  have he : (∑' l, if key l = P then f l else 0) =
      ∑' l : {l // key l = P}, f l.1 := by
    let e : {l // key l = P} ≃ ↥({l | key l = P} : Set _) :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    symm
    calc
      _ = ∑' l : ↥({l | key l = P} : Set _), f l := e.tsum_eq _
      _ = ∑' l, Set.indicator {l | key l = P} f l := tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro l
        by_cases hl : key l = P <;> simp [Set.indicator, hl]
  unfold Restoration.energyChange
  rw [RCLike.norm_ofReal, ← Real.norm_eq_abs]
  have hloc : (if P = Periods.plane.ball R.M Y then
      ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
        (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
          Periods.plane.short R.u (R.star Y) V *
            (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2)) else 0) = d P := by
    by_cases hp : P = Periods.plane.ball R.M Y <;> simp [d, c, hp]
  have hgroup : (∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
      if Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P then
        (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
          Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
            R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)) / R.sym.card else 0) =
      ∑' l : {l // key l = P}, f l.1 := by
    rw [← he]
    apply tsum_congr
    intro l
    by_cases hl : key l = P
    · have hl' : Periods.plane.ball R.M Y ∪
          Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P := hl
      simp [hl, hl', f, rootContribution]
    · have hl' : Periods.plane.ball R.M Y ∪
          Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) ≠ P := hl
      simp [hl, hl']
  rw [hloc, hgroup]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl (norm_tsum_le_tsum_norm (hf.subtype (fun l => key l = P))))

namespace MaskChangeDisk

theorem energy_rows {n L k : ℕ} {Cl : StepClass} {σ : ℕ → ℕ → ℝ}
    {a W Kc P H : ℝ} {X : StepData} (hCl : Cl.IsValid)
    (hX : X.IsRegular Cl n L σ a W Kc P H k) :
    ∀ e : EdgeOf Lattice,
      Summable (fun f : EdgeOf Lattice =>
        ‖X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ∧
      (∑' f : EdgeOf Lattice,
        ‖X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ Cl.B := by
  obtain ⟨ε, κ, C, hS, hR, _⟩ := hX.kernels
  intro e
  simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane] using
    EdgeCoef.distLe_row hCl.c_pos.le hR.root'.bound e

end MaskChangeDisk
end SigmaModel



