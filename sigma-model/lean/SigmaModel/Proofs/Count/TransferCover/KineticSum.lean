module

public import SigmaModel.Proofs.Count.TransferCover.KineticDifference
public import SigmaModel.Proofs.Count.TransferCover.QuadraticDifference
public import SigmaModel.Proofs.Count.TransferCover.AnchorWeight

/-! Absolute summation for the kinetic mask transfers (L7023–L7027). -/

public section

namespace SigmaModel.CountTransferCover

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The output root row used by a restoration. -/
@[expose] def rootRow (R : Restoration 𝕜 n) (e f : EdgeOf Lattice) : ℝ :=
  R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2

/-- Absolute summability of the kinetic mask-change contributions follows
from the absolute row budgets of the edge kernel. -/
theorem maskedRootContribution_summable (R : Restoration 𝕜 n) (Y : Lattice)
    (V : Config Lattice n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B) :
    (Summable fun l => ‖R.maskedRootContribution Y l V‖) ∧
      (∑' l, ‖R.maskedRootContribution Y l V‖) ≤ 8 * B ^ 2 := by
  let w := fun e => 2 * coarseEndWeight Periods.plane e Y
  let a (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    ‖rootRow R e p.1‖ * ‖rootRow R e p.2‖
  have hw0 (e : EdgeOf Lattice) : 0 ≤ w e := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have ha0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ a e p :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha (e : EdgeOf Lattice) : Summable (a e) :=
    (h e).mul_of_nonneg (h e) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hab (e : EdgeOf Lattice) : (∑' p, a e p) ≤ B ^ 2 := by
    rw [(ha e).tsum_prod]
    simp only [a, (h e).tsum_mul_left, (h e).tsum_mul_right]
    rw [pow_two]
    exact mul_le_mul (hb e) (hb e) (tsum_nonneg fun _ => norm_nonneg _) hB
  obtain ⟨hw, hwb⟩ := coarseEndWeight_row_bound Periods.plane Y
  have hww : Summable w := hw.mul_left 2
  have hws : (∑' e, w e) ≤ 8 := by
    dsimp [w]
    rw [hw.tsum_mul_left]
    linarith
  obtain ⟨hs, hsum⟩ := tsum_weighted_rows_le w a hww hw0 ha0 ha (B ^ 2) (sq_nonneg _) hab
  have hdom (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      ‖R.maskedRootContribution Y l V‖ ≤ w l.1 * a l.1 l.2 := by
    simpa [w, a, rootRow, Real.norm_eq_abs, abs_mul] using R.maskedRootContribution_abs_le Y l V
  have hm := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨hm, (hm.tsum_le_tsum hdom hs).trans (hsum.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right hws (sq_nonneg _)

/-- The quadratic coefficient difference multiplied by its common anchor weight. -/
@[expose] noncomputable def rootDifferenceMass (R S : Restoration 𝕜 n) (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) : ℝ :=
  2 * coarseEndWeight Periods.plane l.1 Y *
    ‖rootRow R l.1 l.2.1 * rootRow R l.1 l.2.2 -
        rootRow S l.1 l.2.1 * rootRow S l.1 l.2.2‖

theorem rootDifferenceMass_nonneg (R S : Restoration 𝕜 n) (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
    0 ≤ rootDifferenceMass R S Y l := by
  have hw : 0 ≤ coarseEndWeight Periods.plane l.1 Y := by
    unfold coarseEndWeight
    split_ifs <;> norm_num
  unfold rootDifferenceMass
  positivity

/-- The quadratic difference majorant has a uniform absolute anchor budget. -/
theorem rootDifferenceMass_sum_le (R S : Restoration 𝕜 n) (Y : Lattice)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hF : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hFb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B)
    (hG : ∀ e, Summable fun f => ‖rootRow S e f‖)
    (hGb : ∀ e, (∑' f, ‖rootRow S e f‖) ≤ B)
    (hD : ∀ e, (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ t) :
    Summable (rootDifferenceMass R S Y) ∧
      (∑' l, rootDifferenceMass R S Y l) ≤ 16 * B * t := by
  let w := fun e => 2 * coarseEndWeight Periods.plane e Y
  let a (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    ‖rootRow R e p.1 * rootRow R e p.2 - rootRow S e p.1 * rootRow S e p.2‖
  have hw0 (e : EdgeOf Lattice) : 0 ≤ w e := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have ha0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ a e p :=
    norm_nonneg _
  have hprod (e : EdgeOf Lattice) := tsum_norm_mul_sub_mul_le
    (rootRow R e) (rootRow S e) (hF e) (hG e)
  have ha (e : EdgeOf Lattice) : Summable (a e) := (hprod e).1
  have hab (e : EdgeOf Lattice) : (∑' p, a e p) ≤ 2 * B * t := by
    refine (hprod e).2.trans ?_
    have hh := mul_le_mul (hD e) (add_le_add (hFb e) (hGb e))
      (add_nonneg (tsum_nonneg fun _ => norm_nonneg _)
        (tsum_nonneg fun _ => norm_nonneg _)) ht
    exact hh.trans_eq (by ring)
  obtain ⟨hw, hwb⟩ := coarseEndWeight_row_bound Periods.plane Y
  have hww : Summable w := hw.mul_left 2
  have hws : (∑' e, w e) ≤ 8 := by
    dsimp [w]
    rw [hw.tsum_mul_left]
    linarith
  obtain ⟨hW, hWb⟩ := tsum_weighted_rows_le w a hww hw0 ha0 ha (2 * B * t)
    (by positivity) hab
  refine ⟨hW, hWb.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hws (show 0 ≤ 2 * B * t by positivity)).trans_eq (by ring)

/-- At common mask geometry the kinetic mask-change row is Lipschitz in
the absolute row difference of the output roots. -/
theorem kineticMask_diff_sum_le (R S : Restoration 𝕜 n)
    (hs : R.sym = S.sym) (hu : R.u = S.u) (hM : R.M = S.M)
    (hc : R.geom.c₀ = S.geom.c₀) (hd : R.geom.dStar = S.geom.dStar)
    (hR : R.geom.rStar = S.geom.rStar) (Y : Lattice) (V : Config Lattice n)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hF : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hFb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B)
    (hG : ∀ e, Summable fun f => ‖rootRow S e f‖)
    (hGb : ∀ e, (∑' f, ‖rootRow S e f‖) ≤ B)
    (hD : ∀ e, (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ t) :
    (Summable fun P => ‖R.energyChange Y P V - S.energyChange Y P V‖) ∧
      (∑' P, ‖R.energyChange Y P V - S.energyChange Y P V‖) ≤ 16 * B * t := by
  obtain ⟨hW, hWb⟩ := rootDifferenceMass_sum_le R S Y B t hB ht hF hFb hG hGb hD
  have hdom (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      ‖R.maskedRootContribution Y l V - S.maskedRootContribution Y l V‖ ≤
        rootDifferenceMass R S Y l := by
    simpa only [rootDifferenceMass, rootRow, Restoration.maskedRootContribution,
      Real.norm_eq_abs] using R.maskedRootAvg_sub_le S hs hu hR Y l.1 l.2.1 l.2.2 V
  have hm := hW.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hE := R.energyChange_sub_sum_le S hs hu hM hc hd Y V
    (maskedRootContribution_summable R Y V B hB hF hFb).1
    (maskedRootContribution_summable S Y V B hB hG hGb).1
  exact ⟨hE.1, hE.2.trans ((hm.tsum_le_tsum hdom hW).trans hWb)⟩

/-- Absolute kinetic mask-change rows are uniformly bounded, including
the local surrogate term. -/
theorem energyChange_abs_sum_le (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hFb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B) :
    (Summable fun P => ‖R.energyChange Y P V‖) ∧
      (∑' P, ‖R.energyChange Y P V‖) ≤
      16 * B ^ 2 + 4 * (4 * |R.geom.c₀| + 2 * |R.geom.dStar * R.u|) := by
  classical
  let S : Restoration 𝕜 n := { R with geom := {R.geom with edge := fun _ _ _ _ => 0} }
  have hG (e : EdgeOf Lattice) : Summable fun f => ‖rootRow S e f‖ := by
    simp [S, rootRow]
  have hGb (e : EdgeOf Lattice) : (∑' f, ‖rootRow S e f‖) ≤ B := by
    simpa [S, rootRow] using hB
  have hD (e : EdgeOf Lattice) : (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ B := by
    simpa [S, rootRow] using hFb e
  obtain ⟨hd, hdb⟩ := kineticMask_diff_sum_le R S rfl rfl rfl rfl rfl rfl Y V
    B B hB hB hF hFb hG hGb hD
  let c := 4 * |R.geom.c₀| + 2 * |R.geom.dStar * R.u|
  let a (e : EdgeOf Lattice) := surrogate R.geom.c₀ R.geom.dStar R.u
      ‖Periods.plane.diff V e‖ -
      (Periods.plane.short R.u (R.star Y) V : ℝ) *
        (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2)
  have ha (e : EdgeOf Lattice) : |a e| ≤ c := by
    have hch : ‖Periods.plane.diff V e‖ ≤ 2 := by
      unfold Periods.diff
      simpa [one_add_one_eq_two] using
        norm_sub_le (V (Periods.plane.tip e) : Amb n) (V e.1 : Amb n)
    have hsq : ‖Periods.plane.diff V e‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (Periods.plane.diff V e), hch]
    have hlocal : |R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2| ≤ 2 * |R.geom.c₀| := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖Periods.plane.diff V e‖),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (abs_nonneg R.geom.c₀)]
    unfold a c
    refine (abs_sub _ _).trans ?_
    have hsur : |surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖| ≤
        2 * |R.geom.c₀| + 2 * |R.geom.dStar * R.u| := by
      unfold surrogate
      split_ifs
      · exact hlocal.trans (le_add_of_nonneg_right (by positivity))
      · rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        nlinarith [mul_le_mul_of_nonneg_left hch (abs_nonneg (R.geom.dStar * R.u)),
          abs_nonneg R.geom.c₀]
    have hshort :
        |(Periods.plane.short R.u (R.star Y) V : ℝ) *
          (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2)| ≤ 2 * |R.geom.c₀| := by
      unfold Periods.short
      split_ifs <;> simp [hlocal]
    linarith
  have he (P : Finset Lattice) :
      S.energyChange Y P V = if P = Periods.plane.ball R.M Y then
        ((∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y * a e : ℝ) : 𝕜) else 0 := by
    classical
    have hstar : S.star Y = R.star Y := by
      simp only [S, Restoration.star, Restoration.graph]
    unfold Restoration.energyChange
    rw [hstar]
    by_cases hp : P = Periods.plane.ball R.M Y <;>
      simp [S, Restoration.rootPart, a, hp]
  have hS : Summable fun P => ‖S.energyChange Y P V‖ := by
    apply summable_of_ne_finset_zero (s := {Periods.plane.ball R.M Y})
    intro P hP
    have hp : P ≠ Periods.plane.ball R.M Y := by simpa using hP
    simp [he, hp]
  have hSb : (∑' P, ‖S.energyChange Y P V‖) ≤ 4 * c := by
    rw [tsum_eq_sum (s := {Periods.plane.ball R.M Y}) (fun P hP => by
      have hp : P ≠ Periods.plane.ball R.M Y := by simpa using hP
      simp [he, hp])]
    simp only [Finset.sum_singleton, he, ite_true, RCLike.norm_ofReal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hw0 (e : EdgeOf Lattice) : 0 ≤ coarseEndWeight Periods.plane e Y := by
      unfold coarseEndWeight
      split_ifs <;> norm_num
    calc
      _ ≤ ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y * c := by
        apply Finset.sum_le_sum
        intro e _
        rw [abs_mul, abs_of_nonneg (hw0 e)]
        exact mul_le_mul_of_nonneg_left (ha e) (hw0 e)
      _ = (∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y) * c := by
        rw [Finset.sum_mul]
      _ ≤ _ := by
        obtain ⟨hw, hwb⟩ := coarseEndWeight_row_bound Periods.plane Y
        exact mul_le_mul_of_nonneg_right
          ((hw.sum_le_tsum (R.star Y) (fun e _ => hw0 e)).trans hwb) (by unfold c; positivity)
  have hdom (P : Finset Lattice) : ‖R.energyChange Y P V‖ ≤
      ‖R.energyChange Y P V - S.energyChange Y P V‖ + ‖S.energyChange Y P V‖ := by
    calc
      _ = ‖(R.energyChange Y P V - S.energyChange Y P V) + S.energyChange Y P V‖ := by
        rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h := (hd.add hS).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨h, (h.tsum_le_tsum hdom (hd.add hS)).trans ?_⟩
  rw [hd.tsum_add hS]
  exact add_le_add (hdb.trans_eq (by ring)) hSb

end SigmaModel.CountTransferCover

