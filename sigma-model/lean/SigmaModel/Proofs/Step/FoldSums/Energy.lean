module

public import SigmaModel.Proofs.Step.FoldSums.Grouping
public import SigmaModel.Proofs.Step.FoldSums.EnergyRows

/-! Absolute energy values and mask changes for RestoreFoldSums (L2068–L2079). -/

public section

namespace SigmaModel.FoldSums

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private abbrev Edge := EdgeOf Lattice
private abbrev Triple := Edge × Edge × Edge

private theorem weight_nonneg (Y : Lattice) (e : Edge) :
    0 ≤ coarseEndWeight Periods.plane e Y := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

private theorem average_abs_le {ι : Type} (S : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ S, |f i| ≤ B) :
    |(∑ i ∈ S, f i) / S.card| ≤ B := by
  by_cases hs : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc
        _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum hf
        _ = _ := by simp [mul_comm])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hB]

private theorem diagonal_summable (Y : Lattice) (c : ℝ) :
    Summable fun l : Triple => if l.2.1 = l.1 ∧ l.2.2 = l.1 then
      2 * coarseEndWeight Periods.plane l.1 Y * |c| else 0 := by
  let w (e : Edge) := 2 * coarseEndWeight Periods.plane e Y * |c|
  have hw : Summable w :=
    ((coarseEndWeight_row_bound Periods.plane Y).1.mul_left 2).mul_right |c|
  have hrow (e : Edge) : Summable (fun p : Edge × Edge =>
      if p = (e,e) then w e else 0) := by
    apply summable_of_ne_finset_zero (s := {(e,e)})
    intro p hp
    simp [Finset.notMem_singleton.mp hp]
  have hprod : Summable (fun l : Triple => if l.2 = (l.1,l.1) then w l.1 else 0) := by
    apply (summable_prod_of_nonneg (fun l => ?_)).mpr
    · refine ⟨hrow, ?_⟩
      convert hw using 1
      funext e
      rw [tsum_eq_single (e,e)]
      · simp
      · intro p hp
        simp [hp]
    · split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg Y _)) (abs_nonneg _)
      · exact le_rfl
  simpa only [Prod.ext_iff, w] using hprod

private theorem chord_le_two (V : Config Lattice n) (e : Edge) :
    ‖Periods.plane.diff V e‖ ≤ 2 := by
  unfold Periods.diff
  simpa [one_add_one_eq_two] using
    norm_sub_le (V (Periods.plane.tip e) : Amb n) (V e.1 : Amb n)

private theorem rootPart_abs_le (R : Restoration 𝕜 n) (Y : Lattice)
    (l : Triple) (V : Config Lattice n) :
    |R.rootPart Y l.1 l.2.1 l.2.2 V| ≤
      2 * coarseEndWeight Periods.plane l.1 Y *
        (‖R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2‖ *
         ‖R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2‖) := by
  have hi : |inner ℝ (Periods.plane.diff V l.2.1) (Periods.plane.diff V l.2.2)| ≤ 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [mul_le_mul (chord_le_two V l.2.1) (chord_le_two V l.2.2)
      (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))]
  unfold Restoration.rootPart
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (weight_nonneg Y l.1) (by norm_num))]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hi
      (mul_nonneg (div_nonneg (weight_nonneg Y l.1) (by norm_num))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = _ := by ring

private theorem squarePart_abs_le (R : Restoration 𝕜 n) (Y : Lattice)
    (l : Triple) (V : Config Lattice n) :
    |R.squarePart Y l.1 l.2.1 l.2.2 V| ≤
      (if l.2.1 = l.1 ∧ l.2.2 = l.1 then
        2 * coarseEndWeight Periods.plane l.1 Y * |R.geom.c₀| else 0) +
      2 * coarseEndWeight Periods.plane l.1 Y *
        (‖R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2‖ *
         ‖R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2‖) := by
  unfold Restoration.squarePart
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · have hd := chord_le_two V l.1
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (weight_nonneg Y _) (by norm_num)),
        abs_of_nonneg (sq_nonneg ‖Periods.plane.diff V l.1‖)]
      have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      calc
        _ ≤ (coarseEndWeight Periods.plane l.1 Y / 2 * |R.geom.c₀|) * (2 : ℝ)^2 :=
          mul_le_mul_of_nonneg_left hd2
            (mul_nonneg (div_nonneg (weight_nonneg Y l.1) (by norm_num)) (abs_nonneg _))
        _ = _ := by ring
    · simp
  · exact rootPart_abs_le R Y l V

/-- The unmasked grouped energy converges absolutely everywhere. -/
theorem energyRaw_summable (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ e : EdgeOf Lattice, Summable fun f : EdgeOf Lattice =>
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖)
    (hb : ∀ e : EdgeOf Lattice, (∑' f : EdgeOf Lattice,
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B) :
    Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) => ‖R.energyRaw Y p.1 p.2 V‖ := by
  let K (e f : Edge) := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
  let d (l : Triple) := if l.2.1 = l.1 ∧ l.2.2 = l.1 then
    2 * coarseEndWeight Periods.plane l.1 Y * |R.geom.c₀| else 0
  let a (l : Triple) := 2 * coarseEndWeight Periods.plane l.1 Y *
    (‖K l.1 l.2.1‖ * ‖K l.1 l.2.2‖)
  have hda (l : Triple) : 0 ≤ d l + a l := by
    have hw := weight_nonneg Y l.1
    unfold d a
    split_ifs <;> positivity
  have hs : Summable fun l : Triple => ‖R.squareAvg Y l.1 l.2.1 l.2.2 V‖ := by
    apply ((diagonal_summable Y R.geom.c₀).add
      (root_majorant K Y B hB hr hb)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro l
    rw [Real.norm_eq_abs, Restoration.squareAvg]
    exact average_abs_le _ _ (hda l)
      (fun γ _ => squarePart_abs_le R Y l (Restoration.turned γ Y V))
  let key (l : Triple) :=
    (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2), R.squareGraph Y l.2.1 l.2.2)
  let f (l : Triple) := R.squareAvg Y l.1 l.2.1 l.2.2 V
  apply (summable_norm_grouped key f hs).congr
  intro p
  rw [Restoration.energyRaw, RCLike.norm_ofReal, ← Real.norm_eq_abs,
    ← tsum_group_indicator key f p]
  congr 1
  apply tsum_congr
  intro l
  by_cases he : R.squareGraph Y l.2.1 l.2.2 = p.2
  · simp [key, f, he, Prod.ext_iff]
  · simp [key, f, he, Prod.ext_iff]

/-- The grouped kinetic mask transfers converge absolutely at every configuration. -/
theorem energyChange_summable (R : Restoration 𝕜 n) (Y : Lattice)
    (V : Config Lattice n) (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ e : EdgeOf Lattice, Summable fun f : EdgeOf Lattice =>
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖)
    (hb : ∀ e : EdgeOf Lattice, (∑' f : EdgeOf Lattice,
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B) :
    Summable fun P => ‖R.energyChange Y P V‖ := by
  let key (l : Triple) :=
    Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)
  let f (l : Triple) :=
    (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
      Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
        R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)) / R.sym.card
  let K (e f : Edge) := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
  have hf : Summable fun l => ‖f l‖ :=
    (root_majorant K Y B hB hr hb).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
      rw [Real.norm_eq_abs]
      apply average_abs_le
      · exact mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg Y l.1))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · intro γ _
        have hm : |Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
            (Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V : ℝ)| ≤ 1 := by
          unfold Periods.mask Periods.short
          split_ifs <;> norm_num
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
          (rootPart_abs_le R Y l (Restoration.turned γ Y V))
  let c := ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
    (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
      Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
  let d (P : Finset Lattice) : ℝ := if P = Periods.plane.ball R.M Y then c else 0
  have hd : Summable fun P => ‖d P‖ := by
    apply summable_of_ne_finset_zero (s := {Periods.plane.ball R.M Y})
    intro P hP
    simp [d, Finset.notMem_singleton.mp hP]
  have hN := summable_norm_grouped key f hf
  apply (hd.add hN).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro P
  unfold Restoration.energyChange
  change ‖((d P + (∑' l, if key l = P then f l else 0) : ℝ) : 𝕜)‖ ≤ _
  rw [RCLike.norm_ofReal, ← Real.norm_eq_abs, tsum_group_indicator]
  exact norm_add_le _ _

end SigmaModel.FoldSums
