module

public import KPZ.Defs.Observations
public import KPZ.Proofs.Sec06.Expansion.ShortInitialRatio
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-! Position relabelling and weights for the short-initial terms of Step 6. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

@[expose] public def augmented (a : ObservationShape) (s : ℕ) : ObservationShape :=
  ⟨s + a.initial + a.initialShort, 0, a.first, a.second, a.firstPower, a.secondPower⟩

public theorem augmented_positions (a : ObservationShape) (s : ℕ) :
    (augmented a s).positions = s + a.positions := by
  simp only [augmented, ObservationShape.positions]
  omega

public theorem augmented_size (a : ObservationShape) (s : ℕ) :
    (augmented a s).size = s + a.size := by
  simp only [ObservationShape.size, ObservationShape.positions, augmented]
  omega

@[expose] public def retained (a : ObservationShape) (s : ℕ) :
    Fin a.positions ↪ Fin (augmented a s).positions :=
  (Fin.natAddEmb s).trans (finCongr (augmented_positions a s).symm).toEmbedding

@[expose] public def extra (a : ObservationShape) (s : ℕ) :
    Fin s ↪ Fin (augmented a s).positions :=
  (Fin.castAddEmb a.positions).trans (finCongr (augmented_positions a s).symm).toEmbedding

public theorem retained_group (a : ObservationShape) (s : ℕ) (i : Fin a.positions) :
    (augmented a s).group (retained a s i) = if a.group i = 1 then 0 else a.group i := by
  have hi : ((retained a s i : Fin (augmented a s).positions) : ℕ) = s + (i : ℕ) := rfl
  simp only [ObservationShape.group, augmented, add_zero]
  split_ifs <;> omega

public theorem extra_group (a : ObservationShape) (s : ℕ) (i : Fin s) :
    (augmented a s).group (extra a s i) = 0 := by
  have hi : ((extra a s i : Fin (augmented a s).positions) : ℕ) = (i : ℕ) := rfl
  unfold ObservationShape.group
  rw [hi, ite_eq_left (show i.val < (augmented a s).initial by simp only [augmented]; omega)]

/-- Use the planar ratio at infinite period and extend by one outside the time interval. -/
@[expose] public noncomputable def ratio (l : ℝ≥0∞) (T : ℝ) (x : Plane) : ℝ :=
  if T ∈ Icc (0 : ℝ) 1 then
    if l = ⊤ then heatKernel 1 x / heatKernel (1 + T) x
    else Expansion.shortInitialRatio l T x
  else 1

private theorem heat_measurable {α : Type*} [MeasurableSpace α] {t : α → ℝ} {x : α → Plane}
    (ht : Measurable t) (hx : Measurable x) : Measurable (fun z => heatKernel (t z) (x z)) := by
  unfold heatKernel
  fun_prop

public theorem ratio_joint_measurable (l : ℝ≥0∞) :
    Measurable (fun z : ℝ × Plane => ratio l z.1 z.2) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  have ht : Measurable (fun z : ℝ × Plane => 1 + z.1) :=
    measurable_const.add measurable_fst
  have hp (t : ℝ × Plane → ℝ) (hm : Measurable t) :
      Measurable (fun z : ℝ × Plane => periodize l (heatKernel (t z)) z.2) :=
    Measurable.tsum (fun β : lattice l =>
      heat_measurable hm (measurable_snd.sub_const (β : Plane)))
  unfold ratio
  refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ measurable_const
  by_cases h : l = ⊤
  · simp only [ite_eq_left h]
    exact (heat_measurable measurable_const measurable_snd).div (heat_measurable ht measurable_snd)
  · simp only [ite_eq_right h]
    exact (hp _ measurable_const).div (hp _ ht)

public theorem ratio_pos_le_two {l : ℝ≥0∞} (hl : 1 ≤ l) (T : ℝ) (x : Plane) :
    0 < ratio l T x ∧ ratio l T x ≤ 2 := by
  unfold ratio
  split <;> rename_i hT
  · split <;> rename_i ht
    · exact Expansion.heatRatio_planar_bound hT x
    · exact (Expansion.shortInitialRatio_data hl (lt_top_iff_ne_top.mpr ht) hT).2.2 x
  · norm_num

@[expose] public noncomputable def weight (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞)
    (T : ℝ) (X : Fin (augmented a s).positions → Plane) : ℝ :=
  (∏ i : Fin a.positions, if a.group i = 1 then ratio l T (X (retained a s i)) else 1) *
    ∏ i : Fin s, (ratio l T (X (extra a s i)) - 1)

public theorem weight_joint_measurable (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞) :
    Measurable (fun z : ℝ × (Fin (augmented a s).positions → Plane) => weight a s l z.1 z.2) := by
  unfold weight
  have h (i : Fin (augmented a s).positions) :
      Measurable (fun z : ℝ × (Fin (augmented a s).positions → Plane) => ratio l z.1 (z.2 i)) :=
    (ratio_joint_measurable l).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    by_cases hi : a.group i = 1
    · simp only [ite_eq_left hi]
      exact h _
    · simp only [ite_eq_right hi]
      exact measurable_const
  · exact Finset.measurable_prod _ fun i _ => (h _).sub_const 1

public theorem weight_bound (a : ObservationShape) (s : ℕ) {l : ℝ≥0∞} (hl : 1 ≤ l)
    (T : ℝ) (X : Fin (augmented a s).positions → Plane) :
    |weight a s l T X| ≤ (2 : ℝ) ^ a.positions := by
  unfold weight
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  have h₁ : (∏ i : Fin a.positions,
      |if a.group i = 1 then ratio l T (X (retained a s i)) else 1|) ≤ 2 ^ a.positions := by
    have H : (2 : ℝ) ^ a.positions = ∏ _ : Fin a.positions, (2 : ℝ) := by simp
    rw [H]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    split
    · obtain ⟨hpos, hle⟩ := ratio_pos_le_two hl T (X (retained a s i))
      rwa [abs_of_pos hpos]
    · norm_num
  have h₂ : (∏ i : Fin s, |ratio l T (X (extra a s i)) - 1|) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    obtain ⟨hpos, hle⟩ := ratio_pos_le_two hl T (X (extra a s i))
    exact abs_le.mpr ⟨by linarith only [hpos], by linarith only [hle]⟩
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _) h₂).trans h₁

end KPZ.ShortInitial
