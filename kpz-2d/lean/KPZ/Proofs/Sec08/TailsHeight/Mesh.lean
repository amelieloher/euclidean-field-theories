module

public import KPZ.Proofs.Sec08.TailsHeight.Frozen
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform time meshes for the frozen bridge

The mesh freezes the value at the left endpoint as in Step 3 of the proof of Lemma 8.2.
The last cell includes the final endpoint.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.TailsHeight

noncomputable section

/-- Left endpoint of a cell in a uniform subdivision of `[a,b]`. -/
@[expose] public def meshTime (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  a + (i : ℕ) * ((b - a) / (n + 1 : ℝ))

public def meshIndex (a b : ℝ) (n : ℕ) (r : ℝ) : Fin (n + 1) :=
  ⟨min n ⌊(r - a) * (n + 1 : ℝ) / (b - a)⌋₊,
    Nat.lt_succ_of_le (min_le_left _ _)⟩

public theorem measurable_meshIndex (a b : ℝ) (n : ℕ) : Measurable (meshIndex a b n) := by
  let k := fun (m : ℕ) => (⟨min n m, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n + 1))
  have hk : Measurable k := measurable_from_nat
  exact hk.comp (Nat.measurable_floor.comp (((measurable_id.sub_const a).mul_const _).div_const _))

/-- The portion of the active interval assigned to a mesh point. -/
public def meshCell (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Icc a b ∩ (meshIndex a b n) ⁻¹' {i}

public theorem measurable_meshCell (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (meshCell a b n i) :=
  measurableSet_Icc.inter (measurable_meshIndex a b n (measurableSet_singleton i))

public theorem mem_meshCell_iff (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (r : ℝ) :
    r ∈ meshCell a b n i ↔ r ∈ Icc a b ∧ meshIndex a b n r = i := Iff.rfl

public theorem meshCell_subset (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    meshCell a b n i ⊆ Icc a b := inter_subset_left

public theorem meshCell_partition (a b : ℝ) (n : ℕ) :
    (⋃ i, meshCell a b n i) = Icc a b := by
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    exact meshCell_subset a b n i hi
  · intro hr
    exact mem_iUnion.mpr ⟨meshIndex a b n r, hr, rfl⟩

public theorem meshCell_disjoint (a b : ℝ) (n : ℕ) :
    Pairwise (fun i j => Disjoint (meshCell a b n i) (meshCell a b n j)) := by
  intro i j hij
  refine disjoint_left.mpr fun r hr hr' => hij ?_
  exact hr.2.symm.trans hr'.2

/-- A measurable step function with the assigned spatial position on each cell. -/
public theorem meshCell_shift (a b : ℝ) (n : ℕ) (u : Fin (n + 1) → Plane) :
    ∃ g : ℝ → Plane, Measurable g ∧ ∀ i r, r ∈ meshCell a b n i → g r = u i :=
  ⟨u ∘ meshIndex a b n, (measurable_of_countable u).comp (measurable_meshIndex a b n),
    fun _ _ hr => congrArg u hr.2⟩

public theorem meshTime_strictMono {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (meshTime a b n) := by
  intro i j hij
  unfold meshTime
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity : 0 < (b - a) / (n + 1 : ℝ))) _

public theorem meshTime_mem {a b : ℝ} (hab : a < b) (n : ℕ) (i : Fin (n + 1)) :
    meshTime a b n i ∈ Ico a b := by
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi : (i : ℕ) < n + 1 := i.isLt
  have hm := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi) (div_pos (sub_pos.mpr hab) hn)
  push_cast at hm
  rw [mul_div_cancel₀ _ hn.ne'] at hm
  change a + (i : ℕ) * ((b - a) / (n + 1 : ℝ)) < b
  linarith only [hm]

private theorem meshIndex_error {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b) (n : ℕ) :
    0 ≤ r - meshTime a b n (meshIndex a b n r) ∧
    r - meshTime a b n (meshIndex a b n r) ≤ (b - a) / (n + 1 : ℝ) := by
  let t := (r - a) * (n + 1 : ℝ) / (b - a)
  have ht₀ : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hr.1) (by positivity)) (sub_nonneg.mpr hab.le)
  have ht₁ : t ≤ n + 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    calc
      _ ≤ (b - a) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 a) (by positivity)
      _ = _ := mul_comm _ _
  have hmle : ((min n ⌊t⌋₊ : ℕ) : ℝ) ≤ t :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le ht₀)
  have hmb : t ≤ ((min n ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
    rcases le_total n ⌊t⌋₊ with h | h
    · simpa only [min_eq_left h] using ht₁
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one t).le
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hdelta : 0 < (b - a) / (n + 1 : ℝ) := div_pos (sub_pos.mpr hab) hn
  have he : t * ((b - a) / (n + 1 : ℝ)) = r - a := by
    dsimp only [t]
    field_simp [hn.ne', (sub_pos.mpr hab).ne']
  have h₀ := mul_le_mul_of_nonneg_right hmle hdelta.le
  have h₁ := mul_le_mul_of_nonneg_right hmb hdelta.le
  rw [he] at h₀ h₁
  rw [add_mul, one_mul] at h₁
  change 0 ≤ r - (a + ((min n ⌊t⌋₊ : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ))) ∧ _
  constructor
  · linarith only [h₀]
  · change r - (a + ((min n ⌊t⌋₊ : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ))) ≤ _
    linarith only [h₁]

/-- At each active time the evaluation time of its cell tends to that time. -/
public theorem meshTime_tendsto {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b) :
    Tendsto (fun n => meshTime a b n (meshIndex a b n r)) atTop (𝓝 r) := by
  have hh : Tendsto (fun n : ℕ => (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hn := tendsto_natCast_atTop_atTop (R := ℝ)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 hn)
  have h := squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (meshIndex_error hab hr n).1)),
      neg_sub]
    exact (meshIndex_error hab hr n).2) hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs, abs_zero] using h.norm)

end

end KPZ.TailsHeight
