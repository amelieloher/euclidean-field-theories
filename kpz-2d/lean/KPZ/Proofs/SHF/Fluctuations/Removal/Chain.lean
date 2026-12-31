module

public import KPZ.Proofs.SHF.Fluctuations.Removal.OneStep
import KPZ.Proofs.Foundations.Additivity.Weight

/-!
# Chains of removals (Lemma 6.1, second part: the tool)

Source: `paper-shf/sections/06-fluctuations.tex:21-23` (second paragraph of the proof of Lemma 6.1
`l.rem`).

A chain of removals takes out, one after the other, the closed intervals `[x_j, y_j]`, `j < n`,
each the middle half of `[x_j - (y_j - x_j)/2, y_j + (y_j - x_j)/2] ⊆ [s, t]`, of length at most
`4`. By Minkowski's inequality and the bound of one removal (`one_step`) the gain changes by at
most `n · C(p)` in `L^p` (`chain`). Consecutive intervals `[x_j, y_j]` with `x_{j+1} = y_j` (or
`y_{j+1} = x_j`) cover an interval (`biUnion_Icc_chain`, `biUnion_Icc_chain_rev`); removing a
closed interval or the open one gives the same mass (`mass_diff_Icc`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.RemovalChain

/-- The middle half of `[x - (y - x)/2, y + (y - x)/2]` is `[x, y]`. -/
theorem middleHalf_outer (x y : ℝ) : middleHalf (x - (y - x) / 2) (y + (y - x) / 2) = Icc x y := by
  unfold middleHalf
  congr 1 <;> ring

/-- The set of times left after the first `m` removals of a chain. -/
@[expose] def removed (I : Set ℝ) (x y : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  I \ ⋃ j ∈ Finset.range m, Icc (x j) (y j)

theorem removed_eq (I : Set ℝ) (x y : ℕ → ℝ) (m : ℕ) :
    removed I x y m = I \ ⋃ j ∈ Finset.range m, Icc (x j) (y j) := rfl

theorem removed_zero (I : Set ℝ) (x y : ℕ → ℝ) : removed I x y 0 = I := by
  simp [removed]

theorem removed_succ (I : Set ℝ) (x y : ℕ → ℝ) (m : ℕ) :
    removed I x y (m + 1) = removed I x y m \ Icc (x m) (y m) := by
  simp only [removed, Finset.range_add_one, Finset.set_biUnion_insert, sdiff_sdiff, union_comm]

theorem measurableSet_removed {I : Set ℝ} (hI : MeasurableSet I) (x y : ℕ → ℝ) (m : ℕ) :
    MeasurableSet (removed I x y m) :=
  hI.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)

/-- A chain `x_{j+1} = y_j` of intervals covers `[x_0, y_m]`. -/
theorem biUnion_Icc_chain (x y : ℕ → ℝ) (m : ℕ) (hxy : ∀ j ≤ m, x j ≤ y j)
    (hch : ∀ j < m, x (j + 1) = y j) :
    ⋃ j ∈ Finset.range (m + 1), Icc (x j) (y j) = Icc (x 0) (y m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      ih (fun j hj => hxy j (by omega)) (fun j hj => hch j (by omega)), union_comm,
      ← hch m (by omega)]
    have h0 : x 0 ≤ x m := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk =>
        refine (ihk (fun j hj => hxy j (by omega)) (fun j hj => hch j (by omega))).trans ?_
        rw [hch k (by omega)]
        exact hxy k (by omega)
    exact Icc_union_Icc_eq_Icc (by rw [hch m (by omega)]; exact h0.trans (hxy m (by omega)))
      (hxy (m + 1) le_rfl)

/-- A chain `y_{j+1} = x_j` of intervals (going left) covers `[x_m, y_0]`. -/
theorem biUnion_Icc_chain_rev (x y : ℕ → ℝ) (m : ℕ) (hxy : ∀ j ≤ m, x j ≤ y j)
    (hch : ∀ j < m, y (j + 1) = x j) :
    ⋃ j ∈ Finset.range (m + 1), Icc (x j) (y j) = Icc (x m) (y 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      ih (fun j hj => hxy j (by omega)) (fun j hj => hch j (by omega))]
    have h0 : y m ≤ y 0 := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk =>
        refine le_trans ?_ (ihk (fun j hj => hxy j (by omega)) (fun j hj => hch j (by omega)))
        rw [hch k (by omega)]
        exact hxy k (by omega)
    rw [← hch m (by omega)]
    exact Icc_union_Icc_eq_Icc (hxy (m + 1) le_rfl)
      (by rw [hch m (by omega)]; exact (hxy m (by omega)).trans h0)

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {μ : Measure (Plane × Plane)}
  [IsProbabilityMeasure μ]

/-- Removing the closed or the open interval gives the same mass. -/
theorem mass_diff_Icc (hW : Window V' d v) {I : Set ℝ} (hI : MeasurableSet I) (c e s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (ω : Ω) :
    mass η d v ξ (I \ Icc c e) s t ν ω = mass η d v ξ (I \ Ioo c e) s t ν ω := by
  have hae : (I \ Icc c e) ∩ Icc s t =ᵐ[volume] (I \ Ioo c e) ∩ Icc s t :=
    Filter.EventuallyEqSet.inter
      (Filter.EventuallyEqSet.diff Filter.EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm)
      Filter.EventuallyEqSet.rfl
  have hw : ∀ X, weight η d v ξ ((I \ Icc c e) ∩ Icc s t) X ω =
      weight η d v ξ ((I \ Ioo c e) ∩ Icc s t) X ω := fun X =>
    Foundations.Additivity.weight_eq_of_ae η hW.d_pos hW.v_pos.le (by simp)
      ((hI.diff measurableSet_Icc).inter measurableSet_Icc)
      ((hI.diff measurableSet_Ioo).inter measurableSet_Icc)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top) hae X ω
  simp only [mass, hw]

omit [IsProbabilityMeasure μ] in
theorem gainOf_diff_Icc (hW : Window V' d v) {I : Set ℝ} (hI : MeasurableSet I) (c e s t : ℝ) :
    gainOf η d v ξ (I \ Icc c e) s t μ = gainOf η d v ξ (I \ Ioo c e) s t μ := by
  funext ω
  simp only [gainOf, mass_diff_Icc hW hI]

/-- **A chain of `n` removals** changes the gain by at most `n · C(p)` in `L^p`. -/
theorem chain (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s < t)
    (x y : ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p) (n : ℕ)
    (hs : ∀ j < n, s ≤ x j - (y j - x j) / 2) (hxy : ∀ j < n, x j < y j)
    (ht : ∀ j < n, y j + (y j - x j) / 2 ≤ t) (h2 : ∀ j < n, y j - x j ≤ 2) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (removed I x y n) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (n * oneConst η V' p) := by
  induction n with
  | zero => simp [removed_zero]
  | succ m ih =>
    have ih' := ih (fun j hj => hs j (by omega)) (fun j hj => hxy j (by omega))
      (fun j hj => ht j (by omega)) (fun j hj => h2 j (by omega))
    have hm := measurableSet_removed hI x y m
    have hmb : Bornology.IsBounded (removed I x y m) := hIb.subset sdiff_subset
    have hxm := hxy m (by omega)
    have hstep := (one_step (μ := μ) (η := η) hV' hW hξ hm hmb hst (hs m (by omega))
      (by linarith) (ht m (by omega)) (by linarith [h2 m (by omega)]) hp).1
    rw [middleHalf_outer] at hstep
    rw [removed_succ]
    have hsplit : (fun ω => gainOf η d v ξ I s t μ ω -
        gainOf η d v ξ (removed I x y m \ Icc (x m) (y m)) s t μ ω) =
        (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (removed I x y m) s t μ ω) +
        (fun ω => gainOf η d v ξ (removed I x y m) s t μ ω -
          gainOf η d v ξ (removed I x y m \ Icc (x m) (y m)) s t μ ω) := by
      funext ω; simp only [Pi.add_apply]; ring
    rw [hsplit]
    refine (eLpNorm_add_le (by simpa using hp)).trans ?_
    refine (add_le_add ih' hstep).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity [oneConst_pos η V' p])
      (oneConst_pos η V' p).le]
    push_cast
    ring_nf

end KPZ.SHF.RemovalChain
