module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SigmaModel.Statements.Reflection.Shifted

/-!
# RowShiftedCycle

The row kernel of L275–L284 closes on the period lattice with columns
`(t, y)` and `(0, w)` at L7174–L7176.

The measure reindexing follows `SigmaModel/Proofs/Model/Plane/RowPartitionCycle.lean`.
The integration of the first row follows `SigmaModel/Proofs/Bg/Oper/Gram/Cycle.lean`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

namespace RowShiftedCycle

private abbrev periods (t w y : ℕ) := Bg.periodLattice !![(t : ℤ), 0; y, w]

private abbrev Torus (t w y : ℕ) := Bg.Lattice ⧸ periods t w y

private def latticeClass (t w y : ℕ) (a b : ℤ) : Torus t w y :=
  QuotientAddGroup.mk' (periods t w y) ![a, b]

private theorem latticeClass_eq {t w y : ℕ} {a b a' b' : ℤ} :
    latticeClass t w y a b = latticeClass t w y a' b' ↔
      ∃ k l : ℤ, a - a' = t * k ∧ b - b' = y * k + w * l := by
  change (↑(![a, b] : Bg.Lattice) : Torus t w y) = ↑(![a', b'] : Bg.Lattice) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (∃ z, Matrix.toLin' !![(t : ℤ), 0; y, w] z = ![a, b] - ![a', b']) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z 0, z 1, ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hz 0).symm
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hz 1).symm
  · rintro ⟨k, l, hk, hl⟩
    refine ⟨![k, l], ?_⟩
    funext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hk.symm
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hl.symm

private theorem latticeClass_congr_row {t W y : ℕ} (a : ℤ) {b b' : ℤ}
    (h : (b : ZMod (W + 1)) = (b' : ZMod (W + 1))) :
    latticeClass t (W + 1) y a b = latticeClass t (W + 1) y a b' := by
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  exact latticeClass_eq.mpr ⟨0, l, by simp, by simpa using hl⟩

private theorem cast_val {W : ℕ} (j : ZMod (W + 1)) : ((j.val : ℤ) : ZMod (W + 1)) = j := by
  rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]

private theorem cast_fin_val {W : ℕ} (j : Fin (W + 1)) :
    ((j.val : ℤ) : ZMod (W + 1)) = j :=
  cast_val (W := W) j

private theorem latticeClass_intCast {t W y : ℕ} (a b : ℤ) :
    latticeClass t (W + 1) y a b =
      latticeClass t (W + 1) y a ((b : ZMod (W + 1)).val : ℤ) :=
  latticeClass_congr_row a (cast_val (b : ZMod (W + 1))).symm

private def site {t w y : ℕ} (p : Fin t × Fin w) : Torus t w y :=
  latticeClass t w y p.1.val p.2.val

private theorem site_injective {t w y : ℕ} (ht : 0 < t) :
    Function.Injective (site (t := t) (w := w) (y := y)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨k, l, hk, hl⟩ := latticeClass_eq.mp h
  have hi := i.isLt
  have hi' := i'.isLt
  have hj := j.isLt
  have hj' := j'.isLt
  have ha : (i.val : ℤ) - i'.val = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ (by rw [abs_lt]; omega)
  have hk0 : k = 0 := by
    have hmul : (t : ℤ) * k = 0 := hk.symm.trans ha
    exact (mul_eq_zero.mp hmul).resolve_left (by omega)
  have hb : (j.val : ℤ) - j'.val = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨l, by simpa [hk0] using hl⟩ (by rw [abs_lt]; omega)
  have hiEq : i = i' := Fin.ext (by omega)
  have hjEq : j = j' := Fin.ext (by omega)
  exact Prod.ext hiEq hjEq

private theorem site_surjective (t W y : ℕ) (ht : 0 < t) :
    Function.Surjective (site (t := t) (w := W + 1) (y := y)) := by
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (periods t (W + 1) y) x
  let a := v 0 % (t : ℤ)
  let k := v 0 / (t : ℤ)
  let b := v 1 - y * k
  have ha : 0 ≤ a := Int.emod_nonneg _ (by omega)
  let i : Fin t := ⟨a.toNat, (Int.toNat_lt ha).mpr (Int.emod_lt_of_pos _ (by omega))⟩
  let j : Fin (W + 1) := (b : ZMod (W + 1))
  have hv : ![v 0, v 1] = v := by
    funext d
    fin_cases d <;> rfl
  refine ⟨(i, j), ?_⟩
  change latticeClass t (W + 1) y (i.val : ℤ) (j.val : ℤ) = _
  rw [show (i.val : ℤ) = a from Int.toNat_of_nonneg ha]
  refine (latticeClass_intCast (t := t) (W := W) (y := y) a b).symm.trans ?_
  rw [← hv]
  symm
  refine latticeClass_eq.mpr ⟨k, 0, ?_, by simp [b]⟩
  have h := Int.emod_add_ediv_mul (v 0) t
  change a + k * t = v 0 at h
  rw [mul_comm k] at h
  omega

private noncomputable def siteEquiv (T W y : ℕ) : Fin (T + 1) × Fin (W + 1) ≃
    Torus (T + 1) (W + 1) y :=
  Equiv.ofBijective site ⟨site_injective (Nat.succ_pos _), site_surjective _ _ _ (Nat.succ_pos _)⟩

private def rowOffset (W y : ℕ) : Fin (W + 1) := (y : ZMod (W + 1))

private def rowShift (W y : ℕ) : Equiv.Perm (Fin (W + 1)) :=
  Equiv.addRight (rowOffset W y)

private theorem cycleNext_eq_add_one {W : ℕ} (j : Fin (W + 1)) :
    Bg.cycleNext j = j + 1 := by
  apply Fin.ext
  simp [Bg.cycleNext, Fin.val_add]

private theorem rowShift_apply {W : ℕ} (y : ℕ) (j : Fin (W + 1)) :
    rowShift W y j = Bg.cycleNext^[y] j := by
  induction y with
  | zero =>
      change j + 0 = j
      exact add_zero j
  | succ y ih =>
      rw [Function.iterate_succ_apply', cycleNext_eq_add_one, ← ih]
      have hoffset : rowOffset W (y + 1) = rowOffset W y + 1 :=
        Nat.cast_succ (R := ZMod (W + 1)) y
      change j + rowOffset W (y + 1) = (j + rowOffset W y) + 1
      rw [hoffset, add_assoc]

private theorem latticeClass_add_step {t w y : ℕ} (a b : ℤ) (d : Fin 2) :
    latticeClass t w y a b + QuotientAddGroup.mk' _ (Bg.latticeStep d) =
      latticeClass t w y (a + if d = 0 then 1 else 0) (b + if d = 1 then 1 else 0) := by
  rw [latticeClass, ← map_add]
  congr 1
  funext i
  fin_cases i <;> fin_cases d <;> simp [Bg.latticeStep]

private theorem site_step_time {T W y : ℕ} (i : Fin T) (j : Fin (W + 1)) :
    site (y := y) (i.castSucc, j) + QuotientAddGroup.mk' _ (Bg.latticeStep 0) =
      site (i.succ, j) := by
  simpa [site, Fin.val_succ, Int.natCast_succ] using
    (latticeClass_add_step (t := T + 1) (w := W + 1) (y := y) i.val j.val 0)

private theorem site_step_row {T W y : ℕ} (i : Fin (T + 1)) (j : Fin (W + 1)) :
    site (y := y) (i, j) + QuotientAddGroup.mk' _ (Bg.latticeStep 1) =
      site (i, Bg.cycleNext j) := by
  change latticeClass _ _ _ i.val j.val + _ = latticeClass _ _ _ i.val _
  rw [latticeClass_add_step]
  simp only [Fin.reduceEq, ite_false, ite_true, add_zero]
  apply latticeClass_congr_row
  rw [Int.cast_add, Int.cast_one, cast_fin_val, cast_fin_val]
  exact (cycleNext_eq_add_one j).symm

private theorem site_step_seam {T W : ℕ} (y : ℕ) (j : Fin (W + 1)) :
    site (y := y) (Fin.last T, rowShift W y j) + QuotientAddGroup.mk' _ (Bg.latticeStep 0) =
      site (0, j) := by
  change latticeClass _ _ _ (Fin.last T).val (rowShift W y j).val + _ =
    latticeClass _ _ _ ((0 : Fin (T + 1)).val) j.val
  rw [latticeClass_add_step]
  simp only [ite_true, Fin.reduceEq, ite_false, add_zero, Fin.val_last, Fin.val_zero,
    Nat.cast_zero]
  have hcast : (((rowShift W y j).val : ℤ) : ZMod (W + 1)) =
      (((j.val : ℤ) + y : ℤ) : ZMod (W + 1)) := by
    have h := congrArg (fun z : ZMod (W + 1) => z + (y : ZMod (W + 1))) (cast_fin_val j)
    rw [Int.cast_add, Int.cast_natCast]
    exact (cast_fin_val (rowShift W y j)).trans h.symm
  refine (latticeClass_congr_row _ hcast).trans ?_
  exact latticeClass_eq.mpr ⟨1, 0, by simp, by simp⟩

private noncomputable def joiningEnergy {n w : ℕ} (r s : Config (Fin w) n) : ℝ :=
  ∑ j, ‖(r j : Amb n) - (s j : Amb n)‖ ^ 2

private noncomputable def rowEnergy {n w : ℕ} (r : Config (Fin w) n) : ℝ :=
  joiningEnergy r (fun j => r (Bg.cycleNext j))

private def shiftedRow {n W : ℕ} (y : ℕ) (r : Config (Fin (W + 1)) n) :
    Config (Fin (W + 1)) n := r ∘ rowShift W y

private theorem rowEnergy_shifted {n W : ℕ} (y : ℕ) (r : Config (Fin (W + 1)) n) :
    rowEnergy (shiftedRow y r) = rowEnergy r := by
  unfold rowEnergy joiningEnergy
  conv_rhs => rw [← Equiv.sum_comp (rowShift W y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shiftedRow, Function.comp_apply]
  have h : rowShift W y (Bg.cycleNext j) = Bg.cycleNext (rowShift W y j) := by
    simp only [cycleNext_eq_add_one]
    change (j + 1) + rowOffset W y = (j + rowOffset W y) + 1
    ac_rfl
  rw [h]

private def rows {n T W y : ℕ} (q : Config (Torus (T + 1) (W + 1) y) n) :
    Fin (T + 1) → Config (Fin (W + 1)) n :=
  fun i j => q (site (i, j))

private theorem periodEnergy_eq_rows {n T W y : ℕ}
    [Fintype (Torus (T + 1) (W + 1) y)] (β : ℝ)
    (q : Config (Torus (T + 1) (W + 1) y) n) :
    periodEnergy (QuotientAddGroup.mk' _) β q =
      β / 2 * ((∑ i : Fin T, joiningEnergy (rows q i.castSucc) (rows q i.succ)) +
        joiningEnergy (shiftedRow y (rows q (Fin.last T))) (rows q 0)) +
      β / 2 * ∑ i, rowEnergy (rows q i) := by
  unfold periodEnergy
  rw [Fin.sum_univ_two, ← (siteEquiv T W y).sum_comp, ← (siteEquiv T W y).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  have hsite (p : Fin (T + 1) × Fin (W + 1)) : siteEquiv T W y p = site p := rfl
  apply congrArg₂ (· + ·)
  · apply congrArg (β / 2 * ·)
    rw [Fin.sum_univ_castSucc (n := T)]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [joiningEnergy, rows, hsite, site_step_time]
    · rw [← Equiv.sum_comp (rowShift W y)]
      simp only [hsite, site_step_seam]
      rfl
  · apply congrArg (β / 2 * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rowEnergy, joiningEnergy, rows, hsite, site_step_row]

private def closedChain {X : Type*} {T : ℕ}
    (k l : X × X → ℂ) (r : Fin (T + 1) → X) : ℂ :=
  (∏ i : Fin T, k (r i.castSucc, r i.succ)) * l (r (Fin.last T), r 0)

private theorem rowTransferKernel_eq {n w : ℕ} (β : ℝ) (r s : Config (Fin w) n) :
    rowTransferKernel β (r, s) =
      (Real.exp (-(β / 2 * joiningEnergy r s + β / 4 * (rowEnergy r + rowEnergy s))) : ℂ) := by
  unfold rowTransferKernel
  rw [Finset.sum_add_distrib]
  rfl

private theorem rowEnergy_sum {n T w : ℕ} (r : Fin (T + 1) → Config (Fin w) n) :
    (∑ i : Fin T, (rowEnergy (r i.castSucc) + rowEnergy (r i.succ))) +
      (rowEnergy (r (Fin.last T)) + rowEnergy (r 0)) = 2 * ∑ i, rowEnergy (r i) := by
  rw [Finset.sum_add_distrib]
  have hlast := Fin.sum_univ_castSucc (fun i : Fin (T + 1) => rowEnergy (r i))
  have hzero := Fin.sum_univ_succ (fun i : Fin (T + 1) => rowEnergy (r i))
  linear_combination -hlast - hzero

private theorem closedChain_eq_density {n T W y : ℕ}
    [Fintype (Torus (T + 1) (W + 1) y)] (β : ℝ)
    (q : Config (Torus (T + 1) (W + 1) y) n) :
    closedChain (rowTransferKernel β) (fun p => rowTransferKernel β (shiftedRow y p.1, p.2))
      (rows q) = (Real.exp (-periodEnergy (QuotientAddGroup.mk' _) β q) : ℂ) := by
  rw [closedChain, rowTransferKernel_eq]
  simp only [rowTransferKernel_eq, rowEnergy_shifted]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [periodEnergy_eq_rows, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hr := rowEnergy_sum (rows q)
  linear_combination -(β / 4) * hr

private theorem measurePreserving_uncurry {n T W : ℕ} (hn : 0 < n) :
    MeasurePreserving (MeasurableEquiv.curry (Fin (T + 1)) (Fin (W + 1)) (Sph n)).symm
      (Measure.pi fun _ => productUnif (Fin (W + 1)) n)
      (productUnif (Fin (T + 1) × Fin (W + 1)) n) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Fin (W + 1)) n) := by
    unfold productUnif
    infer_instance
  let e := (MeasurableEquiv.curry (Fin (T + 1)) (Fin (W + 1)) (Sph n)).symm
  refine ⟨e.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [MeasurableEquiv.map_apply]
  have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext q
    simp [e, MeasurableEquiv.curry, Function.uncurry]
  rw [hpre, Measure.pi_pi]
  simp only [productUnif, Measure.pi_pi]
  rw [Fintype.prod_prod_type]

private noncomputable def rowEquiv (n T W y : ℕ) :
    Config (Torus (T + 1) (W + 1) y) n ≃ᵐ (Fin (T + 1) → Config (Fin (W + 1)) n) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (T + 1) × Fin (W + 1) => Sph n)
    (siteEquiv T W y).symm).trans (MeasurableEquiv.curry _ _ _)

private theorem rowEquiv_apply {n T W y : ℕ} (q : Config (Torus (T + 1) (W + 1) y) n) :
    rowEquiv n T W y q = rows q := by
  funext i j
  change Equiv.piCongrLeft (fun _ => Sph n) (siteEquiv T W y).symm q (i, j) = _
  have h := Equiv.piCongrLeft_apply_apply (fun _ => Sph n) (siteEquiv T W y).symm q
    (siteEquiv T W y (i, j))
  rwa [Equiv.symm_apply_apply] at h

private theorem measurePreserving_rows {n T W y : ℕ}
    [Fintype (Torus (T + 1) (W + 1) y)] (hn : 0 < n) :
    MeasurePreserving (rowEquiv n T W y) (productUnif _ n)
      (Measure.pi fun _ => productUnif (Fin (W + 1)) n) := by
  have := isProbabilityMeasure_sphUnif hn
  have he := measurePreserving_piCongrLeft
    (fun _ : Fin (T + 1) × Fin (W + 1) => sphUnif n) (siteEquiv T W y).symm
  exact ((measurePreserving_uncurry hn).symm _).comp he

private theorem closedChain_cons {X : Type*} {T : ℕ} (k l : X × X → ℂ) (x : X)
    (r : Fin (T + 1) → X) :
    closedChain k l (Fin.cons x r) =
      (l (r (Fin.last T), x) * k (x, r 0)) * (∏ i : Fin T, k (r i.castSucc, r i.succ)) := by
  simp [closedChain, Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm]

section KernelIntegrals

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem integral_closedChain_step {T : ℕ} {k l : X × X → ℂ}
    (hk : Continuous k) (hl : Continuous l) :
    (∫ q : Fin (T + 2) → X, closedChain k l q ∂Measure.pi fun _ => μ) =
      ∫ q : Fin (T + 1) → X, closedChain k (Bg.kernelComp μ l k) q ∂Measure.pi fun _ => μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 2) => X) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 2) => μ) 0).symm e
  have he_app (p : X × (Fin (T + 1) → X)) : e.symm p = Fin.cons p.1 p.2 := by
    rw [show e.symm p = Fin.insertNth 0 p.1 p.2 from rfl, Fin.insertNth_zero]
    rfl
  let f (p : X × (Fin (T + 1) → X)) := closedChain k l (Fin.cons p.1 p.2)
  have hc : Continuous f := by
    simp only [f, closedChain_cons]
    fun_prop
  have hf : Integrable f (μ.prod (Measure.pi fun _ => μ)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← he.integral_comp' (closedChain k l)]
  change (∫ p, closedChain k l (e.symm p) ∂_) = _
  simp only [he_app]
  change (∫ p, f p ∂_) = _
  rw [integral_prod_symm f hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [f, closedChain_cons, integral_mul_const]
  unfold closedChain Bg.kernelComp
  exact mul_comm _ _

private theorem continuous_kernelComp {k l : X × X → ℂ}
    (hk : Continuous k) (hl : Continuous l) : Continuous (Bg.kernelComp μ k l) := by
  let F (p : X × X) (x : X) := k (p.1, x) * l (x, p.2)
  have hF : Continuous (fun p : (X × X) × X => F p.1 p.2) := by
    dsimp [F]
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  change Continuous (fun p => ∫ x, F p x ∂μ)
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact fun p => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun p => Filter.Eventually.of_forall fun x => hC (p, x) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun x => hF.comp (continuous_id.prodMk continuous_const)

private theorem continuous_kernelPow {k : X × X → ℂ} (hk : Continuous k) (m : ℕ) :
    Continuous (Bg.kernelPow μ k (m + 1)) := by
  induction m with
  | zero => exact hk
  | succ m ih => exact continuous_kernelComp ih hk

private theorem integral_closedChain_kernelPow {k : X × X → ℂ} (hk : Continuous k)
    {a : X → X} (ha : Continuous a) (T m : ℕ) :
    (∫ q : Fin (T + 1) → X,
      closedChain k (fun p => Bg.kernelPow μ k (m + 1) (a p.1, p.2)) q
        ∂Measure.pi fun _ => μ) =
      ∫ x, Bg.kernelPow μ k (m + T + 1) (a x, x) ∂μ := by
  induction T generalizing m with
  | zero =>
      have he := measurePreserving_funUnique μ (Fin 1)
      simp only [Nat.add_zero]
      rw [← he.integral_comp' (fun x => Bg.kernelPow μ k (m + 1) (a x, x))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [closedChain, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rfl
  | succ T ih =>
      let l (p : X × X) := Bg.kernelPow μ k (m + 1) (a p.1, p.2)
      have hl : Continuous l :=
        (continuous_kernelPow hk m).comp ((ha.comp continuous_fst).prodMk continuous_snd)
      change (∫ q : Fin (T + 2) → X, closedChain k l q ∂Measure.pi fun _ => μ) = _
      rw [integral_closedChain_step hk hl]
      have hcomp : Bg.kernelComp μ l k =
          fun p => Bg.kernelPow μ k (m + 1 + 1) (a p.1, p.2) := rfl
      rw [hcomp, ih (m + 1)]
      rw [show m + 1 + T + 1 = m + (T + 1) + 1 by omega]

end KernelIntegrals

end RowShiftedCycle

open RowShiftedCycle in
theorem RowShiftedCycle.proof : RowShiftedCycle.Stmt := by
  intro n hn β t w y ht hw hfinite
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.out
  obtain ⟨W, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.out
  let _ := Fintype.ofFinite (Torus (T + 1) (W + 1) y)
  have := isProbabilityMeasure_sphUnif hn
  let ν := productUnif (Fin (W + 1)) n
  have : IsProbabilityMeasure ν := by
    unfold ν productUnif
    infer_instance
  let k := rowTransferKernel (n := n) (w := W + 1) β
  let l (p : Config (Fin (W + 1)) n × Config (Fin (W + 1)) n) :=
    k (shiftedRow y p.1, p.2)
  have hk : Continuous k := by
    unfold k rowTransferKernel
    fun_prop
  have hs : Continuous (shiftedRow (n := n) (W := W) y) :=
    continuous_pi fun j => continuous_apply (rowShift W y j)
  have hchain := integral_closedChain_kernelPow (μ := ν) hk hs T 0
  simp only [Nat.zero_add] at hchain
  change (∫ q : Fin (T + 1) → Config (Fin (W + 1)) n,
    closedChain k l q ∂Measure.pi fun _ => ν) =
      ∫ q, Bg.kernelPow ν k (T + 1) (shiftedRow y q, q) ∂ν at hchain
  calc
    _ = ∫ q, closedChain k l q ∂Measure.pi fun _ => ν := by
      simpa only [shiftedRow, Function.comp_def, rowShift_apply] using hchain.symm
    _ = ∫ q, closedChain k l (rowEquiv n T W y q) ∂productUnif _ n :=
      ((measurePreserving_rows hn).integral_comp' (closedChain k l)).symm
    _ = _ := by
      let density (q : Config (Torus (T + 1) (W + 1) y) n) :=
        Real.exp (-periodEnergy (QuotientAddGroup.mk' _) β q)
      change _ = Complex.ofReal (∫ q, density q ∂productUnif _ n)
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      change closedChain k l (rowEquiv n T W y q) = Complex.ofReal (density q)
      rw [rowEquiv_apply]
      exact closedChain_eq_density β q

end SigmaModel
