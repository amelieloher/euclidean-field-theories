module

public import KPZ.Proofs.Sec11.GoodScales.Coordinates
public import Mathlib.Data.Nat.Dist
import KPZ.Statements.Sec11.LimitInstances

/-! Disjoint time blocks and the restriction fields they generate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.GoodScalesProof

public def blockLeft (r₀ : ℝ) (j : ℕ) : ℝ := -((8 : ℝ)^j * r₀)

public def blockRight (r₀ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else blockLeft r₀ (j-1)

public def block (r₀ : ℝ) (j : ℕ) : Set ℝ := Icc (blockLeft r₀ j) (blockRight r₀ j)

public def groupBlock (r₀ : ℝ) (i k : ℕ) : Set ℝ :=
  Icc (blockLeft r₀ (i+k)) (blockRight r₀ (i-k))

public theorem block_ordConnected (r₀ : ℝ) (i : ℕ) : OrdConnected (block r₀ i) :=
  ordConnected_Icc

public theorem group_ordConnected (r₀ : ℝ) (i k : ℕ) : OrdConnected (groupBlock r₀ i k) :=
  ordConnected_Icc

public theorem left_anti {r₀ : ℝ} (hr : 0 ≤ r₀) : Antitone (blockLeft r₀) :=
  fun _ _ h => neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr)

public theorem right_le_left {r₀ : ℝ} (hr : 0 ≤ r₀) {i j : ℕ} (h : i < j) :
    blockRight r₀ j ≤ blockLeft r₀ i := by
  rw [blockRight, ite_eq_right (by omega)]
  exact left_anti hr (by omega)

public theorem right_anti {r₀ : ℝ} (hr : 0 ≤ r₀) : Antitone (blockRight r₀) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    simp only [blockRight]
    split
    · exact le_rfl
    · exact neg_nonpos.mpr (by positivity)
  · simp only [blockRight, ite_eq_right hi, ite_eq_right (show j ≠ 0 by omega)]
    exact left_anti hr (by omega)

private theorem disjoint_interior_Icc_of_le {a b c d : ℝ} (h : b ≤ c) :
    Disjoint (interior (Icc a b)) (interior (Icc c d)) := by
  rw [interior_Icc, interior_Icc]
  exact disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h (h2.1.trans h1.2)

public theorem block_disjoint {r₀ : ℝ} (hr : 0 ≤ r₀) :
    Pairwise fun i j => Disjoint (interior (block r₀ i)) (interior (block r₀ j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (disjoint_interior_Icc_of_le (right_le_left hr h)).symm
  · exact disjoint_interior_Icc_of_le (right_le_left hr h)

public theorem block_subset_group {r₀ : ℝ} (hr : 0 ≤ r₀) {i j k : ℕ}
    (h : Nat.dist i j ≤ k) : block r₀ j ⊆ groupBlock r₀ i k :=
  Icc_subset_Icc (left_anti hr (by have := Nat.dist_tri_left i j; omega)) (right_anti hr (by have := Nat.dist_tri_left' i j; omega))

public theorem group_disjoint {r₀ : ℝ} (hr : 0 ≤ r₀) {i j k : ℕ} (h : i + (2*k+1) ≤ j) :
    Disjoint (interior (groupBlock r₀ i k)) (interior (groupBlock r₀ j k)) :=
  (disjoint_interior_Icc_of_le (right_le_left hr (show i+k < j-k by omega))).symm

public theorem ordinates_in_block {r₀ : ℝ} {i : ℕ} (hr₀ : 0 < r₀)
    {u : ℝ} (hu : u ∈ Icc (-8 : ℝ) (-1)) :
    ((8 : ℝ)^i * r₀) * u ∈ block r₀ (i+1) := by
  have hp : 0 ≤ (8 : ℝ)^i * r₀ := by positivity
  refine ⟨?_, ?_⟩
  · unfold blockLeft
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hu.1 hp]
  · rw [blockRight, ite_eq_right (by omega), Nat.add_sub_cancel, blockLeft]
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hu.2 hp

public theorem ordinates_in_base {r₀ : ℝ} (hr₀ : 0 < r₀) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    r₀ * u ∈ block r₀ 0 := by
  unfold block blockLeft blockRight
  simp only [pow_zero, one_mul]
  exact ⟨by simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hu.1 hr₀.le,
    mul_nonpos_of_nonneg_of_nonpos hr₀.le hu.2⟩

public theorem meeting_slabs {r₀ : ℝ} (hr₀ : 0 < r₀) (i : ℕ) :
    let r := (8 : ℝ)^i*r₀
    Icc (-2*r) (-r) ⊆ block r₀ (i+1) ∧ Icc (-8*r) (-2*r) ⊆ block r₀ (i+1) ∧
    Disjoint (interior (Icc (-2*r) (-r))) (interior (Icc (-8*r) (-2*r))) ∧
    ∀ j, j ≠ i+1 → Disjoint (interior (Icc (-2*r) (-r))) (interior (block r₀ j)) := by
  dsimp only
  let r := (8 : ℝ)^i*r₀
  have hr : 0 < r := by positivity
  have he : block r₀ (i+1) = Icc (-8*r) (-r) := by
    unfold block blockRight blockLeft
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
    congr 1
    dsimp [r]
    ring
  have hm : Icc (-2*r) (-r) ⊆ block r₀ (i+1) := he ▸ Icc_subset_Icc (by linarith only [hr]) le_rfl
  have hu : Icc (-8*r) (-2*r) ⊆ block r₀ (i+1) := he ▸ Icc_subset_Icc le_rfl (by linarith only [hr])
  exact ⟨hm, hu, (disjoint_interior_Icc_of_le le_rfl).symm, fun j hj =>
    (block_disjoint hr₀.le hj.symm).mono_left (interior_mono hm)⟩

private theorem sigma_affine_of_value {Ω : Type} [MeasurableSpace Ω] (F L : Ω → Landscape)
    {I J : Set ℝ} (g : ℝ → ℝ) (hg : StrictMono g) (hIJ : MapsTo g I J)
    (b c : ℝ)
    (hval : ∀ ω s t (hst : s < t) (x y : Plane),
      landscapeValue (F ω) s t hst x y =
        c * landscapeValue (L ω) (g s) (g t) (hg hst) (b • x) (b • y)) :
    landscapeSigma F I ≤ landscapeSigma L J := by
  refine iSup_le fun st => ?_
  apply Measurable.comap_le
  let : MeasurableSpace Ω := landscapeSigma L J
  apply ContinuousMap.measurable_iff_eval.2
  intro p
  let v : OrderedTimes := ⟨(g st.1.1.1, g st.1.1.2), hg st.1.2⟩
  have hv : Measurable (fun ω => kernelSlice (L ω) v) :=
    Measurable.of_comap_le (le_iSup (fun u : {u : OrderedTimes // u.1.1 ∈ J ∧ u.1.2 ∈ J} =>
      MeasurableSpace.comap (fun ω => kernelSlice (L ω) u.1) inferInstance)
      ⟨v, hIJ st.2.1, hIJ st.2.2⟩)
  change Measurable (fun ω => landscapeValue (F ω) _ _ st.1.2 p.1 p.2)
  simp_rw [hval]
  exact measurable_const.mul ((ContinuousMap.measurable_eval (X := Plane × Plane) _).comp hv)

public theorem sigma_rescale {Ω : Type} [MeasurableSpace Ω] (Z : Ω → Landscape × LimitHeight)
    {r q : ℝ} (hr : 0 < r) {I J : Set ℝ} (hIJ : MapsTo (fun u => r*u) I J) :
    landscapeSigma (fun ω => (rescaleLimit r q hr (Z ω)).1) I ≤ landscapeSigma (fun ω => (Z ω).1) J := by
  have he (ω : Ω) : (rescaleLimit r q hr (translateLimit 0 0 (Z ω))).1 =
      (rescaleLimit r q hr (Z ω)).1 := by
    ext p
    simp only [rescaleLimit, translateLimit, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, add_zero]
  simpa only [he] using sigma_affine Z r q 0 hr (fun u hu => by simpa only [add_zero] using hIJ hu)

public theorem sigma_translate {Ω : Type} [MeasurableSpace Ω] (Z : Ω → Landscape × LimitHeight)
    (a : ℝ) {I J : Set ℝ} (hIJ : MapsTo (fun u => u+a) I J) :
    landscapeSigma (fun ω => (translateLimit a 0 (Z ω)).1) I ≤ landscapeSigma (fun ω => (Z ω).1) J :=
  sigma_affine_of_value _ _ _ (fun _ _ h => add_lt_add_left h a) hIJ 1 1 (by
    intro ω s t hst x y
    simp only [landscapeValue, translateLimit, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      add_zero, one_mul, one_smul])

public theorem finite_fields {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Landscape × LimitHeight}
    (h : ∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, OrdConnected (I i)) →
      Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) →
      iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P)
    {ι : Type} [Fintype ι] (I : ι → Set ℝ) (hc : ∀ i, OrdConnected (I i))
    (hd : Pairwise fun i j => Disjoint (interior (I i)) (interior (I j))) :
    iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P := by
  let e := Fintype.equivFin ι
  apply iIndep.of_precomp e.symm.surjective
  exact h _ (I ∘ e.symm) (fun i => hc _) (fun _ _ hij => hd (e.symm.injective.ne hij))

public theorem two_fields {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Landscape × LimitHeight}
    (h : ∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, OrdConnected (I i)) →
      Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) →
      iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P)
    {I J : Set ℝ} (hI : OrdConnected I) (hJ : OrdConnected J)
    (hd : Disjoint (interior I) (interior J)) :
    Indep (landscapeSigma (fun ω => (Z ω).1) I) (landscapeSigma (fun ω => (Z ω).1) J) P := by
  let f : Bool → Set ℝ := fun b => if b then I else J
  have hc : ∀ b, OrdConnected (f b) := by intro b; cases b <;> assumption
  have hd' : Pairwise fun i j => Disjoint (interior (f i)) (interior (f j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd.symm
    · exact hd
    · exact (hij rfl).elim
  exact (finite_fields h f hc hd').indep (by decide : true ≠ false)

end KPZ.GoodScalesProof
