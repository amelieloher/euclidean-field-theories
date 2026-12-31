module

public import YMFlow.M2.Proofs.Comparison.Event
public import YMFlow.M2.Proofs.Comparison.PsiTail
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# p.comparison: the near tuples (Steps 2-4 of the proof)

* `near_sum_le`: the tuples `e, e_2, …` of diameter less than `r` are at most `(4(2r+1)⁴)^j`;
* `inCube_of_pdist`: a link whose base point is within `R - 1` of `o'` is a link of the cube of radius `R`;
* `exists_pick`: a function whose `L¹` norm on an event of positive probability is at most `a` is at most
  `a` at some field of the event (first moment).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-! ## Counting -/

/-- The links within `r` of `e`. -/
def ballAt (e : Link ℤ) (r : ℕ) : Finset (Link ℤ) := (ballLinks r).image fun f => (f.1 + e.1, f.2)

theorem mem_ballAt {e g : Link ℤ} {r : ℕ} (h : ldist e g ≤ r) : g ∈ ballAt e r := by
  refine Finset.mem_image.2 ⟨(g.1 - e.1, g.2), ?_, by simp⟩
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true]
  intro α
  have := YMFlow.Lib.LatticeSym.abs_le_of_pdist_le (x := e.1) (y := g.1) (R := r) h α
  rw [abs_le] at this
  simp only [Pi.sub_apply]
  constructor <;> omega

theorem card_ballAt_le (e : Link ℤ) (r : ℕ) : (ballAt e r).card ≤ (2 * r + 1) ^ 4 * 4 :=
  Finset.card_image_le.trans (YMFlow.Lib.Graphs.card_ballLinks r).le

/-- The near tuples are at most `(4(2r+1)⁴)^j`. -/
theorem near_sum_le {j' : ℕ} (e : Link ℤ) (r : ℕ) (g : (Fin j' → Link ℤ) → ℝ≥0∞) (T : ℝ≥0∞)
    (hg : ∀ es, tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤ r → g es ≤ T) :
    ∑' es : Fin j' → Link ℤ,
        (if tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤ r then g es else 0) ≤
      (((2 * r + 1) ^ 4 * 4) ^ j' : ℕ) * T := by
  set S := Fintype.piFinset fun _ : Fin j' => ballAt e r
  rw [tsum_eq_sum (s := S) fun es hes => ?_]
  · refine (Finset.sum_le_sum (g := fun _ => T) fun es _ => ?_).trans ?_
    · split_ifs with h
      · exact hg es h
      · exact zero_le
    · rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_prod' fun _ _ => card_ballAt_le e r).trans (le_of_eq ?_)
      simp
  · rw [if_neg]
    intro h
    apply hes
    rw [Fintype.mem_piFinset]
    intro i
    refine mem_ballAt (le_trans ?_ h)
    have := YMFlow.Lib.Misc.ldist_le_diam (Fin.cons e es : Fin (j' + 1) → Link ℤ) 0 i.succ
    simpa using this

/-! ## Cubes -/

/-- A link whose base point is within `R - 1` of `o'` is a link of the cube of radius `R`. -/
theorem inCube_of_pdist {o' : Pt ℤ} {R : ℕ} {g : Link ℤ} (h : pdist g.1 o' + 1 ≤ R) :
    InCube o' R g.1 ∧ InCube o' R g.tgt := by
  have h1 : ∀ α, |g.1 α - o' α| ≤ ((R - 1 : ℕ) : ℤ) := fun α =>
    YMFlow.Lib.LatticeSym.abs_le_of_pdist_le (by omega) α
  refine ⟨fun α => (h1 α).trans (by omega), fun α => ?_⟩
  have h2 := YMFlow.Lib.Misc.abs_unit_le g.2 α
  have h3 := h1 α
  simp only [Link.tgt, Pi.add_apply]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> omega

/-! ## First moment -/

/-- **First moment**: some field of the event has a value at most the norm `p = 1`. -/
theorem exists_pick {X : Type} [MeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] (𝒰 : Set X)
    (hU : P 𝒰 ≠ 0) (Z : X → ℝ) (hZ : AEMeasurable Z (P.restrict 𝒰)) {a : ℝ≥0∞}
    (h : normPU P 𝒰 1 Z ≤ a) : ∃ V ∈ 𝒰, ‖Z V‖ₑ ≤ a := by
  obtain ⟨V, hV, hle⟩ := exists_le_setLAverage hU (measure_ne_top P 𝒰) hZ.enorm
  refine ⟨V, hV, hle.trans ?_⟩
  rw [setLAverage_eq]
  unfold normPU at h
  simpa using h

end YMFlow.M2.Proofs.Comparison
