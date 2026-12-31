module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.Room.Fields

/-!
# Countable tests in translated squares

Translate a fixed dense sequence with its square. This preserves the
correspondence of endpoints in the shear estimate of
Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace KPZ.Room

/-- A fixed dense sequence in a product of centred closed squares. -/
public noncomputable def squareTests {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ℕ → ↑(closedSquare 0 r ×ˢ closedSquare 0 R) :=
  let : Nonempty ↑(closedSquare 0 r ×ˢ closedSquare 0 R) :=
    ⟨⟨(0, 0), center_mem_closedSquare_room 0 hr, center_mem_closedSquare_room 0 hR⟩⟩
  denseSeq _

/-- The test sequence fills the product of the two squares densely. -/
public theorem squareTests_dense {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    DenseRange (squareTests hr hR) := by
  let : Nonempty ↑(closedSquare 0 r ×ˢ closedSquare 0 R) :=
    ⟨⟨(0, 0), center_mem_closedSquare_room 0 hr, center_mem_closedSquare_room 0 hR⟩⟩
  exact denseRange_denseSeq _

/-- Translation of a point in a closed square translates its centre. -/
public theorem add_mem_closedSquare {c x : Plane} {r : ℝ} (hx : x ∈ closedSquare c r)
    (e : Plane) : x + e ∈ closedSquare (c + e) r := by
  intro i
  change |(x i + e i) - (c i + e i)| ≤ r / 2
  rw [add_sub_add_right_eq_sub]
  exact hx i

/-- The translated tests dominate the value at any point in the product
when the score is continuous. -/
public theorem le_iSup_squareTests {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {c₁ c₂ x y : Plane} (hx : x ∈ closedSquare c₁ r) (hy : y ∈ closedSquare c₂ R)
    {F : Plane × Plane → ℝ} (hF : Continuous F) :
    F (x, y) ≤ ⨆ j : ℕ, F ((squareTests hr hR j).1.1 + c₁, (squareTests hr hR j).1.2 + c₂) := by
  let K := closedSquare (0 : Plane) r ×ˢ closedSquare (0 : Plane) R
  let T (p : Plane × Plane) : Plane × Plane := (p.1 + c₁, p.2 + c₂)
  have hc : Continuous (F ∘ T) := hF.comp (by unfold T; fun_prop)
  have hK : IsCompact K := (isCompact_closedSquare_room 0 r).prod (isCompact_closedSquare_room 0 R)
  have hImg : IsCompact ((F ∘ T) '' K) := hK.image hc
  have hb : BddAbove (range fun j => F (T (squareTests hr hR j).1)) := by
    refine hImg.bddAbove.mono ?_
    rintro _ ⟨j, rfl⟩
    exact mem_image_of_mem (F ∘ T) (squareTests hr hR j).2
  let B := ⨆ j : ℕ, F (T (squareTests hr hR j).1)
  have hclosed : IsClosed {p : K | F (T p.1) ≤ B} :=
    isClosed_le (hc.comp continuous_subtype_val) continuous_const
  have htest : range (squareTests hr hR) ⊆ {p : K | F (T p.1) ≤ B} :=
    forall_mem_range.mpr fun j => le_ciSup hb j
  have hx' : x - c₁ ∈ closedSquare 0 r := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using add_mem_closedSquare hx (-c₁)
  have hy' : y - c₂ ∈ closedSquare 0 R := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using add_mem_closedSquare hy (-c₂)
  let p : K := ⟨(x - c₁, y - c₂), hx', hy'⟩
  have hp := closure_minimal htest hclosed (squareTests_dense hr hR p)
  change F (T p.1) ≤ B at hp
  have he : T p.1 = (x, y) := by
    dsimp only [T, p]
    rw [sub_add_cancel, sub_add_cancel]
  rwa [he] at hp

end KPZ.Room
