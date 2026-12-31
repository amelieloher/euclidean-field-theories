module

public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Relabel
public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Laws.Kernel.Transport
import Mathlib.Tactic.FinCases

/-! # Child costs read from tiles for `CostHigherSpatialRecurrence` (L4778). -/

public section

open MeasureTheory

namespace SigmaModel.CostTuples

private theorem val_add_one {R W : ℕ} [NeZero R] (hWR : W ≤ R) (x : ZMod R)
    (h : x.val + 1 < W) : (x + 1).val = x.val + 1 := by
  have he : x + 1 = ((x.val + 1 : ℕ) : ZMod R) := by simp
  rw [he, ZMod.val_natCast_of_lt (h.trans_le hWR)]

private theorem val_sub_one {R W : ℕ} [NeZero R] (hWR : W ≤ R) (x : ZMod R)
    (h : 0 < x.val) (hlt : x.val < W) : (x - 1).val = x.val - 1 := by
  have he : x - 1 = ((x.val - 1 : ℕ) : ZMod R) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [he, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (hlt.trans_le hWR))]

private theorem interior_coords {R W v r₁ r₂ : ℕ} (hWR : W ≤ R)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    {x : Site R R} (hx : x ∈ square (squareCorner 0 r₁ r₂) v) :
    (0 < x.1.val ∧ x.1.val + 1 < W) ∧ (0 < x.2.val ∧ x.2.val + 1 < W) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  rw [squareCorner_add]
  simp only [squareCorner, zero_add]
  rw [ZMod.val_natCast_of_lt (by omega : r₁ + i < R),
    ZMod.val_natCast_of_lt (by omega : r₂ + j < R)]
  omega

private theorem patch_coords {R W v r₁ r₂ : ℕ} [NeZero R] (hWR : W ≤ R)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    {x : Site R R}
    (hx : x ∈ square (squareCorner 0 r₁ r₂) v ∨
      x ∈ Bg.exteriorNeighbours (square (squareCorner 0 r₁ r₂) v)) :
    x.1.val < W ∧ x.2.val < W := by
  rcases hx with hx | ⟨_, y, hy, i, he | he⟩
  · have hh := interior_coords hWR hr₁ hr₂ hx
    exact ⟨by omega, by omega⟩
  · subst x
    have hh := interior_coords hWR hr₁ hr₂ hy
    fin_cases i
    · change (y.1 + 1).val < W ∧ (y.2 + 0).val < W
      rw [val_add_one hWR _ hh.1.2, add_zero]
      exact ⟨hh.1.2, by omega⟩
    · change (y.1 + 0).val < W ∧ (y.2 + 1).val < W
      rw [val_add_one hWR _ hh.2.2, add_zero]
      exact ⟨by omega, hh.2.2⟩
  · subst y
    have hh := interior_coords hWR hr₁ hr₂ hy
    fin_cases i
    · change (0 < (x.1 + 1).val ∧ (x.1 + 1).val + 1 < W) ∧ _ at hh
      have hx' := val_sub_one hWR (x.1 + 1) hh.1.1 (by omega)
      rw [add_sub_cancel_right] at hx'
      simp [step] at hh
      exact ⟨by omega, by omega⟩
    · change _ ∧ (0 < (x.2 + 1).val ∧ (x.2 + 1).val + 1 < W) at hh
      have hx' := val_sub_one hWR (x.2 + 1) hh.2.1 (by omega)
      rw [add_sub_cancel_right] at hx'
      simp [step] at hh
      exact ⟨by omega, by omega⟩

private theorem patch_step {S R W v r₁ r₂ : ℕ} [NeZero S] (hWS : W ≤ S)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    (o : Site R R) (i : Fin 2) (x : Site S S)
    (hx : x ∈ bondsMeeting (square (squareCorner 0 r₁ r₂) v) i) :
    squareCorner o (x + step S S i).1.val (x + step S S i).2.val =
      squareCorner o x.1.val x.2.val + step R R i := by
  suffices h : (i = 0 → x.1.val + 1 < W) ∧ (i = 1 → x.2.val + 1 < W) by
    fin_cases i
    · have e := val_add_one hWS x.1 (h.1 rfl)
      simp [step, squareCorner, e, add_assoc]
    · have e := val_add_one hWS x.2 (h.2 rfl)
      simp [step, squareCorner, e, add_assoc]
  rcases Finset.mem_union.mp hx with hx | hx
  · have hh := interior_coords hWS hr₁ hr₂ hx
    exact ⟨fun _ => hh.1.2, fun _ => hh.2.2⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hh := interior_coords hWS hr₁ hr₂ hy
    constructor
    · rintro rfl
      simp [step, val_sub_one hWS _ hh.1.1 (show y.1.val < W by omega)]
      omega
    · intro hi
      subst i
      simp [step, val_sub_one hWS _ hh.2.1 (show y.2.val < W by omega)]
      omega

private theorem patch_map_injective {S R W : ℕ} [NeZero S] (hWR : W ≤ R) (o : Site R R) :
    Set.InjOn (fun x : Site S S => squareCorner o x.1.val x.2.val)
      {x | x.1.val < W ∧ x.2.val < W} := by
  intro x hx y hy he
  let p : Fin W × Fin W := (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩)
  let q : Fin W × Fin W := (⟨y.1.val, hy.1⟩, ⟨y.2.val, hy.2⟩)
  have h : p = q := squareCorner_embedding o hWR he
  apply Prod.ext
  · simpa only [p, q, ZMod.natCast_zmod_val] using
      congrArg (fun t : Fin W × Fin W => (t.1.val : ZMod S)) h
  · simpa only [p, q, ZMod.natCast_zmod_val] using
      congrArg (fun t : Fin W × Fin W => (t.2.val : ZMod S)) h

private theorem child_law_relabel {S R W v r₁ r₂ n : ℕ} [NeZero S]
    (hWS : W ≤ S) (hWR : W ≤ R)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    (β h : ℝ) (o : Site R R) (ξ : Config (Site S S) n) (η : Config (Site R R) n)
    (hη : ∀ x : Site S S, x.1.val < W → x.2.val < W →
      η (squareCorner o x.1.val x.2.val) = ξ x) :
    FormCalc.traceRatio β h (squareCorner 0 r₁ r₂ : Site S S) v ξ =
      FormCalc.traceRatio β h (squareCorner o r₁ r₂) v η := by
  let Q : Finset (Site S S) := square (squareCorner 0 r₁ r₂) v
  let Q' : Finset (Site R R) := square (squareCorner o r₁ r₂) v
  let e : Q ≃ Q' := (squareEquiv _ (by omega : v ≤ S)).symm.trans
    (squareEquiv _ (by omega : v ≤ R))
  let f (x : Site S S) := squareCorner o x.1.val x.2.val
  have he (x : Q) : (e x : Site R R) = f x := by
    let E := squareEquiv (squareCorner (0 : Site S S) r₁ r₂) (by omega : v ≤ S)
    obtain ⟨p, rfl⟩ := E.surjective x
    change (((E.symm.trans (squareEquiv (squareCorner o r₁ r₂) _)) (E p) : Q') : Site R R) =
      f (E p)
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    change squareCorner (squareCorner o r₁ r₂) p.1.val p.2.val =
      squareCorner o (squareCorner (squareCorner (0 : Site S S) r₁ r₂) p.1.val p.2.val).1.val
        (squareCorner (squareCorner (0 : Site S S) r₁ r₂) p.1.val p.2.val).2.val
    rw [squareCorner_add, squareCorner_add]
    have h₁ : r₁ + p.1.val < S := by have := p.1.isLt; omega
    have h₂ : r₂ + p.2.val < S := by have := p.2.isLt; omega
    simp only [squareCorner, zero_add, ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂]
  have hi : Set.InjOn f ((Q : Set (Site S S)) ∪ Bg.exteriorNeighbours Q) :=
    (patch_map_injective hWR o).mono fun _ hx => patch_coords hWS hr₁ hr₂ hx
  have hm := Bg.CondLawTransport.proof n S S R R β Q Q' f e he hi
    (patch_step hWS hr₁ hr₂ o) ξ η
    (fun x hx => have hb := patch_coords hWS hr₁ hr₂ (Or.inr hx); hη x hb.1 hb.2)
  have hmap : MeasurePreserving (fun (q : Config Q n) y => q (e.symm y))
      (condLaw β Q ξ) (condLaw β Q' η) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hm⟩
  unfold FormCalc.traceRatio traceCost
  congr 1
  exact Finset.sum_congr rfl fun p _ => rotCost_relabel e hmap _ (planeGen p.1 p.2)

private def tileExtend {W n : ℕ} (hW : 0 < W) (q : Config (Fin W × Fin W) n)
    (x : Site (2 * W) (2 * W)) : Sph n :=
  if h : x.1.val < W ∧ x.2.val < W then q (⟨x.1.val, h.1⟩, ⟨x.2.val, h.2⟩)
  else q (⟨0, hW⟩, ⟨0, hW⟩)

noncomputable def tileChildTest {W n : ℕ} (hW : 0 < W) (β h : ℝ) (v r₁ r₂ : ℕ) : LocTileTest W n :=
  fun q => FormCalc.traceRatio β h (squareCorner 0 r₁ r₂) v (tileExtend hW q)

theorem tileChildTest_admissible (bounds : FormCalc.TraceRatioBounds.Stmt)
    {W n v : ℕ} (hW : 0 < W) (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hv : 0 < v) (r₁ r₂ : ℕ) :
    (tileChildTest (n := n) hW β h v r₁ r₂).IsAdmissible := by
  have hb := (bounds n (2 * W) (2 * W) hn β hβ (squareCorner 0 r₁ r₂) v hv).1 h hh
  refine ⟨hb.1.comp (Measurable.of_eval fun x => ?_), 1, fun q => hb.2.1 _⟩
  by_cases hx : x.1.val < W ∧ x.2.val < W
  · simpa [tileExtend, hx] using
      (measurable_pi_apply (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩) :
        Measurable (fun q : Config (Fin W × Fin W) n => q _))
  · simpa [tileExtend, hx] using
      (measurable_pi_apply (⟨0, hW⟩, ⟨0, hW⟩) :
        Measurable (fun q : Config (Fin W × Fin W) n => q _))

theorem tileChildTest_eq {W R n v : ℕ} (hW : 0 < W) (hWR : W ≤ R) (β h : ℝ)
    (o : Site R R) (r₁ r₂ : ℕ) (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    (η : Config (Site R R) n) :
    tileChildTest hW β h v r₁ r₂ (locTileView W o false false η) =
      FormCalc.traceRatio β h (squareCorner o r₁ r₂) v η := by
  have : NeZero (2 * W) := ⟨by omega⟩
  apply child_law_relabel (by omega : W ≤ 2 * W) hWR hr₁ hr₂
  intro x hx hy
  simp [tileExtend, hx, hy, locTileView, squareCorner]

end SigmaModel.CostTuples
