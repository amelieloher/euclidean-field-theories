module

public import SigmaModel.Proofs.Stiff.BlockFineMatch.Lift
public import SigmaModel.Proofs.Stiff.BlockFineMatch.Neighbourhood
public import SigmaModel.Proofs.Stiff.BlockFineMatch.Torus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `BlockFineMatch` (P2:L973–978, L2446–2450)

The fine lift matches the neighbourhoods of a connected set of changed blocks at radius
`L * (s - 2) / 2`.
-/

public section

namespace SigmaModel

open Compact FineMatch GluedFineMatch GluedGraphGrowth

namespace BlockFineMatch

private theorem far_margin {R K r : ℕ} {z : ZMod R} (h : Far K z) (hr : r + 1 ≤ K) :
    r + 1 ≤ z.val ∧ z.val + r + 2 ≤ R := by
  obtain ⟨ha, hb⟩ := h
  omega

private theorem coordinate_mod {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} {P : RulePatchMap g.index id g'.index id m} {x : Dom g A s}
    {j : Fin 2} {c : ℤ} (h : ShiftAgree m.sameGrid g'.fine (displacement P j x) c) :
    crd (P.fine x).val j = ((m.sign j * ((crd x.val j).val : ℤ) + c : ℤ) : ZMod g'.fine) := by
  rw [Int.cast_add, ← h.1]
  unfold displacement
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

end BlockFineMatch

open BlockFineMatch in
/-- The fine sites of a connected set of changed blocks match at radius `L * (s - 2) / 2`. -/
theorem BlockFineMatch.proof : BlockFineMatch.Stmt := by
  classical
  intro g g' hg hg' hL A A' s m hs hsame hcross P hP B hB hBne hconn
  let H : LiftData P := ⟨hg, hg', hL, hs, hsame, hP⟩
  let F : Finset g.X := Finset.univ.filter fun x => g.index x ∈ B
  let r := g.L * (s - 2) / 2
  change ∃ (F' : Finset g'.X) (m' : Match F F' r), m'.sameGrid = m.sameGrid ∧
    ∀ x : neighbourhood F r, ∃ hx : g.index x.val ∈ neighbourhood A s,
      (m'.equiv x).val = (P.fine ⟨x.val, hx⟩).val
  have hr : r < g.L * (s - 2) := radius_lt (by have := hg.2.1; omega) hs
  have hrfar : r + 1 ≤ g.L * (s + 1) :=
    (Nat.succ_le_of_lt hr).trans (Nat.mul_le_mul_left _ (by omega))
  have hF (x : g.X) : x ∈ F ↔ g.index x ∈ B := by simp [F]
  have hA (x : g.X) (hx : x ∈ F) : g.index x ∈ A := hB ((hF x).1 hx)
  have hx (x : neighbourhood F r) : g.index x.val ∈ neighbourhood A s := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    exact nbhd_mono (Nat.sub_le _ _) (index_mem_of_short hg (by omega) (hA y hy) (hd.trans_lt hr))
  let f : Dom g A s ↪ g'.X :=
    ⟨fun x => (P.fine x).val, fun _ _ h => P.fine.injective (Subtype.ext h)⟩
  obtain ⟨F', e, he, hchanged⟩ :=
    neighbourhood_equiv f F r m.sign_ok hx
      (fun y x v hy hv h => lift_offset H y x (hA y.val hy) v (hv.trans_lt hr) h)
  change (∀ x, (e x).val = (P.fine ⟨x.val, hx x⟩).val) at he
  obtain ⟨Y₀, hY₀⟩ := hBne
  obtain ⟨x₀, hx₀⟩ := GluedGraphGrowth.exists_site hg Y₀
  have h₀ : g.index x₀ ∈ B := by rwa [hx₀]
  let y₀ : Dom g A s := ⟨x₀, mem_nbhd.mpr ⟨g.index x₀, hB h₀, by simp [siteDist]⟩⟩
  let c (j : Fin 2) := displacement P j y₀
  have hall (x : neighbourhood F r) (j : Fin 2) :
      ShiftAgree m.sameGrid g'.fine (displacement P j ⟨x.val, hx x⟩) (c j) := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    let a : Dom g A s := ⟨y, mem_nbhd.mpr ⟨g.index y, hA y hy, by simp [siteDist]⟩⟩
    obtain ⟨v, hv, _, _, h⟩ := exists_offs x.val y
    have hvshort := (hv.le.trans hd).trans_lt hr
    exact (offset_displacement H a ⟨x.val, hx x⟩ (hA y hy) v hvshort h j).trans
      (component_displacement H hB hconn y₀ a h₀ ((hF y).1 hy) j)
  have hcoord (x : neighbourhood F r) (j : Fin 2) :
      crd (e x).val j = ((m.sign j * ((crd x.val j).val : ℤ) + c j : ℤ) : ZMod g'.fine) := by
    rw [he]
    exact coordinate_mod (hall x j)
  have hinterior (x : neighbourhood F r) (h : m.sameGrid = false) (j : Fin 2) :
      1 ≤ (crd x.val j).val ∧ (crd x.val j).val + 2 ≤ g.fine := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    let a : Dom g A s := ⟨y, mem_nbhd.mpr ⟨g.index y, hA y hy, by simp [siteDist]⟩⟩
    exact interior_of_short H a (hA y hy) (hd.trans_lt hr) (Or.inl h)
  have hadj (x z : neighbourhood F r) :
      siteDist (e x).val (e z).val = 1 ↔ siteDist x.val z.val = 1 := by
    apply signedAffine_adjacency m.sign_ok (hcoord x) (hcoord z)
    cases h : m.sameGrid with
    | true => exact Or.inl (hsame h)
    | false =>
      refine Or.inr fun j => ?_
      have hlt : (((crd x.val j).val : ℤ) - (crd z.val j).val).natAbs + 2 ≤ g.fine := by
        obtain ⟨ha, hb⟩ := hinterior x h j
        obtain ⟨hc, hd⟩ := hinterior z h j
        omega
      exact le_min hlt (hlt.trans (hcross h).1)
  have hmoved (j : Fin 2) (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ c j ≠ 0) :
      AxisMoved m j := axisMoved_of_displacement H y₀ h
  refine ⟨F', {
    equiv := e
    changed := hchanged
    adjacency := hadj
    sign := m.sign
    shift := c
    sign_ok := m.sign_ok
    sameGrid := m.sameGrid
    same_side := hsame
    cross := fun h => ⟨(hcross h).1, (m.cross h).2⟩
    coordinate := fun x j => ?_
    margin := fun a ha j h => ?_
    target_margin := fun a ha j hsm h => ?_
  }, rfl, fun x => ⟨hx x, he x⟩⟩
  · have hkey : if m.sameGrid then
        ((crd (e x).val j).val : ℤ) = m.sign j * ((crd x.val j).val : ℤ) + c j
      else (((crd (e x).val j).val : ℤ) : ZMod g'.fine) =
        ((m.sign j * ((crd x.val j).val : ℤ) + c j : ℤ) : ZMod g'.fine) := by
      split
      · rename_i h
        rw [he, ← (hall x j).2 h]
        unfold displacement
        ring
      · simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hcoord x j
    fin_cases j <;> exact hkey
  · let y : Dom g A s := ⟨a, mem_nbhd.mpr ⟨g.index a, hA a ha, by simp [siteDist]⟩⟩
    have hmargin := far_margin (source_far H y (hA a ha) (hmoved j h)) hrfar
    fin_cases j <;> exact hmargin
  · let z : neighbourhood F' r := ⟨a, mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩⟩
    let x := e.symm z
    have heq : (e x).val = a := congrArg Subtype.val (e.apply_symm_apply z)
    have hxF : x.val ∈ F := (hchanged x).2 (by rwa [heq])
    have hblk : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      simpa [AxisMoved, hsm] using hmoved j (Or.inr h)
    have hfar := target_far H ⟨x.val, hx x⟩ (hA x.val hxF) hsm hblk
    rw [← hL] at hfar
    have hmargin := far_margin hfar hrfar
    rw [(he x).symm.trans heq] at hmargin
    fin_cases j <;> exact hmargin

end SigmaModel
