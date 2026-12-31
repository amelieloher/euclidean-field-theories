module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Compact.LocalCentres.MatchConstruction
import SigmaModel.Proofs.Pred.Distance.CutGeometry
import SigmaModel.Proofs.Pred.Divergence.Strip

/-!
# Cross-grid patches for IncrementHessian
The margin for P2:L2887 expressed using the fixed cut and graph distances.
-/

public section

namespace SigmaModel.IncrementHessian

open Compact SigmaModel.Pred Bg.PathGeometry CompactLocalCentres

variable {R R' : ℕ} [NeZero R] [NeZero R']

private theorem neighbourhood_le {A : Finset (Site R R)} {x y : Site R R} {r s : ℕ}
    (hA : ∀ z ∈ A, siteDist x z ≤ r) (hy : y ∈ neighbourhood A s) :
    siteDist x y ≤ r + s := by
  obtain ⟨z, hz, hzy⟩ := Finset.mem_filter.mp hy |>.2
  exact (dist_triangle x z y).trans (Nat.add_le_add (hA z hz) (dist_comm y z ▸ hzy))

/-- A finite change supported inside a small ball matches its translated image on a
larger grid if each changed site has the required source margin. -/
theorem cross_neighbourhood {A : Finset (Site R R)} (x : Site R R) (x' : Site R' R')
    {r s : ℕ} (hside : R ≤ R') (hr : 4 * (r + s) < R)
    (hA : ∀ z ∈ A, siteDist x z ≤ r)
    (hloc : ∀ j, r + s + 1 ≤ (axis x j).val ∧ (axis x j).val + (r+s) + 2 ≤ R)
    (hm : ∀ z ∈ A, ∀ j, s + 1 ≤ (axis z j).val ∧ (axis z j).val + s + 2 ≤ R) :
    ∃ m : Match A (A.image (patchTransport x x' (fun _ => 1))) s,
      m.sameGrid = false ∧
      ∀ z : neighbourhood A s, (m.equiv z : Site R' R') =
        patchTransport x x' (fun _ => 1) z := by
  classical
  let T := patchTransport x x' (fun _ => 1)
  let A' := A.image T
  let equiv := patchEquiv x x' (fun _ => 1) (fun _ => .inl rfl) (r + s)
    (by omega) (by omega)
  have hdist {y z : Site R R} (hy : siteDist x y ≤ r + s) (hz : siteDist x z ≤ r + s) :
      siteDist (T y) (T z) = siteDist y z :=
    patchTransport_pair_dist x x' _ (fun _ => .inl rfl) hr (hr.trans_le hside) hy hz
  have ht (y : Site R R) (hy : siteDist x y ≤ r + s) :
      T y ∈ neighbourhood A' s ↔ y ∈ neighbourhood A s := by
    simp only [neighbourhood, A', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hd⟩
      exact ⟨z, hz, (hdist hy ((hA z hz).trans (Nat.le_add_right _ _))) ▸ hd⟩
    · rintro ⟨z, hz, hd⟩
      exact ⟨T z, ⟨z, hz, rfl⟩, (hdist hy ((hA z hz).trans (Nat.le_add_right _ _))).symm ▸ hd⟩
  have hA' (z : Site R' R') (hz : z ∈ A') : siteDist x' z ≤ r := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (patchTransport_dist x x' _ (fun _ => .inl rfl) (r := r + s)
      (by omega) ((hA y hy).trans (Nat.le_add_right _ _))).trans_le (hA y hy)
  let map : neighbourhood A s → neighbourhood A' s := fun y =>
    ⟨T y, (ht y (neighbourhood_le hA y.property)).mpr y.property⟩
  have hbij : Function.Bijective map := by
    constructor
    · intro y z he
      apply Subtype.ext
      apply (dist_zero_iff _ _).mp
      rw [← hdist (neighbourhood_le hA y.property) (neighbourhood_le hA z.property)]
      exact (dist_zero_iff _ _).mpr (congrArg Subtype.val he)
    · intro z
      let z' : neighbourhood ({x'} : Finset _) (r + s) :=
        ⟨z, (mem_neighbourhood_singleton _ _ _).mpr (neighbourhood_le hA' z.property)⟩
      let y := equiv.symm z'
      have he : T y = z.val := congrArg Subtype.val (equiv.apply_symm_apply z')
      have hy := (mem_neighbourhood_singleton _ _ _).mp y.property
      exact ⟨⟨y, (ht y hy).mp (he ▸ z.property)⟩, Subtype.ext he⟩
  refine ⟨{
    equiv := Equiv.ofBijective map hbij
    changed := ?_
    adjacency := ?_
    sign := fun _ => 1
    shift := fun j => (axis x' j).val - (axis x j).val
    sign_ok := fun _ => .inl rfl
    sameGrid := false
    same_side := by simp
    cross := fun _ => ⟨hside, fun _ => rfl⟩
    coordinate := ?_
    margin := ?_
    target_margin := by simp }, rfl, fun _ => rfl⟩
  · intro y
    change y.val ∈ A ↔ T y ∈ A'
    constructor
    · exact fun hy => Finset.mem_image_of_mem T hy
    · intro hy
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
      have hd := hdist ((hA z hz).trans (Nat.le_add_right _ _))
        (neighbourhood_le hA y.property)
      rw [he, (dist_zero_iff _ _).mpr rfl] at hd
      exact (dist_zero_iff _ _).mp hd.symm ▸ hz
  · intro y z
    change siteDist (T y.val) (T z.val) = 1 ↔ siteDist y.val z.val = 1
    rw [hdist (neighbourhood_le hA y.property) (neighbourhood_le hA z.property)]
  · intro y
    dsimp only
    intro i
    have hdist' : siteDist x y ≤ r + s := neighbourhood_le hA y.property
    have hraw := axis_val_centered_delta x y i (r+s) hdist' (hloc i).1 (hloc i).2
    have h : ((axis (T y) i).val : ZMod R') =
        (((axis y.val i).val : ℤ) + ((axis x' i).val - (axis x i).val) : ℤ) := by
      rw [ZMod.natCast_zmod_val, patchTransport_axis, one_mul, hraw]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    fin_cases i <;> simpa [map] using h
  · intro y hy i _
    have h := hm y hy i
    fin_cases i <;> simpa using h

private theorem axis_cutDistance (x : Site R R) (i : Fin 2) :
    cutDistance x ≤ (axis x i).val ∧ (axis x i).val + cutDistance x ≤ R := by
  have hx := ZMod.val_lt x.1
  have hy := ZMod.val_lt x.2
  have h₀ : cutDistance x ≤ x.1.val ∧ x.1.val + cutDistance x ≤ R := by
    rw [SigmaModel.Pred.Distance.cutDistance_val]
    omega
  have h₁ : cutDistance x ≤ x.2.val ∧ x.2.val + cutDistance x ≤ R := by
    rw [SigmaModel.Pred.Distance.cutDistance_val]
    omega
  fin_cases i
  · exact h₀
  · exact h₁

/-- A nearby pair matches a reference patch with its first site at the origin. -/
theorem near_pair_match (hside : R ≤ R') (x y : Site R R)
    (hu : 8 ≤ cutDistance x) (hd : siteDist x y ≤ cutDistance x / 8) :
    ∃ (A' : Finset (Site R' R')) (m : Match ({x, y} : Finset _) A' (cutDistance x / 8))
      (x₀ y₀ : neighbourhood ({x, y} : Finset _) (cutDistance x / 8)),
      x₀.val = x ∧ y₀.val = y ∧ m.sameGrid = false ∧ (m.equiv x₀).val = 0 ∧
        (m.equiv y₀).val = (Periods.square R' R').proj ((Periods.square R R).lift (y - x)) := by
  let s := cutDistance x / 8
  let d := siteDist x y
  let A : Finset (Site R R) := {x, y}
  have hx (i : Fin 2) := axis_cutDistance x i
  have hy (i : Fin 2) := axis_cutDistance y i
  have hxy := CutDiv.cutDistance_le x y
  have hs : 8 * s ≤ cutDistance x := by
    dsimp [s]
    omega
  have hs₁ : 1 ≤ s := by dsimp [s]; omega
  have hr : 4 * (d + s) < R := by
    have ha := hx 0
    have hb := ZMod.val_lt (axis x 0)
    change d ≤ s at hd
    omega
  have hA (z : Site R R) (hz : z ∈ A) : siteDist x z ≤ d := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [(dist_zero_iff _ _).mpr rfl]; exact Nat.zero_le _
    · exact le_rfl
  have hloc (i : Fin 2) :
      d + s + 1 ≤ (axis x i).val ∧ (axis x i).val + (d+s) + 2 ≤ R := by
    have := hx i
    change d ≤ s at hd
    omega
  have hm (z : Site R R) (hz : z ∈ A) (i : Fin 2) :
      s + 1 ≤ (axis z i).val ∧ (axis z i).val + s + 2 ≤ R := by
    have hxs := hx i
    have hys := hy i
    change d ≤ s at hd
    change cutDistance x ≤ cutDistance y + d at hxy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  obtain ⟨m, hm₀, he⟩ := cross_neighbourhood x (0 : Site R' R') hside hr hA hloc hm
  have hmem (z : Site R R) (hz : z ∈ A) : z ∈ neighbourhood A s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ((dist_zero_iff _ _).mpr rfl).symm ▸
      Nat.zero_le _⟩
  let x₀ : neighbourhood A s := ⟨x, hmem x (by simp [A])⟩
  let y₀ : neighbourhood A s := ⟨y, hmem y (by simp [A])⟩
  refine ⟨_, m, x₀, y₀, rfl, rfl, hm₀, ?_, ?_⟩
  · rw [he]
    simp [x₀, patchTransport, Bg.centeredSite, Bg.reduceSite]
  · rw [he]
    change patchTransport x (0 : Site R' R') (fun _ => 1) y = _
    simp only [patchTransport, zero_add, one_mul]
    rfl

end SigmaModel.IncrementHessian
