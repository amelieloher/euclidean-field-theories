module

public import YMFlow.Paper.Defs.S11Op
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# l.changevariables: the tree of a cell (11:329)

The links of `𝒯` in a cell (M1 `inTree`: `r_i + 1 < b` and `r_l = 0` for `l > i`) form a tree containing all
points; every internal offset `r ≠ 0` is the target of exactly one of them, `par r = (r - e_top, top)` with
`top` the largest `l` with `r_l ≠ 0`. The gradient on the tree links, `MT`, restricted to internal functions
is invertible on the tree links: `Lmat · Mi = 1`, `Mi · Lmat = P0` (the projection on the tree links).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow

variable {b N : ℕ}

/-- The tree condition in the offsets. -/
theorem tree_iff (a : CellIdx b N) :
    inTree b (a.link 0) ↔ (a.1 a.2.1 : ℕ) + 1 < b ∧ ∀ l, a.2.1 < l → (a.1 l : ℕ) = 0 := by
  have hb : 0 < b := Fin.pos (a.1 0)
  have e : ∀ l, ((b : ℤ) * (0 : Pt ℤ) l + ((a.1 l : ℕ) : ℤ)) % (b : ℤ) = ((a.1 l : ℕ) : ℤ) := fun l => by
    simp only [Pi.zero_apply, mul_zero, zero_add]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a.1 l).isLt)
  simp only [inTree, CellIdx.link]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun l hl => ?_⟩
    · have := e a.2.1; omega
    · have := e l; have := h2 l hl; omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun l hl => ?_⟩
    · have := e a.2.1; omega
    · have := e l; have := h2 l hl; omega

/-- `r` is the offset of the target of the link `a` (inside the cell). -/
@[expose] def IsTgt (a : CellIdx b N) (r : Dir → Fin b) : Prop :=
  ∀ l, (r l : ℕ) = (a.1 l : ℕ) + if l = a.2.1 then 1 else 0

instance (a : CellIdx b N) (r : Dir → Fin b) : Decidable (IsTgt a r) :=
  inferInstanceAs (Decidable (∀ l, (r l : ℕ) = (a.1 l : ℕ) + if l = a.2.1 then 1 else 0))

/-- The gradient on the tree links of one cell, at the unit field: `MT(a, c) = [c = tgt a] - [c = src a]`
on the Lie index of `a`, for a tree link `a`. -/
@[expose] def MT (b N : ℕ) : Matrix (CellIdx b N) (FunIdx b N) ℝ := fun a c =>
  if inTree b (a.link 0) ∧ a.2.2 = c.2 then
    (if IsTgt a c.1 then 1 else 0) - (if a.1 = c.1 then 1 else 0) else 0

/-- `MT` on internal functions. -/
@[expose] def Mi (b N : ℕ) : Matrix (CellIdx b N) (IntIdx b N) ℝ := fun a d => MT b N a d.1

/-- The projection on the tree links. -/
@[expose] def P0 (b N : ℕ) : Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  Matrix.diagonal fun a => if inTree b (a.link 0) then 1 else 0

/-! ## Targets and parents -/

/-- The target of a tree link, an internal offset. -/
def tgtIdx (a : CellIdx b N) (h : inTree b (a.link 0)) : IntIdx b N :=
  ⟨(fun l => ⟨(a.1 l : ℕ) + if l = a.2.1 then 1 else 0, by
      have := ((tree_iff a).1 h).1; have := (a.1 l).isLt
      split_ifs with hl
      · subst hl; omega
      · omega⟩, a.2.2), ⟨a.2.1, by simp⟩⟩

theorem isTgt_tgtIdx (a : CellIdx b N) (h : inTree b (a.link 0)) : IsTgt a (tgtIdx a h).1.1 :=
  fun _ => rfl

private theorem exists_ne (d : IntIdx b N) :
    (Finset.univ.filter fun l : Dir => (d.1.1 l : ℕ) ≠ 0).Nonempty := by
  obtain ⟨i, hi⟩ := d.2
  exact ⟨i, by simp [hi]⟩

/-- The largest direction in which an internal offset is nonzero. -/
def top (d : IntIdx b N) : Dir := (Finset.univ.filter fun l : Dir => (d.1.1 l : ℕ) ≠ 0).max' (exists_ne d)

theorem top_ne (d : IntIdx b N) : (d.1.1 (top d) : ℕ) ≠ 0 := by
  have := Finset.max'_mem _ (exists_ne d)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem top_gt (d : IntIdx b N) (l : Dir) (hl : top d < l) : (d.1.1 l : ℕ) = 0 := by
  by_contra h
  have := Finset.le_max' (Finset.univ.filter fun l : Dir => (d.1.1 l : ℕ) ≠ 0) l (by simp [h])
  exact absurd hl (not_lt.2 this)

/-- The tree link ending at an internal offset. -/
def par (d : IntIdx b N) : CellIdx b N :=
  (fun l => ⟨(d.1.1 l : ℕ) - if l = top d then 1 else 0, by have := (d.1.1 l).isLt; split_ifs <;> omega⟩,
    top d, d.1.2)

theorem par_tree (d : IntIdx b N) : inTree b ((par d).link 0) := by
  rw [tree_iff]
  refine ⟨?_, fun l hl => ?_⟩
  · have := top_ne d; have := (d.1.1 (top d)).isLt
    simp only [par, if_true]; omega
  · have h := top_gt d l hl
    simp only [par]; split_ifs <;> omega

theorem isTgt_par (d : IntIdx b N) : IsTgt (par d) d.1.1 := by
  intro l
  have := top_ne d
  simp only [par]
  split_ifs with h
  · subst h; omega
  · omega

theorem tgtIdx_par (d : IntIdx b N) : tgtIdx (par d) (par_tree d) = d := by
  apply Subtype.ext
  refine Prod.ext (funext fun l => Fin.ext ?_) rfl
  exact (isTgt_par d l).symm

/-- A tree link is determined by its target. -/
theorem eq_par {a : CellIdx b N} (h : inTree b (a.link 0)) {d : IntIdx b N} (ht : IsTgt a d.1.1)
    (hα : a.2.2 = d.1.2) : a = par d := by
  obtain ⟨h1, h2⟩ := (tree_iff a).1 h
  have htop : top d = a.2.1 := by
    refine le_antisymm ?_ ?_
    · by_contra hc
      push Not at hc
      have := top_ne d
      rw [ht (top d), if_neg (ne_of_gt hc), h2 _ hc] at this
      exact this rfl
    · refine Finset.le_max' _ _ ?_
      simp [ht a.2.1]
  refine Prod.ext (funext fun l => Fin.ext ?_) (Prod.ext htop.symm hα)
  simp only [par, htop]
  have := ht l
  split_ifs at this ⊢ <;> omega

theorem par_tgtIdx (a : CellIdx b N) (h : inTree b (a.link 0)) : par (tgtIdx a h) = a :=
  (eq_par h (isTgt_tgtIdx a h) rfl).symm

theorem par_injective : Function.Injective (par : IntIdx b N → CellIdx b N) := fun d d' h => by
  rw [← tgtIdx_par d, ← tgtIdx_par d']
  simp only [h]

/-! ## The square matrix of the tree and its inverse -/

/-- The sum of the coordinates of an offset. -/
def offSum (r : Dir → Fin b) : ℕ := ∑ l, (r l : ℕ)

theorem offSum_par (d : IntIdx b N) : offSum (par d).1 + 1 = offSum d.1.1 := by
  have h : ∀ l, (d.1.1 l : ℕ) = ((par d).1 l : ℕ) + if l = top d then 1 else 0 := isTgt_par d
  simp only [offSum]
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem isTgt_unique {a : CellIdx b N} {r r' : Dir → Fin b} (h : IsTgt a r) (h' : IsTgt a r') : r = r' :=
  funext fun l => Fin.ext ((h l).trans (h' l).symm)

/-- The tree gradient on internal functions, the rows indexed by the targets of the tree links. -/
@[expose] def Msq (b N : ℕ) : Matrix (IntIdx b N) (IntIdx b N) ℝ := fun d d' => Mi b N (par d) d'

theorem Msq_apply (d d' : IntIdx b N) :
    Msq b N d d' = (if d' = d then 1 else 0) - (if d'.1 = ((par d).1, d.1.2) then 1 else 0) := by
  simp only [Msq, Mi, MT]
  by_cases hα : d.1.2 = d'.1.2
  · have ht : (par d).2.2 = d'.1.2 := hα
    rw [if_pos ⟨par_tree d, ht⟩]
    congr 1
    · by_cases h : d' = d
      · subst h; simp [isTgt_par]
      · rw [if_neg h, if_neg]
        intro h'
        exact h (Subtype.ext (Prod.ext (isTgt_unique h' (isTgt_par d)) hα.symm))
    · by_cases h : (par d).1 = d'.1.1
      · rw [if_pos h, if_pos (show d'.1 = ((par d).1, d.1.2) from Prod.ext h.symm hα.symm)]
      · rw [if_neg h, if_neg fun h' => h (congrArg Prod.fst h').symm]
  · have ht : ¬ (par d).2.2 = d'.1.2 := hα
    rw [if_neg fun h => ht h.2, if_neg fun h => hα (by rw [h]), if_neg fun h => hα (by rw [h])]
    simp

theorem Msq_mulVec (v : IntIdx b N → ℝ) (d : IntIdx b N) :
    (Msq b N).mulVec v d = v d - ∑ d', if d'.1 = ((par d).1, d.1.2) then v d' else 0 := by
  simp only [Matrix.mulVec, dotProduct, Msq_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Msq_injective : Function.Injective (Msq b N).mulVec := by
  intro v w hvw
  have h : ∀ d, (Msq b N).mulVec (v - w) d = 0 := fun d => by
    rw [Matrix.mulVec_sub, hvw, sub_self]; rfl
  suffices H : ∀ n, ∀ d : IntIdx b N, offSum d.1.1 = n → (v - w) d = 0 by
    funext d; exact sub_eq_zero.1 (H _ d rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd
    have e := h d
    rw [Msq_mulVec] at e
    have z : (∑ d' : IntIdx b N, if d'.1 = ((par d).1, d.1.2) then (v - w) d' else 0) = 0 := by
      refine Finset.sum_eq_zero fun d' _ => ?_
      split_ifs with hq
      · refine ih (offSum d'.1.1) ?_ d' rfl
        have h1 : offSum d'.1.1 = offSum (par d).1 := by rw [hq]
        have := offSum_par d
        omega
      · rfl
    rw [z, sub_zero] at e
    exact e

theorem Msq_det : IsUnit (Msq b N).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 Msq_injective)

/-- The inverse of the tree gradient: internal functions from the values on the tree links (zero on the
free links). -/
@[expose] def Lmat (b N : ℕ) : Matrix (IntIdx b N) (CellIdx b N) ℝ := fun d a =>
  if h : inTree b (a.link 0) then (Msq b N)⁻¹ d (tgtIdx a h) else 0

theorem Lmat_par (d e : IntIdx b N) : Lmat b N d (par e) = (Msq b N)⁻¹ d e := by
  simp only [Lmat, dif_pos (par_tree e), tgtIdx_par]

theorem Lmat_mul_Mi : Lmat b N * Mi b N = 1 := by
  ext d d'
  rw [Matrix.mul_apply]
  have hsub : (∑ a, Lmat b N d a * Mi b N a d') =
      ∑ a ∈ Finset.univ.image par, Lmat b N d a * Mi b N a d' := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
    by_cases h : inTree b (a.link 0)
    · exact absurd (Finset.mem_image.2 ⟨tgtIdx a h, Finset.mem_univ _, par_tgtIdx a h⟩) ha
    · simp [Lmat, h]
  rw [hsub, Finset.sum_image fun x _ y _ hxy => par_injective hxy]
  simp only [Lmat_par]
  rw [← Matrix.mul_apply]
  change ((Msq b N)⁻¹ * Msq b N) d d' = _
  rw [Matrix.nonsing_inv_mul _ Msq_det]

theorem Mi_mul_Lmat : Mi b N * Lmat b N = P0 b N := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [P0, Matrix.diagonal_apply]
  by_cases h' : inTree b (a'.link 0)
  · by_cases h : inTree b (a.link 0)
    · have e : ∀ d, Mi b N a d * Lmat b N d a' = Msq b N (tgtIdx a h) d * (Msq b N)⁻¹ d (tgtIdx a' h') := by
        intro d
        simp only [Msq, par_tgtIdx, Lmat, dif_pos h']
      simp only [e]
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ Msq_det, Matrix.one_apply, if_pos h]
      by_cases ha : a = a'
      · subst ha; simp
      · rw [if_neg ha, if_neg fun e => ha (by rw [← par_tgtIdx a h, ← par_tgtIdx a' h', e])]
    · have ha : a ≠ a' := fun e => h (e ▸ h')
      rw [if_neg ha]
      exact Finset.sum_eq_zero fun d _ => by simp [Mi, MT, h]
  · rw [Finset.sum_eq_zero fun d _ => by simp [Lmat, h']]
    by_cases ha : a = a'
    · subst ha; rw [if_pos rfl, if_neg h']
    · rw [if_neg ha]

/-! ## The injection of the free links -/

/-- The matrix of `I`. -/
@[expose] def I0 (b N : ℕ) : Matrix (CellIdx b N) (FreeIdx b N) ℝ := fun a f => if a = f.1 then 1 else 0

theorem Lmat_mul_I0 : Lmat b N * I0 b N = 0 := by
  ext d f
  simp [Matrix.mul_apply, I0, Lmat, f.2]

theorem I0t_mul_Mi : (I0 b N).transpose * Mi b N = 0 := by
  ext f d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, I0, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.zero_apply]
  simp [Mi, MT, f.2]

theorem I0t_mul_I0 : (I0 b N).transpose * I0 b N = 1 := by
  ext f f'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, I0, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : f = f'
  · subst h; simp
  · rw [if_neg fun e => h (Subtype.ext e), if_neg h]

theorem I0_mul_I0t : I0 b N * (I0 b N).transpose + P0 b N = 1 := by
  ext a a'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, I0, P0, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases h : inTree b (a.link 0)
  · rw [Finset.sum_eq_zero fun f _ => by rw [if_neg (fun e : a = f.1 => f.2 (e ▸ h)), zero_mul]]
    split_ifs <;> simp
  · rw [Fintype.sum_eq_single ⟨a, h⟩ fun f hf => by
      rw [if_neg fun e => hf (Subtype.ext e.symm), zero_mul]]
    by_cases ha : a = a'
    · subst ha; simp [h]
    · simp [ha, Ne.symm ha]

end YMFlow.M2.Proofs.ChangeVariables
