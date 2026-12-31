module

public import YMFlow.M2.Proofs.DetInterp.Tdk

/-!
# x.detinterp, helper: `∇̃ = 𝒢 · blk(∇^{(t/b²)}) · 𝒱*` (Step 1, 11:32-35, 11:162)

`Ũ^{(t)} = exp(tθ̃X)` with `θ̃(e) = (φ(x_e) + θ₁(e) - φ(x_e + e_i))/b²` (library `magTilde_eq_CovOps`, `thB`),
so `E(tθ̃(e)) = E(tφ(x_e)/b²) E((t/b²)θ₁(e)) E(tφ(x_e+e_i)/b²)*` (`Ead_add`, `Ead_transpose`): the gradient at
`Ũ^{(t)}` is the gradient at `U^{(t/b²)}` rotated by `g_∘` on both sides (`grad_pt`), and `∇̃` is the blocking
map of `∇^{(t)}` (`grad_eq`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Taylor Matrix

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ}

/-- The rotation family on fine fields. -/
def gC (X : Lie N) (b : ℕ) : ℝ → Pt ℤ → Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  gfun X (fun a : CellIdx b N => (a.1, a.2.1)) (fun a => a.2.2) (fun y ρ => wB b y ρ.1)

/-- The rotation family on fine functions. -/
def gV (X : Lie N) (b : ℕ) : ℝ → Pt ℤ → Matrix (FunIdx b N) (FunIdx b N) ℝ :=
  gfun X (fun a : FunIdx b N => a.1) (fun a => a.2) (fun y r => wB b y r)

theorem gC_mul_apply {κ : Type} (X : Lie N) (b : ℕ) (t : ℝ) (y : Pt ℤ) (M : Matrix (CellIdx b N) κ ℝ)
    (a : CellIdx b N) (j : κ) :
    (gC X b t y * M) a j = ∑ l, Ead X (t * wB b y a.1) a.2.2 l * M (a.1, a.2.1, l) j := by
  rw [← blkC_mul_apply]
  simp only [Matrix.mul_apply]
  rfl

theorem mul_gVt_apply {κ : Type} (X : Lie N) (b : ℕ) (t : ℝ) (y : Pt ℤ) (M : Matrix κ (FunIdx b N) ℝ)
    (i : κ) (a : FunIdx b N) :
    (M * (gV X b t y).transpose) i a = ∑ l, M i (a.1, l) * Ead X (t * wB b y a.1) a.2 l := by
  have e : (M * (gV X b t y).transpose) i a = (M * blkF b (Ead X (t * wB b y a.1)).transpose) i a := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, gV, gfun, blkF]
    by_cases h : k.1 = a.1
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [e, mul_blkF_apply]
  rfl

theorem link_one (x : Pt ℤ) (i : Dir) (l : LieIdx N) : CellIdx.link x ((0, i, l) : CellIdx 1 N) = (x, i) := by
  refine Prod.ext (funext fun α => ?_) rfl
  simp [CellIdx.link]

theorem pt_one (x : Pt ℤ) (l : LieIdx N) : FunIdx.pt x ((0, l) : FunIdx 1 N) = x := by
  funext α
  simp [FunIdx.pt]

/-- The entries of `∇` at `exp(tθ₁X)` between `x` and `x'` (with `link_one`, `pt_one`). -/
theorem gF_one (X : Lie N) (u : ℝ) (x x' : Pt ℤ) (i : Dir) (l l' : LieIdx N) :
    gF 1 (thB 1) X u x x' ((0, i, l) : CellIdx 1 N) ((0, l') : FunIdx 1 N) =
      ((if Link.tgt ((x, i) : Link ℤ) = x' then Ead X (u * YMFlow.Lib.Laplace.th1 (x, i)) else 0) -
        (if x = x' then (1 : LieEnd N) else 0)) l l' := by
  simp only [gF, link_one, pt_one, thB_one, Matrix.sub_apply]
  split_ifs <;> simp

theorem Ead_conj (X : Lie N) (u v w : ℝ) : Ead X u * (Ead X v * (Ead X w).transpose) = Ead X (u + v - w) := by
  rw [Ead_transpose, ← Ead_add, ← Ead_add]
  congr 1
  ring

/-- **The pointwise identity**: `∇` at `Ũ^{(t)}` is `g_∘ ∇^{(t/b²)} g_∘*`. -/
theorem grad_pt {b : ℕ} (hb : 0 < b) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    gF b (thB b) X t y y' a a' = (gC X b t y * (bkF b ((b : ℝ) ^ 2)⁻¹
      (fun t x x' i j => gF 1 (thB 1) X t x x' i j) t y y' * (gV X b t y').transpose)) a a' := by
  have hb2 : ((b : ℝ) ^ 2) ≠ 0 := by positivity
  set x := fp b y a.1 with hx
  set x' := fp b y' a'.1 with hx'
  set E1 := Ead X (t * wB b y a.1)
  set E2 := Ead X (t * wB b y' a'.1)
  set v := ((b : ℝ) ^ 2)⁻¹ * t * YMFlow.Lib.Laplace.th1 (x, a.2.1)
  have eR : (gC X b t y * (bkF b ((b : ℝ) ^ 2)⁻¹ (fun t x x' i j => gF 1 (thB 1) X t x x' i j) t y y' *
      (gV X b t y').transpose)) a a' = (E1 * (((if Link.tgt ((x, a.2.1) : Link ℤ) = x' then Ead X v else 0) -
        (if x = x' then (1 : LieEnd N) else 0)) * E2.transpose)) a.2.2 a'.2 := by
    rw [gC_mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_gVt_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.transpose_apply]
    congr 1
    simp only [bkF]
    rw [gF_one]
  rw [eR, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
  have e1 : E1 * ((if Link.tgt ((x, a.2.1) : Link ℤ) = x' then Ead X v else 0) * E2.transpose) =
      if Link.tgt ((x, a.2.1) : Link ℤ) = x' then Ead X (t * thB b (x, a.2.1)) else 0 := by
    split_ifs with h
    · rw [Ead_conj]
      congr 1
      simp only [wB, thB, v, ← hx, ← hx', ← h]
      field_simp
    · simp
  have e2 : E1 * ((if x = x' then (1 : LieEnd N) else 0) * E2.transpose) = if x = x' then 1 else 0 := by
    split_ifs with h
    · have h' : wB b y a.1 = wB b y' a'.1 := by simp only [wB, ← hx, ← hx', h]
      rw [Matrix.one_mul, Ead_transpose, ← Ead_add, h', add_neg_cancel, Ead_zero]
    · simp
  rw [e1, e2]
  have hl : CellIdx.link y a = ((x, a.2.1) : Link ℤ) := rfl
  have hp : FunIdx.pt y' a' = x' := rfl
  simp only [gF, hl, hp]
  split_ifs <;> simp

theorem TD_gF (X : Lie N) (b : ℕ) (θ : Link ℤ → ℝ) (x x' : Pt ℤ) (i : CellIdx b N) (j : FunIdx b N) :
    ∃ d, TD (fun t => gF b θ X t x x' i j) d := by
  unfold gF
  have h1 : ∃ d, TD (fun t => if (i.link x).tgt = j.pt x' then Ead X (t * θ (i.link x)) i.2.2 j.2 else 0) d := by
    split_ifs
    · exact ⟨_, TD_Ead X _ _ _⟩
    · exact ⟨_, TD.const 0⟩
  obtain ⟨d1, h1⟩ := h1
  exact ⟨_, h1.sub (TD.const _)⟩

/-- **`∇̃ = Φ(∇)`**. -/
theorem grad_eq {b : ℕ} (hb : 0 < b) (X : Lie N) :
    gradTilde b X = bconj b ((b : ℝ) ^ 2)⁻¹ (dG X b) (dV X b) (gradCoarse X) := by
  have hO : ∀ n x x' (i : CellIdx 1 N) (j : FunIdx 1 N), gradCoarse X n x x' i j =
      taylorCoeff n (fun t => gF 1 (thB 1) X t x x' i j) := fun n x x' i j => by
    rw [gradCoarse, show magField X = linF_CovOps (thB 1) X from funext (magField_eq_CovOps X), gradT_eq]
  have hT := TDK_bconj (b := b) ((b : ℝ) ^ 2)⁻¹ hO (fun x x' i j => TD_gF X 1 (thB 1) x x' i j)
    (G := gC X b) (fun y i j => TD_gfun X _ _ _ y i j) (G' := gV X b) (fun y i j => TD_gfun X _ _ _ y i j)
  refine TDK_unique hT fun n y y' a a' => ?_
  rw [gradTilde, show magTilde b X = linF_CovOps (thB b) X from funext (magTilde_eq_CovOps b X), gradT_eq]
  congr 1
  funext t
  exact grad_pt hb X t y y' a a'

end YMFlow.M2.Proofs.DetInterp
