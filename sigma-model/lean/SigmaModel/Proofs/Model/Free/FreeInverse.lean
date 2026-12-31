module

public import Mathlib.Algebra.Order.Star.Real
public import SigmaModel.Proofs.Model.Free.FreeAverage

/-!
# FreeInverse

The finite counting-coordinate recursion of L778–L781 has the constants as its
only null vectors, and the inverse in the free prediction at L795 exists.
The Schur complement uses the completed-square identity of L901–L903.
-/

public section

open scoped Matrix

namespace SigmaModel

open Matrix

private theorem diffMatrix_mulVec {w : ℕ} [NeZero w] (f : Site w w → ℝ) (e : Bond w) :
    (diffMatrix w *ᵥ f) e = f e.tip - f e.1 := by
  classical
  simp only [mulVec, dotProduct, diffMatrix, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem eq_const_of_bond_eq {w : ℕ} [NeZero w] {f : Site w w → ℝ}
    (h : ∀ x i, f (x + step w w i) = f x) : ∀ x, f x = f 0 := by
  have hshift (i : Fin 2) (x : Site w w) (m : ℕ) : f (x + m • step w w i) = f x := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ← add_assoc, h, ih]
  intro x
  have hx : x.1.val • step w w 0 + x.2.val • step w w 1 = x := by
    apply Prod.ext
    · simp [step, nsmul_eq_mul]
    · simp [step, nsmul_eq_mul]
  rw [← hx, hshift, ← zero_add (x.1.val • step w w 0), hshift]

private theorem gram_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem gram_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

private theorem diffMatrix_kernel {w : ℕ} [NeZero w] (f : Site w w → ℝ) :
    ((diffMatrix w)ᵀ * diffMatrix w) *ᵥ f = 0 ↔ ∃ c : ℝ, ∀ x, f x = c := by
  have hzero : (diffMatrix w) *ᵥ f = 0 ↔ ∃ c : ℝ, ∀ x, f x = c := by
    constructor
    · intro hf
      refine ⟨f 0, eq_const_of_bond_eq fun x i => ?_⟩
      exact sub_eq_zero.mp ((diffMatrix_mulVec f (x, i)).symm.trans (congrFun hf (x, i)))
    · rintro ⟨c, hc⟩
      funext e
      rw [diffMatrix_mulVec, hc, hc, sub_self]
      rfl
  rw [← (gram_posSemidef (diffMatrix w)).dotProduct_mulVec_zero_iff]
  simpa only [star_trivial, gram_form, dotProduct_self_eq_zero] using hzero

private theorem mulVec_const {ι κ : Type*} [Fintype ι] (Q : Matrix κ ι ℝ)
    (hQ : Q *ᵥ (fun _ => 1) = fun _ => 1) (c : ℝ) :
    Q *ᵥ (fun _ => c) = fun _ => c := by
  funext y
  have h := congrFun hQ y
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  change (∑ j, Q y j * c) = c
  rw [← Finset.sum_mul, h, one_mul]

private theorem add_gram_posDef {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hker : ∀ x, K *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ y, x y = c)
    (Q : Matrix κ ι ℝ) (hQ : Q *ᵥ (fun _ => 1) = fun _ => 1) :
    (K + Qᵀ * Q).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨(hK.add (gram_posSemidef Q)).isHermitian, ?_⟩
  intro x hx
  rw [star_trivial, add_mulVec, dotProduct_add, gram_form]
  have hk : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg x
  have hq : 0 ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg (Q *ᵥ x)
  refine lt_of_le_of_ne (add_nonneg hk hq) fun hz => ?_
  have hKx : K *ᵥ x = 0 := hK.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial]
    linarith)
  have hQx : Q *ᵥ x = 0 := dotProduct_self_eq_zero.mp (by linarith)
  obtain ⟨c, hc⟩ := (hker x).mp hKx
  have hxc : x = fun _ => c := funext hc
  rw [hxc, mulVec_const Q hQ] at hQx
  obtain ⟨y⟩ := ‹Nonempty κ›
  have hc0 : c = 0 := congrFun hQx y
  exact hx (funext fun z => (hc z).trans hc0)

private theorem schur_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (f : κ → ℝ) (u : ι → ℝ)
    (hu : (K + Qᵀ * Q) *ᵥ u = Qᵀ *ᵥ f) :
    f ⬝ᵥ (f - Q *ᵥ u) = (f - Q *ᵥ u) ⬝ᵥ (f - Q *ᵥ u) + u ⬝ᵥ (K *ᵥ u) := by
  have hpair : f ⬝ᵥ (Q *ᵥ u) = (Qᵀ *ᵥ f) ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
  have hsum : f ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (K *ᵥ u) + (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := calc
    _ = u ⬝ᵥ ((K + Qᵀ * Q) *ᵥ u) := by rw [hu, dotProduct_comm u, hpair]
    _ = _ := by rw [add_mulVec, dotProduct_add, gram_form]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (Q *ᵥ u) f]
  linarith only [hsum]

private theorem schur_posSemidef_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hker : ∀ x, K *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ y, x y = c)
    (Q : Matrix κ ι ℝ) (hQ : Q *ᵥ (fun _ => 1) = fun _ => 1)
    (hM : (K + Qᵀ * Q).PosDef) :
    let S := 1 - Q * (K + Qᵀ * Q)⁻¹ * Qᵀ
    S.PosSemidef ∧ (∀ f, S *ᵥ f = 0 ↔ ∃ c : ℝ, ∀ x, f x = c) := by
  intro S
  let M := K + Qᵀ * Q
  let u (f : κ → ℝ) := M⁻¹ *ᵥ (Qᵀ *ᵥ f)
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hu (f : κ → ℝ) : M *ᵥ u f = Qᵀ *ᵥ f := by
    change M *ᵥ (M⁻¹ *ᵥ (Qᵀ *ᵥ f)) = _
    rw [mulVec_mulVec _ M M⁻¹, mul_nonsing_inv M hdet, one_mulVec]
  have hact (f : κ → ℝ) : S *ᵥ f = f - Q *ᵥ u f := by
    simp only [S, M, u, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  have hform (f : κ → ℝ) :
      f ⬝ᵥ (S *ᵥ f) =
        (f - Q *ᵥ u f) ⬝ᵥ (f - Q *ᵥ u f) + u f ⬝ᵥ (K *ᵥ u f) := by
    rw [hact]
    exact schur_form K Q f (u f) (hu f)
  have hk (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (K *ᵥ v) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
  have hd (d : κ → ℝ) : 0 ≤ d ⬝ᵥ d := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg d
  have hS : S.PosSemidef := by
    have hherm : (Q * M⁻¹ * Qᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        isHermitian_conjTranspose_mul_mul Qᵀ (show M.IsHermitian from hM.isHermitian).inv
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hherm) fun f => ?_
    rw [star_trivial, hform]
    exact add_nonneg (hd _) (hk _)
  refine ⟨hS, fun f => ⟨?_, ?_⟩⟩
  · intro hf
    have he := hform f
    rw [hf, dotProduct_zero] at he
    have hk0 : u f ⬝ᵥ (K *ᵥ u f) = 0 := by
      linarith only [he, hd (f - Q *ᵥ u f), hk (u f)]
    have huf : K *ᵥ u f = 0 := hK.dotProduct_mulVec_zero_iff.mp (by
      simpa only [star_trivial] using hk0)
    rw [hk0, add_zero] at he
    have hfu : f = Q *ᵥ u f := sub_eq_zero.mp (dotProduct_self_eq_zero.mp he.symm)
    obtain ⟨c, hc⟩ := (hker (u f)).mp huf
    rw [show u f = fun _ => c from funext hc, mulVec_const Q hQ] at hfu
    exact ⟨c, congrFun hfu⟩
  · rintro ⟨c, hc⟩
    have hf : f = fun _ => c := funext hc
    have hconst : M *ᵥ (fun _ => c) = Qᵀ *ᵥ f := by
      change (K + Qᵀ * Q) *ᵥ (fun _ => c) = _
      rw [add_mulVec, (hker _).mpr ⟨c, fun _ => rfl⟩, zero_add,
        ← mulVec_mulVec, mulVec_const Q hQ, ← hf]
    have huf : u f = fun _ => c := by
      change M⁻¹ *ᵥ (Qᵀ *ᵥ f) = _
      rw [← hconst, mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
    rw [hact, huf, mulVec_const Q hQ, ← hf, sub_self]

private theorem obsSide_shift (L w i : ℕ) : obsSide L w (i + 1) = obsSide L (L * w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change L * obsSide L w (i + 1) = L * obsSide L (L * w) i
    rw [ih]

private theorem freeStep_heq (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    {w v : ℕ} [NeZero w] [NeZero v] (hwv : w = v)
    {A : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ}
    {B : Matrix (Site (L * v) (L * v)) (Site (L * v) (L * v)) ℝ} (hAB : HEq A B) :
    HEq (freeStep φ L w A) (freeStep φ L v B) := by
  subst v
  cases hAB
  rfl

private theorem freeIter_shift (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ)
    (A : Matrix (Site (obsSide L w (i + 1)) (obsSide L w (i + 1)))
      (Site (obsSide L w (i + 1)) (obsSide L w (i + 1))) ℝ)
    (B : Matrix (Site (obsSide L (L * w) i) (obsSide L (L * w) i))
      (Site (obsSide L (L * w) i) (obsSide L (L * w) i)) ℝ)
    (hAB : HEq A B) :
    freeIter φ L w (i + 1) A = freeStep φ L w (freeIter φ L (L * w) i B) := by
  induction i with
  | zero => exact eq_of_heq (freeStep_heq φ L (w := w) (v := w) rfl hAB)
  | succ i ih => exact ih _ _ (freeStep_heq φ L (obsSide_shift L w i) hAB)

private theorem diffGram_heq {w v : ℕ} [NeZero w] [NeZero v] (h : w = v) :
    HEq ((diffMatrix w)ᵀ * diffMatrix w) ((diffMatrix v)ᵀ * diffMatrix v) := by
  subst v
  rfl

private theorem freeKernel_succ (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ) :
    freeKernel φ L w (i + 1) = freeStep φ L w (freeKernel φ L (L * w) i) := by
  exact freeIter_shift φ L w i _ _ (diffGram_heq (obsSide_shift L w i))

private theorem freeKernel_posSemidef_kernel (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (hQ : ∀ (w : ℕ) [NeZero w], obsMatrix φ L w *ᵥ (fun _ => 1) = fun _ => 1)
    (i w : ℕ) [NeZero w] :
    (freeKernel φ L w i).PosSemidef ∧
      (∀ f, freeKernel φ L w i *ᵥ f = 0 ↔ ∃ c : ℝ, ∀ x, f x = c) := by
  induction i generalizing w with
  | zero =>
    exact ⟨gram_posSemidef (diffMatrix w), diffMatrix_kernel⟩
  | succ i ih =>
    rw [freeKernel_succ]
    obtain ⟨hK, hker⟩ := ih (L * w)
    exact schur_posSemidef_kernel hK hker _ (hQ w)
      (add_gram_posDef hK hker _ (hQ w))

theorem FreeInverse.proof : FreeInverse.Stmt := by
  intro φ hφ L _ hL w _ _ i
  have hQ := (FreeAverage.proof φ hφ L hL).2.2
  obtain ⟨hK, hker⟩ := freeKernel_posSemidef_kernel φ L hQ i w
  obtain ⟨hf, hfker⟩ := freeKernel_posSemidef_kernel φ L hQ i (L * w)
  have hM := add_gram_posDef hf hfker (obsMatrix φ L w) (hQ w)
  exact ⟨hK, hker, hM, (isUnit_iff_isUnit_det _).mp hM.isUnit, freeKernel_succ φ L w i⟩

end SigmaModel
