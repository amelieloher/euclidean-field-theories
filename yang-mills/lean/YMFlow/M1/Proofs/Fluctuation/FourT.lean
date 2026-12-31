module

public import YMFlow.M1.Proofs.Fluctuation.Four
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep01

/-!
# The kernel of `T` on absolutely summable fields (helper of Fluctuation)

Finite rows and columns of `Tker`, its shift covariance, absolutely summable images, and the
transforms `(T*g)^(k) = T̂(k)* ĝ(bk)` and `(TX)^(k) = b⁻⁴ Σ_z T̂(k_z) X̂(k_z)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## Kernels with absolutely summable rows on `ℓ¹` -/

theorem act_eq_kact (X : Kern) (A : Field ℤ ℝ) : X.act A = Lib.Misc.kact X A := by
  funext e; simp [Kern.act, Lib.Misc.kact]

theorem L1.bdd {A : Field ℤ ℝ} (hA : L1 A) (e : Link ℤ) : |A e| ≤ ∑' f, |A f| :=
  hA.le_tsum e fun _ _ => abs_nonneg _

theorem L1.kact {X : Kern} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hX' : Lib.Misc.RowB (Lib.Misc.ktr X) S') {A : Field ℤ ℝ}
    (hA : L1 A) : L1 (Lib.Misc.kact X A) := by
  let G : Link ℤ × Link ℤ → ℝ := fun fe => |X fe.2 fe.1| * |A fe.1|
  have hG0 : ∀ fe, 0 ≤ G fe := fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcol : ∀ f : Link ℤ, Summable fun e : Link ℤ => G (f, e) := fun f =>
    ((hX' f).1).mul_right |A f|
  have hcs : ∀ f : Link ℤ, ∑' e : Link ℤ, G (f, e) ≤ S' * |A f| := fun f => by
    have h1 : ∑' e : Link ℤ, G (f, e) = (∑' e : Link ℤ, |Lib.Misc.ktr X f e|) * |A f| := by
      show ∑' e : Link ℤ, |X e f| * |A f| = _
      exact tsum_mul_right
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hX' f).2 (abs_nonneg _)
  have hA' : Summable fun f : Link ℤ => S' * |A f| := Summable.mul_left S' hA
  have hG : Summable G := (summable_prod_of_nonneg hG0).2
    ⟨hcol, hA'.of_nonneg_of_le (fun f => tsum_nonneg fun e => hG0 (f, e)) hcs⟩
  have hrow : ∀ e, Summable fun f => |X e f| * |A f| := fun e =>
    ((hX e).1.mul_right (∑' f, |A f|)).of_nonneg_of_le
      (fun f => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      fun f => mul_le_mul_of_nonneg_left (hA.bdd f) (abs_nonneg _)
  have hS : Summable fun e => ∑' f, |X e f| * |A f| := (hG.prod_symm).prod
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_) hS
  have h2 : Summable fun f => ‖X e f * A f‖ := (hrow e).congr fun f => by
    rw [Real.norm_eq_abs, abs_mul]
  refine (norm_tsum_le_tsum_norm h2).trans (le_of_eq (tsum_congr fun f => ?_))
  rw [Real.norm_eq_abs, abs_mul]

/-- A kernel vanishing outside finite sets of bounded size and bounded entries has bounded rows. -/
theorem rowB_of_fin {X : Kern} (s : Link ℤ → Finset (Link ℤ)) {N : ℕ} {M : ℝ}
    (hs : ∀ e f, X e f ≠ 0 → f ∈ s e) (hN : ∀ e, (s e).card ≤ N) (hM : ∀ e f, |X e f| ≤ M) :
    Lib.Misc.RowB X (N * M) := fun e => by
  have hz : ∀ f ∉ s e, |X e f| = 0 := fun f hf => by
    by_contra h
    exact hf (hs e f fun h' => h (by rw [h', abs_zero]))
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM e e)
  calc ∑ f ∈ s e, |X e f| ≤ ∑ _f ∈ s e, M := Finset.sum_le_sum fun f _ => hM e f
    _ = (s e).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hN e) hM0

/-! ## The rows and columns of `Tker` -/

/-- The index set of `T`. -/
def tIdx (b r : ℕ) : Finset ((Fin r → Pt ℤ) × ℕ) :=
  (Fintype.piFinset fun _ : Fin r => centredCube b) ×ˢ Finset.range b

/-- The weight of `T`. -/
def tW (b r : ℕ) : ℝ := ((centredCube b).card : ℝ)⁻¹ ^ r

theorem tW_nonneg (b r : ℕ) : 0 ≤ tW b r := by unfold tW; positivity

theorem Tker_apply (b r : ℕ) (f e : Link ℤ) :
    Tker b r f e = tW b r * ∑ cj ∈ tIdx b r, if (@Lib.OneStep.tpt b _ f cj.1 cj.2) = e then 1 else 0 := by
  unfold Tker TmapM tW tIdx
  rw [smul_eq_mul, Finset.sum_product]
  simp only [unitField_apply, Lib.OneStep.tpt]

theorem Tker_le (b r : ℕ) (f e : Link ℤ) : |Tker b r f e| ≤ tW b r * (tIdx b r).card := by
  rw [abs_of_nonneg (Lib.Misc.Tker_nonneg b r f e), Tker_apply]
  refine mul_le_mul_of_nonneg_left ?_ (tW_nonneg b r)
  calc ∑ cj ∈ tIdx b r, (if (@Lib.OneStep.tpt b _ f cj.1 cj.2) = e then (1 : ℝ) else 0) ≤ ∑ _cj ∈ tIdx b r, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (tIdx b r).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem Tker_ne_zero (b r : ℕ) {f e : Link ℤ} (h : Tker b r f e ≠ 0) :
    ∃ cj ∈ tIdx b r, (@Lib.OneStep.tpt b _ f cj.1 cj.2) = e := by
  by_contra hc
  push Not at hc
  exact h (by rw [Tker_apply, Finset.sum_eq_zero (fun cj hcj => if_neg (hc cj hcj)), mul_zero])

/-- The row of `T` at `f`. -/
def rowT (b r : ℕ) (f : Link ℤ) : Finset (Link ℤ) := (tIdx b r).image fun cj => (@Lib.OneStep.tpt b _ f cj.1 cj.2)

/-- The column of `T` at `e`. -/
def colT (b r : ℕ) (e : Link ℤ) : Finset (Link ℤ) :=
  (tIdx b r).image fun cj =>
    ((fun α => (e.1 α - (∑ k, cj.1 k) α - (cj.2 : ℤ) * unit e.2 α) / (b : ℤ)), e.2)

theorem mem_rowT (b r : ℕ) {f e : Link ℤ} (h : Tker b r f e ≠ 0) : e ∈ rowT b r f := by
  obtain ⟨cj, hcj, he⟩ := Tker_ne_zero b r h
  exact Finset.mem_image.2 ⟨cj, hcj, he⟩

theorem mem_colT {b : ℕ} (hb : 1 ≤ b) (r : ℕ) {f e : Link ℤ} (h : Tker b r f e ≠ 0) :
    f ∈ colT b r e := by
  obtain ⟨cj, hcj, he⟩ := Tker_ne_zero b r h
  refine Finset.mem_image.2 ⟨cj, hcj, ?_⟩
  have h2 : e.2 = f.2 := by rw [← he]; rfl
  have h1 : ∀ α, e.1 α = (b : ℤ) * f.1 α + (∑ k, cj.1 k) α + (cj.2 : ℤ) * unit f.2 α := fun α => by
    rw [← he]; simp [Lib.OneStep.tpt, coarseZ]
  refine Prod.ext (funext fun α => ?_) h2
  simp only
  rw [h1 α, h2]
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [show (b : ℤ) * f.1 α + (∑ k, cj.1 k) α + (cj.2 : ℤ) * unit f.2 α - (∑ k, cj.1 k) α -
    (cj.2 : ℤ) * unit f.2 α = (b : ℤ) * f.1 α by ring, Int.mul_ediv_cancel_left _ hbz]

theorem Tker_row (b r : ℕ) : Lib.Misc.RowB (Tker b r) ((tIdx b r).card * (tW b r * (tIdx b r).card)) :=
  rowB_of_fin (rowT b r) (fun _ _ h => mem_rowT b r h) (fun _ => Finset.card_image_le)
    (Tker_le b r)

theorem Tker_col {b : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    Lib.Misc.RowB (Lib.Misc.ktr (Tker b r)) ((tIdx b r).card * (tW b r * (tIdx b r).card)) :=
  rowB_of_fin (colT b r) (fun _ _ h => mem_colT hb r h) (fun _ => Finset.card_image_le)
    fun e f => Tker_le b r f e

theorem Tker_shift (b r : ℕ) (f e : Link ℤ) (v : Pt ℤ) :
    Tker b r (f.1 + v, f.2) (e.1 + coarseZ b v, e.2) = Tker b r f e := by
  rw [Tker_apply, Tker_apply]
  congr 1
  refine Finset.sum_congr rfl fun cj _ => ?_
  have h1 : (@Lib.OneStep.tpt b _ (f.1 + v, f.2) cj.1 cj.2) =
      (((@Lib.OneStep.tpt b _ f cj.1 cj.2)).1 + coarseZ b v, ((@Lib.OneStep.tpt b _ f cj.1 cj.2)).2) := by
    simp only [Lib.OneStep.tpt]
    refine Prod.ext (funext fun α => ?_) rfl
    simp only [coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ x y : Link ℤ, ((x.1 + coarseZ b v, x.2) : Link ℤ) = (y.1 + coarseZ b v, y.2) ↔ x = y :=
    fun x y => by
      constructor
      · intro h
        exact Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
      · rintro rfl; rfl
  rw [h1]
  exact if_congr (h2 _ _) rfl rfl

end YMFlow.M1.Fluctuation
