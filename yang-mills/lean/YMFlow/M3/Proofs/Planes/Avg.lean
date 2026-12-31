module

public import YMFlow.M3.Proofs.Planes.Coef
public import YMFlow.M3.Proofs.Planes.VSym

/-!
# l.planes, helper: the average over six permutations of the axes

Six involutions of the axes carry the plane `{0,1}` to the six coordinate planes. The average of the polynomial
`P` of `Coef` over them vanishes (`Pq_avg`), as does the average of the signs `sg = (1,1,-1,-1)` of `𝔮` (`sg_avg`).
A tsum `Σ A·w` with `A` invariant and `Σ_π w∘π = 0` vanishes (`tsum_avg`). The cutoff `χ_R` vanishes outside a
box (`mem_boxP_of`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

open YMFlow

/-- The involution of the axes with the values `v`. -/
def invol (v : Dir → Dir) (h : ∀ k, v (v k) = k) : Equiv.Perm Dir := ⟨v, v, h, h⟩

theorem invol_apply (v : Dir → Dir) (h : ∀ k, v (v k) = k) (k : Dir) : invol v h k = v k := rfl

theorem invol_symm_apply (v : Dir → Dir) (h : ∀ k, v (v k) = k) (k : Dir) : (invol v h).symm k = v k := rfl

/-- The six permutations: the identity, `(12)`, `(13)`, `(02)`, `(03)` and `(02)(13)`. -/
def perm6 : Fin 6 → Equiv.Perm Dir :=
  ![invol ![0, 1, 2, 3] (by decide), invol ![0, 2, 1, 3] (by decide), invol ![0, 3, 2, 1] (by decide),
    invol ![2, 1, 0, 3] (by decide), invol ![3, 1, 2, 0] (by decide), invol ![2, 3, 0, 1] (by decide)]

theorem Pq_avg_at (i j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s i) (perm6 s j) (fun k => y ((perm6 s).symm k)) =
      1 / (4 * Real.pi ^ 2) * ∑ s : Fin 6, ((((if perm6 s i = perm6 s j then qfrak (fun k => y ((perm6 s).symm k)) / 48
        else 0) - esq (fun k => y ((perm6 s).symm k)) / 4 * (OmegaM * OmegaM) (perm6 s i) (perm6 s j)) -
        ((1 / 2) * perpV (fun k => y ((perm6 s).symm k)) (perm6 s i) * perpV (fun k => y ((perm6 s).symm k)) (perm6 s j) +
        ((if perm6 s i = perm6 s j then esq (fun k => y ((perm6 s).symm k)) else 0) +
          2 * y ((perm6 s).symm (perm6 s i)) * y ((perm6 s).symm (perm6 s j))) / 24))) := by
  rw [Finset.mul_sum]; rfl

theorem perpV_apply (x : Dir → ℝ) (i : Dir) : perpV x i = ![x 1, -x 0, 0, 0] i := by
  fin_cases i <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct]

theorem OmegaM2 (i j : Dir) : (OmegaM * OmegaM) i j = if i = j then ![-1, -1, 0, 0] i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [OmegaM, Matrix.mul_apply]

theorem Pq_avg0 (j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s 0) (perm6 s j) (fun k => y ((perm6 s).symm k)) = 0 := by
  rw [Pq_avg_at]; simp only [Equiv.symm_apply_apply, perpV_apply, OmegaM2]
  fin_cases j <;> simp [Fin.sum_univ_six, perm6, invol_apply, invol_symm_apply, qfrak, esq, Fin.sum_univ_four] <;> ring

theorem Pq_avg1 (j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s 1) (perm6 s j) (fun k => y ((perm6 s).symm k)) = 0 := by
  rw [Pq_avg_at]; simp only [Equiv.symm_apply_apply, perpV_apply, OmegaM2]
  fin_cases j <;> simp [Fin.sum_univ_six, perm6, invol_apply, invol_symm_apply, qfrak, esq, Fin.sum_univ_four] <;> ring

theorem Pq_avg2 (j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s 2) (perm6 s j) (fun k => y ((perm6 s).symm k)) = 0 := by
  rw [Pq_avg_at]; simp only [Equiv.symm_apply_apply, perpV_apply, OmegaM2]
  fin_cases j <;> simp [Fin.sum_univ_six, perm6, invol_apply, invol_symm_apply, qfrak, esq, Fin.sum_univ_four] <;> ring

theorem Pq_avg3 (j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s 3) (perm6 s j) (fun k => y ((perm6 s).symm k)) = 0 := by
  rw [Pq_avg_at]; simp only [Equiv.symm_apply_apply, perpV_apply, OmegaM2]
  fin_cases j <;> simp [Fin.sum_univ_six, perm6, invol_apply, invol_symm_apply, qfrak, esq, Fin.sum_univ_four] <;> ring

/-- **The average of `P` over the six permutations vanishes.** -/
theorem Pq_avg (i j : Dir) (y : Dir → ℝ) :
    ∑ s : Fin 6, Pq (perm6 s i) (perm6 s j) (fun k => y ((perm6 s).symm k)) = 0 := by
  fin_cases i
  · exact Pq_avg0 j y
  · exact Pq_avg1 j y
  · exact Pq_avg2 j y
  · exact Pq_avg3 j y

/-- The signs of `𝔮`. -/
def sg : Dir → ℝ := ![1, 1, -1, -1]

theorem sg_avg (d : Dir) : ∑ s : Fin 6, sg (perm6 s d) = 0 := by
  fin_cases d <;> simp [Fin.sum_univ_six, perm6, invol_apply, sg]

/-- `𝔮(-x-e_i) - 𝔮(-x) = sg_i(2x_i + 1)`. -/
theorem qfrak_tgt (e : Link ℤ) :
    qfrak (ptR 0 - ptR e.tgt) - qfrak (ptR 0 - ptR e.1) = sg e.2 * (2 * (e.1 e.2 : ℝ) + 1) := by
  obtain ⟨x, d⟩ := e
  fin_cases d <;> simp [qfrak, ptR, Link.tgt, unit, sg] <;> ring

theorem midpt_lL (π : Equiv.Perm Dir) (e : Link ℤ) : midpt (lL π e) = fun k => midpt e (π.symm k) := by
  funext k
  simp only [midpt, lL_apply, Pi.add_apply, Pi.smul_apply, ptR, smul_eq_mul]
  congr 2
  simp only [Pi.single_apply]
  by_cases h : π.symm k = e.2
  · rw [if_pos h, if_pos (by rw [← h, Equiv.apply_symm_apply])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', Equiv.symm_apply_apply]))]

theorem esq_perm (π : Equiv.Perm Dir) (v : Dir → ℝ) : esq (fun k => v (π.symm k)) = esq v := by
  unfold esq
  exact Equiv.sum_comp π.symm (fun i => v i ^ 2)

theorem chiR_perm (χ : ℝ → ℝ) (R : ℝ) (π : Equiv.Perm Dir) (v : Dir → ℝ) :
    chiR χ R (fun k => v (π.symm k)) = chiR χ R v := by
  unfold chiR; rw [esq_perm]

/-! ## Averaging a tsum -/

/-- **A tsum `Σ A·w` with `A` invariant under the `e s` and `Σ_s w∘e_s = 0` vanishes.** -/
theorem tsum_avg {α ι : Type} [Fintype ι] [Nonempty ι] (A w : α → ℝ) (e : ι → α ≃ α)
    (hA : ∀ s p, A (e s p) = A p) (hw : ∀ p, ∑ s, w (e s p) = 0) (hs : Summable fun p => A p * w p) :
    ∑' p, A p * w p = 0 := by
  have h1 : ∀ s, ∑' p, A p * w p = ∑' p, A p * w (e s p) := by
    intro s
    rw [← (e s).tsum_eq]
    exact tsum_congr fun p => by rw [hA]
  have hs' : ∀ s, Summable fun p => A p * w (e s p) := by
    intro s
    have := (e s).summable_iff.2 hs
    refine this.congr fun p => ?_
    simp only [Function.comp_apply, hA]
  have h2 : (Fintype.card ι : ℝ) * ∑' p, A p * w p = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, Finset.sum_congr rfl fun s _ => h1 s,
      ← Summable.tsum_finsetSum fun s _ => hs' s]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    rw [← Finset.mul_sum, hw, mul_zero]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (by simp)
  · exact h

/-! ## The cutoff has a finite support -/

theorem abs_lt_of_chiR {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {v : Dir → ℝ} (h : chiR χ R v ≠ 0)
    (k : Dir) : |v k| < 2 * R := by
  by_contra hk
  push Not at hk
  apply h
  unfold chiR
  apply hχ.2.2.2
  rw [le_div_iff₀ (by positivity)]
  have h1 : v k ^ 2 ≤ esq v := Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
    (Finset.mem_univ k)
  have h2 : (2 * R) ^ 2 ≤ |v k| ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
  rw [sq_abs] at h2
  nlinarith

theorem mem_boxP_of {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) (x : Pt ℤ) (v : Dir → ℝ)
    (hxv : ∀ k, |(x k : ℝ)| ≤ |v k| + 1) (h : chiR χ R v ≠ 0) : x ∈ Lib.Misc.cubeI (⌈2 * R⌉ + 1) := by
  simp only [Lib.Misc.cubeI, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have h1 := abs_lt_of_chiR hχ hR h k
  have h2 := hxv k
  have h3 := Int.le_ceil (2 * R)
  have h4 : |(x k : ℝ)| ≤ ((⌈2 * R⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [abs_le] at h4
  constructor
  · exact_mod_cast h4.1
  · exact_mod_cast h4.2

end YMFlow.M3.Proofs.Planes
