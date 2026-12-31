module

public import YMFlow.M2.Proofs.FixedField.S3.Phi
public import YMFlow.M2.Proofs.FixedField.S2.InsC2
public import YMFlow.Lib.Graphs.PD1

/-!
# l.fixedfield, helper: the entries of `Q'𝒥 = Q'I𝒞I*Q'*` are finite sums

`Q'_i(y, z)` vanishes unless the fine cell `z` meets a box read by a `Q_f` at `y` (`z ∈ Zc y`, `qPrime_eq_zero`), so all
`tsum`s in `(Q'𝒥)_n(y,y')` are finite: `qJ_apply`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.SUChart (expSU_zero' injIstar_mul_apply)
open YMFlow.Lib.Taylor (Tq qPrime_apply taylorCoeff_zero_fun)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow S2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The fine cells which meet a box read by a `Q_f`, `f` at the coarse point `y`. -/
def Zc (K : Construction N ε) (y : Pt ℤ) : Finset (Pt ℤ) :=
  (Finset.univ.biUnion fun i : Dir => boxF K (y, i)).image fun l => cellZ K.b l.1

theorem mem_Zc (K : Construction N ε) (y z : Pt ℤ) (i : Dir) (x : CellIdx K.b N)
    (h : x.link z ∈ boxF K (y, i)) : z ∈ Zc K y := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  refine Finset.mem_image.2 ⟨x.link z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩, YMFlow.Lib.Graphs.cellZ_link _ hb z x⟩

/-- `Q'_f(Y at e) = 0` unless `e` is read by `Q_f`. -/
theorem qD_eq_zero_box (K : Construction N ε) (U V : Field ℤ (SU N)) (f e : Link ℤ) (Y : Lie N)
    (he : e ∉ boxF K f) : qDerivAt K U V f e Y = 0 := by
  unfold qDerivAt
  have h : ∀ s : ℝ, K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)) =
      K.q f.2 (translate (coarseZ K.b f.1) U) := fun s =>
    q_box K f _ U fun l hl => by
      have hne : l ≠ e := fun h => he (h ▸ hl)
      simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne hne, smul_zero, expSU_zero', one_mul]
  simp only [h, deriv_const]

theorem qPrime_eq_zero (K : Construction N ε) (X : Lie N) (i : Fin 3) (y z : Pt ℤ) (a : CellIdx 1 N)
    (x : CellIdx K.b N) (hz : z ∉ Zc K y) : qPrime K X i y z a x = 0 := by
  rw [qPrime_apply]
  unfold Tq
  have he : x.link z ∉ boxF K (y, a.2.1) := fun h => hz (mem_Zc K y z a.2.1 x h)
  simp only [qD_eq_zero_box K _ _ _ _ _ he, inner_zero_right]
  exact taylorCoeff_zero_fun i

/-- `(IM)_j(z,y')(x,a') = Σ_p [p = x] M_j(z,y')(p,a')`. -/
theorem injI_mul_apply {ι : Type} {b : ℕ} (M : TKernel (FreeIdx b N) ι) (j : Fin 3) (z y' : Pt ℤ)
    (x : CellIdx b N) (a' : ι) :
    ((injI b N).mul M) j z y' x a' = ∑ p : FreeIdx b N, if p.1 = x then M j z y' p a' else 0 := by
  unfold TKernel.mul
  simp only [Matrix.sum_apply]
  have h : ∀ i k : Fin 3, (if (i : ℕ) + k = j then (injI b N i).comp (M k) z y' else 0) x a' =
      if (i : ℕ) + k = j then (if i = 0 then ∑ p : FreeIdx b N, if p.1 = x then M k z y' p a' else 0 else 0)
        else 0 := by
    intro i k
    split_ifs with h1 h2
    · subst h2
      unfold KernelM.comp
      rw [tsum_eq_single z fun z₂ hz => by
        ext x' a''; simp [injI, Matrix.mul_apply, Ne.symm hz]]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [injI, true_and]
      by_cases hp : p.1 = x
      · simp [hp]
      · simp [hp, Ne.symm hp]
    · unfold KernelM.comp
      rw [show (fun z₂ => injI b N i z z₂ * M k z₂ y') = fun _ => 0 from funext fun z₂ => by
        ext x' a''; simp [injI, Matrix.mul_apply, h2]]
      simp
    · rfl
  simp only [h]
  fin_cases j <;> simp [Fin.sum_univ_three]

theorem summable_Zc {f : Pt ℤ → ℝ} (s : Finset (Pt ℤ)) (h : ∀ z ∉ s, f z = 0) : Summable f :=
  summable_of_ne_finset_zero h

theorem tsum_Zc {f : Pt ℤ → ℝ} (s : Finset (Pt ℤ)) (h : ∀ z ∉ s, f z = 0) : ∑' z, f z = ∑ z ∈ s, f z :=
  tsum_eq_sum h

/-- **The entries of `𝒞I*Q'*`.** -/
theorem copQ_apply (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (j : Fin 3) (z y' : Pt ℤ)
    (p : FreeIdx K.b N) (a' : CellIdx 1 N) :
    (Cop K W0 X).mul ((injIstar K.b N).mul (qPrime K X).adj) j z y' p a' =
      ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then
        ∑ z' ∈ Zc K y', ∑ p' : FreeIdx K.b N, Cop K W0 X k z z' p p' * qPrime K X l y' z' a' p'.1 else 0 := by
  have hQ : ∀ (l : Fin 3) (z' : Pt ℤ) (p' : FreeIdx K.b N) (a' : CellIdx 1 N),
      ((injIstar K.b N).mul (qPrime K X).adj) l z' y' p' a' = qPrime K X l y' z' a' p'.1 := by
    intro l z' p' a'
    rw [injIstar_mul_apply]; rfl
  rw [mul_entry]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [tsum_Zc (Zc K y') fun z' hz' => Finset.sum_eq_zero fun p' _ => by
        rw [hQ, qPrime_eq_zero K X l y' z' a' _ hz', mul_zero]]
      simp only [hQ]
    · rfl
  · intro k l _ i p' k'
    refine summable_Zc (Zc K y') fun z' hz' => ?_
    rw [hQ, qPrime_eq_zero K X l y' z' k' _ hz', mul_zero]

/-- **The entries of `Q'𝒥`.** -/
theorem qJ_apply (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ)
    (a a' : CellIdx 1 N) :
    (qPrime K X).mul (Jop K W0 X) n y y' a a' =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then
        ∑ z ∈ Zc K y, ∑ p : FreeIdx K.b N, qPrime K X i y z a p.1 *
          ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then
            ∑ z' ∈ Zc K y', ∑ p' : FreeIdx K.b N, Cop K W0 X k z z' p p' * qPrime K X l y' z' a' p'.1 else 0
        else 0 := by
  unfold Jop
  rw [mul_entry]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [tsum_Zc (Zc K y) fun z hz => Finset.sum_eq_zero fun x _ => by
        rw [qPrime_eq_zero K X i y z a x hz, zero_mul]]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [injI_mul_apply, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, copQ_apply]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    · rfl
  · intro i j _ a₁ x k'
    refine summable_Zc (Zc K y) fun z hz => ?_
    rw [qPrime_eq_zero K X i y z a₁ x hz, zero_mul]

end YMFlow.M2.Proofs.FixedField.S3
