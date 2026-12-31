module

public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.RS1
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Taylor.Taylor21

/-!
# l.compare: algebra of kernels with one finite factor

Associativity of `TKer.mul` when the outer factor has finite columns (or rows) and the other product converges
absolutely; distributivity; the identity kernel; the finite range of `𝒟`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' S'' S''' : Type}

theorem tsum_fin3 {U : Type} {f : Fin 3 → Fin 3 → U → LieEnd N} (hf : ∀ b c, Summable (f b c)) (l : Fin 3) :
    ∑' u, ∑ b : Fin 3, ∑ c : Fin 3, (if (b : ℕ) + c = l then f b c u else 0) =
      ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then ∑' u, f b c u else 0 := by
  have hs : ∀ b c : Fin 3, Summable fun u => if (b : ℕ) + c = l then f b c u else 0 := fun b c => by
    split_ifs
    · exact hf b c
    · exact summable_zero
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hs b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => hs b c]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact tsum_zero

/-- **Associativity** when the last factor has finite columns. -/
theorem assoc_col {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hC : ColFin C)
    (h : A.MulSummable B) : (A.mul B).mul C = A.mul (B.mul C) := by
  classical
  funext n s z
  obtain ⟨V, hV⟩ := hC z
  have hs : ∀ a b v, Summable fun u => A a s u * B b u v := fun a b v => summable_mat (h a b s v)
  let T : Fin 3 → Fin 3 → Fin 3 → LieEnd N := fun a b c => ∑ v ∈ V, (∑' u, A a s u * B b u v) * C c v z
  have hcol : ∀ {T₀ : Type} (G : TKer N T₀ S'') (l : Fin 3) (s₀ : T₀), G.mul C l s₀ z =
      ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then ∑ v ∈ V, G b s₀ v * C c v z else 0 :=
    fun G l s₀ => mul_fin V (fun b c v hv => by rw [hV c v hv, mul_zero]) l
  have h1 : (A.mul B).mul C n s z = ∑ k : Fin 3, ∑ c : Fin 3, if (k : ℕ) + c = n then
      ∑ a : Fin 3, ∑ b : Fin 3, (if (a : ℕ) + b = k then T a b c else 0) else 0 := by
    rw [hcol]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp only [T, TKer.mul, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · exact Finset.sum_const_zero
    · rfl
  have core : ∀ a b c, Summable (fun u => ∑ v ∈ V, A a s u * (B b u v * C c v z)) ∧
      ∑' u, ∑ v ∈ V, A a s u * (B b u v * C c v z) = T a b c := fun a b c => by
    have hv : ∀ v ∈ V, Summable fun u => A a s u * (B b u v * C c v z) := fun v _ =>
      (Summable.mul_right (C c v z) (hs a b v)).congr fun u => mul_assoc _ _ _
    refine ⟨summable_sum hv, ?_⟩
    rw [Summable.tsum_finsetSum hv]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← (hs a b v).tsum_mul_right]
    exact tsum_congr fun u => (mul_assoc _ _ _).symm
  have h2 : A.mul (B.mul C) n s z = ∑ a : Fin 3, ∑ l : Fin 3, if (a : ℕ) + l = n then
      ∑ b : Fin 3, ∑ c : Fin 3, (if (b : ℕ) + c = l then T a b c else 0) else 0 := by
    show (∑ a : Fin 3, ∑ l : Fin 3, if (a : ℕ) + l = n then ∑' u, A a s u * B.mul C l u z else 0) = _
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp_rw [hcol, Finset.mul_sum, mul_ite, mul_zero, Finset.mul_sum]
      rw [tsum_fin3 (fun b c => (core a b c).1)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · exact (core a b c).2
      · rfl
    · rfl
  rw [h1, h2, fin3_assoc]

/-- **Associativity** when the first factor has finite rows. -/
theorem assoc_row {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hA : RowFin A)
    (h : B.MulSummable C) : (A.mul B).mul C = A.mul (B.mul C) := by
  have e := congrArg TKer.adj (assoc_col (RowFin.adj hA) (MulSummable.adj h))
  simp only [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions] at e
  exact e.symm

/-- A product with a kernel with finite columns converges when the first product does. -/
theorem mulSummable_col {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hC : ColFin C)
    (h : A.MulSummable B) : A.MulSummable (B.mul C) := fun a l s z α β => by
  classical
  obtain ⟨V, hV⟩ := hC z
  have e : ∀ u, A a s u * B.mul C l u z = ∑ b : Fin 3, ∑ c : Fin 3,
      if (b : ℕ) + c = l then ∑ v ∈ V, (A a s u * B b u v) * C c v z else 0 := fun u => by
    rw [mul_fin V (fun b c v hv => by rw [hV c v hv, mul_zero]) l]
    simp only [Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have hm : Summable fun u => A a s u * B.mul C l u z := by
    simp only [e]
    refine summable_sum fun b _ => summable_sum fun c _ => ?_
    split_ifs
    · exact summable_sum fun v _ => (summable_mat (h a b s v)).mul_right _
    · exact summable_zero
  exact Pi.summable.1 (Pi.summable.1 hm α) β

end YMFlow.M3.Proofs.Compare
