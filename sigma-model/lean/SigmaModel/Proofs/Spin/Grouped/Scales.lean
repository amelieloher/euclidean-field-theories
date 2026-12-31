module

public import SigmaModel.Statements.Spin.Scales
public import SigmaModel.Proofs.Bg.Lattice.Sums.PowerSum

/-!
# Prediction error summability and exponent normalization
L3544–L3548, L3376–L3381 and L3796–L3800.
-/

public section

namespace SigmaModel

theorem SpinExponents.proof : SpinExponents.Stmt := spin_exponents

theorem SpinErrorSum.proof : SpinErrorSum.Stmt := by
  intro c d ν M hc hd hν hM
  let q := M - ν
  have hq : 1 < q := by dsimp [q]; linarith
  refine ⟨d ^ (-M) * (1 + 1 / (c * (q - 1))), by positivity, ?_⟩
  intro B b k j hkj hB h
  have hBj : 0 < B j := by linarith
  have hM' : 0 < M := by linarith
  have hb (i : ℕ) (hi : i ≤ j) : 0 < B i :=
    hBj.trans_le (le_trans
      (le_add_of_nonneg_right (mul_nonneg hc.le (Nat.cast_nonneg _))) (h i hi).1)
  have hterm (i : ℕ) (hi : i ∈ Finset.Ico k j) :
      (B i / B j) ^ ν * b i ^ (-M) ≤
        (d ^ (-M) * (B j) ^ (-ν)) * (B i) ^ (-q) := by
    have hi' := (Finset.mem_Ico.mp hi).2.le
    have hBi := hb i hi'
    have hb' := Real.rpow_le_rpow_of_nonpos (mul_pos hd hBi) (h i hi').2
      (neg_nonpos.mpr hM'.le)
    calc
      _ ≤ (B i / B j) ^ ν * (d * B i) ^ (-M) :=
        mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg (div_nonneg hBi.le hBj.le) _)
      _ = _ := by
        rw [Real.div_rpow hBi.le hBj.le, Real.mul_rpow hd.le hBi.le,
          Real.rpow_neg hBj.le, div_eq_mul_inv]
        rw [show -q = ν + (-M) by dsimp [q]; ring, Real.rpow_add hBi]
        ring
  have hs : (∑ i ∈ Finset.Ico k j, B i ^ (-q)) ≤
      B j ^ (-q) + B j ^ (1 - q) / (c * (q - 1)) := by
    have hh := Bg.PowerSumComparison.proof q (B j) c hq hBj hc (j-k)
      (fun t => B (j - 1 - t)) (by
        intro t ht
        have hle : j - 1 - t ≤ j := by omega
        refine le_trans ?_ (h _ hle).1
        gcongr
        omega)
    refine le_trans ?_ hh
    apply le_of_eq
    apply Finset.sum_bij (fun i _ => j - 1 - i)
    · intro i hi
      simp only [Finset.mem_range]
      have := Finset.mem_Ico.mp hi
      omega
    · intro i hi u hu he
      have := Finset.mem_Ico.mp hi
      have := Finset.mem_Ico.mp hu
      omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine ⟨j - 1 - t, Finset.mem_Ico.mpr ?_, by omega⟩
      omega
    · intro i hi
      have := Finset.mem_Ico.mp hi
      congr 2
      omega
  have hpow : B j ^ (-q) ≤ B j ^ (1 - q) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  calc
    _ ≤ ∑ i ∈ Finset.Ico k j, (d ^ (-M) * B j ^ (-ν)) * B i ^ (-q) :=
      Finset.sum_le_sum hterm
    _ ≤ (d ^ (-M) * B j ^ (-ν)) *
        (B j ^ (1 - q) + B j ^ (1 - q) / (c * (q - 1))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left hpow _)) (by positivity)
    _ = _ := by
      rw [show (1 - M) = -ν + (1 - q) by dsimp [q]; ring,
        Real.rpow_add hBj]
      ring

end SigmaModel
