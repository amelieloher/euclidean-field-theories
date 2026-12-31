module

public import SigmaModel.Statements.Bg.Lattice.Poisson
public import SigmaModel.Proofs.Bg.Kernels.Strip.PlaneFourier
public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier

/-!
# Rectangular Poisson summation

`Poisson.Stmt` gives the image formula at L2578 and the alias identity used at L3136.
-/

public section

namespace SigmaModel.Bg

private theorem samplingOrthogonality {t w : ℕ} [NeZero t] [NeZero w]
    (x y : Site t w) : by
    classical
    exact ((t : ℂ) * (w : ℂ))⁻¹ * (∑ k : Site t w, rectWave k y * star (rectWave k x)) =
      if y = x then 1 else 0 := by
  classical
  have hsym (k q : Site t w) : rectWave k q = rectWave q k := by
    simp only [rectWave, mul_comm k.1 q.1, mul_comm k.2 q.2]
  have h := (TorusFourier.proof t w).2.1 x y
  simp_rw [hsym _ y, hsym _ x, mul_comm (rectWave y _)]
  rw [h, Nat.cast_mul]
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
  have hw : (w : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne w
  by_cases he : y = x
  · rw [he, ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ (mul_ne_zero ht hw)]
  · simp [he, Ne.symm he]

theorem Poisson.proof : Poisson.Stmt := by
  classical
  intro f hf hp hs t w _ _ x
  refine ⟨hs.subtype _, ?_⟩
  have h (k : Site t w) :
      HasSum (fun z => planeCoeff f z * rectWave k (reduceSite t w z))
        (f (torusMomentum k)) := by
    refine ((PlaneFourier.proof f hf hp).2 hs (torusMomentum k)).congr_fun fun z => ?_
    exact congrArg (planeCoeff f z * ·) ((TorusFourier.proof t w).1 k z)
  have hsum := (hasSum_sum (s := Finset.univ)
    fun k _ => (h k).mul_right (star (rectWave k x))).mul_left (((t : ℂ) * (w : ℂ))⁻¹)
  have hterm (z : Lattice) :
      ((t : ℂ) * (w : ℂ))⁻¹ * (∑ k : Site t w,
        (planeCoeff f z * rectWave k (reduceSite t w z)) * star (rectWave k x)) =
        ({z | reduceSite t w z = x} : Set Lattice).indicator (planeCoeff f) z := by
    simp_rw [mul_assoc, ← Finset.mul_sum,
      mul_left_comm (((t : ℂ) * (w : ℂ))⁻¹), samplingOrthogonality]
    by_cases hz : reduceSite t w z = x <;> simp [hz]
  rw [← hsum.tsum_eq]
  simp_rw [hterm]
  exact tsum_subtype _ _ |>.symm

end SigmaModel.Bg
