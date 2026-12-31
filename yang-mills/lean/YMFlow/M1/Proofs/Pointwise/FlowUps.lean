module

public import YMFlow.M1.Proofs.Pointwise.HFlow
public import YMFlow.M1.Defs.Nodes

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem plaqCount_eq {L : ℕ+} (t : ℝ) (U : Field (Torus L) (SU N)) :
    (plaqCount t U : ℝ) = ((Finset.univ.filter fun p : Plaq (Torus L) => t < absSU (hol U p)).card : ℝ) := by
  unfold plaqCount
  congr

/-- `Υ(U) ≤ C α² 𝒩_τ(U)`, from (e.largeone) and `E_X(1) = 0`. -/
theorem upsilon_le (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) :
    F.Upsilon m hm U ≤ K.C * F.βs m ^ 2 * (plaqCount (F.tau m hm) U : ℝ) := by
  have h := (F.adm m hm).large_one U
  have hE1 : ∑ X, (F.adm m hm).E X (1 : Field (Torus (F.side m)) (SU N)) = 0 :=
    Finset.sum_eq_zero fun X _ => (F.adm m hm).E_flat X
  rw [plaqCount_eq]
  unfold Flow.Upsilon Flow.S Flow.Wt Flow.Em
  simp only [sub_self, mul_zero, zero_add] at *
  unfold Flow.tau
  rw [hE1] at h ⊢
  linarith

end YMFlow.M1.Pointwise
