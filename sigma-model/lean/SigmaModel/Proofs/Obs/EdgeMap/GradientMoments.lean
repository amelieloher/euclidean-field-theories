module

public import SigmaModel.Proofs.Obs.EdgeMap.Differences
public import SigmaModel.Proofs.Obs.EdgeMap.Gradient

/-! Moment identities of the discrete gradient for principal-mode cancellation, L965–L970. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- A summable gradient has zero mass in each direction. -/
theorem gradient_mass {f : Lattice → ℝ} (hf : Summable f) (i : Fin 2) :
    (∑' x : Lattice, (f (x+unitStep i)-f x)) = 0 := by
  let e := Equiv.addRight (unitStep i)
  have hs : Summable (fun x => f (x+unitStep i)) := hf.comp_injective e.injective
  rw [hs.tsum_sub hf]
  change (∑' x, f (e x)) - ∑' x, f x = _
  rw [e.tsum_eq f, sub_self]

/-- The first moment of a forward difference is the negative step times the mass. -/
theorem gradient_first_moment {f : Lattice → ℝ} (hf : Summable f)
    (i j : Fin 2) (hm : Summable (fun x => (x j : ℝ)*f x)) :
    (∑' x : Lattice, (x j : ℝ)*(f (x+unitStep i)-f x)) =
      -(unitStep i j : ℝ)*(∑' x, f x) := by
  let e := Equiv.subRight (unitStep i)
  let w (x : Lattice) := (x j : ℝ)*f (x+unitStep i)
  have he (x : Lattice) : w (e x) =
      (x j : ℝ)*f x - (unitStep i j : ℝ)*f x := by
    change (((x-unitStep i) j : ℤ) : ℝ)*f (x-unitStep i+unitStep i) = _
    rw [sub_add_cancel, Pi.sub_apply, Int.cast_sub, sub_mul]
  have hw : Summable w := e.summable_iff.mp (by
    change Summable (fun x => w (e x))
    simp_rw [he]
    exact hm.sub (hf.mul_left _))
  have heq : (∑' x, w x) = (∑' x, (x j : ℝ)*f x)-(unitStep i j : ℝ)*(∑' x, f x) := by
    rw [← e.tsum_eq]
    simp_rw [he]
    rw [hm.tsum_sub (hf.mul_left _), tsum_mul_left]
  simp only [mul_sub]
  rw [hw.tsum_sub hm, heq]
  ring

end SigmaModel.ObsEdgeMap
