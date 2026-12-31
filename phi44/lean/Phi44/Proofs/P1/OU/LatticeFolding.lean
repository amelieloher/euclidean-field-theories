module

public import Phi44.Defs.Fnd.Defs
public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Defs.S9.FiniteVolume
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Folding a summable lattice test onto a torus

Division with remainder in each coordinate partitions the infinite sum
over lattice sites into finitely many congruence classes. This is the
periodization of the weights at paper line 4948.
-/

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_torus_remainder (x : TorusSite L) (v : Site) :
    toTorusSite L (liftSite x + (L : ℤ) • v) = x := by
  funext k
  exact (ZMod.intCast_eq_iff L _ _).mpr ⟨v k, rfl⟩

private noncomputable def ou_latticeClasses (L : ℕ) [NeZero L] : TorusSite L × Site ≃ Site :=
  Equiv.ofBijective (fun z => liftSite z.1 + (L : ℤ) • z.2) (by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ h
      have hxy := congrArg (toTorusSite L) h
      simp only [ou_torus_remainder] at hxy
      subst y
      congr 1
      funext k
      have hk := congrFun h k
      change ((x k).val : ℤ) + (L : ℤ) * v k = ((x k).val : ℤ) + (L : ℤ) * w k at hk
      exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (NeZero.ne L)) (add_left_cancel hk)
    · intro z
      have hex (k : Fin 4) := (ZMod.intCast_eq_iff L (z k) ((z k : ℤ) : ZMod L)).mp rfl
      choose v hv using hex
      exact ⟨(toTorusSite L z, v), funext fun k => (hv k).symm⟩)

/-- Integration against a periodic field folds each congruence class of
a summable lattice test into one torus weight. -/
public theorem ou_lattice_fold_test (a : Site → ℂ) (ha : Summable (fun z => ‖a z‖))
    (φ : TorusField L) :
    (∑' z : Site, a z * (periodize L φ z : ℂ)) =
      ∑ x : TorusSite L, (∑' v : Site, a (liftSite x + (L : ℤ) • v)) * (φ x : ℂ) := by
  have hB (z : Site) : ‖(periodize L φ z : ℂ)‖ ≤ ∑ x : TorusSite L, |φ x| := by
    change ‖(φ (toTorusSite L z) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun x _ => abs_nonneg (φ x)) (Finset.mem_univ _)
  let f := fun z : Site => a z * (periodize L φ z : ℂ)
  have hf : Summable (fun z => ‖f z‖) := by
    refine (ha.mul_right (∑ x : TorusSite L, |φ x|)).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))
  let e := ou_latticeClasses L
  have he : Summable (fun p => ‖f (e p)‖) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.of_norm.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro v
  change a (liftSite x + (L : ℤ) • v) *
    (φ (toTorusSite L (liftSite x + (L : ℤ) • v)) : ℂ) = _
  rw [ou_torus_remainder]

end Phi44.Proofs
