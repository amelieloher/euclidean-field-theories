module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
public import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Topology.Order.OrderClosed

/-!
# The kernels on `ℤ⁴` as limits of the torus (paper line 790)

From the periodisations of `ReferenceZ4.limit.Stmt` (paper line 1669): at `t ∈ (0, 1]` the kernels on `ℤ⁴` are summable and
are the limits `N → ∞` of the torus entries at the residues of the sites (`refZ4_tendsto_*`); a bound of the torus entries
that is uniform in the side passes to `ℤ⁴`. Here: `e.levels` and the long line of `e.long` (Proposition 7.2, paper
lines 730–744) on `ℤ⁴`, first at `t ∈ (0, 1]`, then at `t = 0` by the limits `t → 0+` of the same statement.
-/

open Filter Topology

namespace Phi44.Proofs

/-- The sides `2(n + 1)` used for the limit `L → ∞`. -/
public instance refZ4_side_neZero (n : ℕ) : NeZero (2 * (n + 1)) := ⟨by omega⟩

public theorem refZ4_side_even (n : ℕ) : Even (2 * (n + 1)) := even_two_mul _

public theorem refZ4_torusLift_zero {N : ℕ} : torusLift (0 : TorusSite N) = 0 := by
  funext k
  simp [torusLift, ZMod.valMinAbs_zero]

/-- `b · 2(n + 1) → ∞`. -/
public theorem refZ4_tendsto_side (s : ℕ) [NeZero s] : Tendsto (fun n : ℕ => s * (2 * (n + 1))) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  have : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  simp only [id]
  nlinarith

/-- Eventually the side exceeds twice the coordinates of `z`. -/
public theorem refZ4_eventually_coord (z : Site) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ∀ᶠ n in atTop, ∀ k, 2 * |z k| < (f n : ℤ) := by
  let R : ℕ := ∑ k, (z k).natAbs
  filter_upwards [hf.eventually (eventually_gt_atTop (2 * R))] with n hn k
  have h1 : (z k).natAbs ≤ R :=
    Finset.single_le_sum (f := fun k => (z k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [Int.abs_eq_natAbs]
  omega

/-- A difference kernel whose torus matrices (sides `N n → ∞`) are its periodisations is the limit of the torus entries. -/
public theorem refZ4_tendsto_diffKernel (K : Site → ℝ) (N : ℕ → ℕ) [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) (T : ∀ n : ℕ, TorusSite (N n) → TorusSite (N n) → ℝ)
    (hT : ∀ n x y, HasSum (fun v : Site => K (torusLift x - torusLift y + (N n : ℤ) • v)) (T n x y))
    (x y : Site) :
    Tendsto (fun n => T n (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop (𝓝 (K (x - y))) := by
  have hK : Summable K := by
    refine refZ4_summable_of_cosets (M := N 0) K fun a => ?_
    simpa [refZ4_torusLift_zero] using (hT 0 a 0).summable
  refine ((refZ4_tendsto_periodize K hK (x - y)).comp hN).congr' ?_
  filter_upwards [refZ4_eventually_coord x hN, refZ4_eventually_coord y hN] with n hx hy
  rw [← (hT n _ _).tsum_eq, refZ4_torusLift_reduce x hx, refZ4_torusLift_reduce y hy]
  rfl

/-- A kernel `K(x, y)` (`x` on the torus of side `Nx n`, `y` on that of side `Ny n`, both `→ ∞`) whose torus matrices are
its periodisations in `x` is the limit of the torus entries. -/
public theorem refZ4_tendsto_pairKernel (K : Site → Site → ℝ) (Nx Ny : ℕ → ℕ) [∀ n, NeZero (Nx n)]
    [∀ n, NeZero (Ny n)] (hNx : Tendsto Nx atTop atTop) (hNy : Tendsto Ny atTop atTop)
    (T : ∀ n : ℕ, TorusSite (Nx n) → TorusSite (Ny n) → ℝ)
    (hT : ∀ n x y, HasSum (fun v : Site => K (torusLift x + (Nx n : ℤ) • v) (torusLift y)) (T n x y))
    (x y : Site) :
    Tendsto (fun n => T n (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop (𝓝 (K x y)) := by
  -- a side on which the residue of `y` lifts to `y`
  obtain ⟨n₀, hn₀⟩ := (refZ4_eventually_coord y hNy).exists
  have hK : Summable fun w => K w y := by
    refine refZ4_summable_of_cosets (M := Nx n₀) _ fun a => ?_
    simpa [refZ4_torusLift_reduce y hn₀] using (hT n₀ a (refZ4Reduce _ y)).summable
  refine ((refZ4_tendsto_periodize (fun w => K w y) hK x).comp hNx).congr' ?_
  filter_upwards [refZ4_eventually_coord x hNx, refZ4_eventually_coord y hNy] with n hx hy
  rw [← (hT n _ _).tsum_eq, refZ4_torusLift_reduce x hx, refZ4_torusLift_reduce y hy]
  rfl

end Phi44.Proofs
