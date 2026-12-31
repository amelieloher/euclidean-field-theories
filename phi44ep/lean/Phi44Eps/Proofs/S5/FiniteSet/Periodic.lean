module

public import Phi44Eps.Defs.S5.Volume

/-!
# The periodic distance and finite sets in a torus

Paper `paper/phi44eps.tex`, lines 758 and 1007–1012. The periodic distance `|x|` is subadditive and at most the distance on `ℤ³`; for sites of the cube both agree. A finite set is contained in the cube
of every large torus, and it embeds into this torus.
-/

public section

open Finset

namespace Phi44Eps.Proofs.FiniteSet

variable {N : ℕ}

theorem torusNorm_nonneg (x : TorusSite N) : 0 ≤ torusNorm x := norm_nonneg _

theorem siteNorm_nonneg (x : Site) : 0 ≤ siteNorm x := norm_nonneg _

theorem siteNorm_zero : siteNorm 0 = 0 := by simp [siteNorm_eq]

theorem torusNorm_zero : torusNorm (0 : TorusSite N) = 0 := by
  simp [torusNorm, siteNorm_eq, torusRep]

theorem torusNorm_add_le (u v : TorusSite N) : torusNorm (u + v) ≤ torusNorm u + torusNorm v := by
  have hrep (i : Fin 3) : (torusRep (u + v) i).natAbs ≤ (torusRep u i + torusRep v i).natAbs := by
    simp only [torusRep, Pi.add_apply, Int.natAbs_neg, ← neg_add]
    simpa only [neg_add, add_comm (-v i) (-u i)] using ZMod.natAbs_valMinAbs_add_le (-u i) (-v i)
  have hcoord (i : Fin 3) : |(torusRep (u + v) i : ℝ)| ≤ |((torusRep u i + torusRep v i : ℤ) : ℝ)| := by
    exact_mod_cast (show |torusRep (u + v) i| ≤ |torusRep u i + torusRep v i| by
      simp only [Int.abs_eq_natAbs]
      exact_mod_cast hrep i)
  have hmin : torusNorm (u + v) ≤ siteNorm (torusRep u + torusRep v) := by
    unfold torusNorm
    rw [siteNorm_eq, siteNorm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hcoord i))
  refine hmin.trans ?_
  have hsum : siteToSpace (torusRep u + torusRep v) = siteToSpace (torusRep u) + siteToSpace (torusRep v) := by
    ext i
    simp [siteToSpace]
  simpa only [torusNorm, siteNorm, hsum] using norm_add_le (siteToSpace (torusRep u)) (siteToSpace (torusRep v))

/-- The representative in the cube is a shortest one. -/
theorem torusNorm_torusProj_le [NeZero N] (z : Site) : torusNorm (torusProj N z) ≤ siteNorm z := by
  unfold torusNorm
  rw [siteNorm_eq, siteNorm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr ?_)
  have h : (torusRep (torusProj N z) i).natAbs ≤ (z i).natAbs := by
    simp only [torusRep, torusProj, Int.natAbs_neg]
    have h2 := ZMod.natAbs_min_of_le_div_two N ((-((z i : ℤ) : ZMod N)).valMinAbs) (-(z i)) (by simp)
      (ZMod.natAbs_valMinAbs_le _)
    rwa [Int.natAbs_neg] at h2
  exact_mod_cast (show |torusRep (torusProj N z) i| ≤ |z i| by
    simp only [Int.abs_eq_natAbs]
    exact_mod_cast h)

theorem torusProj_sub (u v : Site) : torusProj N (u - v) = torusProj N u - torusProj N v := by
  funext k
  simp [torusProj]

theorem torusProj_zero : torusProj N 0 = 0 := by
  funext k
  simp [torusProj]

theorem torusRep_injective : Function.Injective (torusRep : TorusSite N → Site) :=
  Function.LeftInverse.injective torusProj_torusRep

/-- Sites with coordinates smaller than `N/2` are in the cube. -/
theorem inTorusCube_of_lt [NeZero N] {x : Site} (hx : ∀ k, 2 * |x k| < N) : InTorusCube N x := by
  funext k
  have h1 : (-((x k : ℤ) : ZMod N)).valMinAbs = -(x k) := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp, ?_⟩
    have h := abs_lt.1 (show |2 * x k| < N by rw [abs_mul, abs_two]; exact hx k)
    constructor <;> omega
  change -(-((x k : ℤ) : ZMod N)).valMinAbs = x k
  rw [h1, neg_neg]

theorem embedsInTorus_of_cube {Λ : Finset Site} (h : ∀ x ∈ Λ, InTorusCube N x) : EmbedsInTorus N Λ := fun x hx y hy hxy => by
  rw [← h x hx, ← h y hy, hxy]

theorem torusNorm_of_cube {x : Site} (h : InTorusCube N x) : torusNorm (torusProj N x) = siteNorm x := by
  rw [torusNorm, h]

theorem inTorusCube_of_mem_box {n : ℕ} [NeZero N] (hN : 2 * n + 1 ≤ N) {x : Site} (hx : x ∈ box n) : InTorusCube N x :=
  inTorusCube_of_lt fun k => by
    have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx k)
    have h2 := abs_le.2 h
    omega

/-- A finite set is contained in a box. -/
theorem exists_subset_box (Λ : Finset Site) : ∃ n : ℕ, Λ ⊆ box n := by
  refine ⟨∑ x ∈ Λ, ∑ k, (x k).natAbs, fun x hx => Fintype.mem_piFinset.2 fun k => ?_⟩
  have h1 : (x k).natAbs ≤ ∑ x ∈ Λ, ∑ k, (x k).natAbs :=
    (single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
      (single_le_sum (f := fun x : Site => ∑ k, (x k).natAbs) (fun _ _ => Nat.zero_le _) hx)
  rw [Finset.mem_Icc]
  omega

end Phi44Eps.Proofs.FiniteSet
