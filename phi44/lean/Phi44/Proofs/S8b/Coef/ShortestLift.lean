module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Positivity
public import Phi44.Defs.S8a.Tensor
import Phi44.Proofs.S8b.Coef.MomentSums
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith

/-!
# Shortest representatives in the second-moment calculation

The periodization identity at paper line 2150 uses a partition of the lattice by
the residue and its period translate. Wrapping changes the second-moment weight
only on displacements of length at least half the torus side.
-/

namespace Phi44.Proofs

/-- Coordinatewise reduction of a fine-lattice displacement to the torus. -/
@[expose] public def coef_reduce (N : ℕ) (z : Site) : TorusSite N := fun i => (z i : ZMod N)

private theorem reduce_lift_period {N : ℕ} [NeZero N] (x : TorusSite N) (v : Site) :
    coef_reduce N (torusLift x + (N : ℤ) • v) = x := by
  funext i
  simp [coef_reduce, torusLift]

/-- Every lattice site has exactly one decomposition into its chosen shortest
representative plus a period translate. -/
public noncomputable def coef_lift_equiv (N : ℕ) [NeZero N] : TorusSite N × Site ≃ Site :=
  Equiv.ofBijective (fun p => torusLift p.1 + (N : ℤ) • p.2) (by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ he
      have hxy : x = y := by simpa only [reduce_lift_period] using congrArg (coef_reduce N) he
      subst y
      refine Prod.ext rfl (funext fun i => ?_)
      have hh := congrFun (add_left_cancel he) i
      exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne N) hh
    · intro z
      let x := coef_reduce N z
      have h (i : Fin 4) : (N : ℤ) ∣ z i - torusLift x i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        simp [x, coef_reduce, torusLift]
      choose v hv using h
      refine ⟨(x, v), funext fun i => ?_⟩
      change torusLift x i + (N : ℤ) * v i = z i
      linarith [hv i])

private theorem coef_weight_eq_of_coordinate_lt {N : ℕ} [NeZero N] (z : Site)
    (hz : |(z 0 : ℝ)| < (N : ℝ) / 2) :
    firstCoordSq (coef_reduce N z) = (z 0 : ℝ) ^ 2 := by
  have hi : (2 : ℤ) * |z 0| < N := by
    exact_mod_cast (show (2 : ℝ) * |(z 0 : ℝ)| < N by linarith)
  have he : (coef_reduce N z 0).valMinAbs = z 0 := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
    constructor <;> linarith [neg_abs_le (z 0), le_abs_self (z 0)]
  rw [firstCoordSq, he]

/-- Wrapping leaves the weight unchanged inside the open ball of radius half
the torus side. -/
public theorem coef_shortest_weight_eq {N : ℕ} [NeZero N] (z : Site)
    (hz : siteNorm z < (N : ℝ) / 2) :
    firstCoordSq (coef_reduce N z) = (z 0 : ℝ) ^ 2 :=
  coef_weight_eq_of_coordinate_lt z ((Real.abs_le_sqrt (Finset.single_le_sum
    (f := fun i : Fin 4 => ((z i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))).trans_lt hz)

private theorem coef_shortest_weight_le {N : ℕ} [NeZero N] (z : Site) :
    firstCoordSq (coef_reduce N z) ≤ (z 0 : ℝ) ^ 2 := by
  by_cases h : |(z 0 : ℝ)| < N / 2
  · exact (coef_weight_eq_of_coordinate_lt z h).le
  · have hh := Nat.le_div_two_iff_mul_two_le.mp ((coef_reduce N z 0).natAbs_valMinAbs_le)
    have hh' : |((coef_reduce N z 0).valMinAbs : ℝ)| * 2 ≤ N := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hh
    have hle : |((coef_reduce N z 0).valMinAbs : ℝ)| ≤ |(z 0 : ℝ)| := by
      linarith [le_of_not_gt h]
    unfold firstCoordSq
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- The second moment of a periodization differs from the lattice moment by at
most the absolute second moment outside the shortest-lift ball. -/
public theorem coef_periodized_secondMoment {N : ℕ} [NeZero N] (K : Site → ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hrow : ∀ x, HasSum (fun v : Site => K (torusLift x + (N : ℤ) • v)) (F 0 x))
    (hK : Summable (fun z : Site => (z 0 : ℝ) ^ 2 * K z)) :
    |secondMoment F - secondMomentZ4 K| ≤
      ∑' z : Site, if (N : ℝ) / 2 ≤ siteNorm z then (z 0 : ℝ) ^ 2 * |K z| else 0 := by
  let W (z : Site) := firstCoordSq (coef_reduce N z) * K z
  have hW : Summable W := hK.norm.of_norm_bounded (fun z => by
    have hnon : 0 ≤ firstCoordSq (coef_reduce N z) := sq_nonneg _
    simp only [W, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon, abs_of_nonneg (sq_nonneg (z 0 : ℝ))]
    exact mul_le_mul_of_nonneg_right (coef_shortest_weight_le z) (abs_nonneg _))
  have hs : secondMoment F = ∑' z, W z := by
    rw [← (coef_lift_equiv N).tsum_eq W]
    have hW' : Summable (fun p : TorusSite N × Site => W (coef_lift_equiv N p)) :=
      (coef_lift_equiv N).summable_iff.mpr hW
    rw [hW'.tsum_prod, tsum_fintype]
    unfold secondMoment
    refine Finset.sum_congr rfl fun x _ => ?_
    have he (v : Site) : W (coef_lift_equiv N (x, v)) =
        firstCoordSq x * K (torusLift x + (N : ℤ) • v) := by
      change firstCoordSq (coef_reduce N (torusLift x + (N : ℤ) • v)) *
        K (torusLift x + (N : ℤ) • v) = _
      rw [reduce_lift_period]
    simp_rw [he, tsum_mul_left, (hrow x).tsum_eq]
  let T (z : Site) := if (N : ℝ) / 2 ≤ siteNorm z then (z 0 : ℝ) ^ 2 * |K z| else 0
  have hT : Summable T := hK.norm.of_norm_bounded fun z => by
    dsimp [T]
    split_ifs
    · simp [abs_mul, sq_abs]
    · simp
      positivity
  rw [hs, secondMomentZ4, ← hW.tsum_sub hK]
  refine (norm_tsum_le_tsum_norm (hW.sub hK).norm).trans
    ((hW.sub hK).norm.tsum_le_tsum ?_ hT)
  intro z
  change ‖W z - (z 0 : ℝ) ^ 2 * K z‖ ≤ T z
  dsimp only [W, T]
  by_cases h : (N : ℝ) / 2 ≤ siteNorm z
  · rw [ite_eq_left h, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_nonpos (sub_nonpos.mpr (coef_shortest_weight_le z)), neg_sub]
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (show 0 ≤ firstCoordSq (coef_reduce N z) from sq_nonneg _)) (abs_nonneg _)
  · rw [ite_eq_right h, coef_shortest_weight_eq z (lt_of_not_ge h), sub_self, norm_zero]

/-- A fixed exponential decay rate gives a wrapping error exponentially small
in the torus side, for the periodized second moment in paper line 2150. -/
public theorem coef_periodized_secondMoment_exp {a : ℝ} (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (K : Site → ℝ)
      (F : Matrix (TorusSite N) (TorusSite N) ℝ) (A : ℝ), 0 ≤ A →
      (∀ z, |K z| ≤ A * Real.exp (-a * siteNorm z)) →
      (∀ x, HasSum (fun v : Site => K (torusLift x + (N : ℤ) • v)) (F 0 x)) →
      |secondMoment F - secondMomentZ4 K| ≤ C * A * Real.exp (-(a / 4) * N) := by
  let G (z : Site) := (z 0 : ℝ) ^ 2 * Real.exp (-(a / 2) * siteNorm z)
  have hG : Summable G := coef_summable_moment_of_exp (A := 1) (half_pos ha)
    (fun z => by rw [abs_of_nonneg (Real.exp_nonneg _), one_mul]) 2
  have hG0 : ∀ z, 0 ≤ G z := fun z => by dsimp [G]; positivity
  refine ⟨1 + ∑' z, G z, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hG0), ?_⟩
  intro N _ K F A hA hK hrow
  have hsum := coef_summable_moment_of_exp ha hK 2
  let T (z : Site) := if (N : ℝ) / 2 ≤ siteNorm z then (z 0 : ℝ) ^ 2 * |K z| else 0
  have hT (z : Site) : T z ≤ (A * Real.exp (-(a / 4) * N)) * G z := by
    dsimp only [T]
    split_ifs with h
    · have htail : Real.exp (-(a / 2) * siteNorm z) ≤ Real.exp (-(a / 4) * N) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have he : |K z| ≤ (A * Real.exp (-(a / 4) * N)) * Real.exp (-(a / 2) * siteNorm z) := by
        refine (hK z).trans ?_
        rw [mul_assoc, show -a * siteNorm z =
          -(a / 2) * siteNorm z + -(a / 2) * siteNorm z by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _)) hA
      dsimp [G]
      exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)
    · exact mul_nonneg (by positivity) (hG0 z)
  have hTs : Summable T := (hG.mul_left _).of_nonneg_of_le (fun z => by dsimp [T]; split_ifs <;> positivity) hT
  calc
    _ ≤ ∑' z, T z := coef_periodized_secondMoment K F hrow hsum
    _ ≤ ∑' z, (A * Real.exp (-(a / 4) * N)) * G z := hTs.tsum_le_tsum hT (hG.mul_left _)
    _ = (∑' z, G z) * A * Real.exp (-(a / 4) * N) := by rw [tsum_mul_left]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) (Real.exp_nonneg _)

end Phi44.Proofs
