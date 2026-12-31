module

public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.PSeries

/-!
Uniform radial sums on arbitrary lattice quotients (L2364–L2372, L4044–L4048).
Use the shell estimate for any nonnegative summable radial profile, and
the exponential estimates for period-independent bounds and tails.
The shell argument generalizes `Bg.TorusShellSum.proof`, and the Euclidean
exponential estimate uses `DriftHighPrediction.dist_exp_mass`.
-/

public section

open scoped ENNReal

namespace SigmaModel.Tools

variable {G : Type} [AddCommGroup G]

/-- A graph shell is finite and has at most four times its radius plus four sites. -/
theorem graphShell_card_le (T : Periods G) (o : G) (r : ℕ) :
    Finite {x : G // T.graphDist o x = r} ∧
      Nat.card {x : G // T.graphDist o x = r} ≤ 4 * (r + 1) := by
  classical
  let S := {x : G // T.graphDist o x = r}
  choose z hz hn using ObsLoads.graphDist_witness T o
  have hnorm (x : S) : (z x.val 0).natAbs + (z x.val 1).natAbs = r :=
    (hn x.val).trans x.property
  let enc (x : S) : Fin (r + 1) × Bool × Bool :=
    (⟨(z x.val 0).natAbs, by have := hnorm x; omega⟩,
      decide (0 ≤ z x.val 0), decide (0 ≤ z x.val 1))
  have hinj : Function.Injective enc := by
    intro x y h
    have ha₀ : (z x.val 0).natAbs = (z y.val 0).natAbs := congrArg (fun p => p.1.val) h
    have ha₁ : (z x.val 1).natAbs = (z y.val 1).natAbs := by
      have hx := hnorm x
      have hy := hnorm y
      omega
    have hs₀ : decide (0 ≤ z x.val 0) = decide (0 ≤ z y.val 0) := congrArg (·.2.1) h
    have hs₁ : decide (0 ≤ z x.val 1) = decide (0 ≤ z y.val 1) := congrArg (·.2.2) h
    simp only [decide_eq_decide] at hs₀ hs₁
    have he : z x.val = z y.val := by
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · have := hs₀
        omega
      · have := hs₁
        omega
    have hxy : x.val - o = y.val - o := by
      rw [← hz x.val, ← hz y.val, he]
    exact Subtype.ext (sub_left_injective hxy)
  refine ⟨Finite.of_injective enc hinj, ?_⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm] using
    Nat.card_le_card_of_injective enc hinj

/-- A radial graph-distance profile is summable under the weighted one-dimensional bound. -/
theorem sum_graphDist (T : Periods G) (o : G) (φ : ℕ → ℝ) (hφ : ∀ r, 0 ≤ φ r)
    (hs : Summable fun r : ℕ => ((r : ℝ) + 1) * φ r) :
    Summable (fun x => φ (T.graphDist o x)) ∧
      ∑' x, φ (T.graphDist o x) ≤ 4 * ∑' r : ℕ, ((r : ℝ) + 1) * φ r := by
  have hs4 : Summable (fun r : ℕ => (4 * ((r : ℝ) + 1)) * φ r) := by
    simpa [mul_assoc] using hs.mul_left 4
  let fiber := Equiv.sigmaFiberEquiv fun x : G => T.graphDist o x
  have key : (∑' x : G, ENNReal.ofReal (φ (T.graphDist o x))) ≤
      ∑' r : ℕ, ENNReal.ofReal ((4 * ((r : ℝ) + 1)) * φ r) := by
    rw [← fiber.tsum_eq, ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun r => ?_
    obtain ⟨hfin, hcard⟩ := graphShell_card_le T o r
    have hdist (x : {x : G // T.graphDist o x = r}) :
        T.graphDist o (fiber ⟨r, x⟩) = r := x.property
    simp only [hdist]
    rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENNReal.ofReal_mul (by positivity)]
    gcongr
    calc
      ((Nat.card {x : G // T.graphDist o x = r} : ℕ∞) : ℝ≥0∞) =
          ENNReal.ofReal (Nat.card {x : G // T.graphDist o x = r}) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
  have hR : (∑' r : ℕ, ENNReal.ofReal ((4 * ((r : ℝ) + 1)) * φ r)) =
      ENNReal.ofReal (4 * ∑' r : ℕ, ((r : ℝ) + 1) * φ r) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by positivity) (hφ r)) hs4,
      ← tsum_mul_left]
    simp only [mul_assoc]
  have hsum : Summable (fun x : G => φ (T.graphDist o x)) := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top (hR ▸ ENNReal.ofReal_ne_top) key)
    simpa [ENNReal.toReal_ofReal, hφ] using this
  refine ⟨hsum, ?_⟩
  rw [hR, ← ENNReal.ofReal_tsum_of_nonneg (fun x => hφ _) hsum] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (tsum_nonneg fun r => mul_nonneg (by positivity) (hφ r)))).1 key

/-- A positive exponential rate gives a uniform mass bound on all finite quotients. -/
theorem sum_exp_dist {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x : G),
      ∑ y, Real.exp (-a * T.dist x y) ≤ C := by
  refine ⟨DriftHighPrediction.latticeExpSum a, DriftHighPrediction.latticeExpSum_pos ha, ?_⟩
  intro G _ _ T x
  simpa only [tsum_fintype] using (DriftHighPrediction.dist_exp_mass T ha x).2

/-- A polynomial profile of exponent less than minus two has uniform graph-distance mass. -/
theorem sum_poly_graphDist {p : ℝ} (hp : p < -2) (T : Periods G) (o : G) :
    Summable (fun x => (1 + (T.graphDist o x : ℝ)) ^ p) ∧
      (∑' x, (1 + (T.graphDist o x : ℝ)) ^ p) ≤
        4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (p + 1) := by
  have hs : Summable (fun r : ℕ => (1 + (r : ℝ)) ^ (p + 1)) := by
    have h := (Real.summable_nat_rpow.mpr (show p + 1 < -1 by linarith))
    simpa [Function.comp_def, Nat.cast_add, add_comm] using h.comp_injective Nat.succ_injective
  have he (r : ℕ) : ((r : ℝ) + 1) * (1 + (r : ℝ)) ^ p =
      (1 + (r : ℝ)) ^ (p + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, add_comm (r : ℝ), mul_comm]
  have hs' : Summable (fun r : ℕ => ((r : ℝ) + 1) * (1 + (r : ℝ)) ^ p) := by
    simpa only [he] using hs
  simpa only [he] using sum_graphDist T o (fun r => (1 + (r : ℝ)) ^ p)
    (fun _ => by positivity) hs'

/-- The graph exponential tail has uniform mass with decay at half the original rate. -/
theorem sum_exp_graphDist_tail {a : ℝ} (ha : 0 < a) (T : Periods G) (o : G) (R : ℝ) :
    Summable (fun x => if R ≤ (T.graphDist o x : ℝ)
      then Real.exp (-a * T.graphDist o x) else 0) ∧
      (∑' x, if R ≤ (T.graphDist o x : ℝ) then Real.exp (-a * T.graphDist o x) else 0) ≤
        DriftHighPrediction.latticeExpSum (a / 2) * Real.exp (-(a / 2) * R) := by
  obtain ⟨hs, hb⟩ := DriftHighPrediction.dist_exp_mass T (show 0 < a / 2 by positivity) o
  let c := Real.exp (-(a / 2) * R)
  let f (x : G) := if R ≤ (T.graphDist o x : ℝ)
    then Real.exp (-a * T.graphDist o x) else 0
  have hle (x : G) : f x ≤ c * Real.exp (-(a / 2) * T.dist o x) := by
    dsimp [f, c]
    split
    · rename_i hR
      obtain ⟨z, hz, hd⟩ := ObsLoads.graphDist_witness T o x
      have hdist : T.dist o x ≤ (T.graphDist o x : ℝ) := by
        rw [← hd]
        exact (ObsTorus.dist_le T hz).trans (ObsLoads.euclNorm_le_stepNorm z)
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    · positivity
  have hnon (x : G) : 0 ≤ f x := by dsimp [f]; split <;> positivity
  have hs' : Summable f := (hs.mul_left c).of_nonneg_of_le hnon hle
  refine ⟨hs', ?_⟩
  change ∑' x, f x ≤ _
  calc
    _ ≤ ∑' x, c * Real.exp (-(a / 2) * T.dist o x) :=
      hs'.tsum_le_tsum hle (hs.mul_left c)
    _ = c * ∑' x, Real.exp (-(a / 2) * T.dist o x) := tsum_mul_left
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)

end SigmaModel.Tools

