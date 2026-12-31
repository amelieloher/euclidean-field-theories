module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sites of `ℤ⁴` on large tori (paper line 790)

A site `x ∈ ℤ⁴` is read on the torus of side `N` as its residue `x mod N` (`refZ4Reduce`). For `N` larger than twice the
coordinates involved, the lift of the residue is `x` again, the distance of two residues on the torus is the distance in
`ℤ⁴`, and the site `b y` of the torus of side `b N` is the residue of `b y`. Also: the Euclidean norm `siteNorm` of `ℤ⁴` is a
norm (triangle inequality, homogeneity), and `e^{-a|x - w|}` is summable over `x ∈ ℤ⁴`.
-/

open Filter Topology

namespace Phi44.Proofs

/-- The residue of a site of `ℤ⁴` on the torus of side `N`. -/
public def refZ4Reduce (N : ℕ) (x : Site) : TorusSite N := fun k => ((x k : ℤ) : ZMod N)

/-! ### The Euclidean norm of `ℤ⁴` -/

private theorem siteNorm_eq_norm (z : Site) :
    siteNorm z = ‖(WithLp.toLp 2 (fun k => (z k : ℝ)) : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [siteNorm, Real.norm_eq_abs, sq_abs]

public theorem refZ4_siteNorm_nonneg (z : Site) : 0 ≤ siteNorm z := Real.sqrt_nonneg _

public theorem refZ4_siteNorm_add_le (z w : Site) : siteNorm (z + w) ≤ siteNorm z + siteNorm w := by
  rw [siteNorm_eq_norm, siteNorm_eq_norm, siteNorm_eq_norm]
  convert norm_add_le _ _ using 2
  ext k
  simp

public theorem refZ4_siteNorm_neg (z : Site) : siteNorm (-z) = siteNorm z := by
  simp [siteNorm]

public theorem refZ4_siteNorm_sub_comm (z w : Site) : siteNorm (z - w) = siteNorm (w - z) := by
  rw [← neg_sub, refZ4_siteNorm_neg]

public theorem refZ4_siteNorm_sub_le (x y z : Site) : siteNorm (x - z) ≤ siteNorm (x - y) + siteNorm (y - z) := by
  have := refZ4_siteNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

public theorem refZ4_siteNorm_smul (s : ℕ) (z : Site) : siteNorm ((s : ℤ) • z) = s * siteNorm z := by
  simp only [siteNorm, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]

public theorem refZ4_abs_le_siteNorm (z : Site) (k : Fin 4) : |(z k : ℝ)| ≤ siteNorm z := by
  rw [siteNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ((z k : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k))

/-! ### Exponential sums over `ℤ⁴` -/

private theorem exp_int_summable {r : ℝ} (hr : 0 < r) : Summable fun k : ℤ => Real.exp (-r * |(k : ℝ)|) := by
  have he : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hn := summable_geometric_of_lt_one (Real.exp_pos _).le he
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hn.congr fun k => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_nat_mul, mul_comm]
  · refine hn.congr fun k => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_nat_mul, mul_comm]

private theorem exp_pi_summable {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable fun z : Fin d → ℤ => Real.exp (-r * ∑ k, |(z k : ℝ)|) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have h := (exp_int_summable hr).mul_of_nonneg ih (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine e.summable_iff.mp (h.congr ?_)
    intro z
    have he (k : Fin (d + 1)) : e z k = Fin.cons (α := fun _ : Fin (d + 1) => ℤ) z.1 z.2 k := rfl
    simp only [Function.comp_apply, he, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Real.exp_add]

/-- `e^{-a|x - w|}` is summable over `x ∈ ℤ⁴`. -/
public theorem refZ4_exp_summable {a : ℝ} (ha : 0 < a) (w : Site) :
    Summable fun x : Site => Real.exp (-a * siteNorm (x - w)) := by
  have hs : Summable fun x : Site => Real.exp (-(a / 4) * ∑ k, |((x - w) k : ℝ)|) :=
    (exp_pi_summable (by positivity) 4).comp_injective (sub_left_injective (b := w))
  refine hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun x => Real.exp_le_exp.mpr ?_
  have h : ∑ k, |((x - w) k : ℝ)| ≤ ∑ _k : Fin 4, siteNorm (x - w) :=
    Finset.sum_le_sum fun k _ => refZ4_abs_le_siteNorm _ k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ a / 4)
  linarith

/-! ### Residues on large tori -/

/-- The lift of the residue of `x` is `x` when the side exceeds twice the coordinates. -/
public theorem refZ4_torusLift_reduce {N : ℕ} [NeZero N] (x : Site) (hx : ∀ k, 2 * |x k| < N) :
    torusLift (refZ4Reduce N x) = x := by
  funext k
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  have h := hx k
  have h1 := neg_abs_le (x k)
  have h2 := le_abs_self (x k)
  constructor <;> linarith

private theorem cdist_eq_natAbs {N : ℕ} [NeZero N] (a c : ZMod N) : cdist a c = ((a - c).valMinAbs).natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist]
  have hca : c - a = -(a - c) := (neg_sub a c).symm
  rw [hca, ZMod.neg_val]
  have hl := ZMod.val_lt (a - c)
  split_ifs with h
  · rw [h]; simp
  · omega

/-- The distance of two residues is the distance in `ℤ⁴` when the side exceeds twice the coordinates of the difference. -/
public theorem refZ4_torusDist_reduce {N : ℕ} [NeZero N] (x y : Site) (hxy : ∀ k, 2 * |x k - y k| < N) :
    torusDist (refZ4Reduce N x) (refZ4Reduce N y) = siteNorm (x - y) := by
  unfold torusDist siteNorm
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (refZ4Reduce N x k - refZ4Reduce N y k).valMinAbs = x k - y k := by
    have := congrFun (refZ4_torusLift_reduce (N := N) (x - y) fun k => by simpa using hxy k) k
    simpa [refZ4Reduce, torusLift] using this
  rw [cdist_eq_natAbs, hk, Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The site `b y` of the torus of side `b N` is the residue of `b y`. -/
public theorem refZ4_scaleSite_reduce (s N : ℕ) [NeZero N] (y : Site) :
    scaleSite s (refZ4Reduce N y) = refZ4Reduce (s * N) ((s : ℤ) • y) := by
  funext k
  simp only [scaleSite, refZ4Reduce, Pi.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero]
  have he : ((((y k : ZMod N).val * s : ℕ) : ZMod (s * N)) - ((s * y k : ℤ) : ZMod (s * N))) =
      (((((y k : ZMod N).val * s : ℕ) : ℤ) - s * y k : ℤ) : ZMod (s * N)) := by push_cast; ring
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd : (N : ℤ) ∣ (((y k : ZMod N).val : ℕ) : ℤ) - y k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, ?_⟩
  push_cast
  linear_combination (s : ℤ) * hq

/-- Eventually along `N → ∞` the side exceeds any given bound. -/
public theorem refZ4_eventually_side (R : ℝ) : ∀ᶠ n : ℕ in atTop, R < ((2 * (n + 1) : ℕ) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

end Phi44.Proofs
