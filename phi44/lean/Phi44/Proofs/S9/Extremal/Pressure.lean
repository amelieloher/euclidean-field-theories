module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Ring

/-! Pressure comparisons by Jensen's inequality, for Lemma 9.2, lines 2752 and 2787–2791. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44.Proofs.Extremal

/-- Adding an integrable linear perturbation to a log density gives a supporting
inequality for the logarithm of its partition function. -/
public theorem log_partition_support {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A B : X → ℝ} (hA : Integrable (fun x => Real.exp (A x)) ν)
    (hZ : 0 < ∫ x, Real.exp (A x) ∂ν)
    (hB : Integrable (fun x => Real.exp ((A + B) x)) ν)
    (hI : Integrable B (ν.tilted A)) :
    (∫ x, B x ∂ν.tilted A) ≤
      Real.log (∫ x, Real.exp ((A + B) x) ∂ν) - Real.log (∫ x, Real.exp (A x) ∂ν) := by
  let : NeZero ν := ⟨by
    intro h
    simp [h] at hZ⟩
  let : IsProbabilityMeasure (ν.tilted A) := isProbabilityMeasure_tilted hA
  have he : Integrable (fun x => Real.exp (B x)) (ν.tilted A) := by
    rw [integrable_tilted_iff hA]
    simpa only [smul_eq_mul, ← Real.exp_add, Pi.add_apply] using hB
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) hI he
  change Real.exp (∫ x, B x ∂ν.tilted A) ≤ ∫ x, Real.exp (B x) ∂ν.tilted A at hj
  rw [integral_exp_tilted] at hj
  have hpos : 0 < (∫ x, Real.exp ((A + B) x) ∂ν) / ∫ x, Real.exp (A x) ∂ν :=
    (Real.exp_pos _).trans_le hj
  have hBpos := (div_pos_iff.mp hpos).resolve_right (fun h => hZ.not_gt h.2) |>.1
  have hlog := Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) hpos hj
  rwa [Real.log_exp, Real.log_div hBpos.ne' hZ.ne'] at hlog

private theorem torus_mean_integrable (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (m h : ℝ) (x : TorusSite N) :
    Integrable (fun φ => φ x) (torusGibbsField N m g h) := by
  simpa only [Fin.prod_univ_one, dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField] using
    ((hd g hg).2.1 N (SiteData.uniform m h)).2 1 (fun _ => x)

private theorem torus_sum_shift {N : ℕ} [NeZero N] (x : TorusSite N) (φ : TorusField N) :
    (∑ y, DynExist.torusShift N x φ y) = ∑ y, φ y :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => DynExist.torusShift_apply N x φ y)

private theorem torus_mean_shift {N : ℕ} [NeZero N] (m g h : ℝ) (x : TorusSite N) :
    (∫ φ, φ x ∂torusGibbsField N m g h) = ∫ φ, φ 0 ∂torusGibbsField N m g h := by
  unfold torusGibbsField
  rw [integral_tilted, integral_tilted]
  let w (φ : TorusField N) :=
    Real.exp (-torusFieldEnergy N m g h φ) / ∫ ψ, Real.exp (-torusFieldEnergy N m g h ψ)
  have he := (DynExist.measurePreserving_torusShift N x).integral_comp
    (DynExist.torusShift N x).measurableEmbedding (fun φ => w φ • φ 0)
  have hw (φ : TorusField N) : w (DynExist.torusShift N x φ) = w φ := by
    simp only [w, torusFieldEnergy, torus_sum_shift, DynExist.gibbsEnergy_torusShift]
  simpa only [Function.comp_def, hw, DynExist.torusShift_apply, zero_add] using he

/-- A torus pressure lies above the affine support with its one-site mean. -/
public theorem torus_pressure_support (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (m h k : ℝ) :
    (k - h) * (∫ φ, φ 0 ∂torusGibbsField N m g h) ≤
      torusPressure N m g k - torusPressure N m g h := by
  let A (φ : TorusField N) := -torusFieldEnergy N m g h φ
  let B (φ : TorusField N) := (k - h) * ∑ x, φ x
  have he (φ : TorusField N) : (A + B) φ = -torusFieldEnergy N m g k φ := by
    simp only [A, B, Pi.add_apply, torusFieldEnergy]
    ring
  have hi := torus_mean_integrable hd hg m h (N := N)
  have hB : Integrable B (volume.tilted A) :=
    (integrable_finsetSum _ (fun x _ => hi x)).const_mul _
  have hs := log_partition_support (A := A) (ν := volume) ((hd g hg).2.2 N m h).1.1
    ((hd g hg).2.2 N m h).1.2 (B := B) (by simp_rw [he]; exact ((hd g hg).2.2 N m k).1.1) hB
  change (∫ φ, B φ ∂torusGibbsField N m g h) ≤ _ at hs
  simp_rw [he] at hs
  simp only [B, integral_const_mul, integral_finsetSum _ (fun x _ => hi x), torus_mean_shift m g h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hcard : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite, ZMod.card]
  rw [hcard, Nat.cast_pow] at hs
  rw [torusPressure, torusPressure, ← sub_div, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _)]
  simpa only [torusPartition, A, mul_left_comm, mul_comm, mul_assoc] using hs

private theorem torus_convex (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (m : ℝ) :
    ConvexOn ℝ univ (torusPressure N m g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let t := a * x + b * y
  let M := ∫ φ, φ 0 ∂torusGibbsField N m g t
  have hx : (x - t) * M ≤ torusPressure N m g x - torusPressure N m g t :=
    torus_pressure_support hd hg m t x
  have hy : (y - t) * M ≤ torusPressure N m g y - torusPressure N m g t :=
    torus_pressure_support hd hg m t y
  have hz : a * (x - t) * M + b * (y - t) * M = 0 := by
    calc
      _ = (t - (a + b) * t) * M := by dsimp only [t]; ring
      _ = 0 := by rw [hab, one_mul, sub_self, zero_mul]
  change torusPressure N m g t ≤ a * torusPressure N m g x + b * torusPressure N m g y
  nlinarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    hz, congrArg (fun z => z * torusPressure N m g t) hab]

/-- Pointwise pressure convergence preserves convexity. -/
public theorem limit_pressure_convex (hd : DataGibbsIsProbability.Stmt) (hp : PressureLimit.Stmt)
    {g : ℝ} (hg : 0 < g) (m : ℝ) : ConvexOn ℝ univ (pressure g m) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have ht (h : ℝ) := (hp g hg m h).2.2.1
  exact le_of_tendsto_of_tendsto (ht (a • x + b • y))
    (((ht x).const_mul a).add ((ht y).const_mul b))
    (Eventually.of_forall fun n => (torus_convex hd hg (N := n + 1) m).2
      (mem_univ x) (mem_univ y) ha hb hab)

private theorem torus_even {N : ℕ} [NeZero N] (m g h : ℝ) :
    torusPressure N m g (-h) = torusPressure N m g h := by
  have he (φ : TorusField N) : gibbsEnergy N m g (-φ) = gibbsEnergy N m g φ := by
    unfold gibbsEnergy torusGrad
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.neg_apply]
    have hs : (∑ k : Fin 4, (-φ (x + unitSite k) - -φ x) ^ 2) =
        ∑ k : Fin 4, (φ (x + unitSite k) - φ x) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    ring
  have he' (φ : TorusField N) :
      torusFieldEnergy N m g h (-φ) = torusFieldEnergy N m g (-h) φ := by
    simp only [torusFieldEnergy, he, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have hm : MeasurePreserving (fun φ : TorusField N => -φ) volume volume :=
    Measure.measurePreserving_neg _
  have hi := hm.integral_comp (Homeomorph.neg (TorusField N)).measurableEmbedding
    (fun φ => Real.exp (-torusFieldEnergy N m g h φ))
  have hz : torusPartition N m g (-h) = torusPartition N m g h := by
    simpa only [torusPartition, Function.comp_apply, he'] using hi
  simp only [torusPressure, hz]

/-- Spin flip makes the limiting pressure even. -/
public theorem limit_pressure_even (hp : PressureLimit.Stmt) {g : ℝ} (hg : 0 < g) (m h : ℝ) :
    pressure g m (-h) = pressure g m h :=
  tendsto_nhds_unique (hp g hg m (-h)).2.2.1
    ((hp g hg m h).2.2.1.congr fun n => (torus_even (N := n + 1) m g h).symm)

end Phi44.Proofs.Extremal
