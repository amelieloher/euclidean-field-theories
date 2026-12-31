module

public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
The potential estimate in Theorem D, Step 3 (paper line 4983). The spin
difference controls the square difference by Hölder's inequality. The
boundary term in (e.iterate) still vanishes after counting the sites.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.LocalApprox

/-- An (L^2) error of the coupled spins controls the (L^1) error of the
onsite potentials. The torus moment and the spin error bound the box moment. -/
public theorem potential_difference_L1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u v : Ω → ℝ}
    (hu : AEMeasurable u P) (hv : AEMeasurable v P) {m mb g : ℝ} (hg : 0 ≤ g)
    {B d : ℝ≥0∞} (hB : eLpNorm v 2 P ≤ B) (hd : eLpNorm (fun ω => u ω - v ω) 2 P ≤ d) :
    eLpNorm (fun ω => (mb + 3 * g * u ω ^ 2) - (m + 3 * g * v ω ^ 2)) 1 P ≤
      ENNReal.ofReal |mb - m| + ENNReal.ofReal (3 * g) * (d * (d + 2 * B)) := by
  let a (ω : Ω) := u ω - v ω
  let b (ω : Ω) := u ω + v ω
  have ha : AEMeasurable a P := hu.fun_sub hv
  have hb : AEMeasurable b P := hu.fun_add hv
  have hsum : eLpNorm b 2 P ≤ d + 2 * B := by
    have e : b = (fun ω => a ω + (2 : ℝ) * v ω) := by
      funext ω
      dsimp only [a, b]
      ring
    rw [e]
    refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
    have hscale : eLpNorm (fun ω => (2 : ℝ) * v ω) 2 P = 2 * eLpNorm v 2 P := by
      change eLpNorm ((2 : ℝ) • v) 2 P = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num)]
      norm_num
    rw [hscale]
    gcongr
  have hmul : eLpNorm (fun ω => a ω * b ω) 1 P ≤
      eLpNorm a 2 P * eLpNorm b 2 P := by
    change eLpNorm (a • b) 1 P ≤ _
    exact eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable hb.aestronglyMeasurable
  have hscale : eLpNorm (fun ω => (3 * g) * (a ω * b ω)) 1 P =
      ENNReal.ofReal (3 * g) * eLpNorm (fun ω => a ω * b ω) 1 P := by
    change eLpNorm ((3 * g) • (fun ω => a ω * b ω)) 1 P = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
  have he (ω : Ω) : mb + 3 * g * u ω ^ 2 - (m + 3 * g * v ω ^ 2) =
      mb - m + (3 * g) * (a ω * b ω) := by
    dsimp only [a, b]
    ring
  simp_rw [he]
  refine (eLpNorm_add_le (p := 1) le_rfl).trans ?_
  rw [hscale, eLpNorm_const (mb - m) (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ]
  simp only [ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]
  have hfinal : eLpNorm (fun ω => a ω * b ω) 1 P ≤ d * (d + 2 * B) :=
    hmul.trans (by gcongr)
  gcongr

/-- For an inner half-box, factorial spatial decay absorbs the number of
boundary sources appearing in (e.iterate). -/
public theorem box_volume_mul_boundary_decay :
    Tendsto (fun n : ℕ => ((box (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hcard (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
    rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [h]
  have hlim := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
    (r := 1 / 2) (by norm_num)).tendsto_atTop_zero.const_mul (5 ^ 4 : ℝ)
  rw [mul_zero] at hlim
  refine Tendsto.squeeze' tendsto_const_nhds hlim (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [hcard]
  push_cast
  rw [← mul_assoc (5 ^ 4 : ℝ), ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity)

end Phi44.Proofs.LocalApprox
