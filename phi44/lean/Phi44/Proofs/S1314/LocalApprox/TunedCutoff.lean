module

public import Phi44.Proofs.S1314.LocalApprox.CutoffComparison
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.P1.DynExist.PairEstimate
import Phi44.Proofs.P1.Walk.Geometry

/-!
Select the radius and then the torus depth in the finite-time estimate of
Theorem D, Step 3 (paper line 4985).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

private theorem abs_eventually_le {m : ℕ → ℝ} {a : ℝ} (hm : Tendsto m atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |m n| ≤ |a| + 1 := by
  filter_upwards [hm.abs.eventually_lt_const (lt_add_one |a|)] with n hn
  exact hn.le

private theorem expTail_eventually_le (T : ℝ) (hT : 0 ≤ T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 2 * expTail T n ≤ η := by
  have hh : Tendsto (fun n : ℕ => 2 * DynExist.expSeries16 T * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * DynExist.expSeries16 T)
  filter_upwards [hh.eventually_lt_const hη] with n hn
  calc
    _ ≤ 2 * ((1 / 2 : ℝ) ^ n * DynExist.expSeries16 T) :=
      mul_le_mul_of_nonneg_left (DynExist.expTail_le hT n) (by norm_num)
    _ = 2 * DynExist.expSeries16 T * (1 / 2 : ℝ) ^ n := by ring
    _ ≤ η := hn.le

/-- The box cutoff approximates the torus cutoff, with the box radius fixed
before the depth. The bound holds uniformly on the fixed time interval. -/
public theorem tuned_walk_cutoff_small (hwalk : WalkBounds.Stmt)
    {D : TunedSetup} (hb : 1 < D.b) {g : ℝ} (hg : 0 < g) (flow : TunedFlow D g)
    (hm : Tendsto flow.lam atTop (𝓝 (criticalMass g))) {B : ℝ} (hB : 0 ≤ B)
    (hmom : ∀ M, 1 ≤ M → ∀ y : TorusSite (D.side M),
      eLpNorm (fun a : TorusE (D.side M) => a y) 2
        (HelfferSjostrand.gibbs (torusPot (D.side M) (flow.lam M) g)) ≤ ENNReal.ofReal B)
    {H d : ℝ} (hH : 0 ≤ H) (hd : 0 < d) :
    ∃ ρ : ℕ, ∀ᶠ M in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ H →
      eLpNorm (fun a => torusWalkAverage (flow.lam M) g hg.le t a -
        boxWalkAverage ρ (criticalMass g) g hg.le
          ((Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w))
          (coupledBoxInitial a) t) 2
        (HelfferSjostrand.gibbs (torusPot (D.side M) (flow.lam M) g)) ≤ ENNReal.ofReal d := by
  let mb := criticalMass g
  let K := (Real.exp ((|mb| + 1) * H) + Real.exp (|mb| * H)) *
    Real.exp ((|mb| + 1 + |mb|) * H)
  let η := d ^ 2 / (K * (H + 1))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (expTail_eventually_le H hH hη)
  obtain ⟨n, hn, hpot⟩ := tuned_potential_error_small hm hg.le hB hH hη n₀
  let ρ := 2 * n
  refine ⟨ρ, ?_⟩
  have hside := tendsto_natCast_atTop_iff.mp (tendsto_tunedSide_atTop D hb)
  filter_upwards [hpot, abs_eventually_le hm, eventually_ge_atTop 1,
    hside.eventually (eventually_gt_atTop (2 * ρ + 2))] with M hpot hmass hM hL
  intro t ht
  have hk : n ≤ ρ := by dsimp only [ρ]; omega
  have hnorm := coupled_walk_error_L2 hwalk hL hk mb (flow.lam M) g hg t
    (B := ENNReal.ofReal η) ?_
  · have hmexp : Real.exp (|flow.lam M| * (t : ℝ)) ≤ Real.exp ((|mb| + 1) * H) :=
      Real.exp_le_exp.mpr (mul_le_mul hmass ht t.2 (by positivity))
    have hbexp : Real.exp (|mb| * (t : ℝ)) ≤ Real.exp (|mb| * H) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    have hexp : Real.exp ((|flow.lam M| + |mb|) * (t : ℝ)) ≤ Real.exp ((|mb| + 1 + |mb|) * H) :=
      Real.exp_le_exp.mpr (mul_le_mul (add_le_add_left hmass _) ht t.2 (by positivity))
    have htail : 2 * expTail t n ≤ η :=
      (mul_le_mul_of_nonneg_left (DynExist.expTail_mono t.2 ht n) (by norm_num)).trans (hn₀ n hn)
    have hconst : ENNReal.ofReal (Real.exp ((|mb| + 1) * H) + Real.exp (|mb| * H)) *
          (ENNReal.ofReal (Real.exp ((|mb| + 1 + |mb|) * H)) *
            (ENNReal.ofReal H * ENNReal.ofReal η + ENNReal.ofReal η)) = (ENNReal.ofReal d) ^ 2 := by
      rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_add (by positivity) hη.le,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow hd.le]
      congr 1
      have hh : H + 1 ≠ 0 := by positivity
      have he : H * η + η = (H + 1) * η := by ring
      calc
        _ = K * (H + 1) * η := by rw [he]; dsimp only [K]; ring
        _ = d ^ 2 := by dsimp only [η]; field_simp [hK.ne', hh]
    rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num), ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
    refine hnorm.trans ?_
    rw [← hconst]
    gcongr
  · intro s hs y hy
    have hy' := Walk.mem_box_of_dist_le (Finset.mem_filter.mp hy).2 (le_refl n)
    have h := coupled_potential_L1 hwalk (show 2 * ρ < D.side M by omega) hk hy'
      mb (flow.lam M) g hg (T := H) ⟨hs.1, hs.2.trans ht⟩ (hmom M hM)
    have hn' : ρ - n = n := by dsimp only [ρ]; omega
    dsimp only at hpot h
    rw [hn'] at h
    let Vf (p : TorusE (D.side M) × Wiener.WienerPath (TorusSite (D.side M))) :=
      flow.lam M + 3 * g * periodicTorusPath (flow.lam M) g hg.le p.1 p.2 s y ^ 2
    let Vb (p : TorusE (D.side M) × Wiener.WienerPath (TorusSite (D.side M))) :=
      mb + 3 * g * boxFlow ρ mb g hg.le (coupledBoxInitial p.1)
        (coupledBoxDriver (by omega : 2 * ρ < D.side M) p.2) s y ^ 2
    change eLpNorm (Vf - Vb) 1 _ ≤ _
    rw [eLpNorm_sub_comm]
    exact h.trans hpot.le

end Phi44.Proofs.LocalApprox
