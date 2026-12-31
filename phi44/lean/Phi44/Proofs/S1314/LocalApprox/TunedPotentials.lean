module

public import Phi44.Proofs.S1314.LocalApprox.Coupling
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.Exports
import Phi44.Proofs.S1314.LocalApprox.PotentialComparison
import Phi44.Proofs.S12.Metric.TunedMoments

/-!
For bounded times, the expected onsite potential difference on the inner box
vanishes by first taking large torus depth for the mass error, then using the
factorial boundary estimate. This is the potential comparison at line 4983.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

private theorem tuned_initial_spin_L2 {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {C : ℝ} {M : ℕ} (hm : SubGaussianMoments D.b D.Q M C (T.lam M) g M)
    (y : TorusSite (D.side M)) :
    eLpNorm (fun a : TorusE (D.side M) => a y) 2
      (HelfferSjostrand.gibbs (torusPot (D.side M) (T.lam M) g)) ≤
      ENNReal.ofReal (C * Real.sqrt 2) := by
  rw [gibbs_torusPot]
  rw [eLpNorm_map_measure (p := 2)
    (g := fun a : TorusE (D.side M) => a y)
    (PiLp.continuous_apply 2 _ y).measurable.aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  change eLpNorm (fun a : TorusField (D.side M) => a y) 2 (T.gibbs M) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2)
    (f := fun a : TorusField (D.side M) => a y) (by norm_num) (by norm_num)
    (measurable_pi_apply y).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  exact (hm 2 le_rfl).2 y

/-- Uniform second moments of the initial Euclidean Gibbs fields, from (S3). -/
public theorem tuned_initial_spin_moments (hF : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M → ∀ y : TorusSite (D.side M),
        eLpNorm (fun a : TorusE (D.side M) => a y) 2
          (HelfferSjostrand.gibbs (torusPot (D.side M) (T.lam M) g)) ≤ ENNReal.ofReal C := by
  unfold TunedSetup.Eventually at *
  have h := metric_tuned_site_moments hF
  unfold TunedSetup.Eventually at h
  filter_upwards [h] with κ h
  filter_upwards [h] with b h
  intro hb ho
  filter_upwards [h hb ho] with θ h
  intro Q hQ hr
  filter_upwards [h Q hQ hr] with Cbar h
  filter_upwards [h] with K' h
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  filter_upwards [h] with g h
  exact fun T M hM y => tuned_initial_spin_L2 T (h T M hM).2 y

/-- The error bound in the potential estimate can be made arbitrarily small
for an arbitrarily large inner box, uniformly for large torus depth. -/
public theorem tuned_potential_error_small {m : ℕ → ℝ} {mb g B H : ℝ}
    (hm : Tendsto m atTop (𝓝 mb)) (hg : 0 ≤ g) (hB : 0 ≤ B) (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ᶠ M in atTop,
      let d := ENNReal.ofReal (Real.exp ((|mb| + 16) * H)) * (box (2 * n)).card * ENNReal.ofReal H *
        ((ENNReal.ofReal |mb - m M| + 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) * ENNReal.ofReal B)
      ENNReal.ofReal |mb - m M| + ENNReal.ofReal (3 * g) * (d * (d + 2 * ENNReal.ofReal B)) <
        ENNReal.ofReal ε := by
  let c := Real.exp ((|mb| + 16) * H) * H * B
  let e (n : ℕ) := c * 8 * (((box (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using box_volume_mul_boundary_decay.const_mul (c * 8)
  let F (d : ℝ) := 3 * g * (d * (d + 2 * B))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hF0 : F 0 = 0 := by simp [F]
  have hL : Tendsto (fun n => F (e n)) atTop (𝓝 0) := hF0 ▸ (hF.tendsto 0).comp he
  obtain ⟨n, hn, hnε⟩ := ((eventually_ge_atTop n₀).and (hL.eventually_lt_const hε)).exists
  refine ⟨n, hn, ?_⟩
  let d (M : ℕ) := c * (box (2 * n)).card * (|mb - m M| + 8 * (1 / 2 : ℝ) ^ n)
  have hmass : Tendsto (fun M => |mb - m M|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := mb)).sub hm).abs
  have hd : Tendsto d atTop (𝓝 (e n)) := by
    have hh := (hmass.add_const (8 * (1 / 2 : ℝ) ^ n)).const_mul (c * (box (2 * n)).card)
    dsimp only [d, e]
    convert hh using 2
    ring
  have hLim : Tendsto (fun M => |mb - m M| + F (d M)) atTop (𝓝 (F (e n))) := by
    simpa only [zero_add, Function.comp_apply] using hmass.add ((hF.tendsto (e n)).comp hd)
  filter_upwards [hLim.eventually_lt_const hnε] with M hM
  have hnon : 0 ≤ d M := by dsimp only [d, c]; positivity
  have hD : ENNReal.ofReal (d M) =
      ENNReal.ofReal (Real.exp ((|mb| + 16) * H)) * (box (2 * n)).card * ENNReal.ofReal H *
        ((ENNReal.ofReal |mb - m M| + 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) * ENNReal.ofReal B) := by
    dsimp only [d, c]
    simp only [ENNReal.ofReal_mul (show 0 ≤ Real.exp ((|mb| + 16) * H) * H * B * (box (2 * n)).card by positivity),
      ENNReal.ofReal_mul (show 0 ≤ Real.exp ((|mb| + 16) * H) * H * B by positivity),
      ENNReal.ofReal_mul (show 0 ≤ Real.exp ((|mb| + 16) * H) * H by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (abs_nonneg _) (show 0 ≤ 8 * (1 / 2 : ℝ) ^ n by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num)]
    norm_num
    ring
  dsimp only
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal B = ENNReal.ofReal (2 * B) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← hD, htwo]
  rw [← ENNReal.ofReal_add hnon (by positivity), ← ENNReal.ofReal_mul hnon,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * g),
    ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hM

end Phi44.Proofs.LocalApprox
