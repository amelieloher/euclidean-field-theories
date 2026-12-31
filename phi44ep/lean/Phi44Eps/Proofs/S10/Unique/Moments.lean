module

public import Phi44Eps.Proofs.S10.Unique.Mean
public import Phi44Eps.Defs.S7.WeakRegion
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S9.ZeroSource.Proof

/-!
# All moments of `μ_{n,R}` are bounded for weak laws

Paper `paper/phi44eps.tex`, line 3536: each moment of the measures `μ_{n,N_k}` is bounded uniformly in `k`. Here they are bounded with a constant that may depend on `ε`, which is fixed in Proposition 10.1, from the moments in
Proposition 9.4 (`decayAtZeroSource`): in units of `R` the sum of `(1+diam/R)^k V_n` is at most `C_{n,k} g_R^{n-1} χ̄_R^{-2n}`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem cutMass_one_pos {ε : ℝ} (h1 : ε < 1) : 0 < cutMass ε 1 :=
  div_pos (Real.rpow_pos_of_pos one_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))

theorem IsLaw.scaledChi_pos (H : IsLaw ε g lam R) : 0 < scaledChi ε g lam R :=
  mul_pos (Real.rpow_pos_of_pos H.pos _) (shapeSeries ε g lam R H.flow H.pos H.chi).chi_pos

private theorem norm_scaled_le {n : ℕ} (hn : 1 ≤ n) (hR : 0 < R) (x : PinnedFamily Site (2 * n)) : ‖fun i => scaledSite R (x.1 i)‖ ≤ siteDiam x.1 / R := by
  have hd : 0 ≤ siteDiam x.1 := Metric.diam_nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h0 : x.1 ⟨0, by omega⟩ = 0 := x.2 _ rfl
  have h1 : ‖siteToSpace (x.1 i)‖ ≤ siteDiam x.1 := by
    have h2 := Metric.dist_le_diam_of_mem (Set.finite_range fun i => siteToSpace (x.1 i)).isBounded (Set.mem_range_self i) (Set.mem_range_self ⟨0, by omega⟩)
    beta_reduce at h2
    rw [h0, dist_eq_norm] at h2
    have h3 : siteToSpace 0 = 0 := by
      ext k
      simp [siteToSpace]
    rwa [h3, sub_zero] at h2
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)

/-- The moments of `μ_{n,R}` from those of the cumulants on the lattice. -/
private theorem lintegral_le (H : IsLaw ε g lam R) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {C : ℝ}
    (hs : Summable fun x : PinnedFamily Site (2 * n) => (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1)
    (hC : ∑' x : PinnedFamily Site (2 * n), (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1 ≤
      C * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂runningShape ε g lam R n ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ (n - 1) / scaledChi ε g lam R ^ (2 * n)) := by
  have hR := H.pos
  have hS := shapeSeries ε g lam R H.flow hR H.chi
  obtain ⟨hV, -⟩ := hS.shape n hn
  set A := R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n) with hA
  have hA0 : 0 ≤ A := div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hS.chi_pos.le _)
  have hd (x : PinnedFamily Site (2 * n)) : 0 ≤ siteDiam x.1 / R := div_nonneg Metric.diam_nonneg hR.le
  rw [lintegral_runningShape]
  calc _ ≤ ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (A * ((1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1)) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [shapeWeight_fin, ← hA, ← ENNReal.ofReal_mul (mul_nonneg hA0 (hV _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_scaled_le hn hR x) 1) k
        calc _ ≤ A * signedCumulant (cutLaw ε g lam R 0) x.1 * (1 + siteDiam x.1 / R) ^ k := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA0 (hV _))
          _ = _ := by ring
    _ = ENNReal.ofReal (A * ∑' x : PinnedFamily Site (2 * n), (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1) := by
        rw [← tsum_mul_left]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hA0 (mul_nonneg (pow_nonneg (by linarith [hd x]) _) (hV _))) (hs.mul_left A)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hC hA0).trans_eq ?_)
        have hc := hS.chi_pos.ne'
        have e : R ^ ((n : ℝ) * alphaExp ε - 3 * ((n : ℝ) - 1)) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)) * (R ^ (-alphaExp ε)) ^ (2 * n) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR, ← Real.rpow_add hR]
          refine Eq.trans ?_ (Real.rpow_zero R)
          congr 1
          push_cast
          ring
        have hr : (R ^ (-alphaExp ε)) ^ (2 * n) ≠ 0 := (pow_pos (Real.rpow_pos_of_pos hR _) _).ne'
        rw [hA, scaledChi, mul_pow, eq_div_iff (mul_ne_zero hr (pow_ne_zero _ hc))]
        calc _ = C * runningCoupling ε g lam R ^ (n - 1) * (R ^ ((n : ℝ) * alphaExp ε - 3 * ((n : ℝ) - 1)) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)) *
              (R ^ (-alphaExp ε)) ^ (2 * n)) * ((cutChi ε g lam R ^ (2 * n))⁻¹ * cutChi ε g lam R ^ (2 * n)) := by ring
          _ = _ := by rw [e, inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one, mul_one]

/-- A weak law at `R ≥ R_* ≥ 1` satisfies `IsLaw`, with `χ̄_R` between two positive numbers that depend only on `ε`. -/
theorem IsWeak.isLaw {K : StaticConstants} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hg : IsFerroParam g (-lam)) (hR : 1 ≤ R) (hK : K.δ ≤ 1 / 2) (h : IsWeak K ε g lam R) :
    IsLaw ε g lam R ∧ (2 * cutMass ε 1)⁻¹ ≤ scaledChi ε g lam R ∧ scaledChi ε g lam R ≤ 2 / cutMass ε 1 := by
  have hc := cutMass_one_pos (ε := ε) (by linarith)
  have hm := abs_le.1 h.mass
  rw [runningMass_eq_mul_scaledChi] at hm
  refine ⟨⟨⟨hε, hε1, hg⟩, hR, h.chi_lt_top⟩, ?_, ?_⟩
  · rw [mul_inv, inv_mul_le_iff₀ two_pos, inv_le_iff_one_le_mul₀ hc]
    linarith [hm.1]
  · rw [le_div_iff₀ hc]
    linarith [hm.2]

/-- **All moments of `μ_{n,R}` are bounded** for the weak laws and `R ≥ R_*`, for fixed `ε` (line 3536). -/
theorem exists_moments : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ n k : ℕ, 1 ≤ n → ∃ C : ℝ,
    ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
      ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂runningShape ε g lam R n ≤ ENNReal.ofReal C := by
  filter_upwards [decayAtZeroSource] with Cw ⟨_, _, _, Cnk, h⟩
  refine (h.and (forStaticConstants_bounds Cw one_half_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨ε₀, hε₀, h⟩, ⟨_, hδ⟩, ⟨hg0, _⟩, hK⟩ => ?_
  refine ⟨min ε₀ (1 / 10), by positivity, fun ε h0 hlt n k hn => ?_⟩
  obtain ⟨e1, e2⟩ := lt_min_iff.1 hlt
  refine ⟨|Cnk n k| * K.gw ^ (n - 1) * (2 * cutMass ε 1) ^ (2 * n), fun g lam R hg hR hw => ?_⟩
  have hwR := hw R ⟨hR, le_rfl⟩
  obtain ⟨H, hχ, -⟩ := IsWeak.isLaw h0.le e2.le hg (hK.trans hR) hδ hwR
  obtain ⟨hs, hC⟩ := (h ε h0.le e1 g lam hg R hR hw).2.2 n k hn
  have hc := (shapeSeries ε g lam R H.flow H.pos H.chi).coupling_pos
  have hm := cutMass_one_pos (ε := ε) (by linarith)
  refine (lintegral_le H hn k hs hC).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv, ← inv_pow]
  have h3 : (scaledChi ε g lam R)⁻¹ ≤ 2 * cutMass ε 1 := inv_le_of_inv_le₀ (by positivity) hχ
  have h4 : 0 ≤ (scaledChi ε g lam R)⁻¹ := inv_nonneg.2 H.scaledChi_pos.le
  have h5 := hwR.coupling
  have h6 := le_abs_self (Cnk n k)
  gcongr

end Phi44Eps.Proofs.FixedUnique
