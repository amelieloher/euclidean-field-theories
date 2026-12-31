module

public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S9.TunedTori
public import Phi44.Proofs.S1011.Block.ReferenceSum
public import Phi44.Proofs.S1011.Block.Moments
public import Phi44.Proofs.S1011.Block.Discrepancy
import Phi44.Proofs.S1011.Cov.DepthLimit

/-! # Taking the depth limit at fixed block level

These estimates use the local convergence of the spin laws at the two
depths, as in line 3779, and retain the reference normalization in line
3795 until the lattice sum is compared with the continuum integral.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44.Proofs

open BlockCells

/-- The infinite-volume block cumulant `s_m` of line 3773. -/
@[expose] public def criticalBlockCumulant (D : TunedSetup) (g : ℝ) (m : ℕ) : ℝ :=
  cum4 (criticalLaw g) (blockAverage D.b m)

/-- The cumulant of the spin block on a tuned torus, read as a periodic lattice law. -/
@[expose] public def tunedBlockCumulant {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M m : ℕ) : ℝ :=
  cum4 (torusLaw (D.side M) (T.gibbs M)) (blockAverage D.b m)

private theorem depth_mass_identity {D : TunedSetup} {M m : ℕ} (hm : m ≤ M) :
    (D.levSide M m : ℝ) ^ 2 * schedAt D.b M D.θ m = D.θ * (D.Q : ℝ) ^ 2 := by
  have hb : (D.b : ℝ) ≠ 0 := (Nat.cast_pos.mpr D.b_pos).ne'
  have hz : (m : ℤ) - M = -(↑(M - m) : ℤ) := by omega
  rw [schedAt, TunedSetup.levSide, levelSide, Nat.cast_mul, Nat.cast_pow, hz, mul_neg,
    zpow_neg, show (2 * (↑(M - m) : ℤ)) = ↑(2 * (M - m) : ℕ) by norm_num,
    zpow_natCast, Nat.mul_comm, pow_mul]
  field_simp [pow_ne_zero _ hb]

/-- At fixed level the Gaussian quartic normalization converges to the lattice sum. -/
public theorem blockTuned_reference_tendsto (hRef : GaussianReference.Stmt) (hG : LatticeGreen.asymptotics.Stmt)
    {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (hb : 3 ≤ D.b) (ho : Odd D.b)
    (hQ : IsDepthRatio D.b D.θ D.Q) (hθ : D.θ ≤ 1) (m : ℕ)
    (hν : 0 < T.critNu m) (hνM : ∀ᶠ M in atTop, T.nu M m ∈ Icc (1 / 2 : ℝ) 2) :
    Tendsto (fun M => latticeBlockIntegral D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m))
      atTop (𝓝 ((T.critNu m)⁻¹ ^ 4 * ∑' x, blockGreenProfile (D.b ^ m) x ^ 4)) := by
  refine blockReferenceSum_tendsto hRef hG hb ho m (covariance_levelSide_tendsto (by omega) m)
    hν (T.tendsto_nu m) (covariance_schedAt_tendsto (by omega) m) ?_
  filter_upwards [hνM, eventually_ge_atTop (max 1 m)] with M hν' hM
  have hm : m ≤ M := (le_max_right _ _).trans hM
  have hM' : 1 ≤ M := (le_max_left _ _).trans hM
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM'
  have hc := hr m hm (T.lam M) (Set.mem_singleton _)
  have he : Even (D.levSide M m) := hQ.2.2.1.mul_right _
  refine ⟨he, hν', ⟨hc.1.1.1, hc.1.1.2.trans hθ⟩, ?_⟩
  rw [mul_comm, depth_mass_identity hm]
  have hh := (div_le_iff₀ hQ.1).mp hQ.2.2.2
  rw [mul_comm] at hh
  have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast (show 1 ≤ D.b by omega)
  exact (one_le_pow₀ hb').trans hh

/-- The diagonal Wick estimates give the finite-volume cumulant bound. -/
public theorem blockTuned_level_cum4_abs {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M m : ℕ) (C : ℝ)
    (hp : IsProbabilityMeasure (T.law M m))
    (h2 : Integrable (fun φ => φ 0 ^ 2) (T.law M m)) (h4 : Integrable (fun φ => φ 0 ^ 4) (T.law M m))
    (hW : ∀ d : ℕ, (d = 2 ∨ d = 4) → ∀ xs : Fin d → TorusSite (D.levSide M m),
        Integrable (wickProduct (refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)) d xs) (T.law M m) ∧
        |∫ φ, wickProduct (refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)) d xs φ ∂T.law M m| ≤
          C * T.coup M m) :
    |cum4 (T.law M m) (fun φ => φ 0)| ≤ C * T.coup M m + 3 * (C * T.coup M m) ^ 2 := by
  let V := refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)
  have w2 := (hW 2 (Or.inl rfl) (fun _ => 0)).2
  have w4 := (hW 4 (Or.inr rfl) (fun _ => 0)).2
  have hWick (φ : TorusField (D.levSide M m)) :
      wickProduct V 4 (fun _ => 0) φ =
        φ 0 ^ 4 - 6 * V 0 0 * φ 0 ^ 2 + 3 * V 0 0 ^ 2 := by
    simp [wickProduct, Fin.tail, Fin.removeNth]
    ring
  change |∫ φ, wickProduct V 2 (fun _ => 0) φ ∂T.law M m| ≤ _ at w2
  change |∫ φ, wickProduct V 4 (fun _ => 0) φ ∂T.law M m| ≤ _ at w4
  have hw2 (φ : TorusField (D.levSide M m)) :
      wickProduct V 2 (fun _ => 0) φ = φ 0 ^ 2 - V 0 0 := by
    simpa only [pow_two] using wickProduct_two V (fun _ => 0) φ
  simp_rw [hw2] at w2
  simp_rw [hWick] at w4
  exact block_cum4_abs_of_wick (T.law M m) (fun φ => φ 0) (V 0 0) _ h4 h2 w4 w2

/-- Pass the finite-torus comparison and Wick bounds to the critical block. -/
public theorem blockTuned_critical_abs {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (m : ℕ)
    (Cw Cb : ℝ)
    (hS : Tendsto (fun M => tunedBlockCumulant T M m) atTop (𝓝 (criticalBlockCumulant D g m)))
    (hcmp : ∀ᶠ M in atTop,
      |cum4 (T.law M m) (fun φ => φ 0) - tunedBlockCumulant T M m| ≤ Cb / (D.b : ℝ) ^ m)
    (hw : ∀ᶠ M in atTop, |cum4 (T.law M m) (fun φ => φ 0)| ≤
      Cw * T.coup M m + 3 * (Cw * T.coup M m) ^ 2) :
    |criticalBlockCumulant D g m| ≤ Cw * T.critG m + 3 * (Cw * T.critG m) ^ 2 + Cb / (D.b : ℝ) ^ m := by
  have ht := (T.tendsto_coup m).const_mul Cw
  have hlim := (ht.add ((ht.pow 2).const_mul 3)).add_const (Cb / (D.b : ℝ) ^ m)
  apply le_of_tendsto_of_tendsto hS.abs hlim
  filter_upwards [hcmp, hw] with M hM hW
  have he := abs_sub_le (tunedBlockCumulant T M m) (cum4 (T.law M m) (fun φ => φ 0)) 0
  rw [sub_zero, sub_zero, abs_sub_comm (tunedBlockCumulant T M m)] at he
  exact he.trans ((add_le_add hM hW).trans_eq (add_comm _ _))

/-- The consecutive-level comparison after taking the two depths to infinity. -/
public theorem blockTuned_consecutive_limit {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (m : ℕ)
    (C c Cb : ℝ)
    (hS : ∀ j, Tendsto (fun M => tunedBlockCumulant T M j) atTop (𝓝 (criticalBlockCumulant D g j)))
    (hcmp : ∀ j, ∀ᶠ M in atTop,
      |cum4 (T.law M j) (fun φ => φ 0) - tunedBlockCumulant T M j| ≤ Cb / (D.b : ℝ) ^ j)
    (hI : Tendsto (fun M => latticeBlockIntegral D.b (m + 1) (D.levSide M (m + 1))
      (T.nu M (m + 1)) (schedAt D.b M D.θ (m + 1))) atTop
      (𝓝 ((T.critNu (m + 1))⁻¹ ^ 4 * ∑' x, blockGreenProfile (D.b ^ (m + 1)) x ^ 4)))
    (hC : ∀ᶠ M in atTop,
      |cum4 (T.law M (m + 1)) (fun φ => φ 0) -
        cum4 (T.law (M - 1) m) (fun φ => φ 0) +
        6 * twoToriQ T M (m + 1) *
          latticeBlockIntegral D.b (m + 1) (D.levSide M (m + 1))
            (T.nu M (m + 1)) (schedAt D.b M D.θ (m + 1))| ≤
        C * (T.coup M (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1))) :
    |criticalBlockCumulant D g (m + 1) - criticalBlockCumulant D g m +
      6 * (T.critNu (m + 1) ^ 2 * T.critG (m + 1) - T.critNu m ^ 2 * T.critG m) *
        ((T.critNu (m + 1))⁻¹ ^ 4 * ∑' x, blockGreenProfile (D.b ^ (m + 1)) x ^ 4)| ≤
      C * (T.critG (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1)) +
        (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m) := by
  have hdepth := tendsto_sub_atTop_nat 1
  have hq : Tendsto (fun M => twoToriQ T M (m + 1)) atTop
      (𝓝 (T.critNu (m + 1) ^ 2 * T.critG (m + 1) - T.critNu m ^ 2 * T.critG m)) := by
    simpa only [twoToriQ, primeNu, primeG, Nat.add_sub_cancel, Function.comp_apply] using
      (((T.tendsto_nu (m + 1)).pow 2).mul (T.tendsto_coup (m + 1))).sub
        ((((T.tendsto_nu m).comp hdepth).pow 2).mul ((T.tendsto_coup m).comp hdepth))
  have hl := (((hS (m + 1)).sub ((hS m).comp hdepth)).add ((hq.const_mul 6).mul hI)).abs
  have hr := ((((T.tendsto_coup (m + 1)).pow 3).add_const (D.ell (m + 1) ^ (-c))).add_const
    ((1 / 2 : ℝ) ^ (m + 1))).const_mul C |>.add_const
      (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hC, hcmp (m + 1), hdepth.eventually (hcmp m)] with M hM hA hB
  let u := cum4 (T.law M (m + 1)) (fun φ => φ 0)
  let v := cum4 (T.law (M - 1) m) (fun φ => φ 0)
  let a := tunedBlockCumulant T M (m + 1)
  let b := tunedBlockCumulant T (M - 1) m
  let z := 6 * twoToriQ T M (m + 1) *
    latticeBlockIntegral D.b (m + 1) (D.levSide M (m + 1)) (T.nu M (m + 1)) (schedAt D.b M D.θ (m + 1))
  change |a - b + z| ≤ _
  rw [show a - b + z = (u - v + z) + ((a - u) + (v - b)) by ring]
  refine (abs_add_le _ _).trans (add_le_add hM ((abs_add_le _ _).trans ?_))
  rw [abs_sub_comm a u]
  exact add_le_add hA hB

end Phi44.Proofs
