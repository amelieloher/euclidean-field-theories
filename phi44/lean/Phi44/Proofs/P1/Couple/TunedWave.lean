module

public import Phi44.Proofs.P1.Couple.TunedDescent
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Proofs.P1.Couple.TorusStationary
import Phi44.Proofs.P1.Couple.ComplexCarry
import Phi44.Proofs.P1.Couple.SpinLinkData

/-! The depth-uniform tuned-torus wave estimate, paper lines 3338–3348. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Filter
open scoped ENNReal Topology

/-- After taking the common parameters of the tuned-flow and reference
bounds, the wave budget is uniform in the small coupling and in the depth. -/
public theorem coupling_tuned_torus_wave (hOne : OneLink.Stmt) (hChain : LevelLawChain.Stmt)
    (hTune : TunedMass.Stmt) (hExports : FlowExports.Stmt) (hBounds : BoundsAtEveryField.Stmt)
    (hRef : GaussianReference.Stmt) (hPlane : GaussianReference.planeWave.Stmt)
    (hAlias : GaussianReference.alias.Stmt) (hIR : InfraredBound.Stmt) :
    TunedSetup.Eventually fun D => 3 ≤ D.b ∧ Even D.Q ∧
      ∃ U > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
        let N := D.side M
        let C := covariance_secondMoments (T.gibbs M)
        ∃ P : Measure (TorusField N × TorusField N), IsProbabilityMeasure P ∧
          P.map Prod.fst = T.gibbs M ∧ P.map Prod.snd = centredGaussian C ∧ C.PosDef ∧
          (∀ x, MemLp (fun φ => φ x) 2 (T.gibbs M)) ∧
          (∀ a, P.map (couplingTorusShift a) = P) ∧
          ∀ j : TorusSite N,
            let ρ := (Real.sqrt (omegaSymbol (torusMomentum j) + ((D.b : ℝ) ^ M)⁻¹ ^ 2))⁻¹
            (∫⁻ z, ENNReal.ofReal (‖wave j (z.1 - z.2)‖ ^ 2) ∂P) ≤
              ENNReal.ofReal (U * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2) := by
  have hRefCopy := hRef
  obtain ⟨c, hc, _, _, hRefData⟩ := hRefCopy
  have hC := coupling_tuned_curvature hTune hBounds
  have hEx := coupling_tuned_exports hExports
  unfold TunedSetup.Eventually at *
  filter_upwards [hC, hEx] with κ hC hEx
  filter_upwards [hC, hEx] with b hC hEx
  intro hb₀ ho
  let : NeZero b := ⟨hb₀.ne'⟩
  filter_upwards [hC hb₀ ho, hEx hb₀ ho] with θ hC hEx
  intro Q hQ₀ hRatio
  let : NeZero Q := ⟨hQ₀.ne'⟩
  filter_upwards [hC Q hQ₀ hRatio, hEx Q hQ₀ hRatio] with Cbar hC hEx
  filter_upwards [hC, hEx] with K' hC hEx
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb₀, hQ₀⟩
  obtain ⟨hb, hQ, hθ, c₀, hc₀, _, _, E, _, K, hK, hCurv⟩ := hC
  obtain ⟨C, hC, hEx⟩ := hEx
  have hθ₀ : 0 < θ := hRatio.1
  let d := min (min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹) (c * θ)
  have hd : 0 < d :=
    lt_min (mul_pos (lt_min hc (by norm_num)) (by positivity)) (mul_pos hc hθ₀)
  let σ := max (48 : ℝ)⁻¹ (d / 2)⁻¹
  have hσ : 0 < σ := (by norm_num : (0 : ℝ) < (48 : ℝ)⁻¹).trans_le (le_max_left _ _)
  have hσb : ((min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹) / 2)⁻¹ ≤ σ :=
    (inv_anti₀ (half_pos hd) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))).trans
      (le_max_right _ _)
  have hσt : ((c * θ) / 2)⁻¹ ≤ σ :=
    (inv_anti₀ (half_pos hd) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))).trans
      (le_max_right _ _)
  let J := max K 1
  have hJ : 0 < J := hK.trans_le (le_max_left _ _)
  let A := 1 + σ * (5 * C)
  have hA : 0 < A := by dsimp only [A]; positivity
  let R : ℝ := 2 * b + 5
  let B := 8 * ((A * 100) * (2 * b) ^ 2) * J * R * (1 + Real.log (2 + R) + Real.log b)
  have hB : 0 < B := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast hb₀)
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hlog' := Real.log_nonneg (show (1 : ℝ) ≤ 2 + R by linarith)
    dsimp only [B, R]
    positivity
  refine ⟨hb, hQ, 2 * B ^ 2, by positivity, ?_⟩
  let a := Real.sqrt (d / (2 * C))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < min 1 (min (1 / K) (a / K)) := lt_min (by norm_num)
    (lt_min (by positivity) (div_pos ha hK))
  filter_upwards [hCurv, hEx, Ioc_mem_nhdsGT hh] with g hCurv hEx hg
  have hg₁ : g ≤ 1 := hg.2.trans (min_le_left _ _)
  have hgK : K * g ≤ 1 := by
    have h := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp h
  have hgA : K * g ≤ a := by
    have h := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp h
  intro T M hM
  have hExpM := hEx T M hM
  have hSmall (m : ℕ) (hm : m ≤ M) : T.coup M m ≤ K * g := by
    have h := (hCurv T M hM m hm).2.2.2.2.1
    refine h.trans ?_
    have hInv : 0 < g⁻¹ := inv_pos.mpr hg.1
    exact (div_le_div_of_nonneg_left hK.le hInv (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans_eq
      (by rw [div_eq_mul_inv, inv_inv])
  have hPos (m : ℕ) (hm : m ≤ M) : 0 < T.coup M m := (hCurv T M hM m hm).2.2.2.1
  have hRefM (m : ℕ) (hm : m ≤ M) :
      let N := D.levSide M m
      let t := schedAt D.b M D.θ m
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) _ ℝ)))
        (refCov D.b m N (T.nu M m) t)⁻¹ := by
    obtain ⟨_, hν, ht, _⟩ := hCurv T M hM m hm
    exact ((hRefData b hb ho).1 (D.levSide M m) (hQ.mul_right _) m _ hν _
      ⟨ht.1, ht.2.trans hθ⟩).2.2.2.1
  have hBM (m : ℕ) (hm : m ≤ M) : CouplingLevelBounds T M m C σ := by
    obtain ⟨hR, hν, ht, hγ, _, hH⟩ := hCurv T M hM m hm
    have hErr : C * (T.coup M m) ^ 2 ≤ d / 2 := by
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hγ.le ((hSmall m hm).trans hgA) 2) hC.le
      have he : a ^ 2 = d / (2 * C) := Real.sq_sqrt (by positivity)
      rw [he] at hh
      convert hh using 1
      field_simp
    exact coupling_tuned_level_bounds hChain hRef hPlane hAlias hb ho hQ hθ hg.1 T hC.le hExpM
      hc hRefM m hm hc₀.le hR hν ht ⟨hγ.le, (hSmall m hm).trans hgK⟩
      (fun φ => (hH φ).1) hErr σ hσb hσt
  obtain ⟨P, hp, hPμ, hPG, hPc⟩ := coupling_tuned_torus_directional hOne hChain hg.1 T hC.le hExpM
    σ hσ (le_max_left _ _) hBM hPos
  have hC₀ := (coupling_tuned_spin_score hChain hg.1 T hC.le hExpM).1
  obtain ⟨P', hp', hPμ', hPG', hSta, hWave⟩ := coupling_stationary_torus_average (T.lam M) g P
    hPμ hPG hC₀.posSemidef
  refine ⟨P', hp', hPμ', hPG', hC₀, (covariance_subGaussian_L2 hExpM.moments).2, hSta, fun j => ?_⟩
  refine (hWave j).trans_le (coupling_wave_cost_of_carry hChain hPlane hIR hg.1 hg₁ hb ho hQ
    hExpM.moments P hA hJ (T.coup M) ?_ ?_ j)
  · intro i hi
    refine ⟨(hPos i hi).le, (hCurv T M hM i hi).2.2.2.2.1.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_left _ _)
      (add_nonneg (inv_nonneg.mpr hg.1.le) (Nat.cast_nonneg _))
  · intro v
    refine (hPc v).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) hA.le))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hg.1.le (le_max_right _ _))
      (Real.sqrt_nonneg _)

end Phi44.Proofs
