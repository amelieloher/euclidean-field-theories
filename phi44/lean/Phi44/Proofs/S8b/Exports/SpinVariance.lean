module

public import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S8b.Exports.Scale
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scale selection and the lower bound on the spin variance, paper lines 2658–2664. -/

namespace Phi44.Proofs

open scoped ENNReal

private theorem cast_momNorm {N L : ℕ} [NeZero N] [NeZero L]
    (e : N = L) (p : TorusSite N) : momNorm (siteCast e p) = momNorm p := by
  subst L
  rfl

private theorem cast_spin_variance {N L : ℕ} [NeZero N] [NeZero L] (e : N = L)
    (p : TorusSite N) (mass g : ℝ) :
    (sqNorm (torusGibbs L mass g) (wave (siteCast e p))).toReal =
      (sqNorm (torusGibbs N mass g) (wave p)).toReal := by
  subst L
  rfl

/-- Once the retained levels have the inverse variance upper bound of
Step 3, the longest suitable scale gives the spin bound of Step 5. -/
public theorem exports_spin_variance_lower (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g θ A ε η : ℝ}
    (hg : 0 < g) (hQ : Even Q) (hA : 0 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsmall : A * (2 * ε ^ 2 + η ^ 2) ≤ 1 / 5)
    (s : Stop b θ M) (hMom : SubGaussianMoments b Q M C mass g s.n)
    (hBare : ∀ p : TorusSite (levelSide Q b M 0),
      ((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ ≤ A)
    (hRetained : ∀ j ≤ s.n, ∀ q : TorusSite (levelSide Q b M j),
      let W := (sqNorm (levelLaw b Q M mass g j) (wave q)).toReal
      0 < W ∧ W⁻¹ ≤ A * (omegaSymbol (torusMomentum q) + s.sched j + η ^ 2)) :
    let c := min 1 (4 / Real.pi ^ 2)
    let K := max (A / (c * ε ^ 2)) ((c * min (θ / (b : ℝ) ^ 2) (ε ^ 2 / (b : ℝ) ^ 2))⁻¹)
    ∀ p : TorusSite (levelSide Q b M 0),
      ((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ ≤
        K * (omegaSymbol (torusMomentum p) + s.sched 0) := by
  intro c K p
  let t := s.sched 0
  let ω := omegaSymbol (torusMomentum p)
  let V := (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
  let d := min (θ / (b : ℝ) ^ 2) (ε ^ 2 / (b : ℝ) ^ 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hd : 0 < d := lt_min (div_pos s.theta_pos (sq_pos_of_pos hb)) (by positivity)
  have ht := s.sched_pos 0
  have hω : c * (momNorm p ^ 2 + t) ≤ ω + t :=
    calc
      _ = c * momNorm p ^ 2 + c * t := mul_add _ _ _
      _ ≤ ω + t :=
        add_le_add ((mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) _) (sq_nonneg _)).trans
          (exports_omega_bounds p).1) (mul_le_of_le_one_left ht.le hc₁)
  have hω₀ : 0 ≤ ω + t := (mul_nonneg hc.le (add_nonneg (sq_nonneg _) ht.le)).trans hω
  have hfar (h : ε ^ 2 ≤ momNorm p ^ 2 + t) : V⁻¹ ≤ K * (ω + t) := by
    have hh := (mul_le_mul_of_nonneg_left h hc.le).trans hω
    have hpos : 0 < c * ε ^ 2 := by positivity
    calc
      _ ≤ A := hBare p
      _ = (A / (c * ε ^ 2)) * (c * ε ^ 2) := (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ (A / (c * ε ^ 2)) * (ω + t) := mul_le_mul_of_nonneg_left hh (div_nonneg hA hpos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hω₀
  by_cases hpε : momNorm p ≤ ε
  · by_cases htε : t ≤ ε ^ 2
    · obtain ⟨j, hj, hjp, hjt, hscale⟩ := exports_select_wave_level s hε hpε htε
      let N := levelSide Q b M j
      let e := covariance_levelSide_split b Q M j (hj.trans s.n_le)
      let p' : TorusSite (b ^ j * N) := siteCast e p
      let q : TorusSite N := foldMomentum p'
      let W := (sqNorm (levelLaw b Q M mass g j) (wave q)).toReal
      have hp' : momNorm p' = momNorm p := cast_momNorm e p
      have hfold := exports_fold_momNorm_le p'
      rw [hp', Nat.cast_pow] at hfold
      have hq : momNorm q ≤ ε := hfold.trans hjp
      have hωq : omegaSymbol (torusMomentum q) ≤ ε ^ 2 :=
        (exports_omega_bounds q).2.1.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2)
      have hRet := hRetained j hj q
      have hW : W⁻¹ ≤ 1 / 5 := hRet.2.trans ((mul_le_mul_of_nonneg_left
        (by linarith only [hωq, hjt]) hA).trans hsmall)
      have hW₀ : 0 < W := hRet.1
      have hW₅ : 5 ≤ W := by
        have hW' := mul_le_mul_of_nonneg_right hW hW₀.le
        rw [inv_mul_cancel₀ hW₀.ne'] at hW'
        linarith only [hW']
      have hsmall' : (b : ℝ) ^ j * momNorm p' < Real.pi := by
        rw [hp']
        exact hjp.trans_lt (hε₁.trans_lt (by linarith only [Real.pi_gt_three]))
      have hCV := exports_wave_central_variance_bound hChain hp hIR hg s.odd_b s.three_le_b hQ hj
        (hj.trans s.n_le) hMom p' hsmall'
      have hV' : (sqNorm (torusGibbs (b ^ j * N) mass g) (wave p')).toReal = V :=
        cast_spin_variance e p mass g
      rw [hV'] at hCV
      have hs : 0 < ((b : ℝ) ^ j) ^ 2 := by positivity
      have hV : ((b : ℝ) ^ j) ^ 2 ≤ V := by
        apply (le_of_mul_le_mul_left ?_ (inv_pos.mpr hs))
        rw [inv_mul_cancel₀ hs.ne', ← inv_pow]
        linarith only [hCV, hW₅]
      have hscale' : c * d ≤ ((b : ℝ) ^ j) ^ 2 * (ω + t) := by
        have hmin : d ≤ min s.θ' (ε ^ 2 / (b : ℝ) ^ 2) := min_le_min s.lower le_rfl
        calc
          _ ≤ c * (((b : ℝ) ^ j) ^ 2 * (momNorm p ^ 2 + t)) :=
            mul_le_mul_of_nonneg_left (hmin.trans hscale) hc.le
          _ = ((b : ℝ) ^ j) ^ 2 * (c * (momNorm p ^ 2 + t)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hω hs.le
      calc
        V⁻¹ ≤ (((b : ℝ) ^ j) ^ 2)⁻¹ := inv_anti₀ hs hV
        _ ≤ (c * d)⁻¹ * (ω + t) := by
          have hcd : 0 < c * d := mul_pos hc hd
          calc
            _ = (c * d)⁻¹ * ((c * d) / ((b : ℝ) ^ j) ^ 2) := by
              rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hcd.ne', one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr (by simpa only [mul_comm (ω + t)] using hscale')) (inv_nonneg.mpr hcd.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hω₀
    · exact hfar ((le_of_not_ge htε).trans (le_add_of_nonneg_left (sq_nonneg _)))
  · have hh := pow_le_pow_left₀ hε.le (le_of_not_ge hpε) 2
    exact hfar (hh.trans (le_add_of_nonneg_right ht.le))

end Phi44.Proofs
