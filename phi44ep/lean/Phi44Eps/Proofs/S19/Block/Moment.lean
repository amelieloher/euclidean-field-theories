module

public import Phi44Eps.Statements.S19.BlockStatements
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S18A.HeatBath.Schur
import Phi44Eps.Proofs.S19.Block.First
import Phi44Eps.Proofs.S19.Block.Recursion
import Phi44Eps.Proofs.S19.Block.Step
import Phi44Eps.Proofs.S19.Block.Variance
import Phi44Eps.Proofs.S19.BlockBounds.Size
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.Size.Torus
import Phi44Eps.Statements.P1a.LateCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Second moment of the transported vector (Lemma 19.8)

Paper `paper/phi44eps.tex`, `l.upper.moment` (line 8548), proof lines 8557–8577. The recursion along the blocks is `BlockChain.recursion`. Here the constants are put together, the blocks are shown to satisfy the hypotheses of
Proposition 19.4, the first vector is treated (`E ‖v₀‖² ≤ C` by the second bound in e.src.size), and the product of the factors is bounded by the power of `R₀/R_g`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs

namespace BlockChain

open BlockVar

/-- `|u|²` is a measurable function of the source. -/
private theorem measurable_sqNorm_u {B : UpperBlock} (hg : 0 < B.g) (v : B.Fld) : Measurable fun h : B.Fld => sqNorm (B.u h v) := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := B.N) B.ε hg B.lam B.R
  have hi {F : B.Fld → ℝ} (hF : Continuous F) : Measurable fun h : B.Fld => ∫ φ, F φ ∂B.lawR h :=
    ((hF.measurable.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := Chain.fieldKernel B.N B.ε B.g B.lam B.R)).measurable
  have hG (x y : TorusSite B.N) : Measurable fun h : B.Fld => B.GR h x y := by
    have e : (fun h : B.Fld => B.GR h x y) = fun h => ∫ φ, φ x * φ y ∂B.lawR h - (∫ φ, φ x ∂B.lawR h) * ∫ φ, φ y ∂B.lawR h := funext fun h => by
      have hP : IsProbabilityMeasure (B.lawR h) := hK.isProbabilityMeasure h
      have hL (z : TorusSite B.N) : MemLp (fun φ : B.Fld => φ z) 2 (B.lawR h) := FieldCovariance.memLp_apply hg _ _ _ z
      exact covariance_eq_sub (hL x) (hL y)
    rw [e]
    exact (hi ((continuous_apply x).mul (continuous_apply y))).sub ((hi (continuous_apply x)).mul (hi (continuous_apply y)))
  have h1 (x : TorusSite B.N) : Measurable fun h : B.Fld => B.u h v x :=
    (Finset.measurable_fun_sum _ fun y _ => (hG x y).mul_const (v y)).const_mul B.dR
  exact Finset.measurable_fun_sum _ fun x _ => (h1 x).pow_const 2

/-- The number of blocks and the product of the factors (line 8576). -/
private theorem product_le {M : ℕ} {K ℓ L γ ε C₁ D Y C : ℝ} (hMK : M * K = ℓ) (hL : 0 < L) (hK : 1 / 32 * L ≤ K) (hγ : 0 ≤ γ) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hY : 0 ≤ Y) (hC : Y + 32 * C₁ * D ≤ C) :
    Y * (1 + γ * K * ε ^ 2 + C₁ * ε ^ 2 * D) ^ M ≤ C * Real.exp (ℓ * (γ * ε ^ 2 + C * ε ^ 2 / L)) := by
  have hK0 : 0 ≤ K := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hℓ : 0 ≤ ℓ := hMK ▸ mul_nonneg hM hK0
  have hCD : 0 ≤ C₁ * D := mul_nonneg hC₁ hD
  have h1 : (M : ℝ) ≤ 32 * ℓ / L := by
    rw [le_div_iff₀ hL, ← hMK]
    linarith [mul_le_mul_of_nonneg_left hK hM]
  have h2 : (1 + γ * K * ε ^ 2 + C₁ * ε ^ 2 * D) ^ M ≤ Real.exp (M * (γ * K * ε ^ 2 + C₁ * ε ^ 2 * D)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ M
    linarith [Real.add_one_le_exp (γ * K * ε ^ 2 + C₁ * ε ^ 2 * D)]
  have h3 : M * (γ * K * ε ^ 2 + C₁ * ε ^ 2 * D) ≤ ℓ * (γ * ε ^ 2 + C * ε ^ 2 / L) := by
    calc _ = ℓ * (γ * ε ^ 2) + M * (C₁ * D * ε ^ 2) := by rw [← hMK]; ring
      _ ≤ ℓ * (γ * ε ^ 2) + 32 * ℓ / L * (C₁ * D * ε ^ 2) := add_le_add_right (mul_le_mul_of_nonneg_right h1 (by positivity)) _
      _ = ℓ * (γ * ε ^ 2 + 32 * C₁ * D * ε ^ 2 / L) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)) hL.le) _) hℓ
          linarith
  exact mul_le_mul (by nlinarith) (h2.trans (Real.exp_le_exp.2 h3)) (by positivity) (by nlinarith)

/-- `E e^{-K} ≤ 1/2` and `K ≥ 1`, if `log(1/ε)` is large compared with `E`. -/
private theorem scale_large {ε K E : ℝ} (hE : 0 ≤ E) (h0 : 0 < ε) (hε : ε < Real.exp (-(32 * (1 + 2 * E)))) (hK : 1 / 32 * Real.log (1 / ε) ≤ K) :
    32 ≤ Real.log (1 / ε) ∧ 1 ≤ K ∧ E * Real.exp (-K) ≤ 1 / 2 := by
  have h1 : 32 * (1 + 2 * E) ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    linarith [(Real.log_lt_iff_lt_exp h0).2 hε]
  have h2 : 1 + 2 * E ≤ K := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 := Real.add_one_le_exp K
  have h4 : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 := Real.exp_pos (-K)
  nlinarith

/-- Every block of the chain satisfies the conditions of Section 19. -/
private theorem setting_block {X : UpperChain} {T : GoodTorusConstants} {Rstar : ℝ} (hRs : 1 ≤ Rstar) (hε : 0 < X.ε) (hε1 : X.ε ≤ 1) (hg : X.g < ⊤) (hRg : X.Rg = lateLength Rstar X.ε X.g)
    (hG : IsGoodUpTo T Rstar X.ε X.g X.lam X.N X.R₀) (hM : 1 ≤ X.M) (hK1 : 1 ≤ X.K) (hK2 : X.K ≤ 1 / 16 * Real.log (1 / X.ε)) {j : ℕ} (hj : j < X.M) : (X.block j).Setting T Rstar := by
  have h0 : 0 < X.R₀ := zero_lt_one.trans_le (hRs.trans hG.Rstar_le)
  have hK : 0 ≤ X.K := zero_le_one.trans hK1
  have h1 : Rstar ≤ X.Rg := hRg ▸ le_lateLength X.g (zero_le_one.trans hRs) hε hε1
  have h2 : X.Rg ≤ X.len (j + 1) := (X.len_last (by omega) h0 (zero_lt_one.trans_le (hRs.trans h1))).symm.trans_le (len_anti h0 hK hj)
  have h3 : X.len j ≤ X.R₀ := (len_anti h0 hK (Nat.zero_le j)).trans_eq (len_zero X)
  have h4 := len_pos h0 j
  exact
    { coupling_lt_top := hg
      good := hG.mono ((h1.trans h2).trans (len_anti h0 hK (Nat.le_succ j))) h3
      late := hRg ▸ h2
      pos := len_pos h0 (j + 1)
      lt := by
        change X.len (j + 1) < X.len j
        rw [len_succ]
        exact mul_lt_of_lt_one_right h4 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
      one_le := (block_K h0 j).symm ▸ hK1
      le_log := (block_K h0 j).symm ▸ hK2 }

end BlockChain

open BlockChain BlockVar

/-- **Lemma 19.8, Second moment of the transported vector** (`Phi44Eps.TransportedMoment.Stmt`, `l.upper.moment`). -/
theorem transportedMoment : Phi44Eps.TransportedMoment.Stmt := by
  filter_upwards [blockVariance, stepBds, blockBoundsSize] with Cw h1 h2 h3 T
  obtain ⟨C₁, hC₁, -, -, h1⟩ := h1 T
  obtain ⟨C₂, hC₂, -, -, h2⟩ := h2 T
  obtain ⟨C₃, hC₃, -, -, h3⟩ := h3 T
  obtain ⟨_, Cm, h4⟩ := observationSizeTorus T.C
  set C₄ := max (Cm 40) 1 with hC₄
  have hC₄0 : 0 < C₄ := lt_max_of_lt_right one_pos
  set E := 2 ^ 39 * C₃ * C₂ with hE
  have hE0 : 0 < E := by positivity
  set D := 2 * E + C₄ with hD
  have hD0 : 0 < D := by positivity
  set Y := 1 + C₂ * C₄ with hY
  have hY0 : 0 < Y := by positivity
  have hγ := gammaTwo_nonneg
  refine ⟨Y + 32 * C₁ * D, by positivity, 1, one_pos, (((h1.and h2).and h3).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_⟩
  rintro A - ⟨⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩, -, -, hA⟩
  refine ⟨min (min ε₁ ε₂) (min ε₃ (min (1 / 10) (Real.exp (-(32 * (1 + 2 * E)))))), ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 (lt_min (by norm_num) (Real.exp_pos _))),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ Rg R₀
  simp only [lt_min_iff] at hε
  obtain ⟨⟨l1, l2⟩, l3, l4, l5⟩ := hε
  choose f hf using h1 ε ⟨h0, l1⟩
  let lenOf (M j : ℕ) : ℝ := R₀ * Real.exp (-(j * ((M : ℝ)⁻¹ * Real.log (R₀ / Rg))))
  let m : ℕ := ⌈32 * Real.log (R₀ / Rg) / Real.log (1 / ε)⌉₊
  refine ⟨(range (m + 1)).sup fun M => (range M).sup fun j => f (lenOf M (j + 1)) (lenOf M j), ?_⟩
  rintro X rfl rfl rfl hn hg hRg hG hM hK1 hK2 J hJ Ω _ P φ H hch
  obtain ⟨hL, hK, hEK⟩ := scale_large hE0.le h0 l5 hK1
  have hε1 : X.ε ≤ 1 := by linarith
  have hP := hch.isProbabilityMeasure
  have hR₀1 : 1 ≤ X.R₀ := hA.trans hG.Rstar_le
  have hR₀ : 0 < X.R₀ := zero_lt_one.trans_le hR₀1
  have hRg0 : 0 < X.Rg := zero_lt_one.trans_le (hA.trans (hRg ▸ le_lateLength X.g (zero_le_one.trans hA) h0 hε1))
  have hMpos : (0 : ℝ) < X.M := Nat.cast_pos.2 hM
  have hMK : X.M * X.K = Real.log (X.R₀ / X.Rg) := by rw [UpperChain.K, mul_inv_cancel_left₀ hMpos.ne']
  have hMm : X.M ≤ m := by
    have a1 : (X.M : ℝ) ≤ 32 * Real.log (X.R₀ / X.Rg) / Real.log (1 / X.ε) := by
      rw [le_div_iff₀ (by linarith), ← hMK]
      linarith [mul_le_mul_of_nonneg_left hK1 hMpos.le]
    exact_mod_cast a1.trans (Nat.le_ceil _)
  have hset {j : ℕ} (hj : j < X.M) : (X.block j).Setting T A.Rstar := setting_block hA h0 hε1 hg hRg hG hM hK hK2 hj
  have hnj {j : ℕ} (hj : j < X.M) : f (X.len (j + 1)) (X.len j) ≤ X.N :=
    ((le_sup (f := fun j => f (lenOf X.M (j + 1)) (lenOf X.M j)) (mem_range.2 hj)).trans
      (le_sup (f := fun M => (range M).sup fun j => f (lenOf M (j + 1)) (lenOf M j)) (mem_range.2 (Nat.lt_succ_of_le hMm)))).trans hn
  have hstep {j : ℕ} (hj : j < X.M) : StepBds C₂ (X.block j) := h2 X.ε ⟨h0, l2⟩ (X.block j) rfl (hset hj)
  have hρ {j : ℕ} (hj : j < X.M) : (X.block j).ρ ≤ 1 / 2 := (scale_bounds (hset hj) (hstep hj).contractive h0).1
  have hα : 1 ≤ 20 * (3 - alphaExp X.ε) := by unfold alphaExp; linarith
  -- the first vector
  have hlen0 : X.len 0 = X.R₀ := len_zero X
  have hsize (x : TorusSite X.N) := ((h4 X.N X.ε X.g X.lam h0.le (by linarith) hG.ferroParam hG.criticalMass_lt (Fluctuations.hasBallMass_of_good ⟨h0.le, by linarith⟩ hG le_rfl)).2
    (X.len 0) (hlen0 ▸ hR₀1) (hlen0 ▸ hG.le_side) Ω P φ H hch).2 x 40 (by norm_num) |>.1
  have hz : sqNorm (zeroWave X.N) = 1 := IsingResponse.sqNorm_zeroWave
  have iw0 (x : TorusSite X.N) : Integrable (fun ω => (X.block 0).w (H (X.len 0) ω) x ^ 40 * zeroWave X.N x ^ 2) P := (hsize x).1.mul_const _
  have iw : Integrable (fun ω => (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N)) P := integrable_finsetSum _ fun x _ => iw0 x
  have hw0 : ∫ ω, (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N) ∂P ≤ C₄ := by
    have e : ∫ ω, (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N) ∂P = ∑ x, ∫ ω, (X.block 0).w (H (X.len 0) ω) x ^ 40 * zeroWave X.N x ^ 2 ∂P := integral_finsetSum _ fun x _ => iw0 x
    rw [e]
    calc _ ≤ ∑ x, C₄ * zeroWave X.N x ^ 2 := sum_le_sum fun x _ => by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right ((hsize x).2.trans (le_max_left _ _)) (sq_nonneg _)
      _ = C₄ * sqNorm (zeroWave X.N) := (mul_sum _ _ _).symm
      _ = C₄ := by rw [hz, mul_one]
  have hu (ω : Ω) : sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N)) ≤ C₂ * (X.block 0).normSq (H (X.len 0) ω) (zeroWave X.N) :=
    (hstep hM).u_le _ _ ((hJ 0 hM).2 _) (hρ hM) _
  have iu : Integrable (fun ω => sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N))) P := by
    refine (iw.const_mul C₂).mono' ((measurable_sqNorm_u (B := X.block 0) hG.ferroParam.1 (zeroWave X.N)).comp (hch.measurable_obs (X.len 0) ⟨len_pos hR₀ 0, le_top⟩)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
    exact hu ω
  have hu0 : 1 + ∫ ω, sqNorm ((X.block 0).u (H (X.len 0) ω) (zeroWave X.N)) ∂P ≤ Y := by
    refine add_le_add_right ((integral_mono iu (iw.const_mul C₂) hu).trans ?_) 1
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hw0 hC₂.le
  -- the recursion
  have hvar (j : ℕ) (hj : j < X.M) (h v : (X.block j).Fld) : ∫ k, sqNorm ((X.block j).u' (J j h) v k - (X.block j).u h v) ∂(X.block j).obs h ≤
      gammaTwo * X.K * X.ε ^ 2 * sqNorm ((X.block j).u h v) + C₁ * X.ε ^ 2 * (X.block j).normSq h v := by
    have a1 := (hf (X.len (j + 1)) (X.len j) (X.block j) rfl (hset hj) rfl rfl (hnj hj) h (J j h) ((hJ j hj).2 h) v).2
    rw [block_K hR₀ j] at a1
    exact a1
  have hwt (j : ℕ) (hj : j < X.M) (h v : (X.block j).Fld) : Integrable (nextSq (X.block j) (J j h) v) ((X.block j).obs h) ∧
      ∫ k, nextSq (X.block j) (J j h) v k ∂(X.block j).obs h ≤ E * sqNorm v + 1 / 2 * (X.block j).normSq h v := by
    obtain ⟨a1, a2⟩ := weight_next (B := X.block j) hC₃ hα (hstep hj) (h3 X.ε ⟨h0, l3⟩ (X.block j) rfl (hset hj) h) ((hJ j hj).2 h) v
    refine ⟨a1, a2.trans ?_⟩
    rw [block_K hR₀ j, mul_add, ← mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hEK (sum_nonneg fun x _ => mul_nonneg ((by decide : Even 40).pow_nonneg _) (sq_nonneg _))) _
  obtain ⟨⟨-, i2, -⟩, b1, -, b2⟩ := recursion hch hR₀ (by linarith) hJ (fun j hj => (hstep hj).contractive) (by positivity) (by positivity) hE0.le (by rw [hD]; linarith : 2 * E ≤ D) hvar hwt iu iw hz.le
    (hw0.trans (by rw [hD]; linarith)) hu0 X.M le_rfl
  refine ⟨i2, (b1.trans b2).trans ?_⟩
  rw [Real.rpow_def_of_pos (div_pos hR₀ hRg0)]
  exact product_le hMK (by linarith) hK1 hγ hC₁.le hD0.le hY0.le le_rfl

end Phi44Eps.Proofs
