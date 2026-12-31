module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Flux.Sums
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S18A.Block.CondMean
import Phi44Eps.Proofs.S18A.Block.CutBlock
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Gradient
import Phi44Eps.Proofs.S18A.Block.Means
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The energy of the conditional mean of the slow part

Paper `paper/phi44eps.tex`, lines 7651–7668 (Step 2 of the proof of Proposition 18.1). Let `u(h) = E_{r,h}[U_v]` for the slow part `U_v` of `X_v` under `E_R` at a rate `κ ≤ θ`. On the event `ς_{r,0}(h_r) ≤ 2l` the energy of
`u` is bounded by the cost at the length `r` (sites `|x| ≤ L`) and by first moments (sites `|x| > L`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ A Rmax r R κ : ℝ} {M : ObsModel}

namespace ObsInputs

variable (I : ObsInputs c₁ A M Rmax) (hc : 0 < c₁) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : A * R ≤ Rmax)

include I hc hr hrR hR

/-- The first moments of `K_r^{1/2} ∂E_{r,h_r}[U_v]` decay at the length `R` (line 7662). -/
private theorem first_moment (hκ : 0 < κ) (hκθ : κ ≤ M.θ) :
    (∀ x, ∀ᵐ k ∂M.obsLaw r (.ofReal R) 0, 0 ≤ (M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k) x) ∧
    (∀ x, Integrable (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k) x) (M.obsLaw r (.ofReal R) 0)) ∧
    ∀ x, ∫ k, (M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k) x ∂M.obsLaw r (.ofReal R) 0 ≤ A ^ 2 * R ^ (M.α - 3) * Real.exp (-(2 * c₁ * (torusNorm x / R))) := by
  have hs := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hRm := I.R_le hR0.le hR
  have hv (y : TorusSite M.N) : 0 ≤ farWave M.N R y ∧ farWave M.N R y ≤ A * R ^ (-3 : ℝ) * Real.exp (-(4 * c₁ * torusNorm y / R)) := by
    have h1 := I.heat R (by linarith) hRm y
    rwa [smoothMatrix, Matrix.circulant_apply, sub_zero] at h1
  obtain ⟨k, ⟨hk0, hk⟩, H⟩ := I.first R r hr hrR.le hRm
  obtain ⟨h1, h2, h3⟩ := H κ hκ hκθ (farWave M.N R) fun y => (hv y).1
  refine ⟨fun x => h1.mono fun k hk => hk x, h2, fun x => (h3 x).trans ?_⟩
  have e : R ^ (M.α - 3) = R ^ M.α * R ^ (-3 : ℝ) := by rw [← Real.rpow_add hR0, sub_eq_add_neg]
  have h4 (y : TorusSite M.N) : k (x - y) * farWave M.N R y ≤ (A * R ^ (-3 : ℝ) * Real.exp (-(2 * c₁ * (torusNorm x / R)))) * (k (x - y) * Real.exp (2 * c₁ * torusNorm (x - y) / R)) := by
    have a1 : torusNorm x ≤ torusNorm (x - y) + torusNorm y := by
      have := FiniteSet.torusNorm_add_le (x - y) y
      rwa [sub_add_cancel] at this
    have a2 : Real.exp (-(4 * c₁ * torusNorm y / R)) ≤ Real.exp (-(2 * c₁ * (torusNorm x / R))) * Real.exp (2 * c₁ * torusNorm (x - y) / R) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have a3 : torusNorm x / R ≤ torusNorm (x - y) / R + torusNorm y / R := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right a1 hR0.le
      have a4 : 0 ≤ torusNorm y / R := div_nonneg (FiniteSet.torusNorm_nonneg y) hR0.le
      rw [mul_div_assoc, mul_div_assoc]
      nlinarith
    calc _ ≤ k (x - y) * (A * R ^ (-3 : ℝ) * Real.exp (-(4 * c₁ * torusNorm y / R))) := mul_le_mul_of_nonneg_left (hv y).2 (hk0 _)
      _ ≤ k (x - y) * (A * R ^ (-3 : ℝ) * (Real.exp (-(2 * c₁ * (torusNorm x / R))) * Real.exp (2 * c₁ * torusNorm (x - y) / R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 (by positivity)) (hk0 _)
      _ = _ := by ring
  have h5 : ∑ y, k (x - y) * Real.exp (2 * c₁ * torusNorm (x - y) / R) ≤ A * R ^ M.α :=
    ((Equiv.subLeft x).sum_comp fun z => k z * Real.exp (2 * c₁ * torusNorm z / R)).trans_le hk
  calc (Matrix.circulant k *ᵥ farWave M.N R) x = ∑ y, k (x - y) * farWave M.N R y := by simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    _ ≤ ∑ y, (A * R ^ (-3 : ℝ) * Real.exp (-(2 * c₁ * (torusNorm x / R)))) * (k (x - y) * Real.exp (2 * c₁ * torusNorm (x - y) / R)) := Finset.sum_le_sum fun y _ => h4 y
    _ ≤ (A * R ^ (-3 : ℝ) * Real.exp (-(2 * c₁ * (torusNorm x / R)))) * (A * R ^ M.α) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by rw [e]; ring

omit hc

/-- The fourth moments of `K_r^{1/2} ∂E_{r,h_r}[U_v]` (line 7663). -/
private theorem fourth_moment (hκ : 0 < κ) (x : TorusSite M.N) :
    Integrable (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k) x ^ 4) (M.obsLaw r (.ofReal R) 0) ∧
    ∫ k, (M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k) x ^ 4 ∂M.obsLaw r (.ofReal R) 0 ≤ (A ^ 5 * r ^ (M.α - 3) * farVar M R) ^ 2 := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hsr : M.s₀ < r := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hRm := I.R_le hR0.le hR
  have hR4 : 4 * M.s₀ ≤ R := hr.trans hrR.le
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  obtain ⟨hU4, i4, m4⟩ := I.four_slow hR4 hR hκ
  obtain ⟨U, hU⟩ : ∃ U, U = M.slow (.ofReal R) 0 κ (farWave M.N R) := ⟨_, rfl⟩
  rw [← hU] at hU4 i4 m4 ⊢
  have hUm : Measurable U := hU ▸ (Lp.stronglyMeasurable (M.slowPair (.ofReal R) 0 κ (farWave M.N R)).fst).measurable
  have hU2 : MemLp U 2 (M.etaLaw (.ofReal R) 0) := hU4.mono_exponent (by norm_num)
  have hG := memLp_smoothGrad hM hsr hrR hU4 x
  have e4 : (fun η => (U η ^ 2) ^ 2) = fun η => U η ^ 4 := funext fun η => by ring
  have hUs : MemLp (fun η => U η ^ 2) 2 (M.etaLaw (.ofReal R) 0) := (memLp_two_iff_integrable_sq (hUm.pow_const 2).aestronglyMeasurable).2 (by rwa [e4])
  obtain ⟨g1, g2, -⟩ := condMean_moments hM hsr hrR hUs
  rw [e4] at g2
  have hb (k : M.Fld) : (M.smooth r *ᵥ M.meanGrad (.ofReal r) U k) x ^ 4 ≤ (A * r ^ (M.α - 3)) ^ 2 * (∫ η, U η ^ 2 ∂M.etaLaw (.ofReal r) k) ^ 2 := by
    have hP' := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal r) k
    have b0 := NoiseLayer.memLp_of_finer hM hsr hrR hU2 k
    have b1 := MeanDeriv.memLp_comp_snd b0
    have b2 := I.site r k (by linarith) (hrR.le.trans hRm) (fun p => U p.2) b1 x
    rw [((meanDerivative M hM r k hsr).2.1 U b0).2.2.1] at b2
    have b3 : Var[fun p : M.Fld × M.Fld => U p.2; M.fieldEtaLaw (.ofReal r) k] ≤ ∫ η, U η ^ 2 ∂M.etaLaw (.ofReal r) k := by
      refine (variance_le_expectation_sq b1.aestronglyMeasurable).trans_eq ?_
      rw [← MeanDeriv.map_snd_fieldEtaLaw, integral_map measurable_snd.aemeasurable (hUm.pow_const 2).aestronglyMeasurable]
      rfl
    have b4 : 0 ≤ A * r ^ (M.α - 3) := by positivity
    have b5 := b2.trans (mul_le_mul_of_nonneg_left b3 b4)
    calc _ = ((M.smooth r *ᵥ M.meanGrad (.ofReal r) U k) x ^ 2) ^ 2 := by ring
      _ ≤ (A * r ^ (M.α - 3) * ∫ η, U η ^ 2 ∂M.etaLaw (.ofReal r) k) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) b5 2
      _ = _ := mul_pow _ _ _
  have hi : Integrable (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) U k) x ^ 4) (M.obsLaw r (.ofReal R) 0) := by
    refine (g1.integrable_sq.const_mul ((A * r ^ (M.α - 3)) ^ 2)).mono' (hG.aestronglyMeasurable.pow 4) (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb k
  refine ⟨hi, (integral_mono hi (g1.integrable_sq.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ (A * r ^ (M.α - 3)) ^ 2 * (A ^ 8 * farVar M R ^ 2) := mul_le_mul_of_nonneg_left (g2.trans m4) (sq_nonneg _)
    _ = _ := by ring

end ObsInputs

/-- **The energy of `u = E_{r,·}[U_v]` where the observation is not large** (lines 7653–7668). -/
theorem exists_slow_energy (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hA1 : 1 ≤ A) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (M : ObsModel) (Rmax r R κ l L Nr : ℝ), ObsInputs c₁ A M Rmax → 4 * M.s₀ ≤ r → r < R → A * R ≤ Rmax → 0 < κ → κ ≤ M.θ →
    0 < l → 0 ≤ Nr → M.cost r ≤ .ofReal Nr → ∃ (u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)),
      InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V ∧ (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, u k = ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) ∧
      ∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V k).ofLp)) k ∂blockObsLaw M.N M.ε M.g M.lam r R ≤
        D * (√(Real.log (Real.exp 1 + L / r)) * l * Nr * r ^ M.α * M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) +
          Real.exp (-(c₁ * L / (2 * R))) * (R / r) ^ 3 * farVar M R) := by
  obtain ⟨D, hD, hDs⟩ := FluxBounds.exists_sum_weight_le 0 (show 0 < c₁ / 2 by positivity) (show c₁ / 2 ≤ 1 by linarith)
  have hA : 0 < A := one_pos.trans_le hA1
  refine ⟨2 * A + 2 * A ^ 7 * D, ?_, fun M Rmax r R κ l L Nr I hr hrR hR hκ hκθ hl hNr0 hNr => ?_⟩
  · have : 0 ≤ 2 * A ^ 7 * D := by positivity
    linarith
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hsr : M.s₀ < r := by linarith
  have hR4 : 4 * M.s₀ ≤ R := hr.trans hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hsr.trans hrR) (0 : M.Fld)
  obtain ⟨hV, -⟩ := I.wave_size hR4 hR
  obtain ⟨hU4, -, -⟩ := I.four_slow hR4 hR hκ
  obtain ⟨u, W, h1, h2, h3⟩ := exists_condMean hM hsr hrR hU4
  refine ⟨u, W, h1, h2, ?_⟩
  have hG := memLp_smoothGrad hM hsr hrR hU4
  have hgrad := ObsForm.slow_hasGradient hM hb hκ (farWave M.N R)
  have hnear := near_le hM hr hrR hNr0 hNr hl (L := L) hU4 hgrad
  obtain ⟨f1, f2, f3⟩ := I.first_moment hc hr hrR hR hκ hκθ
  have f4 := I.fourth_moment hr hrR hR hκ
  have hrα := Real.rpow_pos_of_pos hr0 (M.α - 3)
  have hfar := far_le (L := L) hc (by positivity) (show 0 < A ^ 5 * r ^ (M.α - 3) * farVar M R by positivity) hR0 f1 f2 f3 (fun x => (f4 x).1) (fun x => (f4 x).2) (fun x => (hG x).integrable_sq)
    ((Finset.sum_le_sum fun x _ => by simp).trans (hDs M.N R 0 (by linarith [I.two_le])))
  obtain ⟨G, hGe⟩ : ∃ G : M.Fld → M.Fld, G = fun k => M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k := ⟨_, rfl⟩
  have eG (k : M.Fld) : M.smooth r *ᵥ M.meanGrad (.ofReal r) (M.slow (.ofReal R) 0 κ (farWave M.N R)) k = G k := by rw [hGe]
  simp only [eG] at hG hnear hfar
  obtain ⟨E, hE⟩ : ∃ E, E = M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) := ⟨_, rfl⟩
  rw [← hE] at hnear ⊢
  have hE0 : 0 ≤ E := hE ▸ CostDual.energy_nonneg hM hb _
  have hm : MeasurableSet {k : M.Fld | M.size r 0 k ≤ 2 * l} := measurableSet_le (sizeMeasurableSites M r 0) measurable_const
  have hrα' := Real.rpow_nonneg hr0.le (-M.α)
  -- the energy is at most the sum of the two parts
  have j1 : Integrable ({k | M.size r 0 k ≤ 2 * l}.indicator fun k => ∑ x with torusNorm x ≤ L, G k x ^ 2) (M.obsLaw r (.ofReal R) 0) := (integrable_finsetSum _ fun x _ => (hG x).integrable_sq).indicator hm
  have j2 : Integrable (fun k => ∑ x with L < torusNorm x, G k x ^ 2) (M.obsLaw r (.ofReal R) 0) := integrable_finsetSum _ fun x _ => (hG x).integrable_sq
  have key : ∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (W k).ofLp)) k ∂blockObsLaw M.N M.ε M.g M.lam r R ≤
      A * r ^ (-M.α) * (∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => ∑ x with torusNorm x ≤ L, G k x ^ 2) k ∂M.obsLaw r (.ofReal R) 0 + ∑ x with L < torusNorm x, ∫ k, G k x ^ 2 ∂M.obsLaw r (.ofReal R) 0) := by
    rw [← integral_finsetSum _ fun x _ => (hG x).integrable_sq, ← integral_add j1 j2, ← integral_const_mul]
    refine integral_mono_ae ((integrable_form (memLp_coord W) (memLp_coord W) _).indicator hm) ((j1.add j2).const_mul _) ?_
    filter_upwards [h3] with k hk
    have a1 : 0 ≤ ∑ x with L < torusNorm x, G k x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hk' : M.size r 0 k ≤ 2 * l
    · rw [Set.indicator_of_mem (by exact hk'), Set.indicator_of_mem (by exact hk')]
      refine (I.form_le hr0 hrR _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
      rw [hk, eG, sqNorm, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun x : TorusSite M.N => torusNorm x ≤ L]
      simp only [not_le]
    · rw [Set.indicator_of_notMem (by exact hk'), Set.indicator_of_notMem (by exact hk'), zero_add]
      positivity
  -- the constants
  have hB : √(A ^ 5 * r ^ (M.α - 3) * farVar M R) ≤ A ^ 3 * r ^ (M.α - 3) := by
    have a1 : farVar M R ≤ A * r ^ (M.α - 3) := by
      refine ((I.sizes r R hr hrR.le hR).2.2.2.2.1).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
      exact Real.rpow_le_rpow_of_nonpos hr0 hrR.le (by linarith [(GoodRate.alpha_mem hM).2])
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ A ^ 5 * r ^ (M.α - 3) * (A * r ^ (M.α - 3)) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have hRV : A ^ 2 * R ^ (M.α - 3) ≤ A ^ 3 * farVar M R := by
    calc _ ≤ A ^ 2 * (A * farVar M R) := mul_le_mul_of_nonneg_left (I.sizes r R hr hrR.le hR).2.2.2.1 (by positivity)
      _ = _ := by ring
  have hS : √(A ^ 5 * r ^ (M.α - 3) * farVar M R) * (A ^ 2 * R ^ (M.α - 3)) + A ^ 5 * r ^ (M.α - 3) * farVar M R ≤ 2 * A ^ 6 * r ^ (M.α - 3) * farVar M R := by
    have a1 := mul_le_mul hB hRV (by positivity) (by positivity)
    have a2 : A ^ 5 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ r ^ (M.α - 3) * farVar M R by positivity)
    linarith
  have hx := Real.exp_pos (-(c₁ * L / (2 * R)))
  have hfar' := hfar.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS hx.le) (by positivity))
  have e1 : r ^ (-M.α) * r ^ (2 * M.α) = r ^ M.α := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have e2 : r ^ (-M.α) * r ^ (M.α - 3) * R ^ 3 = (R / r) ^ 3 := by
    rw [← Real.rpow_add hr0, show -M.α + (M.α - 3) = -((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hr0.le, Real.rpow_natCast, div_pow]
    field_simp
  refine key.trans ((mul_le_mul_of_nonneg_left (add_le_add hnear hfar') (by positivity)).trans ?_)
  obtain ⟨S, hSe⟩ : ∃ S, S = √(Real.log (Real.exp 1 + L / r)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hSe ▸ Real.sqrt_nonneg _
  rw [← hSe]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(c₁ * L / (2 * R))) := ⟨_, rfl⟩
  rw [← hX] at hx ⊢
  have e3 : A * r ^ (-M.α) * (S * (2 * l) * (Nr * (r ^ (2 * M.α) * E)) + 2 * A ^ 6 * r ^ (M.α - 3) * farVar M R * X * (D * R ^ 3)) =
      2 * A * (S * l * Nr * r ^ M.α * E) + 2 * A ^ 7 * D * (X * (R / r) ^ 3 * farVar M R) := by
    rw [← e1, ← e2]
    ring
  rw [e3]
  have p1 : 0 ≤ S * l * Nr * r ^ M.α * E := by positivity
  have p2 : 0 ≤ X * (R / r) ^ 3 * farVar M R := by positivity
  have p3 : 0 ≤ 2 * A ^ 7 * D := by positivity
  nlinarith [mul_nonneg p3 p1, mul_nonneg hA.le p2]

end Phi44Eps.Proofs.BlockCostProof
