module

public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.Fnd.Convex
import Phi44.Proofs.S7b.Adm.Mode
import Phi44.Proofs.S7b.Adm.Diagonal
import Phi44.Proofs.S7b.Adm.TestFields
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.OrderClosed

/-!
# Proposition 7.13: admissibility is preserved

Assemble the mode and the three intermediate statements. The cubic estimate
uses the geometric mean of the two entrywise bounds in Step 7, paper lines
1518–1532. The filters implement the choices in lines 1536–1538.
-/

open Filter
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

private theorem adm_preliminary_decay {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    {w : TorusField N} (ys : Fin 3 → TorusSite N) :
    env (4 * r) (fun z => √(w z)) ys ≤
      Real.exp (-r * admSeparation ys) * env r (fun z => √(w z)) ys := by
  unfold env
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hd := mul_le_mul_of_nonneg_left (adm_separation_le (ys := ys) z) hr
  have hsum : 0 ≤ ∑ i, torusDist z (ys i) := Finset.sum_nonneg fun _ _ => coercive_dist_nonneg _ _
  have := mul_nonneg hr hsum
  linarith only [hd, this]

private theorem adm_geometric_mean {X A B E a r d q : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hq : 0 < q) (hq₁ : q < 1) (hqbal : q * (a + 2 * r) = r)
    (hSharp : X ≤ A * Real.exp ((a + r) * d) * E)
    (hPre : X ≤ B * Real.exp (-r * d) * E) (hSmall : A ^ q * B ^ (1 - q) ≤ 1) :
    X ≤ E := by
  have he (v : ℝ) (hv : 0 ≤ v) : v ^ q * v ^ (1 - q) = v := by
    rw [← Real.rpow_add_of_nonneg hv hq.le (sub_nonneg.mpr hq₁.le), add_sub_cancel, Real.rpow_one]
  have hExp : ((a + r) * d) * q + (-r * d) * (1 - q) = 0 := by
    calc
      _ = (q * (a + 2 * r) - r) * d := by ring
      _ = 0 := by rw [hqbal, sub_self, zero_mul]
  calc
    X = X ^ q * X ^ (1 - q) := (he _ hX).symm
    _ ≤ (A * Real.exp ((a + r) * d) * E) ^ q * (B * Real.exp (-r * d) * E) ^ (1 - q) :=
      mul_le_mul (Real.rpow_le_rpow hX hSharp hq.le)
        (Real.rpow_le_rpow hX hPre (sub_nonneg.mpr hq₁.le))
        (Real.rpow_nonneg hX _) (Real.rpow_nonneg (by positivity) _)
    _ = (A ^ q * B ^ (1 - q)) * E := by
      rw [Real.mul_rpow (by positivity) hE, Real.mul_rpow (by positivity) hE,
        Real.mul_rpow hA (Real.exp_nonneg _), Real.mul_rpow hB (Real.exp_nonneg _),
        ← Real.exp_mul, ← Real.exp_mul]
      calc
        _ = (A ^ q * B ^ (1 - q)) *
            (Real.exp (((a + r) * d) * q) * Real.exp ((-r * d) * (1 - q))) *
            (E ^ q * E ^ (1 - q)) := by ring
        _ = _ := by rw [← Real.exp_add, hExp, Real.exp_zero, mul_one, he _ hE]
    _ ≤ E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hE

private theorem adm_eventually_small {q : ℝ} (hq : 0 < q) (A B : ℝ) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), (A * √σ) ^ q * B ^ (1 - q) ≤ 1 := by
  let f (σ : ℝ) := (A * √σ) ^ q * B ^ (1 - q)
  have hc : Continuous f :=
    ((Real.continuous_rpow_const hq.le).comp (Real.continuous_sqrt.const_mul A)).mul continuous_const
  have hf : f 0 = 0 := by
    simp only [f, Real.sqrt_zero, mul_zero, Real.zero_rpow hq.ne', zero_mul]
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hc.continuousWithinAt
    simpa only [hf] using hh
  filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with σ hσ
  exact (show f σ < 1 from hσ).le

/-- Admissibility renewal from the order bounds, regularity and mode hypotheses. -/
public theorem admissibilityPreserved_of
    (h1 : Phi44.AdmissibilityPreserved.OrdersTwoToFour.Stmt)
    (h2 : Phi44.AdmissibilityPreserved.OrderFive.Stmt)
    (h3 : Phi44.StepImage.Regular.Stmt)
    (h4 : Phi44.UniformlyConvex.minimizer.Stmt)
    (h5 : Phi44.BoundsAtEveryField.Stmt) : Phi44.AdmissibilityPreserved.Stmt := by
  classical
  obtain ⟨c, hc, h5⟩ := h5
  have hpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3, h5, hpos] with ϱ h1 h2 h3 h5 hϱ
  filter_upwards [h1, h2, h3, h5, hpos] with κ h1 h2 h3 h5 hκ
  filter_upwards [h1, h2, h3, h5, hpos] with δ h1 h2 h3 h5 hδ
  filter_upwards [h1, h2, h3, h5, eventually_ge_atTop (0 : ℝ)] with Λ h1 h2 h3 h5 hΛ
  let S := admSlowConstant ϱ
  have hS : 0 < S := admSlowConstant_pos hϱ
  let a := min (ϱ / 16) (√(κ / S) / 2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hs : 2 * a ≤ ϱ / 8 := by
    have hh := min_le_left (ϱ / 16) (√(κ / S) / 2)
    linarith only [hh]
  have hslow : admSlowConstant ϱ * (2 * a) ^ 2 ≤ κ := by
    have hh := min_le_right (ϱ / 16) (√(κ / S) / 2)
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * a by positivity)
      (show 2 * a ≤ √(κ / S) by linarith only [hh]) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    change S * (2 * a) ^ 2 ≤ κ
    exact (le_div_iff₀' hS).mp hsq
  have hrates : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioo 0 (a / 3) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [h1, h2, h3, h5, hrates] with ϱ' h1 h2 h3 h5 hϱ'
  obtain ⟨C, hC, h5⟩ := h5
  have hr' : 0 < ϱ' := hϱ'.1
  have har : 3 * ϱ' ≤ a := by linarith only [hϱ'.2]
  let q := ϱ' / (a + 2 * ϱ')
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := (div_lt_one (by positivity)).mpr (by linarith only [ha, hr'])
  have hqbal : q * (a + 2 * ϱ') = ϱ' := div_mul_cancel₀ _ (by positivity)
  let A := admProbeConstant a * (2 * √(convexExpMass ϱ' * Λ) * convexExpMass (ϱ / 2))
  have hA : 0 ≤ A := by
    have hp := adm_probeConstant_pos ha
    have hm := convexExpMass_pos (show 0 < ϱ / 2 by positivity)
    dsimp [A]
    positivity
  filter_upwards [h1, h2, h3, eventually_ge_atTop (3 : ℕ)] with b h1 h2 h3 hb
  -- Oddness is a premise of the bound used to obtain the mode.
  by_cases hbodd : Odd b
  · have : NeZero b := ⟨by omega⟩
    obtain ⟨Cb, hCb, h1⟩ := h1
    have h5 := h5 b hb hbodd
    filter_upwards [h1, h2, h3, h5] with θ h1 h2 h3 h5
    filter_upwards [h1, h2, h3, h5] with Λ' h1 h2 h3 h5
    have hσ₁ : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h1, h2, h3, h5, hσ₁, adm_eventually_small hq A (2 * Cb)] with σ h1 h2 h3 h5 hσ hSmall
    obtain ⟨_, _, _, hS1⟩ := h5
    have hthreshold : 0 < c * ((b : ℝ) ^ 2)⁻¹ / C := by
      have hb₀ : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
      positivity
    have hε₀ : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        z ∈ Set.Ioo 0 (min 1 (c * ((b : ℝ) ^ 2)⁻¹ / C)) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one hthreshold)
    filter_upwards [h1, h2, h3, hε₀] with ε₀ h1 h2 h3 hε₀
    intro _ _ N' _ hEven m ε ε' H hε hεrel hε' hstep hbase
    let K : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', σ, θ⟩
    let H' := rgStep b N' H
    obtain ⟨hDom, hReg⟩ := h3 hbodd N' hEven m ε H hε hstep
    have hεpos := hstep.1.1.1
    have hε'pos : 0 < ε' := (mul_pos (by norm_num) hεpos).trans_le hεrel
    have hε'₁ : ε' ≤ 1 := hε'.trans (hε₀.2.le.trans (min_le_left _ _))
    have hmode (x : TorusField N') : ∃! q, IsMode b H x q := by
      obtain ⟨ν, t, _, hbaseIn⟩ := hstep.2
      have he : C * ε ≤ c * ((b : ℝ) ^ 2)⁻¹ := by
        rw [mul_comm]
        exact (le_div_iff₀ hC).mp (hε.trans (hε₀.2.le.trans (min_le_right _ _)))
      exact adm_mode_exists h4 hstep.1.2.1.1 hc
        (hS1 N' hEven m ε H hstep.1 ν hbaseIn.1 t hbaseIn.2.1 ε hεpos.le hbaseIn.2.2.1 he) x
    have horders := h1 hbodd N' hEven m ε ε' H hε hεrel hε' hstep
    have hfifth := h2 hbodd N' hEven m ε ε' H hε hεrel hε' hstep
    have hlocal (x : TorusField N') :
        ∃ q v, IsMode b H x q ∧ IsWeight v ∧ AdmAtField K ε H q v := by
      obtain ⟨q, hqMode⟩ := (hmode x).exists
      obtain ⟨v, hv, hva⟩ := hstep.1.2.2.2 q
      exact ⟨q, v, hqMode, hv, hva⟩
    have hfields (x : TorusField N') : ∃ w, IsWeight w ∧
        CurvatureBounds (κ * δ) δ Λ ϱ (hessian H' x - hessian H' 0) w ∧
        ∀ f : TorusField N', iteratedFDeriv ℝ 4 H' x (fun _ => f) - iteratedFDeriv ℝ 4 H' 0 (fun _ => f) ≤
          σ * ε' ^ 2 * ∑ z, ∑ y, w z * Real.exp (-ϱ' * torusDist z y) * f y ^ 4 := by
      obtain ⟨q, v, hqMode, hv, hva⟩ := hlocal x
      obtain ⟨_, _, hw, hh, _, _, hquartic⟩ := horders x q v hqMode hv hva
      exact ⟨_, hw, hh, hquartic⟩
    obtain ⟨ν', t', hbaseOut⟩ := hbase
    have hrenew (x : TorusField N') (qMode v : TorusField (b * N'))
        (hqMode : IsMode b H x qMode) (hv : IsWeight v) (hva : AdmAtField K ε H qMode v) :
        CapacityAttained b ϱ δ (hessian H qMode - hessian H 0) v ∧
          IsWeight (modeWeight b ϱ δ H qMode v) ∧
          AdmAtField K ε' H' x (modeWeight b ϱ δ H qMode v) := by
      obtain ⟨_, hcap, hw, hcurv, hpre, hentry4, hquartic⟩ := horders x qMode v hqMode hv hva
      obtain ⟨_, _, hentry5⟩ := hfifth x qMode v hqMode hv hva
      refine ⟨hcap, hw, hcurv, ?_, hentry4, hquartic, hentry5⟩
      intro ys
      let w := modeWeight b ϱ δ H qMode v
      let E := env ϱ' (fun z => √(w z)) ys
      have hE : 0 ≤ E :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
      let D := 2 * √(convexExpMass ϱ' * Λ) * convexExpMass (ϱ / 2)
      have hD : 0 ≤ D := by
        have hm := convexExpMass_pos (show 0 < ϱ / 2 by positivity)
        dsimp [D]
        positivity
      have hdiag (f : TorusField N') (hf : AdmSlow (2 * a) f) := adm_diagonal_cubic hϱ hr' (by positivity) hs hδ.le hslow hΛ hσ.1 hσ.2.le
        hε'pos hReg.1 hbaseOut.2.2.2.1 hfields hw hcurv hf
      have hSharp := adm_entry_of_diagonal hReg.1 ha hr'.le har
        (show 0 ≤ D * √σ * ε' by positivity) hw hdiag ys
      have hSharp' : |derivEntry 3 H' x ys| ≤
          (A * √σ) * Real.exp ((a + ϱ') * admSeparation ys) * (ε' * E) := by
        refine hSharp.trans_eq ?_
        change admProbeConstant a * (D * √σ * ε') * _ * E = _
        dsimp only [A, D]
        ring
      have hpre' : |derivEntry 3 H' x ys| ≤
          (2 * Cb) * Real.exp (-ϱ' * admSeparation ys) * (ε' * E) := by
        have he : ε ≤ 2 * ε' := by linarith only [hεrel, hε'pos]
        calc
          _ ≤ (Cb * ε) * env (4 * ϱ') (fun z => √(w z)) ys := hpre ys
          _ ≤ (Cb * (2 * ε')) * (Real.exp (-ϱ' * admSeparation ys) * E) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he hCb.le) (adm_preliminary_decay hr'.le ys)
              (Finset.sum_nonneg fun z _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
              (by positivity)
          _ = _ := by ring
      exact adm_geometric_mean (abs_nonneg _) (by positivity) (by positivity) (by positivity)
        hq hq₁ hqbal hSharp' hpre' hSmall
    refine ⟨hDom, ⟨⟨hε'pos, hε'₁⟩, hReg, ⟨ν', t', hbaseOut⟩, ?_⟩,
      fun x => ⟨hmode x, hrenew x⟩⟩
    intro x
    obtain ⟨q, v, hqMode, hv, hva⟩ := hlocal x
    exact ⟨_, (hrenew x q v hqMode hv hva).2⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ _ hb' => (hbodd hb').elim

end Phi44.Proofs
