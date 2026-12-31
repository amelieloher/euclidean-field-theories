module

public import SigmaModel.Proofs.Pred.HeatKernel.Ellipticity
public import SigmaModel.Proofs.Pred.HeatKernel.Tilt
public import SigmaModel.Proofs.Pred.HeatKernel.Differences
public import SigmaModel.Proofs.Obs.FreeStep.Taylor

/-!
# CutHeatKernel, P2:L2423

The heat kernel representation of the shifted Fourier estimate. The
quadratic shift error and up to two Gaussian-weighted differences have
constants uniform over the reference form class.
-/

public section

namespace SigmaModel.CutHeat

open Bg FreeStep Complex MeasureTheory Set

private theorem norm_diffFactors {b d s : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : Fin 2 → ℝ) (hv : ∀ i, |v i| ≤ s)
    (ds : List (Fin 2)) :
    ‖diffFactors ds (shifted v u)‖ * Real.exp (-b*d*energy u)^ds.length ≤
      ((Real.exp 1 + 2) * (2 * Real.pi * (1 + b⁻¹) + 1) *
        ((Real.sqrt d)⁻¹ + s))^ds.length := by
  let W := Real.exp (-b*d*energy u)
  let C := (Real.exp 1 + 2) * (2 * Real.pi * (1 + b⁻¹) + 1) *
    ((Real.sqrt d)⁻¹ + s)
  change _ * W^ds.length ≤ C^ds.length
  induction ds with
  | nil => simp [diffFactors]
  | cons i ds ih =>
    have hi : ‖factor (shifted v u) i‖ * W ≤ C := by
      calc
        _ ≤ (Real.exp 1 + 2) * ((2 * Real.pi * |u i| + s) * W) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (factor_bound u v hs hs' hv i) (by positivity)
        _ ≤ (Real.exp 1 + 2) * ((2 * Real.pi * (1 + b⁻¹) + 1) *
            ((Real.sqrt d)⁻¹ + s)) :=
          mul_le_mul_of_nonneg_left (gaussian_linear hb hd hs u i) (by positivity)
        _ = C := by dsimp [C]; ring
    simp only [diffFactors, List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    change ‖factor (shifted v u) i‖ * ‖diffFactors ds (shifted v u)‖ *
      (W^ds.length * W) ≤ C^ds.length * C
    rw [show ∀ (a b w k : ℝ), a*b*(k*w) = (b*k)*(a*w) by intros; ring]
    exact mul_le_mul ih hi (by positivity) (by positivity)

private theorem real_symbol_lower {c : ℝ} (hc : 0 < c)
    {κ : Lattice → ℝ} (hell : ∀ p, c * latticeSymbol p ≤ formSymbol κ p)
    (u : Fin 2 → ℝ) (hu : u ∈ unitMomentumCube) :
    16 * c * energy u ≤ formSymbol κ (momentum u) := by
  have hq (i : Fin 2) : |momentum u i| ≤ Real.pi := by
    rw [momentum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    have h : |u i| ≤ 1/2 := by
      apply abs_le.mpr
      constructor
      · convert hu.1 i using 1; norm_num
      · exact hu.2 i
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  refine le_trans ?_ (hell _)
  have h := mul_le_mul_of_nonneg_left (latticeSymbol_ge_square (momentum u) hq) hc.le
  refine le_trans ?_ h
  apply le_of_eq
  simp only [energy, momentum, Fin.sum_univ_two]
  field_simp
  ring

private theorem signed_shift (x : Lattice) {s : ℝ} (hs : 0 ≤ s) :
    ∃ v : Fin 2 → ℝ, (∀ i, |v i| ≤ s) ∧
      ∑ i, v i * (x i : ℝ) = -s * stepNorm x := by
  let v (i : Fin 2) := if 0 ≤ x i then -s else s
  refine ⟨v, fun i => ?_, ?_⟩
  · by_cases hi : 0 ≤ x i <;> simp [v, hi, abs_of_nonneg hs]
  · rw [← size_eq_stepNorm, latticeSize, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ x i
    · simp [v, hi, abs_of_nonneg (show 0 ≤ (x i : ℝ) by exact_mod_cast hi)]
    · simp [v, hi, abs_of_nonpos (show (x i : ℝ) ≤ 0 by exact_mod_cast le_of_not_ge hi)]

private theorem heat_integrand_bound {a M c : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hc : 0 < c)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x) (hκ : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ))
    (hsum : ∀ p ∈ momentumStrip a, Summable fun x => ‖(κ x : ℂ) * latticeWave p x‖)
    (hell : ∀ p, c * latticeSymbol p ≤ formSymbol κ p)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hs₂ : s ≤ a/4)
    (ds : List (Fin 2)) (hd : ds.length ≤ 2) (x : Lattice)
    (v : Fin 2 → ℝ) (hv : ∀ i, |v i| ≤ s)
    (hshift : ∑ i, v i * (x i : ℝ) = -s * stepNorm x)
    (u : Fin 2 → ℝ) (hu : u ∈ unitMomentumCube) :
    let b := 4*c
    let D := (Real.exp 1 + 2) * (2 * Real.pi * (1 + b⁻¹) + 1)
    let H := 2 * M / (a/2)^2
    ‖Complex.exp (-(t : ℂ) * waveSymbol κ (shifted v u)) *
      diffFactors ds (shifted v u) * latticeWave (-shifted v u) x‖ ≤
      Real.exp (-s*stepNorm x + H*t*s^2 + 4*b) *
        (D * ((Real.sqrt (1+t))⁻¹ + s))^ds.length *
          Real.exp (-b*(1+t)*energy u) := by
  intro b D H
  let W := Real.exp (-b*(1+t)*energy u)
  have hb : 0 < b := by dsimp [b]; positivity
  have hE : 0 ≤ energy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEt := energy_cube_le u hu
  have htilt := tilted_re_lower ha hM he hf hsum (momentum u) v hs hs₂ hv
  rw [waveSymbol_real he hκ, ofReal_re] at htilt
  have hreal := real_symbol_lower hc hell u hu
  have hre : 4*b*energy u - H*s^2 ≤ (waveSymbol κ (shifted v u)).re := by
    change _ ≤ (waveSymbol κ (shifted v u)).re at htilt
    dsimp [b,H]
    linarith
  have hN : (ds.length : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_succ hd
  have hExp : ‖Complex.exp (-(t : ℂ) * waveSymbol κ (shifted v u))‖ ≤
      Real.exp (H*t*s^2 + 4*b) * W^(ds.length+1) := by
    rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero]
    have h₁ := mul_le_mul_of_nonneg_left hre ht
    have h₂ : b*(1+t)*energy u*((ds.length : ℝ)+1) ≤ 4*b*(1+t)*energy u := by
      have h := mul_le_mul_of_nonneg_left (show (ds.length : ℝ)+1 ≤ 4 by linarith)
        (show 0 ≤ b*(1+t)*energy u by positivity)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left hEt (show 0 ≤ 4*b by positivity)
    push_cast
    nlinarith
  have hF := norm_diffFactors hb (show 0 < 1+t by positivity) hs hs₁ u v hv ds
  change ‖diffFactors ds (shifted v u)‖ * W^ds.length ≤ _ at hF
  rw [norm_mul, norm_mul, shifted_wave_norm, hshift]
  calc
    _ ≤ (Real.exp (H*t*s^2 + 4*b) * W^(ds.length+1)) *
        ‖diffFactors ds (shifted v u)‖ * Real.exp (-s*stepNorm x) := by
      gcongr
    _ = Real.exp (-s*stepNorm x + H*t*s^2 + 4*b) *
        (‖diffFactors ds (shifted v u)‖ * W^ds.length) * W := by
      simp only [pow_succ, Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr

private theorem heat_bound {a M c : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hc : 0 < c)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x) (hκ : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ))
    (hsum : ∀ p ∈ momentumStrip a, Summable fun x => ‖(κ x : ℂ) * latticeWave p x‖)
    (hell : ∀ p, c * latticeSymbol p ≤ formSymbol κ p)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hs₂ : s ≤ a/4)
    (ds : List (Fin 2)) (hd : ds.length ≤ 2) (x : Lattice) :
    let b := 4*c
    let D := (Real.exp 1 + 2) * (2 * Real.pi * (1 + b⁻¹) + 1)
    let H := 2 * M / (a/2)^2
    let C := Real.exp (4*b) * (max 1 D)^2 * Real.pi / b
    |latticeDiff ds (heat κ t) x| ≤ C / (1+t) *
      ((Real.sqrt (1+t))⁻¹+s)^ds.length * Real.exp (-s*stepNorm x + H*t*s^2) := by
  intro b D H C
  obtain ⟨v,hv,hshift⟩ := signed_shift x hs
  have hv' (i : Fin 2) : |v i| < a := (hv i).trans_lt (by linarith)
  rw [heat_shifted ha hM he hκ hf t v hv']
  let F (u : Fin 2 → ℝ) := Complex.exp (-(t : ℂ) * waveSymbol κ (shifted v u)) *
    diffFactors ds (shifted v u) * latticeWave (-shifted v u) x
  have hcont : Continuous F := by
    have hshifted : Continuous (shifted v) := by unfold shifted momentum; fun_prop
    have hw : Continuous (fun u => waveSymbol κ (shifted v u)) :=
      hf.2.1.continuousOn.comp_continuous hshifted (fun u i => by
        simpa [shifted, add_im, mul_im] using hv' i)
    have hfactor (ds : List (Fin 2)) : Continuous (fun u => diffFactors ds (shifted v u)) := by
      induction ds with
      | nil => simp [diffFactors, continuous_const]
      | cons i ds ih =>
        simp only [diffFactors, List.map_cons, List.prod_cons]
        unfold factor
        exact (by fun_prop : Continuous (fun u => Complex.exp (-I * shifted v u i) - 1)).mul ih
    unfold F latticeWave
    fun_prop
  let P := Real.exp (-s*stepNorm x + H*t*s^2 + 4*b) *
      (D * ((Real.sqrt (1+t))⁻¹+s))^ds.length
  have hP : 0 ≤ P := by dsimp [P,D,b]; positivity
  have hB (u : Fin 2 → ℝ) (hu : u ∈ unitMomentumCube) :
      ‖F u‖ ≤ P * Real.exp (-b*(1+t)*energy u) :=
    heat_integrand_bound ha hM hc he hκ hf hsum hell ht hs hs₁ hs₂ ds hd x v hv hshift u hu
  have hi : IntegrableOn F unitMomentumCube :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hg : Continuous (fun u : Fin 2 → ℝ => P * Real.exp (-b*(1+t)*energy u)) := by
    unfold energy
    fun_prop
  have hb : 0 < b := by dsimp [b]; positivity
  have hgauss := gaussian_cube (b := b*(1+t)) (by positivity)
  change |(∫ u in unitMomentumCube, F u).re| ≤ _
  calc
    _ ≤ ‖∫ u in unitMomentumCube, F u‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ u in unitMomentumCube, ‖F u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in unitMomentumCube, P * Real.exp (-b*(1+t)*energy u) :=
      setIntegral_mono_on hi.norm (hg.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hB
    _ ≤ P * (Real.pi / (b*(1+t))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hgauss) hP
    _ ≤ _ := by
      have hD : 0 ≤ D := by dsimp [D,b]; positivity
      have hpow : D^ds.length ≤ (max 1 D)^2 :=
        (pow_le_pow_left₀ hD (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hd)
      dsimp [P, C]
      rw [mul_pow, Real.exp_add]
      calc
        _ ≤ Real.exp (-s*stepNorm x + H*t*s^2) * Real.exp (4*b) *
              ((max 1 D)^2 * ((Real.sqrt (1+t))⁻¹+s)^ds.length) *
                (Real.pi / (b*(1+t))) := by gcongr
        _ = _ := by rw [div_eq_mul_inv, mul_inv_rev]; ring

end SigmaModel.CutHeat

namespace SigmaModel

open CutHeat

theorem CutHeatKernel.proof : CutHeatKernel.Stmt := by
  intro c B rate hc hB hr
  let a := rate/4
  let M := B * DriftHighPrediction.latticeExpSum (rate/2)
  let b := 4*c
  let D := (Real.exp 1 + 2) * (2 * Real.pi * (1 + b⁻¹) + 1)
  let H := 2 * M / (a/2)^2
  let C₀ := Real.exp (4*b) * (max 1 D)^2 * Real.pi / b
  let C := max C₀ H + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 ≤ M := mul_nonneg hB.le (DriftHighPrediction.latticeExpSum_pos
    (show 0 < rate / 2 by positivity)).le
  have hC : 0 < C := by
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀,b]; positivity
    dsimp [C]
    linarith [le_max_left C₀ H]
  refine ⟨min 1 (a/4), C, lt_min zero_lt_one (by positivity), hC, ?_⟩
  intro κ h
  obtain ⟨hf, hs, hκ⟩ := planeForm_symbol hB hr h
  have he := planeForm_even h
  have hell := planeForm_elliptic h hκ
  refine ⟨heat κ, heat_zero ha he hκ hf, fun t _ => heat_even κ t,
    fun t _ => heat_deriv ha hM he hκ hf t, ?_⟩
  intro t s ht hs₀ hsδ ds hd x
  have hb := heat_bound ha hM hc he hκ hf hs hell ht hs₀
    (hsδ.trans (min_le_left _ _)) (hsδ.trans (min_le_right _ _)) ds hd x
  change |latticeDiff ds (heat κ t) x| ≤ C₀/(1+t) *
    ((Real.sqrt (1+t))⁻¹+s)^ds.length * Real.exp (-s*stepNorm x + H*t*s^2) at hb
  refine hb.trans ?_
  have hC₀ : C₀ ≤ C := by dsimp [C]; linarith [le_max_left C₀ H]
  have hH : H ≤ C := by dsimp [C]; linarith [le_max_right C₀ H]
  gcongr

end SigmaModel
