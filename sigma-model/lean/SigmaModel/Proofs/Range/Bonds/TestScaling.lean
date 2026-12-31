module

public import SigmaModel.Statements.Range.Bonds

/-! Common bond test observables and rescaling, P2:L6375–6389, L6456. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeBonds

@[expose] noncomputable def bondLocal {ι : Type} [DecidableEq ι] {n : ℕ} (a b : ι)
    (β k : ℝ) : LocalFun ι n where
  sites := {a, b}
  toFun q := (k * β * ‖q ⟨a, by simp⟩ - q ⟨b, by simp⟩‖ ^ 2 : ℝ)
  smooth := by
    apply Complex.ofRealCLM.contDiff.comp
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : ({a, b} : Finset ι) → Amb n =>
        q ⟨a, by simp⟩ - q ⟨b, by simp⟩) := by fun_prop
    convert (contDiff_const (c := k * β)).mul (ContDiff.inner ℝ h h) using 1
    funext q
    simp only [real_inner_self_eq_norm_sq]
    rfl

theorem bondLocal_val {ι : Type} [DecidableEq ι] {n : ℕ} (a b : ι)
    (β k : ℝ) (q : Config ι n) :
    (bondLocal a b β k).val q = (k * β * ‖(q a : Amb n) - (q b : Amb n)‖ ^ 2 : ℝ) :=
  rfl

private theorem relaxBondV_diff {R n : ℕ} [NeZero R] (β : ℝ)
    (q : Config (Site R R) n) (a b : Site R R) :
    relaxBondV β (fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)) q =
      √β • ((q a : Amb n) - (q b : Amb n)) := by
  unfold relaxBondV
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
  simp

theorem relaxBondEnergy_F {R n : ℕ} [NeZero R] {β : ℝ} (hβ : 0 ≤ β)
    (q : Config (Site R R) n) :
    relaxBondEnergy β (relaxBondF R) q =
      (β * ‖(q 0 : Amb n) - (q (step R R 1) : Amb n)‖ ^ 2 : ℝ) := by
  change ((‖relaxBondV β (relaxBondF R) q‖ ^ 2 : ℝ) : ℂ) = _
  unfold relaxBondF
  rw [relaxBondV_diff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ]

theorem relaxBondEnergy_G {R n : ℕ} [NeZero R] {β : ℝ} (hβ : 0 ≤ β)
    (q : Config (Site R R) n) :
    relaxBondEnergy β (relaxBondG R) q =
      (β * ‖(q (step R R 0) : Amb n) -
        (q (step R R 0 + step R R 1) : Amb n)‖ ^ 2 : ℝ) := by
  have hg : relaxBondG R = fun x =>
      (if x = step R R 0 then 1 else 0) -
        (if x = step R R 0 + step R R 1 then 1 else 0) := by
    funext x
    unfold relaxBondG relaxBondF
    simp [sub_eq_iff_eq_add, add_comm]
  change ((‖relaxBondV β (relaxBondG R) q‖ ^ 2 : ℝ) : ℂ) = _
  rw [hg, relaxBondV_diff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ]

theorem scaled_bondW_ae {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (β k : ℝ) (f : Site R R → ℝ) :
    ((k : ℂ) • relaxBondW μ β f : FunL2 μ) =ᵐ[μ]
      (fun q => (k : ℂ) * relaxBondEnergy β f q -
        ∫ η, (k : ℂ) * relaxBondEnergy β f η ∂μ) := by
  have h := (Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f))
    (Lp.const 2 μ (∫ q, relaxBondEnergy β f q ∂μ))).trans
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (relaxBondEnergy β f)).sub
        (Lp.coeFn_const 2 μ _))
  apply (Lp.coeFn_smul (k : ℂ) (relaxBondW μ β f)).trans
  filter_upwards [h] with q hq
  change (k : ℂ) * relaxBondW μ β f q =
    (k : ℂ) * relaxBondEnergy β f q - ∫ η, (k : ℂ) * relaxBondEnergy β f η ∂μ
  rw [integral_const_mul]
  change relaxBondW μ β f q = relaxBondEnergy β f q - _ at hq
  rw [hq, mul_sub]
  rfl

@[expose] noncomputable def scaleLocal {ι : Type} {n : ℕ} (k : ℝ) (F : LocalFun ι n) :
    LocalFun ι n where
  sites := F.sites
  toFun q := (k : ℂ) • F.toFun q
  smooth := F.smooth.const_smul (k : ℂ)

private theorem scaleLocal_grad {ι : Type} {n : ℕ} (k : ℝ) (F : LocalFun ι n)
    (q : Config ι n) (x : ι) :
    (scaleLocal k F).grad q x = (k : ℂ) • F.grad q x := by
  classical
  have ha (i : Fin n) : (scaleLocal k F).ambGrad q x i = (k : ℂ) * F.ambGrad q x i := by
    unfold LocalFun.ambGrad
    change (if h : x ∈ F.sites then
      fderiv ℝ ((k : ℂ) • F.toFun) (fun y => (q y : Amb n))
        (Pi.single ⟨x, h⟩ (EuclideanSpace.single i 1)) else 0) =
      (k : ℂ) * (if h : x ∈ F.sites then
        fderiv ℝ F.toFun (fun y => (q y : Amb n))
          (Pi.single ⟨x, h⟩ (EuclideanSpace.single i 1)) else 0)
    split_ifs with hx
    · rw [fderiv_const_smul (F.smooth.differentiable (by simp) _)]
      rfl
    · simp
  ext i
  simp only [LocalFun.grad, WithLp.ofLp_toLp, PiLp.smul_apply, ha, smul_eq_mul]
  have hs : (∑ j, ((q x : Amb n) j : ℂ) * ((k : ℂ) * F.ambGrad q x j)) =
      (k : ℂ) * ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

theorem invariantTest_scale {ι : Type} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (A : Finset ι) (p : RangeState μ)
    (h : IsInvariantTest μ A p) (k : ℝ) :
    IsInvariantTest μ A ((k : ℂ) • p) := by
  obtain ⟨F, hA, him, hinv, hmean, hf, hg⟩ := h
  refine ⟨scaleLocal k F, hA, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change ((k : ℂ) * F.val q).im = 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him q, mul_zero, zero_mul,
      add_zero]
  · intro g q
    change (k : ℂ) * F.val (rotConfig g q) = (k : ℂ) * F.val q
    rw [hinv]
  · change (∫ q, (k : ℂ) * F.val q ∂μ) = 0
    rw [integral_const_mul, hmean, mul_zero]
  · change ((k : ℂ) • p.fst : FunL2 μ) =ᵐ[μ] _
    apply (Lp.coeFn_smul (k : ℂ) p.fst).trans
    filter_upwards [hf] with q hq
    change (k : ℂ) * p.fst q = (k : ℂ) * F.val q
    rw [hq]
  · change ((k : ℂ) • p.snd : FormL2 μ) =ᵐ[μ.prod Measure.count] _
    apply (Lp.coeFn_smul (k : ℂ) p.snd).trans
    filter_upwards [hg] with z hz
    change (k : ℂ) • p.snd z = (scaleLocal k F).grad z.1 z.2
    rw [hz, scaleLocal_grad]

theorem scalar_pairing_scale {ι : Type} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsFiniteMeasure μ] (F G : FunL2 μ) (k v : ℝ) :
    relaxScalarPairing v ((k : ℂ) • G) ((k : ℂ) • F) =
      (k : ℂ) ^ 2 * relaxScalarPairing v G F := by
  unfold relaxScalarPairing
  split
  · simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [show (fun t => (Real.exp (-v * t) : ℂ) *
      ((k : ℂ) * ((k : ℂ) * ⟪G, heat μ t F⟫_ℂ))) =
        fun t => (k : ℂ) ^ 2 * ((Real.exp (-v * t) : ℂ) * ⟪G, heat μ t F⟫_ℂ) by
      funext t
      ring, integral_const_mul]
    ring
  · rw [integral_congr_ae (Lp.coeFn_smul (k : ℂ) F)]
    change ⟪(k : ℂ) • G, (k : ℂ) • F -
      Lp.const 2 μ (∫ q, (k : ℂ) * F q ∂μ)⟫_ℂ = _
    rw [integral_const_mul]
    have he (z : ℂ) : Lp.const 2 μ ((k : ℂ) * z) = (k : ℂ) • Lp.const 2 μ z := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 μ ((k : ℂ) * z),
        Lp.coeFn_smul (k : ℂ) (Lp.const 2 μ z), Lp.coeFn_const 2 μ z] with q h1 h2 h3
      rw [h1, h2]
      change _ = (k : ℂ) * (Lp.const 2 μ z) q
      rw [h3]
      rfl
    rw [he, ← smul_sub, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring

end SigmaModel.RangeBonds
