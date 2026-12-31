module

public import SigmaModel.Proofs.Lift.Twisted.HistoryMoment
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! LiftMomentsSecond, L4079 and L4119–L4129, using the first differentiated-score bound. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.LiftTwisted

open Bg
open Classical
noncomputable section

private theorem coordinate_le {G : Type} {n : ℕ}
    (a : LiftLabel G n → ℝ) (x : G) (τ : RotPlane n) :
    |a (x, τ)| ≤ ‖liftAtSite a x‖ := by
  exact PiLp.norm_apply_le (liftAtSite a x) τ

private theorem grad_memLp {Ω : Type*} {G : Type} [MeasurableSpace Ω] [AddCommGroup G]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (step : Fin 2 → G)
    (a : Ω → LiftLabel G n → ℝ) (ha : Measurable a) (T : ℝ)
    (hT : ∀ q x, ‖liftAtSite (a q) x‖ ≤ T) (e : EdgeOf G) :
    MemLp (liftSpatialGrad step (fun x q => liftAtSite (a q) x) e) 4 μ := by
  have hm (x : G) : Measurable (fun q => liftAtSite (a q) x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : RotPlane n => ℝ)).measurable.comp
    exact Measurable.of_eval fun τ => (measurable_pi_apply (x,τ)).comp ha
  apply MemLp.of_bound ((hm (e.1 + step e.2)).sub (hm e.1)).aestronglyMeasurable (2*T)
  refine ae_of_all _ fun q => (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (hT q (e.1 + step e.2)) (hT q e.1)

private theorem grad_coordinate {Ω : Type*} {G : Type} [MeasurableSpace Ω]
    [Fintype G] [AddCommGroup G]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (step : Fin 2 → G)
    (a : Ω → LiftLabel G n → ℝ) (ha : Measurable a) (T r : ℝ)
    (hT : ∀ q x, ‖liftAtSite (a q) x‖ ≤ T) (hr : 0 < r) (τ : RotPlane n) :
    let da := liftSpatialGrad step (fun x q => liftAtSite (a q) x)
    let ds := liftSpatialGrad step (fun x q => r⁻¹ * a q (x,τ))
    (∀ e, MemLp (ds e) (ENNReal.ofReal 4) μ) ∧
      MixedNorm.squareNorm μ 4 ds ≤ r⁻¹ * MixedNorm.squareNorm μ 4 da := by
  intro da ds
  have hm (e : EdgeOf G) : MemLp (da e) 4 μ := grad_memLp μ step a ha T hT e
  have hd (e : EdgeOf G) (q : Ω) : ‖ds e q‖ ≤ r⁻¹ * ‖da e q‖ := by
    have he : ds e q = r⁻¹ * (da e q) τ := by
      unfold ds da liftSpatialGrad liftAtSite
      simp [mul_sub]
    rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (da e q) τ) (inv_nonneg.mpr hr.le)
  have hds (e : EdgeOf G) : MemLp (ds e) 4 μ := by
    apply ((hm e).norm.const_mul r⁻¹).mono'
    · exact ((measurable_const.mul ((measurable_pi_apply (e.1 + step e.2,τ)).comp ha)).sub
        (measurable_const.mul ((measurable_pi_apply (e.1,τ)).comp ha))).aestronglyMeasurable
    · exact ae_of_all _ (hd e)
  refine ⟨fun e => by simpa using hds e, ?_⟩
  have hn (e : EdgeOf G) : lpNorm (ds e) 4 μ ≤ r⁻¹ * lpNorm (da e) 4 μ := by
    have h := lpNorm_mono_real ((hm e).norm.const_mul r⁻¹) (hd e)
    simpa only [show (fun q => r⁻¹ * ‖da e q‖) = r⁻¹ • fun q => ‖da e q‖ from rfl,
      lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      lpNorm_norm (hm e).aestronglyMeasurable] using h
  unfold MixedNorm.squareNorm
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ ≤ Real.sqrt (∑ e, (r⁻¹ * lpNorm (da e) 4 μ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun e _ => by
        exact pow_le_pow_left₀ lpNorm_nonneg (hn e) 2
    _ = _ := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr.le)]

private theorem single_plane_estimate (hMoment : LiftMomentDerivative.Stmt)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val+1)) n)
    (_ : X.IsCompatible g J) (_ : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (_ : LiftSmoothKernel U) (_ : LiftOffsetCancels X g b β i U)
    (ε T : ℝ) (_ : 0 ≤ ε) (_ : 0 ≤ T)
    (τ : RotPlane n) (_ : X.liftOffsetNorm g b β i U τ 1 2 ≤ ENNReal.ofReal ε)
    (a : X.LocHistory J n → LiftLabel (X.Grp (i.val+1)) n → ℝ)
    (_ : X.IsLocFuture (i.val+1) a) (_ : ∀ q x, ‖liftAtSite (a q) x‖ ≤ T),
    let μ := X.locHistoryLaw (n := n) g b β J
    let da := liftSpatialGrad (X.per (i.val+1)).step (fun x q => liftAtSite (a q) x)
    let z := fun q => X.liftError g b β i U (fun γ => if γ.2 = τ then a q γ else 0)
      (q i.castSucc) (q i.succ)
    MemLp z 2 μ ∧
      lpNorm z 2 μ ≤ Real.sqrt C * Real.sqrt ε * MixedNorm.squareNorm μ 4 da := by
  obtain ⟨C, hC, hder⟩ := hMoment n 1 hn le_rfl
  refine ⟨C, hC, ?_⟩
  intro g A b β J X i U hc hr hU hcancel ε T hε hT τ hoff a ha hb μ da z
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let r := T+1
  have hrpos : 0 < r := by dsimp [r]; linarith
  let c := fun (q : X.LocHistory J n) x => r⁻¹ * a q (x,τ)
  have hcf : X.IsLocFuture (i.val+1) c := by
    refine ⟨Measurable.of_eval fun x =>
      measurable_const.mul ((measurable_pi_apply (x,τ)).comp ha.1), ?_⟩
    intro p q hpq
    funext x
    simp only [c, ha.2 hpq]
  have hcb (q x) : |c q x| ≤ 1 := by
    rw [show c q x = r⁻¹ * a q (x,τ) from rfl, abs_mul, abs_of_pos (inv_pos.mpr hrpos)]
    calc
      _ ≤ r⁻¹ * T := mul_le_mul_of_nonneg_left ((coordinate_le _ x τ).trans (hb q x))
        (inv_nonneg.mpr hrpos.le)
      _ ≤ 1 := by rw [inv_mul_eq_div, div_le_iff₀ hrpos]; dsimp [r]; linarith
  let cτ := fun q (γ : LiftLabel (X.Grp (i.val+1)) n) =>
    if γ.2 = τ then c q γ.1 else 0
  have hcτ : X.IsLocFuture (i.val+1) cτ := by
    refine ⟨Measurable.of_eval fun γ => ?_, ?_⟩
    · by_cases h : γ.2 = τ
      · simp only [cτ, ite_eq_left h]
        exact (measurable_pi_apply γ.1).comp hcf.1
      · simp only [cτ, ite_eq_right h]; exact measurable_const
    · intro p q hpq
      funext γ
      simp only [cτ, hcf.2 hpq]
  have hcτb (q γ) : |cτ q γ| ≤ 1 := by
    by_cases h : γ.2 = τ <;> simp [cτ, h, hcb]
  obtain ⟨hdm, hdb⟩ := grad_coordinate μ (X.per (i.val+1)).step a ha.1 T r hb hrpos τ
  have h := hder g A b β J X i U 1 hc hr le_rfl hU hcancel ε τ c hε
    (by simpa using hoff) hcf hcb (by simpa only [mul_one] using hdm)
  let F := fun q => liftAlong U (cτ q) (X.liftError g b β i U (cτ q))
    (q i.castSucc) (q i.succ)
  let z₀ := fun q => X.liftError g b β i U (cτ q) (q i.castSucc) (q i.succ)
  have hF : MemLp F 1 μ := by simpa [F, cτ, Function.iterate_one] using h.1
  have hFb : lpNorm F 1 μ ≤ C * ε *
      MixedNorm.squareNorm μ 4 (liftSpatialGrad (X.per (i.val+1)).step
        (fun x q => c q x)) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_lpNorm hF]
    simpa [F, cτ, Function.iterate_one] using h.2
  have hz₀ : MemLp z₀ 2 μ :=
    jointDiv_memLp μ 2 hU (reverse_smooth (by omega) X g A b β i
      (fun k hk => hr k (by have := i.isLt; omega)))
      (measurable_pi_apply _) (measurable_pi_apply _) hcτ.1 1 hcτb
  have hsq := history_second hn X g A b β J hc hr i U hU cτ hcτ hz₀
    (hF.integrable le_rfl)
  have hs : lpNorm z₀ 2 μ ≤ Real.sqrt C * Real.sqrt ε *
      (r⁻¹ * MixedNorm.squareNorm μ 4 da) := by
    have hh := hsq.trans hFb
    have hnn : 0 ≤ MixedNorm.squareNorm μ 4 da := Real.sqrt_nonneg _
    have hdb' : MixedNorm.squareNorm μ 4
        (liftSpatialGrad (X.per (i.val+1)).step (fun x q => c q x)) ≤
        r⁻¹ * MixedNorm.squareNorm μ 4 da := hdb
    have hbound : lpNorm z₀ 2 μ ^ 2 ≤ C * ε * (r⁻¹ * MixedNorm.squareNorm μ 4 da)^2 :=
      hh.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hdb' 2) (mul_nonneg hC.le hε))
    have he : (Real.sqrt C * Real.sqrt ε * (r⁻¹ * MixedNorm.squareNorm μ 4 da))^2 =
        C * ε * (r⁻¹ * MixedNorm.squareNorm μ 4 da)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hε]
    rw [← he] at hbound
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hbound
  have he : z = r • z₀ := by
    funext q
    have ha' : (fun γ : LiftLabel (X.Grp (i.val+1)) n =>
      if γ.2 = τ then a q γ else 0) = fun γ => r * cτ q γ := by
      funext γ
      by_cases h : γ.2 = τ
      · simp only [cτ, c, ite_eq_left h, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
        congr 1
        exact Prod.ext rfl h
      · simp [cτ, h]
    change X.liftError g b β i U _ _ _ = r * X.liftError g b β i U (cτ q) _ _
    rw [ha']
    exact jointDiv_mul hU _ _ _ _ _
  rw [he]
  refine ⟨hz₀.const_smul r, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hrpos.le]
  calc
    _ ≤ r * (Real.sqrt C * Real.sqrt ε * (r⁻¹ * MixedNorm.squareNorm μ 4 da)) :=
      mul_le_mul_of_nonneg_left hs hrpos.le
    _ = _ := by field_simp

end
end SigmaModel.LiftTwisted

namespace SigmaModel

open LiftTwisted in
theorem LiftMomentsSecond.proof_of (hMoment : LiftMomentDerivative.Stmt) :
    LiftMomentsSecond.Stmt := by
  intro n hn
  obtain ⟨C, hC, hplane⟩ := single_plane_estimate hMoment n hn
  let N := (Fintype.card (Bg.RotPlane n) : ℝ)
  refine ⟨(N+1) * Real.sqrt C, by positivity, ?_⟩
  intro g A b β J X i U hc hr hU hcancel μ ε T a hε hT hoff ha hb da z
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let f := fun τ (q : X.LocHistory J n) =>
    X.liftError g b β i U (fun γ => if γ.2 = τ then a q γ else 0)
      (q i.castSucc) (q i.succ)
  have hf (τ) := hplane g A b β J X i U hc hr hU hcancel ε T hε hT τ (hoff τ) a ha hb
  have he : z = ∑ τ, f τ := by
    funext q
    simp only [Finset.sum_apply, f, z, TorusChain.liftError]
    exact jointDiv_planes hU _ _ _ _
  have hz : MemLp z 2 μ := by
    rw [he]
    exact memLp_finsetSum' _ fun τ _ => (hf τ).1
  refine ⟨hz, fun e => grad_memLp μ (X.per (i.val+1)).step a ha.1 T hb e, ?_⟩
  rw [← ofReal_lpNorm hz]
  apply ENNReal.ofReal_le_ofReal
  rw [he]
  calc
    _ ≤ ∑ τ, lpNorm (f τ) 2 μ := lpNorm_sum_le (fun τ _ => (hf τ).1) (by norm_num)
    _ ≤ ∑ _ : Bg.RotPlane n, Real.sqrt C * Real.sqrt ε * Bg.MixedNorm.squareNorm μ 4 da :=
      Finset.sum_le_sum fun τ _ => (hf τ).2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * (Real.sqrt C * Real.sqrt ε * Bg.MixedNorm.squareNorm μ 4 da) ≤ _
      have hh : 0 ≤ Real.sqrt C * Real.sqrt ε * Bg.MixedNorm.squareNorm μ 4 da :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      nlinarith

end SigmaModel




