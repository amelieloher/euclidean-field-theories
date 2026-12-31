module

public import YMFlow.M2.Proofs.PertLimits.Same
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14

/-!
# x.pertlimits, helper: the hypotheses of l.actions pass to limits and to differences (08:392)

For fixed `A, φ` and order `u` the Taylor coefficient in (e.invariant) is a linear function of finitely many
coefficients `F_l(e_1,…,e_l)`, elements of finite dimensional spaces (`gauge_lin`). So it is continuous, and gauge
invariance up to order `n` passes to coefficientwise limits and to differences.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow Filter Topology
open scoped ENNReal NNReal

variable {N : ℕ}

instance finite_CM (l : ℕ) : Module.Finite ℝ (Lib.Misc.CM N l) := by
  let T : Lib.Misc.CM N l →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
    IsLinearMap.mk' (fun L => L.toMultilinearMap) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact Module.Finite.of_injective T ContinuousMultilinearMap.toMultilinearMap_injective

/-- Coefficientwise convergence. -/
def FTends {l : ℕ} (X : ℕ → Form N l) (Y : Form N l) : Prop :=
  ∀ es, Tendsto (fun m => X m es) atTop (𝓝 (Y es))

theorem FTends.eval {l : ℕ} {X : ℕ → Form N l} {Y : Form N l} (h : FTends X Y) (es : Fin l → Link ℤ)
    (v : Fin l → Lie N) : Tendsto (fun m => X m es v) atTop (𝓝 (Y es v)) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Lie N) ℝ v).continuous.tendsto (Y es)).comp (h es)

theorem FTends.inv4 {l : ℕ} {X : ℕ → Form N l} {Y : Form N l} (h : FTends X Y) (hX : ∀ m, Inv4 (X m)) :
    Inv4 Y := by
  refine ⟨fun σ es v => ?_, fun x es => ?_, fun σ => funext fun es => ?_, fun V es v => ?_⟩
  · refine tendsto_nhds_unique (h.eval (es ∘ σ) (v ∘ σ)) ?_
    simpa only [(hX _).1 σ es v] using h.eval es v
  · refine tendsto_nhds_unique (h fun i => ((es i).1 + x, (es i).2)) ?_
    simpa only [(hX _).2.1 x es] using h es
  · have h1 : Tendsto (fun m => (X m).pull σ es) atTop (𝓝 (Y.pull σ es)) := (h _).const_smul _
    refine tendsto_nhds_unique h1 ?_
    simpa only [(hX _).2.2.1 σ] using h es
  · refine tendsto_nhds_unique (h.eval es fun s => adSU V (v s)) ?_
    simpa only [(hX _).2.2.2 V es v] using h.eval es v

/-- The derivative of order `u` at `0` along a smooth curve is linear in the multilinear map. -/
theorem curve_lin {l : ℕ} (v : ℝ → Fin l → Lie N) (hv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v 0) (u : ℕ) :
    ∃ Λ : Lib.Misc.CM N l →ₗ[ℝ] ℝ, ∀ L, Λ L = iteratedDeriv u (fun z => L (v z)) 0 := by
  have hc : ∀ L : Lib.Misc.CM N l, ContDiffAt ℝ u (fun z => L (v z)) 0 := fun L =>
    L.contDiff.contDiffAt.comp (0 : ℝ) (hv.of_le (by exact_mod_cast le_top))
  exact ⟨IsLinearMap.mk' (fun L : Lib.Misc.CM N l => iteratedDeriv u (fun z => L (v z)) 0)
    ⟨fun L M => iteratedDeriv_fun_add (hc L) (hc M), fun r L => iteratedDeriv_const_mul r (hc L)⟩, fun L => rfl⟩

theorem gauge_lin {c₁ : ℝ} (h : Lib.Gaussian.SUUsed N c₁) (hN : 0 < N) (n u : ℕ) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) : ∃ Λ : (l : ℕ) → (Fin l → Link ℤ) → (Lib.Misc.CM N l →ₗ[ℝ] ℝ), ∀ F : (l : ℕ) → Form N l,
      taylorCoeff u (fun z : ℝ => ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
        ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
          (F l).evalOn (gaugeSupp A φ) (z • ⇑A))) =
        ∑ l ∈ Finset.Icc 1 n, ∑ es ∈ Fintype.piFinset (fun _ : Fin l => gaugeSupp A φ), Λ l es (F l es) := by
  have hv1 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun (z : ℝ) (i : Fin l) => gaugeLie (z • ⇑A) (z • ⇑φ) (es i)) 0 := fun l es =>
    contDiffAt_pi.2 fun i => (Lib.Gaussian.curve_facts h hN (φ (es i).1) (A (es i)) (φ (es i).tgt)).1
  have hv2 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun (z : ℝ) (i : Fin l) => (z • ⇑A) (es i)) 0 := fun l es =>
    contDiffAt_pi.2 fun i => contDiffAt_id.smul contDiffAt_const
  choose Λ₁ h₁ using fun (l : ℕ) (es : Fin l → Link ℤ) => curve_lin _ (hv1 l es) u
  choose Λ₂ h₂ using fun (l : ℕ) (es : Fin l → Link ℤ) => curve_lin _ (hv2 l es) u
  refine ⟨fun l es => ((u.factorial : ℝ)⁻¹ * (l.factorial : ℝ)⁻¹) • (Λ₁ l es - Λ₂ l es), fun F => ?_⟩
  have hc1 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ u
      (fun z : ℝ => F l es (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i))) 0 := fun l es =>
    (F l es).contDiff.contDiffAt.comp (0 : ℝ) ((hv1 l es).of_le (by exact_mod_cast le_top))
  have hc2 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ u
      (fun z : ℝ => F l es (fun i => (z • ⇑A) (es i))) 0 := fun l es =>
    (F l es).contDiff.contDiffAt.comp (0 : ℝ) ((hv2 l es).of_le (by exact_mod_cast le_top))
  unfold taylorCoeff
  simp only [Form.evalOn, ← Finset.sum_sub_distrib]
  rw [iteratedDeriv_fun_sum fun l _ => contDiffAt_const.mul
    (ContDiffAt.sum fun es _ => (hc1 l es).sub (hc2 l es)), Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum fun es _ => (hc1 l es).sub (hc2 l es),
    div_eq_inv_mul, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [iteratedDeriv_fun_sub (hc1 l es) (hc2 l es), LinearMap.smul_apply, LinearMap.sub_apply, h₁, h₂, smul_eq_mul]

theorem gaugeInv_lim (hN : 2 ≤ N) {n : ℕ} {X : ℕ → (l : ℕ) → Form N l} {Y : (l : ℕ) → Form N l}
    (hX : ∀ m, GaugeInvUpTo n (X m)) (hl : ∀ l, 1 ≤ l → l ≤ n → FTends (fun m => X m l) (Y l)) :
    GaugeInvUpTo n Y := by
  obtain ⟨c₁, hc⟩ := suUsed_of_two_le hN
  refine ⟨(hX 0).1, fun l h1 h2 σ es v => ?_, fun A φ u hu => ?_⟩
  · refine tendsto_nhds_unique ((hl l h1 h2).eval (es ∘ σ) (v ∘ σ)) ?_
    simpa only [(hX _).2.1 l h1 h2 σ es v] using (hl l h1 h2).eval es v
  · obtain ⟨Λ, hΛ⟩ := gauge_lin hc (by omega) n u A φ
    have h0 : ∀ m, ∑ l ∈ Finset.Icc 1 n, ∑ es ∈ Fintype.piFinset (fun _ : Fin l => gaugeSupp A φ),
        Λ l es (X m l es) = 0 := fun m => by rw [← hΛ]; exact (hX m).2.2 A φ u hu
    rw [hΛ]
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun l hlm => tendsto_finsetSum _ fun es _ => ?_)
      ((tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun m => (h0 m).symm)
    rw [Finset.mem_Icc] at hlm
    exact ((Λ l es).continuous_of_finiteDimensional.tendsto _).comp (hl l hlm.1 hlm.2 es)

theorem gaugeInv_sub (hN : 2 ≤ N) {n : ℕ} {F G : (l : ℕ) → Form N l} (hF : GaugeInvUpTo n F)
    (hG : GaugeInvUpTo n G) : GaugeInvUpTo n fun l => F l - G l := by
  obtain ⟨c₁, hc⟩ := suUsed_of_two_le hN
  refine ⟨hF.1, fun l h1 h2 => Lib.Misc.isSymm_sub (hF.2.1 l h1 h2) (hG.2.1 l h1 h2), fun A φ u hu => ?_⟩
  obtain ⟨Λ, hΛ⟩ := gauge_lin hc (by omega) n u A φ
  have h1 := hF.2.2 A φ u hu
  have h2 := hG.2.2 A φ u hu
  rw [hΛ] at h1 h2 ⊢
  simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]

/-! ## Convergence in the norm gives coefficientwise convergence (copied from x.pertconv, `GoodLim`) -/

theorem fTends_of_wnorm {l : ℕ} (hl : 0 < l) {ν C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {X : ℕ → Form N l}
    {Y : Form N l} (h : ∀ m : ℕ, (X m - Y).wnorm ν ≤ ENNReal.ofReal (C * Real.exp (-(c * m)))) : FTends X Y := by
  intro es
  set w := Real.exp (ν * tupleDiam es)
  have hw : 0 < w := Real.exp_pos _
  rw [tendsto_iff_norm_sub_tendsto_zero (E := Lib.Misc.CM N l)]
  refine squeeze_zero (fun m => norm_nonneg (E := Lib.Misc.CM N l) _) (fun m => ?_) (Lib.Misc.tendsto_exp_neg hc (w⁻¹ * C))
  have h1 := Lib.Misc.coef_le_of_wnorm hl (mul_nonneg hC (Real.exp_pos _).le) (X m - Y) (h m) es
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hw, mul_comm]
  exact h1

end YMFlow.M2.Proofs.PertLimits
