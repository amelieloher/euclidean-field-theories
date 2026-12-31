module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! General differential estimates used for CompactQuarticJets (P2:L1021–1027). -/

public section

namespace SigmaModel.CompactQuartic

open Filter Set
open scoped Topology

noncomputable section

/-- Vanishing positive-order derivatives transfer through a smooth local composition. -/
theorem flat_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {g : E → F}
    {x : E} {m : ℕ} (hm : 0 < m) (hf : ContDiffAt ℝ m f (g x))
    (hg : ContDiffAt ℝ m g x)
    (hz : ∀ j, 1 ≤ j → j ≤ m → iteratedFDeriv ℝ j f (g x) = 0) :
    iteratedFDeriv ℝ m (f ∘ g) x = 0 := by
  let f₀ := f - fun _ => f (g x)
  have hf₀ : ContDiffAt ℝ m f₀ (g x) := hf.sub contDiffAt_const
  have hzero (j : ℕ) (hj : j ≤ m) : iteratedFDeriv ℝ j f₀ (g x) = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · ext v
      simp [f₀, iteratedFDeriv_zero_apply]
    · dsimp only [f₀]
      rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj)) contDiffAt_const,
        iteratedFDeriv_const_of_ne hjp.ne', hz j hjp hj]
      simp
  let D : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j g x‖
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hbound := Bg.ChartEstimates.normCompAt hg hf₀
    (C := 0) (D := D) (fun j hj => by simp [hzero j hj]) (fun j hj₀ hj => by
      calc
        _ ≤ D := by
          have h := Finset.single_le_sum
            (f := fun j => ‖iteratedFDeriv ℝ j g x‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          dsimp [D]
          linarith
        _ ≤ D ^ j := le_self_pow₀ hD (by omega))
  have hh : iteratedFDeriv ℝ m (f₀ ∘ g) x = 0 := by
    simpa using hbound
  have he : f₀ ∘ g = (f ∘ g) - fun _ => f (g x) := rfl
  rw [he, iteratedFDeriv_sub_apply (hf.comp x hg) contDiffAt_const,
    iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, sub_zero] at hh
  exact hh

theorem hessian_norm_sq_zero {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : E → V} {p : E}
    (hg : ContDiffAt ℝ 2 g p) (hzero : g p = 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun z => ‖g z‖ ^ 2) p ![v,w] =
      2 * inner ℝ (fderiv ℝ g p v) (fderiv ℝ g p w) := by
  let f : E → ℝ := fun z => ‖g z‖ ^ 2
  let L := ContinuousLinearMap.apply ℝ ℝ w
  let M := ContinuousLinearMap.apply ℝ V w
  have hf : ContDiffAt ℝ 2 f p := by
    simpa only [f, real_inner_self_eq_norm_sq] using hg.inner ℝ hg
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ : (L ∘ fderiv ℝ f) =ᶠ[𝓝 p]
      fun z => 2 * inner ℝ (g z) (fderiv ℝ g z w) := by
    obtain ⟨s, hs, hgs⟩ := hg.contDiffOn (show (2 : WithTop ℕ∞) ≤ 2 from le_rfl)
      (by norm_num)
    obtain ⟨t, hts, hto, hpt⟩ := mem_nhds_iff.mp hs
    filter_upwards [hto.mem_nhds hpt] with z hz
    have hd := ((hgs.mono hts).contDiffAt (hto.mem_nhds hz)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    change fderiv ℝ f z w = _
    rw [hd.hasFDerivAt.norm_sq.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  have h₂ := (L.hasFDerivAt.comp p hdf.hasFDerivAt).fderiv
  change iteratedFDeriv ℝ 2 f p ![v,w] = _
  rw [iteratedFDeriv_two_apply]
  change (L.comp (fderiv ℝ (fderiv ℝ f) p)) v = _
  rw [← h₂, h₁.fderiv_eq]
  have hder := ((hg.differentiableAt (by norm_num)).hasFDerivAt.inner ℝ
    (M.hasFDerivAt.comp p hdg.hasFDerivAt)).const_mul 2
  change fderiv ℝ (fun z => 2 * inner ℝ (g z) ((M ∘ fderiv ℝ g) z)) p v = _
  rw [hder.fderiv]
  simp [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, hzero, M]

theorem jet_path_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : ℝ → E} {t : ℝ} {m : ℕ} (v : Fin m → E)
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f (p t)) (hp : DifferentiableAt ℝ p t) :
    HasDerivAt (fun s => iteratedFDeriv ℝ m f (p s) v)
      (iteratedFDeriv ℝ (m + 1) f (p t) (Fin.cons (deriv p t) v)) t := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ v
  have hd := hf.differentiableAt_iteratedFDeriv (m := m)
    (by exact_mod_cast Nat.lt_succ_self m)
  have h' := L.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hp.hasDerivAt)
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact h'

theorem exp_reciprocal_power {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (k : ℕ) :
    Real.exp (-a / u) ≤ (k.factorial : ℝ) / a ^ k * u ^ k := by
  have h := Real.pow_div_factorial_le_exp (a / u) (by positivity) k
  rw [show -a / u = -(a / u) by ring, Real.exp_neg]
  have hp : 0 < (a / u) ^ k / (k.factorial : ℝ) := by positivity
  have hi : ((a / u) ^ k / (k.factorial : ℝ))⁻¹ ≤
      (k.factorial : ℝ) / a ^ k * u ^ k := by
    rw [inv_div, div_pow]
    field_simp
    exact le_rfl
  exact ((inv_le_inv₀ (Real.exp_pos _) hp).mpr h).trans hi

end

end SigmaModel.CompactQuartic
