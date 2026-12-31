module

public import Phi44Eps.Proofs.S8.Response.Attach
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Flow.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Proof
import Phi44Eps.Proofs.S7.Smooth.Proof
import Phi44Eps.Proofs.S7.Smooth.Series
import Phi44Eps.Proofs.S8.Response.Calculus
import Phi44Eps.Proofs.S8.Response.Primes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The flow of a sum with a bounded weight of either sign

Paper `paper/phi44eps.tex`, lines 5075–5090. `Proofs/S8/Response/Window.lean` differentiates `∑ W(x) V_n(x)` for weights `W ≥ 0`. The weights of Proposition 14.1 are waves `cos(p·(x_j - x_k))`. The
arguments are the same for a bounded weight, and they are copied here with `|W|` in place of `W`. The sum with `V_{n+1}` is again a sum of this kind, with the weight `W(x₁,…,x_{2n}) K_R(x_{2n+1} - x_{2n+2})`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-- A bounded weight. -/
@[expose] def IsTame {m : ℕ} (W : (Fin m → Site) → ℝ) : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |W x| ≤ A

private theorem IsTame.exp {m : ℕ} {W : (Fin m → Site) → ℝ} (h : IsTame W) {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |W x| ≤ A * Real.exp (c * familyNorm x) := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun x => (h x).trans (le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg hc.le (Real.iSup_nonneg fun _ => norm_nonneg _))))⟩

/-- The weight `W(x₁,…,x_{2n}) K_R(x_{2n+1} - x_{2n+2})`. -/
@[expose] noncomputable def lift (n : ℕ) (R : ℝ) (W : (Fin (2 * n) → Site) → ℝ) (y : Fin (2 * (n + 1)) → Site) : ℝ :=
  W (fun i => y ((lastTwo n).symm (some (some i)))) * smoothingKernel R (y ((lastTwo n).symm (some none)) - y ((lastTwo n).symm none))

theorem isTame_lift {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ} (h : IsTame W) (R : ℝ) : IsTame (lift n R W) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, fun y => ?_⟩
  rw [lift, abs_mul, abs_of_nonneg (FlowRunning.smoothingKernel_nonneg R _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Kernels.heatKernel_le_one (sq_nonneg R) _)).trans (h _)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {Q : Site → ℝ} {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ}

/-- The sum with `V_{n+1}` as a weighted sum over the families of `2n + 2` points. -/
theorem rLoop_lift (μ : Measure Field) (hn : 1 ≤ n) (ε R : ℝ) (W : (Fin (2 * n) → Site) → ℝ) :
    rLoop μ n (flowKernel ε R) W = alphaExp ε * cutMass ε R * rSum μ (n + 1) (lift n R W) := by
  rw [rLoop, rSum, ← (attachEquiv hn).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  have h : lift n R W (attachEquiv hn t).1 = W t.1.1 * smoothingKernel R (t.2.1 - t.2.2) := by
    simp [lift, attachEquiv, attachSite]
  rw [h, signedCumulant_attach, flowKernel]
  ring

section Smooth

variable {R₂ s₁ R₀ : ℝ}

private theorem uniqueDiff (hR₀ : R₀ < R₂) (hs₁ : 0 < s₁) : UniqueDiffOn ℝ (Icc R₀ R₂ ×ˢ Icc 0 s₁) := (uniqueDiffOn_Icc hR₀).prod (uniqueDiffOn_Icc hs₁)

private theorem smooth_terms (hw : IsFlowWindow ε g lam Q R₂ s₁) (hs₁ : 0 < s₁) (hd : DecaysExponentially Q) (hR₀ : R₀ ∈ Ioo 0 R₂) (hn : 1 ≤ n) :
    (∀ x : Fin (2 * n) → Site, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x) (Icc R₀ R₂ ×ˢ Icc 0 s₁)) ∧
    ∃ c > 0, ∃ M : PinnedFamily Site (2 * n) → ℝ, Summable M ∧ ∀ k ≤ 2, ∀ p ∈ Icc R₀ R₂ ×ˢ Icc 0 s₁, ∀ x : PinnedFamily Site (2 * n),
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p‖ * Real.exp (c * familyNorm x.1) ≤ M x := by
  obtain ⟨h1, h2⟩ := flowEquationSmooth ε g lam Q R₂ s₁ hw hs₁ n hn
  have hsub : Icc R₀ R₂ ×ˢ Icc 0 s₁ ⊆ Ioc 0 R₂ ×ˢ Icc 0 s₁ := prod_mono (fun _ ht => ⟨hR₀.1.trans_le ht.1, ht.2⟩) subset_rfl
  have hu := uniqueDiff hR₀.2 hs₁
  have hu' : UniqueDiffOn ℝ (Ioc 0 R₂ ×ˢ Icc 0 s₁) := (uniqueDiffOn_Ioc 0 R₂).prod (uniqueDiffOn_Icc hs₁)
  refine ⟨fun x => (by exact_mod_cast contDiffOn_infty.1 (h1 x) 2 : ContDiffOn ℝ 2 _ _).mono hsub, ?_⟩
  choose c hc hcQ M hM hb using fun k => h2 k R₀ (Ioo_subset_Ioc_self hR₀)
  have hc0 (k : ℕ) : 0 < c k := hcQ k hd
  refine ⟨min (c 0) (min (c 1) (c 2)), lt_min (hc0 0) (lt_min (hc0 1) (hc0 2)), fun x => M 0 x + (M 1 x + M 2 x), (hM 0).add ((hM 1).add (hM 2)), fun k hk p hp x => ?_⟩
  have hM0 (k : ℕ) : 0 ≤ M k x := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hb k p hp x)
  have h3 : min (c 0) (min (c 1) (c 2)) ≤ c k := by
    interval_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h4 : 0 ≤ familyNorm x.1 := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [iteratedFDerivWithin_subset hsub hu hu' ((h1 x.1).of_le (by exact_mod_cast le_top)) hp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 h4)) (norm_nonneg _)).trans ((hb k p hp x).trans ?_)
  have := hM0 0
  have := hM0 1
  have := hM0 2
  interval_cases k <;> linarith

private theorem smooth_sum (hw : IsFlowWindow ε g lam Q R₂ s₁) (hs₁ : 0 < s₁) (hd : DecaysExponentially Q) (hR₀ : R₀ ∈ Ioo 0 R₂) (hn : 1 ≤ n) (hW : IsTame W) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => rSum (insertedLaw ε g lam p.1 p.2 Q) n W) (Icc R₀ R₂ ×ˢ Icc 0 s₁) ∧ ∀ p ∈ Icc R₀ R₂ ×ˢ Icc 0 s₁, ∀ v : ℝ × ℝ,
      HasSum (fun x : PinnedFamily Site (2 * n) =>
          W x.1 * fderivWithin ℝ (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p v)
        (fderivWithin ℝ (fun p : ℝ × ℝ => rSum (insertedLaw ε g lam p.1 p.2 Q) n W) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p v) := by
  obtain ⟨h1, c, hc, M, hM, hb⟩ := smooth_terms hw hs₁ hd hR₀ hn
  obtain ⟨A, hA, hWA⟩ := hW.exp hc
  set K := Icc R₀ R₂ ×ˢ Icc 0 s₁
  have hK : Convex ℝ K := (convex_Icc R₀ R₂).prod (convex_Icc 0 s₁)
  have hu : UniqueDiffOn ℝ K := uniqueDiff hR₀.2 hs₁
  let f (x : PinnedFamily Site (2 * n)) (p : ℝ × ℝ) : ℝ := W x.1 * signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1
  have hf (x : PinnedFamily Site (2 * n)) : ContDiffOn ℝ (2 : ℕ) (f x) K := contDiffOn_const.mul (h1 x.1)
  have hfb (x : PinnedFamily Site (2 * n)) (k : ℕ) (hk : k ≤ 2) (p : ℝ × ℝ) (hp : p ∈ K) : ‖iteratedFDerivWithin ℝ k (f x) K p‖ ≤ A * M x := by
    have h2 : iteratedFDerivWithin ℝ k (f x) K p =
        W x.1 • iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p :=
      iteratedFDerivWithin_const_smul_apply (a := W x.1) (((h1 x.1) p hp).of_le (by exact_mod_cast hk)) hu hp
    rw [h2, norm_smul, Real.norm_eq_abs]
    calc _ ≤ A * Real.exp (c * familyNorm x.1) * ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p‖ :=
          mul_le_mul_of_nonneg_right (hWA x.1) (norm_nonneg _)
      _ = A * (‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p‖ * Real.exp (c * familyNorm x.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb k hk p hp x) hA
  have hu' := hM.mul_left A
  refine ⟨FlowSmooth.contDiffOn_tsum (k := 2) hK hu hf hu' hfb, fun p hp v => ?_⟩
  have h3 := FlowSmooth.iteratedFDerivWithin_tsum (k := 2) hK hu hf hu' hfb (j := 1) one_le_two p hp
  have h4 : HasSum (fun x => iteratedFDerivWithin ℝ 1 (f x) K p) (iteratedFDerivWithin ℝ 1 (fun p => ∑' x, f x p) K p) := by
    rw [h3]
    exact (hu'.of_norm_bounded fun x => hfb x 1 one_le_two p hp).hasSum
  have h5 := h4.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ fun _ => v)
  simp only [ContinuousMultilinearMap.apply_apply, iteratedFDerivWithin_one_apply (hu p hp)] at h5
  refine h5.congr_fun fun x => ?_
  have h6 := fderivWithin_const_mul (hu p hp) ((h1 x.1).differentiableOn (by norm_num) p hp) (W x.1)
  change _ = fderivWithin ℝ (fun p : ℝ × ℝ => W x.1 * signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p v
  rw [h6]
  rfl

end Smooth

section Flow

variable (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hQ hd hR hχ

/-- The derivative in `s` of a weighted sum. -/
theorem hasDerivWithinAt_tame (hn : 1 ≤ n) (hW : IsTame W) :
    (Summable fun x : PinnedFamily Site (2 * n) => W x.1 * insertedCumulant ε g lam R Q x.1) ∧
    HasDerivWithinAt (fun s => rSum (insertedLaw ε g lam R s Q) n W) (dSum ε g lam R Q n W) (Ici 0) 0 := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h1, -⟩ := smooth_terms (n := n) hw hs₁ hd hR₀ hn
  obtain ⟨h2, h3⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  have hmem : R ∈ Icc (R / 2) R₂ := ⟨(half_lt_self hR).le, hR₂.le⟩
  have h4 := h3 (R, 0) ⟨hmem, le_rfl, hs₁.le⟩ (0, 1)
  have h5 (x : PinnedFamily Site (2 * n)) := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hasDerivWithinAt_slice hs₁ (h1 x.1) hmem)
    ((hasDerivWithinAt_cumulant hp hQ hd hR hχ hn).1 x.1)
  simp only [h5] at h4
  exact ⟨h4.summable, (hasDerivWithinAt_slice hs₁ h2 hmem).congr_deriv h4.tsum_eq.symm⟩

/-- The equation in `R` of a weighted sum, for small `s ≥ 0`. -/
private theorem hasDerivAt_rSum (hn : 1 ≤ n) (hW : IsTame W) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), HasDerivAt (fun r => rSum (insertedLaw ε g lam r s Q) n W)
      (R⁻¹ * (1 / 2 * (rPairs (insertedLaw ε g lam R s Q) n (flowKernel ε R) W - rLoop (insertedLaw ε g lam R s Q) n (flowKernel ε R) W))) R := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h1, -⟩ := smooth_terms (n := n) hw hs₁ hd hR₀ hn
  obtain ⟨h2, h3⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  have hmem : R ∈ Ioo (R / 2) R₂ := ⟨half_lt_self hR, hR₂⟩
  filter_upwards [Icc_mem_nhdsGE hs₁] with s hs
  have hps : ((R, s) : ℝ × ℝ) ∈ Icc (R / 2) R₂ ×ˢ Icc 0 s₁ := ⟨Ioo_subset_Icc_self hmem, hs⟩
  have h4 := h3 (R, s) hps (1, 0)
  have h5 (x : PinnedFamily Site (2 * n)) := (hasDerivAt_slice hs hmem ((h1 x.1).differentiableOn (by norm_num) (R, s) hps)).unique
    (((flowEquationInsertion ε g lam Q R₂ s₁ hw R ⟨hR, hR₂.le⟩ s hs).2 n hn x.1).2.2.hasDerivAt (Ioc_mem_nhds hR hR₂))
  simp only [h5] at h4
  -- the sums on the right side converge, since they do for the weight `1`
  obtain ⟨A, hA, hWA⟩ := hW
  obtain ⟨t1, t2, -⟩ := hasSum_insertionDeriv hw hd hR hR₂.le hs hn (isSlow_one n) (Or.inr rfl)
  have hb {f : PinnedFamily Site (2 * n) × Site × Site → ℝ} (hf : Summable fun t => wOne n t.1.1 * f t) : Summable fun t => W t.1.1 * f t :=
    (hf.abs.mul_left A).of_norm_bounded fun t => by
      rw [wOne, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hWA _) (abs_nonneg _)
  have s1 := hb t1
  have s2 := hb t2
  have h6 := (((s1.sub s2).hasSum.prod_fiberwise fun x => ((s1.sub s2).prod_factor x).hasSum).mul_left (1 / 2)).mul_left R⁻¹
  rw [s1.tsum_sub s2] at h6
  refine (hasDerivAt_slice hs hmem (h2.differentiableOn (by norm_num) (R, s) hps)).congr_deriv (h4.unique (h6.congr_fun fun x => ?_))
  have h7 : ∑' p : Site × Site, (W x.1 * (flowKernel ε R (p.1 - p.2) * insertionPairs (insertedLaw ε g lam R s Q) x.1 p.1 p.2) -
      W x.1 * (flowKernel ε R (p.1 - p.2) * signedCumulant (insertedLaw ε g lam R s Q) (attachSite (attachSite x.1 p.1) p.2))) =
      W x.1 * ∑' p : Site × Site, flowKernel ε R (p.1 - p.2) *
        (insertionPairs (insertedLaw ε g lam R s Q) x.1 p.1 p.2 - signedCumulant (insertedLaw ε g lam R s Q) (attachSite (attachSite x.1 p.1) p.2)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by ring
  rw [h7, insertionDeriv]
  ring

/-- **The flow of `∑ W(x) V_n'(x)`** for a bounded weight: `R ∂_R ∑ W V_n' = ½ (j - α d_R ∑ W K_R V_{n+1}')`, if the sum of the products has the derivative `j` in `s`. -/
theorem flow_dSum (hn : 1 ≤ n) (hW : IsTame W) {j : ℝ} (hj : HasDerivWithinAt (fun s => rPairs (insertedLaw ε g lam R s Q) n (flowKernel ε R) W) j (Ici 0) 0) :
    HasDerivAt (fun r => dSum ε g lam r Q n W) (R⁻¹ * (1 / 2 * (j - alphaExp ε * cutMass ε R * dSum ε g lam R Q (n + 1) (lift n R W)))) R := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h2, -⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  obtain ⟨-, h4⟩ := exchange_derivatives hs₁ h2 ⟨half_lt_self hR, hR₂⟩ (hasDerivAt_rSum hp hQ hd hR hχ hn hW)
  have h7 := (hasDerivWithinAt_tame hp hQ hd hR hχ (n := n + 1) (by omega) (isTame_lift hW R)).2.const_mul (alphaExp ε * cutMass ε R)
  simp only [← rLoop_lift _ hn] at h7
  have h8 := (((hj.sub h7).const_mul (1 / 2)).const_mul R⁻¹).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h9 : HasDerivAt (fun r => derivWithin (fun s => rSum (insertedLaw ε g lam r s Q) n W) (Ici 0) 0)
      (R⁻¹ * (1 / 2 * (j - alphaExp ε * cutMass ε R * dSum ε g lam R Q (n + 1) (lift n R W)))) R := by
    rw [← h8]
    exact h4
  refine h9.congr_of_eventuallyEq ?_
  filter_upwards [finite_nhds hp hR hχ] with r hr
  exact ((hasDerivWithinAt_tame hp hQ hd hr.1 hr.2 hn hW).2.derivWithin (uniqueDiffWithinAt_Ici 0)).symm

end Flow

/-- **The flow of `∑ W(x) V_n(x)`** for a bounded weight. -/
theorem flow_rSum (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) (hW : IsTame W) :
    HasDerivAt (fun r => rSum (cutLaw ε g lam r 0) n W)
      (R⁻¹ * (1 / 2 * (rPairs (cutLaw ε g lam R 0) n (flowKernel ε R) W - alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) (n + 1) (lift n R W)))) R := by
  have h := (hasDerivAt_rSum hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ hn hW).self_of_nhdsWithin self_mem_Ici
  simpa only [insertedLaw_zero, rLoop_lift _ hn] using h

end Phi44Eps.Proofs.ResponseWave
