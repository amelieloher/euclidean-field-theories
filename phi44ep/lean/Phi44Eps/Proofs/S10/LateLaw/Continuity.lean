module

public import Phi44Eps.Proofs.S10.LateLaw.Kit
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S7.Bounds.Moments
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# The coefficients of the evolution of `E_{4,R}` are continuous in the length

Paper `paper/phi44eps.tex`, lines 3561–3565 and 3656–3667. Near a length with `χ_R < ∞` the weights of `P_R`, `K_R`, `μ_{n,R}`, of the contacts, of `η_R` and of the forcing `F_{4,R}` have common summable bounds and
are continuous in `R`; so are `ρ_R` and `σ_R`.
-/

public section

open Finset Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.LateFixed

open Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The laws of the displacements -/

theorem profile_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Dominated R fun r x => profileWeight ε g lam r x := by
  obtain ⟨c, hc, h⟩ := NormFlow.profile_lipFamily hp hR hχ
  exact Dominated.of_lip h fun x => Real.one_le_exp (mul_nonneg hc.le (siteNorm_nonneg x))

theorem kernel_dominated (hR : 0 < R) : Dominated R fun r x => smoothingKernel r x := by
  obtain ⟨C, hC, h⟩ := FlowSeries.exists_smoothingKernel_le (R + 1)
  refine ⟨fun x => ((Kernels.continuous_heatKernel x).comp (continuous_pow 2)).continuousAt, fun x => C * Real.exp (-siteNorm x), ?_, ?_⟩
  · have h1 := (SourceLimit.summable_exp_mul_pow one_pos 0).mul_left C
    simpa only [one_mul, pow_zero, mul_one] using h1
  · filter_upwards [Ioo_mem_nhds hR (lt_add_one R)] with r hr x
    rw [abs_of_nonneg (FlowRunning.smoothingKernel_nonneg r x)]
    exact h r hr.1.le hr.2.le x

theorem jump_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Dominated R fun r x => jumpWeight ε g lam r x := by
  have h := (profile_dominated hp hR hχ).prod (kernel_dominated hR)
  have he : Function.Injective fun p : Site × Site => (p.2, p.1 - p.2) := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact Prod.ext (sub_left_injective h2) h1
  exact (h.comp he).fiber

/-! ### Cumulants and contacts -/

theorem shape_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {k n : ℕ} (hn : 1 ≤ n) (hk : k = 2 * n) :
    Dominated R fun r (x : PinnedFamily Site k) => shapeWeight ε g lam r x.1 := by
  subst hk
  exact Dominated.of_lip (NormFlow.shapeWeight_momentLip hp hR hχ hn) fun x => NormFlow.one_le_size x.1

private def contactLabel (m : ℕ) : Option (Option (Fin m)) ≃ Fin (m + 2) := (Equiv.optionCongr finSuccEquivLast.symm).trans finSuccEquivLast.symm

private theorem contactLabel_zero {m : ℕ} (hm : 0 < m) : (contactLabel m (some (some ⟨0, hm⟩))).val = 0 := by
  have h (k : ℕ) (i : Fin k) : (finSuccEquivLast.symm (some i)).val = i.val := by rw [finSuccEquivLast_symm_some]; rfl
  exact (h _ _).trans (h _ _)

/-- The configuration of `m + 2` points in a contact. -/
private def contactFamily {m : ℕ} (hm : 0 < m) (p : PinnedFamily Site m × Site × Site) : PinnedFamily Site (m + 2) :=
  ⟨attachSite (attachSite p.1.1 p.2.1) p.2.2 ∘ (contactLabel m).symm, fun i hi => by
    obtain rfl : i = contactLabel m (some (some ⟨0, hm⟩)) := Fin.ext (hi.trans (contactLabel_zero hm).symm)
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact p.1.2 _ rfl⟩

private theorem contactFamily_injective {m : ℕ} (hm : 0 < m) : Function.Injective (contactFamily hm) := fun p q h => by
  have h1 : attachSite (attachSite p.1.1 p.2.1) p.2.2 = attachSite (attachSite q.1.1 q.2.1) q.2.2 :=
    (contactLabel m).symm.surjective.injective_comp_right (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (funext fun i => congrFun h1 (some (some i)))) (Prod.ext (congrFun h1 (some none)) (congrFun h1 none))

private theorem kernel_le_one (r : ℝ) (x : Site) : |smoothingKernel r x| ≤ 1 := by
  rw [abs_of_nonneg (FlowRunning.smoothingKernel_nonneg r x)]
  exact le_hasSum (hasSum_kernel r) x fun y _ => FlowRunning.smoothingKernel_nonneg r y

theorem contact_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {m n : ℕ} (hm : 0 < m) (hmn : m + 2 = 2 * n) :
    Dominated R fun r (x : PinnedFamily Site m) => contactShape r (shapeWeight ε g lam r) x.1 := by
  have h := (shape_dominated hp hR hχ (by omega) hmn).comp (contactFamily_injective hm)
  have hK (p : PinnedFamily Site m × Site × Site) : ContinuousAt (fun r : ℝ => r ^ 3 * smoothingKernel r (p.2.1 - p.2.2)) R :=
    (continuous_pow 3).continuousAt.mul ((kernel_dominated hR).1 _)
  have hb : ∀ᶠ r : ℝ in 𝓝 R, ∀ p : PinnedFamily Site m × Site × Site, |r ^ 3 * smoothingKernel r (p.2.1 - p.2.2)| ≤ (R + 1) ^ 3 := by
    filter_upwards [Ioo_mem_nhds hR (lt_add_one R)] with r hr p
    have hr0 : 0 < r := hr.1
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (kernel_le_one r _)).trans (pow_le_pow_left₀ hr0.le hr.2.le 3)
  refine (h.mul_bounded hK hb).fiber.congr fun r x => ?_
  refine tsum_congr fun p => ?_
  rw [mul_comm]
  congr 1
  have h1 := shapeWeight_reindex (ε := ε) (g := g) (lam := lam) (R := r) (contactLabel m) (contactFamily hm (x, p)).1
  rw [← h1]
  congr 1
  funext o
  exact (congrArg _ ((contactLabel m).symm_apply_apply o)).symm

/-! ### The loops and the defect -/

theorem mass_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (runningMass ε g lam) R :=
  (runningEquations ε g lam R hp hR hχ).2.2.2.2.2.1.continuousAt

theorem coupling_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (runningCoupling ε g lam) R :=
  (runningEquations ε g lam R hp hR hχ).2.2.2.2.2.2.continuousAt

theorem scaledChi_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (scaledChi ε g lam) R :=
  (Real.continuousAt_rpow_const R _ (Or.inl hR.ne')).mul (runningEquations ε g lam R hp hR hχ).2.2.2.2.1.continuousAt

private theorem eventually_near (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ∀ᶠ r in 𝓝 R, 0 < r ∧ cutSusceptibility ε g lam r < ⊤ :=
  (lt_mem_nhds hR).and (NormFlow.eventually_finite hp hR hχ)

private theorem factor_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (k : ℕ) :
    ContinuousAt (fun r => alphaExp ε * runningMass ε g lam r * scaledChi ε g lam r ^ k) R :=
  (continuousAt_const.mul (mass_continuousAt hp hR hχ)).mul ((scaledChi_continuousAt hp hR hχ).pow k)

theorem massLoop_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (massLoop ε g lam) R := by
  have h := ((factor_continuousAt hp hR hχ 2).div_const 2).mul
    (contact_dominated hp hR hχ (m := 2) (n := 2) two_pos (by norm_num)).continuousAt
  refine h.congr ?_
  filter_upwards [eventually_near hp hR hχ] with r hr
  exact (loopMasses ε g lam r hp hr.1 hr.2).2.1.symm

theorem couplingLoop_continuousAt (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (couplingLoop ε g lam) R := by
  have hg := (shapeSeries ε g lam R hp hR hχ).coupling_pos
  have h12 : ContinuousAt (fun r => 12 * runningCoupling ε g lam r) R := continuousAt_const.mul (coupling_continuousAt hp hR hχ)
  have h := ((factor_continuousAt hp hR hχ 1).div h12 (mul_pos (by norm_num : (0 : ℝ) < 12) hg).ne').mul (contact_dominated hp hR hχ (m := 4) (n := 3) (by norm_num) (by norm_num)).continuousAt
  refine h.congr ?_
  filter_upwards [eventually_near hp hR hχ] with r hr
  simp only [pow_one]
  exact (loopMasses ε g lam r hp hr.1 hr.2).2.2.1.symm

theorem defect_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Dominated R fun r x => profileDefect ε g lam r x := by
  have he : Function.Injective fun z : Site => (⟨![0, z], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩ : PinnedFamily Site 2) := fun z z' h => congrFun (congrArg Subtype.val h) 1
  have h1 := (contact_dominated hp hR hχ (m := 2) (n := 2) two_pos (by norm_num)).comp he
  have h2 := h1.smul (φ := fun r => -(alphaExp ε * runningMass ε g lam r * scaledChi ε g lam r ^ 2 / 2))
    ((factor_continuousAt hp hR hχ 2).div_const 2).neg
  refine (((profile_dominated hp hR hχ).smul (massLoop_continuousAt hp hR hχ)).add h2).congr fun r x => ?_
  rw [profileDefect, sub_eq_add_neg, neg_mul]

/-! ### The forcing -/

private theorem star_dominated {m : ℕ} (hm : 0 < m) {q : Fin m → ℝ → Site → ℝ} (h : ∀ i, Dominated R (q i)) :
    Dominated R fun r (x : PinnedFamily Site m) => starShape (fun i => q i r) x.1 := by
  have he : Function.Injective fun (p : PinnedFamily Site m × Site) (i : Fin m) => p.1.1 i - p.2 := fun p p' h => by
    have h0 : p.2 = p'.2 := by
      have h1 := congrFun h ⟨0, hm⟩
      dsimp only at h1
      rwa [p.1.2 _ rfl, p'.1.2 _ rfl, zero_sub, zero_sub, neg_inj] at h1
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) h0
    have h1 := congrFun h i
    dsimp only at h1
    rw [h0] at h1
    exact sub_left_injective h1
  exact ((Dominated.pi h).comp he).fiber

theorem forcing_dominated (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    Dominated R fun r (x : PinnedFamily Site 4) => quarticForcing ε g lam r x.1 := by
  have hg := coupling_continuousAt hp hR hχ
  have h1 := (star_dominated (m := 4) (by norm_num) fun _ => profile_dominated hp hR hχ).smul ((continuousAt_const.mul hg).mul (couplingLoop_continuousAt hp hR hχ) :
    ContinuousAt (fun r => 6 * runningCoupling ε g lam r * couplingLoop ε g lam r) R)
  have hf := factor_continuousAt hp hR hχ 1
  simp only [pow_one] at hf
  have h2 := (contact_dominated hp hR hχ (m := 4) (n := 3) (by norm_num) (by norm_num)).smul
    (φ := fun r => -(alphaExp ε * runningMass ε g lam r * scaledChi ε g lam r / 2)) (hf.div_const 2).neg
  have h3 (j : Fin 4) : Dominated R fun r (x : PinnedFamily Site 4) => starShape (Function.update (fun _ => profileWeight ε g lam r) j (profileDefect ε g lam r)) x.1 := by
    refine (star_dominated (m := 4) (by norm_num) (q := fun i r => if i = j then profileDefect ε g lam r else profileWeight ε g lam r) fun i => ?_).congr fun r x => ?_
    · by_cases hi : i = j
      · simpa only [hi, ite_true] using defect_dominated hp hR hχ
      · simpa only [hi, ite_false] using profile_dominated hp hR hχ
    · congr 1
      funext i
      rw [Function.update_apply]
  have h4 := (Dominated.sum univ fun j _ => h3 j).smul (φ := fun r => -(6 * runningCoupling ε g lam r)) (continuousAt_const.mul hg).neg
  refine ((h1.add h2).add h4).congr fun r x => ?_
  rw [quarticForcing, sub_eq_add_neg, sub_eq_add_neg, neg_mul, neg_mul]
  rfl

end Phi44Eps.Proofs.LateFixed
