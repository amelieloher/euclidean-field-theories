module

public import YMFlow.Defs.Deriv
public import YMFlow.M1.Proofs.Pointwise.Log
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R]

/-- The change of chart: `exp(a + a')U = exp(φ_a(a')) exp(a) U` with `φ_a(a')_e = Ψ(a_e, a'_e)`. -/
theorem chart_trans (hL : LogOK N c₁ L) {X : Finset (Link R)} {f : Field R (SU N) → ℝ}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (a a' : X → Lie N)
    (hW : ∀ e, (a e, a' e) ∈ Wtr N c₁) :
    chart f X U (a + a') =
      chart f X (expMul (extendZero X a) U) (fun e => Psi N L (a e, a' e)) := by
  unfold chart
  refine hf _ _ fun e he => ?_
  have key : ∀ b : X → Lie N, extendZero X b e = b ⟨e, he⟩ := fun b => dif_pos he
  show expSU (extendZero X (a + a') e) * U e =
    expSU (extendZero X (fun e => Psi N L (a e, a' e)) e) * (expSU (extendZero X a e) * U e)
  rw [key, key, key, ← mul_assoc]
  exact congrArg (· * U e) (expSU_Psi hL (hW ⟨e, he⟩)).symm

theorem eventually_mem_Wtr (hL : LogOK N c₁ L) (hN : N ≠ 0) {ι : Type} [Fintype ι]
    (a : ι → Lie N) : ∀ᶠ a' in nhds (0 : ι → Lie N), ∀ e, (a e, a' e) ∈ Wtr N c₁ := by
  rw [Filter.eventually_all]
  intro e
  have hc : Continuous fun a' : ι → Lie N => (a e, a' e) :=
    continuous_const.prodMk (continuous_apply e)
  exact (hc.continuousAt.preimage_mem_nhds
    (isOpen_Wtr.mem_nhds (by simpa using mem_Wtr_zero hL hN (a e))))

theorem contDiffAt_phi (hL : LogOK N c₁ L) (hN : N ≠ 0) {ι : Type} [Fintype ι]
    (a : ι → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (a' : ι → Lie N) e => Psi N L (a e, a' e)) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h1 := (contDiffOn_Psi hL).contDiffAt (isOpen_Wtr.mem_nhds (mem_Wtr_zero hL hN (a e)))
  have hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a' : ι → Lie N => (a e, a' e)) 0 :=
    (contDiff_const.prodMk (contDiff_apply ℝ (Lie N) e)).contDiffAt
  exact ContDiffAt.comp (g := Psi N L) (f := fun a' : ι → Lie N => (a e, a' e)) (0 : ι → Lie N)
    h1 hc

theorem phi_zero (hL : LogOK N c₁ L) (hN : N ≠ 0) {ι : Type} (a : ι → Lie N) :
    (fun e => Psi N L (a e, (0 : ι → Lie N) e)) = 0 := by
  funext e
  exact Psi_zero hL hN (a e)

/-- Smoothness of the chart at every point, from smoothness at `0` of all charts. -/
theorem contDiffAt_chart_ball (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) (a : X → Lie N) :
    ContDiffAt ℝ n (chart f X U) a := by
  have h1 := contDiffAt_phi hL hN a
  have h0 := phi_zero hL hN a
  have h2 : ContDiffAt ℝ n (chart f X (expMul (extendZero X a) U))
      ((fun (a' : X → Lie N) e => Psi N L (a e, a' e)) 0) := by
    simp only [h0]; exact hCk _
  have h3 := (h2.comp (0 : X → Lie N) (h1.of_le (by exact_mod_cast le_top)))
  have hev : (fun a' : X → Lie N => chart f X U (a + a')) =ᶠ[nhds 0]
      (chart f X (expMul (extendZero X a) U) ∘ fun (a' : X → Lie N) e => Psi N L (a e, a' e)) := by
    filter_upwards [eventually_mem_Wtr hL hN a] with a' ha'
    exact chart_trans hL hf U a a' ha'
  have h4 := h3.congr_of_eventuallyEq hev
  have h5 : ContDiffAt ℝ n (fun a' : X → Lie N => chart f X U (a + a')) 0 := h4
  have h6 : ContDiffAt ℝ n (fun x : X → Lie N => chart f X U (a + (x - a))) a :=
    ContDiffAt.comp (g := fun a' : X → Lie N => chart f X U (a + a')) (f := fun x => x - a) a
      (by simpa using h5) (contDiffAt_id.sub contDiffAt_const)
  simpa using h6

theorem exists_const_Psi (hL : LogOK N c₁ L) (hN : N ≠ 0) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ c : Lie N, ‖c‖ ≤ 1 → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y => Psi N L (c, y)) 0‖ ≤ D ^ i := by
  choose B hB0 hB using fun i => exists_bound_Psi hL hN i
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), B i, ?_, fun c hc i hi1 hi => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (n + 1), B i := Finset.sum_nonneg fun i _ => hB0 i
    linarith
  · have h1 : B i ≤ ∑ i ∈ Finset.range (n + 1), B i :=
      Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_range.2 (by omega))
    have h0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), B i := Finset.sum_nonneg fun i _ => hB0 i
    calc _ ≤ B i := hB i c hc
      _ ≤ 1 + ∑ i ∈ Finset.range (n + 1), B i := by linarith
      _ ≤ (1 + ∑ i ∈ Finset.range (n + 1), B i) ^ i :=
        le_self_pow₀ (by linarith) (by omega)

theorem norm_proj_le_one {ι : Type} [Fintype ι] (e : ι) :
    ‖(ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_le_pi_norm x e

/-- The derivatives of the transition map `a' ↦ (Ψ(a_e, a'_e))_e` at `0`, in the sup norm. -/
theorem norm_iteratedFDeriv_phi_le (hL : LogOK N c₁ L) (hN : N ≠ 0) {ι : Type} [Fintype ι]
    (a : ι → Lie N) (ha : ‖a‖ ≤ 1) {D : ℝ} {m : ℕ} (hD : 1 ≤ D)
    (hDc : ∀ c : Lie N, ‖c‖ ≤ 1 → ∀ i : ℕ, 1 ≤ i → i ≤ m →
      ‖iteratedFDeriv ℝ i (fun y => Psi N L (c, y)) 0‖ ≤ D ^ i) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (fun (a' : ι → Lie N) e => Psi N L (a e, a' e)) 0‖ ≤ D ^ i := by
  refine Lib.Taylor.norm_iteratedFDeriv_pi_le_Mixed (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)
    (fun e => ?_) (by positivity) fun e => ?_
  · have h1 := (contDiffOn_Psi hL).contDiffAt (isOpen_Wtr.mem_nhds (mem_Wtr_zero hL hN (a e)))
    exact ContDiffAt.comp (g := Psi N L) (f := fun a' : ι → Lie N => (a e, a' e)) (0 : ι → Lie N)
      h1 (contDiff_const.prodMk (contDiff_apply ℝ (Lie N) e)).contDiffAt
  · have h1 := (contDiffOn_Psi hL).contDiffAt (isOpen_Wtr.mem_nhds (mem_Wtr_zero hL hN (a e)))
    have h2 : ContDiffAt ℝ i (fun y => Psi N L (a e, y)) ((ContinuousLinearMap.proj e :
        (ι → Lie N) →L[ℝ] Lie N) 0) := by
      have := ContDiffAt.comp (g := Psi N L) (f := fun y : Lie N => (a e, y)) (0 : Lie N) h1
        (contDiff_const.prodMk contDiff_id).contDiffAt
      exact (this.of_le (by exact_mod_cast le_top))
    have h3 := Lib.Taylor.iteratedFDeriv_comp_clm_at (ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N)
      h2 (le_refl i)
    have h4 : (fun a' : ι → Lie N => Psi N L (a e, a' e)) =
        (fun y => Psi N L (a e, y)) ∘ (ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N) := rfl
    rw [h4, h3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ∏ _l : Fin i, ‖(ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
        (fun _ _ => norm_proj_le_one e)
    have hae : ‖a e‖ ≤ 1 := (norm_le_pi_norm a e).trans ha
    calc _ ≤ ‖iteratedFDeriv ℝ i (fun y => Psi N L (a e, y)) 0‖ * 1 :=
          mul_le_mul_of_nonneg_left (by simpa using hp) (norm_nonneg _)
      _ ≤ D ^ i := by rw [mul_one]; exact hDc _ hae i hi1 hi

/-- The derivatives of the chart at a point `a` of the unit ball, from those at `0` of all charts. -/
theorem norm_chart_le (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) {M D : ℝ} (hD : 1 ≤ D)
    (hDc : ∀ c : Lie N, ‖c‖ ≤ 1 → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y => Psi N L (c, y)) 0‖ ≤ D ^ i)
    (hM : ∀ U l, l ≤ n → ‖iteratedFDeriv ℝ l (chart f X U) 0‖ ≤ M)
    (U : Field R (SU N)) (a : X → Lie N) (ha : ‖a‖ ≤ 1) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (chart f X U) a‖ ≤ j.factorial * M * D ^ j := by
  have h0 := phi_zero hL hN a
  have hev : (fun a' : X → Lie N => chart f X U (a + a')) =ᶠ[nhds 0]
      (chart f X (expMul (extendZero X a) U) ∘ fun (a' : X → Lie N) e => Psi N L (a e, a' e)) := by
    filter_upwards [eventually_mem_Wtr hL hN a] with a' ha'
    exact chart_trans hL hf U a a' ha'
  have e1 : iteratedFDeriv ℝ j (chart f X U) a =
      iteratedFDeriv ℝ j (chart f X (expMul (extendZero X a) U) ∘
        fun (a' : X → Lie N) e => Psi N L (a e, a' e)) 0 := by
    rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_comp_add_left, add_zero]
  rw [e1]
  have hg : ContDiffAt ℝ j (chart f X (expMul (extendZero X a) U))
      ((fun (a' : X → Lie N) e => Psi N L (a e, a' e)) 0) := by
    simp only [h0]; exact (hCk _).of_le (by exact_mod_cast hj)
  have hφ : ContDiffAt ℝ j (fun (a' : X → Lie N) e => Psi N L (a e, a' e)) 0 :=
    (contDiffAt_phi hL hN a).of_le (by exact_mod_cast le_top)
  refine Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed hg hφ (C := M) (D := D) (fun i hi => ?_)
    (fun i hi1 hi => norm_iteratedFDeriv_phi_le hL hN a ha hD hDc i hi1 (hi.trans hj))
  simp only [h0]
  exact hM _ i (hi.trans hj)

end YMFlow.M1.Pointwise
