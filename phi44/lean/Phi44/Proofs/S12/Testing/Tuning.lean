module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S7b.Calc.Image

/-! On the tuned torus the spin posterior is strictly convex, and each
subsequent posterior has the coercivity required by (e.gradient). -/

open Filter Matrix Finset
open scoped Topology Matrix ContDiff

namespace Phi44.Proofs.S12Testing

private theorem scheduled_mass_le {b M j : ℕ} [NeZero b] {θ : ℝ} (hθ : 0 < θ) (hj : j < M) :
    schedAt b M θ j ≤ θ / (b : ℝ) ^ 2 := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (NeZero.pos b)
  have he : (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ (b : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hb (by omega)
  calc
    _ ≤ θ * (b : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left he hθ.le
    _ = _ := by rw [_root_.zpow_neg, zpow_ofNat]; ring

private theorem stepAdmissible_cast {b m N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {A : AdmConstants} {a : ℝ} (h : N = N') {V : TorusField N → ℝ}
    (hV : IsStepAdmissible A b m N a V) :
    IsStepAdmissible A b m N' a (fun z => V (castField h.symm z)) := by
  subst N'
  exact hV

private theorem mass_positive (D : TunedSetup) {g : ℝ} (T : TunedFlow D g) {M : ℕ}
    (hM : 1 ≤ M) (hθ : D.θ ∈ Set.Ioc 0 (1 / 2)) (hg : D.Cbar * g < 64) :
    0 < 64 + T.lam M := by
  let t := schedAt D.b M D.θ 0
  have ht : 0 ≤ t := by exact mul_nonneg hθ.1.le (zpow_nonneg (Nat.cast_nonneg _) _)
  have ht' : t ≤ 1 := by
    have hh := scheduled_mass_le (b := D.b) hθ.1 (show 0 < M by omega)
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    exact hh.trans (div_le_one_of_le₀ (hθ.2.trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans
      (one_le_pow₀ hb))) (by positivity))
  have hcenter : 0 ≤ bandCentre t := by
    unfold bandCentre
    exact div_nonneg ht (by linarith only [ht'])
  have hmass := T.isTunedMass M hM
  change IsStopMass D.b D.Q M D.θ g M D.θ D.Cbar D.K' (T.lam M) at hmass
  have htune : |T.lam M - bandCentre t| ≤ D.Cbar * g := hmass.1.1
  linarith only [(abs_le.mp htune).1, hcenter, hg]

/-- At sufficiently small bare coupling, all the one-step convexity hypotheses
hold simultaneously for the tuned flow. -/
public theorem tunedStepRegular (hMix : MixtureCoercivity.Stmt) (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M, 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      0 < 64 + T.lam M ∧
        (∀ j ≤ M, IsRegularEnergy (Ch.H j) ∧ 0 < T.coup M j ∧ T.coup M j ≤ 2 * g) ∧
        (∀ j (hj : j < M), HasBoundedHigherDerivs (Ch.stepEnergy j hj) ∧
          ∃ c > (0 : ℝ), ∀ s, HessianGE c (conditionalPotential D.b (Ch.stepEnergy j hj) s)) := by
  obtain ⟨c, hc, hMix⟩ := hMix
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨c₀, hc₀, hMix⟩ := (hpos.and hMix).exists
  obtain ⟨ϱ, hMix, hTune⟩ := (hMix.and hTune).exists
  unfold TunedSetup.Eventually
  filter_upwards [hMix, hTune] with κ hMix hTune
  obtain ⟨δ, hMix, hTune⟩ := (hMix.and hTune).exists
  obtain ⟨Λ, hMix, hTune⟩ := (hMix.and hTune).exists
  obtain ⟨ζ, hζ, hMix⟩ := (hpos.and hMix).exists
  obtain ⟨ϱ', hMix, hTune⟩ := (hMix.and hTune).exists
  filter_upwards [hMix, hTune, eventually_ge_atTop (3 : ℕ)] with b hMix hTune hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨ε, hε, hMix⟩ := (hpos.and hMix).exists
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 (1 / 2) :=
    hpos.and (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)))
  filter_upwards [hTune hodd, hθ] with θ hTune hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  obtain ⟨K, hTune⟩ := (hTune Q hratio).exists
  obtain ⟨_, _, _, _, hTune⟩ := hTune
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with K' hTune
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, max K 0 * Real.sqrt (2 * g) < ε := by
    apply nhdsWithin_le_nhds
    have hn : Continuous (fun x : ℝ => max K 0 * Real.sqrt (2 * x)) := by fun_prop
    exact hn.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
  have hmass : ∀ᶠ g : ℝ in 𝓝[>] 0, Cbar * g < 64 := by
    apply nhdsWithin_le_nhds
    exact (continuous_const.mul continuous_id).continuousAt.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hTune, hsmall, hmass] with g hTune hsmall hmass
  intro T M hM Ch
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hCoords, hInfo⟩ :=
    (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hFamilies⟩ := hCoords.exists_isFlowCoords
  have h := hInfo ν rem gm hFamilies
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hcoup (j : ℕ) (hj : j ≤ M) : gm j (T.lam M) = T.coup M j := by
    have hc := (hCoords j hj (T.lam M) ⟨hα, hβ⟩).unique
      (y₁ := (ν j (T.lam M), rem j (T.lam M), gm j (T.lam M)))
      (y₂ := (T.nu M j, r j (T.lam M), T.coup M j))
      (hFamilies j hj (T.lam M) ⟨hα, hβ⟩) (hr j hj (T.lam M) rfl)
    exact congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) hc
  refine ⟨mass_positive _ T hM hθ hmass, ?_, fun j hj => ?_⟩
  · intro j hj
    obtain ⟨_, hAdm, _, _, hcouplingPos, hcoupling, _⟩ :=
      (h.1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
    exact ⟨hAdm.2.1, hcoup j hj ▸ hcouplingPos, hcoup j hj ▸ hcoupling⟩
  obtain ⟨_, hAdm, _, _, _, hcoupling, _⟩ := (h.1 j hj.le).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hbase := (h.2.2.2.2 j hj.le).1
  have ht : s.sched j ≤ θ / (b : ℝ) ^ 2 := by
    simpa only [s, Stop.sched_eq, Stop.last] using scheduled_mass_le hθ.1 hj
  have hs : K * Real.sqrt (gm j (T.lam M)) ≤ ε := by
    calc
      _ ≤ max K 0 * Real.sqrt (2 * g) := mul_le_mul (le_max_left _ _)
        (Real.sqrt_le_sqrt hcoupling) (Real.sqrt_nonneg _) (le_max_right _ _)
      _ ≤ ε := hsmall.le
  let N := levelSide Q b M (j + 1)
  have hEven : Even N := hratio.2.2.1.mul_right _
  have hadm : IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b j
      (b * N) (K * Real.sqrt (gm j (T.lam M))) (Ch.stepEnergy j hj) :=
    stepAdmissible_cast (Ch.side_step j hj) ⟨hAdm, _, _, ht, hbase⟩
  obtain ⟨hr, hh⟩ := hMix θ hθ Λ' ς hodd N hEven j _ (shift_mixture_self hs hadm)
  exact ⟨hr, c * ((b : ℝ) ^ 2)⁻¹, by positivity, shift_mixture_hessianGE hc hc₀.le hζ.le hr hh⟩

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem boundedHigherDerivs_add {X : Type*} [Fintype X] [DecidableEq X]
    {V W : (X → ℝ) → ℝ} (hV : HasBoundedHigherDerivs V) (hW : HasBoundedHigherDerivs W) :
    HasBoundedHigherDerivs (fun x => V x + W x) := by
  refine ⟨hV.contDiff.add hW.contDiff, ?_⟩
  intro n hn
  obtain ⟨CV, hCV⟩ := hV.bounded n hn
  obtain ⟨CW, hCW⟩ := hW.bounded n hn
  refine ⟨CV + CW, fun x => ?_⟩
  have he : iteratedFDeriv ℝ n (fun x => V x + W x) x =
      iteratedFDeriv ℝ n V x + iteratedFDeriv ℝ n W x := by
    exact fun_iteratedFDeriv_add_apply (hV.contDiff.of_le (by simp)).contDiffAt
      (hW.contDiff.of_le (by simp)).contDiffAt
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hCV x) (hCW x))

private theorem boundedHigherDerivs_square {X : Type*} [Fintype X] [DecidableEq X]
    (L : (X → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    HasBoundedHigherDerivs (fun x => 1 / 2 * (L x - a) ^ 2) := by
  let G (x : X → ℝ) : ℝ := 1 / 2 * (L x - a) ^ 2
  refine ⟨((L.contDiff.sub contDiff_const).pow 2).const_smul (1 / 2 : ℝ), ?_⟩
  have hD (x : X → ℝ) : HasFDerivAt G ((L x - a) • L) x := by
    have h := (((L.hasFDerivAt (x := x)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext w
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  have hDD : fderiv ℝ (fderiv ℝ G) = fun _ => L.smulRight L := by
    funext x
    rw [show fderiv ℝ G = (fun z => (L z - a) • L) from funext fun z => (hD z).fderiv]
    exact ((L.hasFDerivAt.sub_const a).smul_const L).fderiv
  intro n hn
  refine ⟨‖L.smulRight L‖, fun x => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv (n := m + 1), ← norm_iteratedFDeriv_fderiv (n := m), hDD]
  cases m with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ m =>
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg (L.smulRight L)

private theorem boundedHigherDerivs_finset_sum {X ι : Type*} [Fintype X] [DecidableEq X]
    (s : Finset ι) (V : ι → (X → ℝ) → ℝ) (hV : ∀ i ∈ s, HasBoundedHigherDerivs (V i)) :
    HasBoundedHigherDerivs (fun x => ∑ i ∈ s, V i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show HasBoundedHigherDerivs (fun _ : X → ℝ => (0 : ℝ)) from
        ⟨contDiff_const, fun n hn => ⟨0, fun x => by
          simp [iteratedFDeriv_const_of_ne (show n ≠ 0 by omega)]⟩⟩)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact boundedHigherDerivs_add (hV _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hV _ (Finset.mem_insert_of_mem hi))

private theorem conditional_boundedHigherDerivs {H : TorusField (b * N) → ℝ}
    (hH : HasBoundedHigherDerivs H) (p : TorusField N) :
    HasBoundedHigherDerivs (conditionalPotential b H p) := by
  let L (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap
  have he : conditionalPotential b H p = fun x =>
      H x + ∑ y, 1 / 2 * (L y x - p y) ^ 2 := by
    funext x
    rw [conditionalPotential, Finset.mul_sum]
    rfl
  rw [he]
  exact boundedHigherDerivs_add hH
    (boundedHigherDerivs_finset_sum _ _ fun y _ => boundedHigherDerivs_square (L y) (p y))

private theorem castField_cancel {A B : ℕ} (h : A = B) (x : TorusField B) :
    castField h (castField h.symm x) = x := by cases h; rfl

private theorem castSite_cancel {A B : ℕ} (h : A = B) (x : TorusSite B) :
    castSite h (castSite h.symm x) = x := by cases h; rfl

/-- Assemble the link family from a positive Hessian bound for each step. -/
public theorem linkFamily_of_step_hessian (hT : TransferMatrix.ExistsUnique.Stmt)
    (hW : SpinPotential.Regular.Stmt) (C : ObservationChain)
    (hg : 0 < C.g) (hm : 0 < 64 + C.mass)
    (hreg : ∀ j (hj : j < C.M), HasBoundedHigherDerivs (C.stepEnergy j hj))
    (hco : ∀ j (hj : j < C.M), ∃ c > (0 : ℝ), ∀ p,
      HessianGE c (conditionalPotential C.b (C.stepEnergy j hj) p)) :
    ∃ J : C.LinkFamily, C.IsLinkFamily J := by
  classical
  obtain ⟨spinJ, hSpin, _⟩ := SpinLink.ExistsUnique.of_transferMatrix hT hW (C.side 0) C.mass C.g hg hm
  have hStep (j : ℕ) (hj : j < C.M) :
      ∃ J, IsLink C.b (C.stepEnergy j hj) J := by
    obtain ⟨c, hc, hcoerc⟩ := hco j hj
    have hExist (p : TorusField (C.side (j + 1))) :
        ∃ J, IsTransfer C.b (C.stepEnergy j hj) p J :=
      (hT _ _ _ c hc ((conditional_boundedHigherDerivs (hreg j hj) p).hasPolyHigherDerivs)
        (hcoerc p) (blockAvg C.b (C.side (j + 1)))ᵀ).2.exists
    exact ⟨fun p => (hExist p).choose, fun p => (hExist p).choose_spec⟩
  let J : C.LinkFamily
    | 0 => spinJ
    | j + 1 => fun p x => if hj : j < C.M then
        Matrix.of fun u y => (hStep j hj).choose p (castField (C.side_step j hj) x)
          (castSite (C.side_step j hj) u) y
      else 0
  refine ⟨J, hSpin, fun j hj => ?_⟩
  have hEq : (fun (p : TorusField (C.side (j + 1))) x => Matrix.of fun u y =>
      J (j + 1) p (castField (C.side_step j hj).symm x) (castSite (C.side_step j hj).symm u) y) =
      (hStep j hj).choose := by
    funext p x u y
    simp only [J, dite_eq_left hj, of_apply]
    exact congrArg₂ (fun f a => (hStep j hj).choose p f a y)
      (castField_cancel (C.side_step j hj) x) (castSite_cancel (C.side_step j hj) u)
  exact (congrArg (IsLink C.b (C.stepEnergy j hj)) hEq).mpr (hStep j hj).choose_spec

end Phi44.Proofs.S12Testing
