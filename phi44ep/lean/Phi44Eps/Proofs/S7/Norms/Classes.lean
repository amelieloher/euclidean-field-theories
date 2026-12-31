module

public import Phi44Eps.Proofs.S7.Norms.Jump
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The two classes of test functions

Paper `paper/phi44eps.tex`, lines 1911–1917 and 2128–2139. `lipClass` are the functions with Lipschitz constant one that vanish if all points coincide; for measures of total mass zero the supremum over
this class is `‖·‖_Lip`. `boundedClass` are the functions of `‖·‖_BL`. The factors for the change of the unit by `s` are `s` and `max 1 s`; so only the first norm contracts for `s < 1`.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NormFlow

variable {m : ℕ} {R : ℝ} {q : Site → ℝ} {w : (Fin m → Site) → ℝ} {f : (Fin m → Space) → ℝ}

/-- The test functions of `‖·‖_Lip`, normalised (line 2134). -/
def lipClass (m : ℕ) : Set ((Fin m → Space) → ℝ) := {f | IsLipschitzTest f ∧ f 0 = 0}

/-- The test functions of `‖·‖_BL`. -/
def boundedClass (m : ℕ) : Set ((Fin m → Space) → ℝ) := {f | IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1}

theorem lipClass_growth (hf : f ∈ lipClass m) : Growth f := fun z => by
  have h := hf.1.2 z 0
  rw [hf.2, sub_zero] at h
  simp only [Pi.zero_apply, sub_zero] at h
  linarith

theorem boundedClass_growth (hf : f ∈ boundedClass m) : Growth f := fun z =>
  (hf.2 z).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))

/-- The rescaled test function `z ↦ f(sz)/t` for `t ≥ s` (line 2129). -/
private theorem isLipschitzTest_scale {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hf : IsLipschitzTest f) :
    IsLipschitzTest fun z => t⁻¹ * f fun i => s • z i := by
  have ht : 0 < t := hs.trans_le hst
  constructor
  · intro z c
    simp only [smul_add]
    rw [hf.1 (fun i => s • z i) (s • c)]
  · intro z z'
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]
    refine (hf.2 _ _).trans ?_
    simp only [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, ← mul_sum]
    exact mul_le_mul_of_nonneg_right hst (sum_nonneg fun _ _ => norm_nonneg _)

theorem isTestClass_lip (m : ℕ) : IsTestClass (lipClass m) id where
  growth _ hf := lipClass_growth hf
  scale_pos _ hs := hs
  scale s hs f hf := by
    refine ⟨fun z => s⁻¹ * f fun i => s • z i, ⟨isLipschitzTest_scale hs le_rfl hf.1, ?_⟩, fun z => (mul_inv_cancel_left₀ hs.ne' _).symm⟩
    simp only [Pi.zero_apply, smul_zero]
    rw [show (fun _ : Fin m => (0 : Space)) = 0 from rfl, hf.2, mul_zero]

theorem isTestClass_bounded (m : ℕ) : IsTestClass (boundedClass m) (max 1) where
  growth _ hf := boundedClass_growth hf
  scale_pos _ _ := lt_max_of_lt_left one_pos
  scale s hs f hf := by
    have ht : 0 < max 1 s := lt_max_of_lt_left one_pos
    refine ⟨fun z => (max 1 s)⁻¹ * f fun i => s • z i, ⟨isLipschitzTest_scale hs (le_max_right _ _) hf.1, fun z => ?_⟩,
      fun z => (mul_inv_cancel_left₀ ht.ne' _).symm⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_one]
    exact (hf.2 _).trans (le_max_left _ _)

/-! ### The norms of the paper -/

private theorem shapeIntegral_sub_const {c : ℝ} (hw : Summable fun x : PinnedFamily Site m => w x.1)
    (hf : Summable fun x : PinnedFamily Site m => w x.1 * (f (fun i => scaledSite R (x.1 i)) - c)) :
    shapeIntegral R w f = shapeIntegral R w (fun z => f z - c) + c * shapeMass w := by
  rw [shapeIntegral, shapeIntegral, shapeMass, ← tsum_mul_left, ← hf.tsum_add (hw.mul_left c)]
  exact tsum_congr fun x => by ring

/-- For total mass zero a constant can be subtracted from the test function. -/
private theorem exists_normalised (hR : 0 < R) (hw : HasMoment w) (h0 : shapeMass w = 0) (hf : IsLipschitzTest f) :
    ∃ h ∈ lipClass m, shapeIntegral R w f = shapeIntegral R w h := by
  have h1 : IsLipschitzTest fun z => f z - f 0 := by
    refine ⟨fun z c => congrArg (· - f 0) (hf.1 z c), fun z z' => ?_⟩
    rw [sub_sub_sub_cancel_right]
    exact hf.2 z z'
  have hh : (fun z => f z - f 0) ∈ lipClass m := ⟨h1, sub_self (f 0)⟩
  have hs := summable_integrand (f := fun z => f z - f 0) hR (lipClass_growth hh) hw
  have he := shapeIntegral_sub_const (c := f 0) hw.summable hs
  rw [h0, mul_zero, add_zero] at he
  exact ⟨fun z => f z - f 0, hh, he⟩

/-- For total mass zero the normalised functions give the norm (line 2134). -/
theorem lipNorm_eq (hR : 0 < R) (hw : HasMoment w) (h0 : shapeMass w = 0) : lipNorm R w = testNorm (lipClass m) R w := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  · obtain ⟨h, hh, he⟩ := exists_normalised hR hw h0 hf
    rw [he]
    exact le_iSup₂ (f := fun (f : (Fin m → Space) → ℝ) (_ : f ∈ lipClass m) => ENNReal.ofReal (shapeIntegral R w f)) h hh
  · exact le_iSup₂ (f := fun (f : (Fin m → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R w f)) f hf.1

/-! ### The jumps do not increase the norms -/

section Jumps

variable [NeZero m]

theorem jump_le_bounded (hR : 0 < R) (hq : StepMoment q) (hq0 : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hw : HasMoment w) (hi : Invariant w) (i : Fin m)
    (hf : f ∈ boundedClass m) : shapeIntegral R (jumpShape q i w) f ≤ classNorm (boundedClass m) R w := by
  have hg := boundedClass_growth hf
  rw [shapeIntegral_jump hR hq hw hi hg hf.1.1 i]
  exact (isTestClass_bounded m).le_classNorm hR hw ⟨isLipschitzTest_jumpTest hR hq hq0 hq1 hg hf.1 i, abs_jumpTest_le_one hq0 hq1 hf.2 i⟩

theorem jump_le_lip (hR : 0 < R) (hq : StepMoment q) (hq0 : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hw : HasMoment w) (hi : Invariant w) (h0 : shapeMass w = 0)
    (i : Fin m) (hf : f ∈ lipClass m) : shapeIntegral R (jumpShape q i w) f ≤ classNorm (lipClass m) R w := by
  have hg := lipClass_growth hf
  rw [shapeIntegral_jump hR hq hw hi hg hf.1.1 i]
  obtain ⟨h, hh, he⟩ := exists_normalised hR hw h0 (isLipschitzTest_jumpTest hR hq hq0 hq1 hg hf.1 i)
  rw [he]
  exact (isTestClass_lip m).le_classNorm hR hw hh

end Jumps

/-! ### The change of the unit at the first order -/

theorem tendsto_scale_lip (hR : 0 < R) : Tendsto (fun r => (r - R)⁻¹ * (id (R / r) - 1)) (𝓝[>] R) (𝓝 (-(R⁻¹ * 1))) := by
  have h : Tendsto (fun r : ℝ => -r⁻¹) (𝓝[>] R) (𝓝 (-(R⁻¹ * 1))) := by
    rw [mul_one]
    exact ((continuousAt_inv₀ hR.ne').neg.tendsto).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 : r - R ≠ 0 := (sub_pos.2 hr).ne'
  have h2 : r ≠ 0 := (hR.trans hr).ne'
  rw [id]
  field_simp
  ring

theorem tendsto_scale_bounded (hR : 0 < R) : Tendsto (fun r => (r - R)⁻¹ * (max 1 (R / r) - 1)) (𝓝[>] R) (𝓝 (-(R⁻¹ * 0))) := by
  rw [mul_zero, neg_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [max_eq_left ((div_le_one (hR.trans hr)).2 (le_of_lt hr)), sub_self, mul_zero]

theorem tendsto_max_one : Tendsto (max (1 : ℝ)) (𝓝 1) (𝓝 1) := by
  have h : Continuous (max (1 : ℝ)) := continuous_const.max continuous_id
  simpa using h.tendsto 1

end Phi44Eps.Proofs.NormFlow
