module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentWeight
public import SigmaModel.Proofs.Drift.FoldedJets.CommonWeight
public import SigmaModel.Proofs.Drift.FoldedJets.CompactScale
import SigmaModel.Proofs.Spin.Output.Graph

/-!
# Uniform overlap of the two positive graph caps at bounded scaled fields,
L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter
open scoped Topology Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d)

theorem graph_norm_unit {n : ℕ} (T : Sph n) (z : Amb n)
    (hz : inner ℝ (T : Amb n) z = 0) (hs : ‖z‖ ≤ 1) :
    ‖Real.sqrt (1-‖z‖^2) • (T : Amb n) + z‖ = 1 := by
  let u : Bg.SpinTangent T := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz⟩
  exact SpinOutput.norm_graph T u hs

private theorem positive_inner_close {n : ℕ} (u w : Amb n)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ‖u-w‖ < 1) : 0 < inner ℝ u w := by
  have hsq := norm_sub_sq_real u w
  rw [hu, hw] at hsq
  nlinarith [norm_nonneg (u-w)]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem cap_of_close (g : ℝ) (q : X → Amb (d+1))
    (hq : ∀ x, ‖q x‖ = 1)
    (hT : ∀ x, ‖scaledRef I v g x‖ = 1)
    (hclose : ∀ x, ‖q x - pole d‖ < 1/4)
    (hpole : ∀ x, ‖scaledRef I v g x - pole d‖ < 1/4) :
    ambientCap I v g q := by
  have he : ‖pole d‖ = 1 := by simp [pole]
  refine ⟨pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun x => (hq x).le, ?_, ?_⟩
  · intro x
    apply positive_inner_close _ _ he (hq x)
    rw [norm_sub_rev]
    exact (hclose x).trans (by norm_num)
  · intro x
    apply positive_inner_close _ _ (hT x) (hq x)
    calc
      ‖scaledRef I v g x - q x‖ ≤
          ‖scaledRef I v g x - pole d‖ + ‖pole d - q x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1 := by rw [norm_sub_rev (pole d)]; linarith [hpole x,hclose x]

omit [DecidableEq X] [DecidableEq Y] in
theorem parent_ref_near :
    ∀ᶠ g in 𝓝 (0:ℝ), (∀ y, g^2*‖v y‖^2 ≤ 1/4) ∧
      (∀ x, ‖scaledRef I v g x‖ = 1) ∧
      (∀ x, ‖scaledRef I v g x - pole d‖ < 1/4) := by
  have hv (y : Y) : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖v y‖^2 ≤ 1/4 := by
    have h : ContinuousAt (fun g : ℝ => g^2*‖v y‖^2) 0 := by fun_prop
    exact (h.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have hc (x : X) : ∀ᶠ g : ℝ in 𝓝 0, ‖scaledRef I v g x - pole d‖ < 1/4 := by
    have h : ContinuousAt (fun g => scaledRef I v g x) 0 :=
      (scaled_ref_smooth I v x (r := 0)).continuous.continuousAt
    have hn : ContinuousAt (fun g => ‖scaledRef I v g x - pole d‖) 0 :=
      (h.sub continuousAt_const).norm
    exact hn.eventually_lt_const (by simp [scaledRef])
  filter_upwards [Filter.eventually_all.mpr hv, Filter.eventually_all.mpr hc] with g hg h
  refine ⟨hg,fun x => ?_, h⟩
  rw [← parent_spin_val I v g hg]
  simp

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem parent_small (R : ℝ) (x : X) :
    ∀ᶠ g in 𝓝 (0:ℝ), ∀ w : X → Amb (d+1), ‖w‖ ≤ R →
      ‖g • parentBase (v (I.parent x)) g (w x)‖ < 1/4 := by
  let E := ℝ × (X → Amb (d+1))
  let f : ℝ × Amb (d+1) → Amb (d+1) := fun p => parentBase (v (I.parent x)) p.1 p.2
  let q : E → ℝ × Amb (d+1) := fun p => (p.1,p.2 x)
  have hf : Continuous f := (parent_base_smooth (v (I.parent x)) (r := 0)).continuous
  have hq : Continuous q := continuous_fst.prodMk ((continuous_apply x).comp continuous_snd)
  exact compact_scale_small (f ∘ q) (hf.comp hq) R (1/4) (by norm_num)

omit [AddCommGroup X] [DecidableEq X] in
private theorem out_small (R : ℝ) (x : X) :
    ∀ᶠ g in 𝓝 (0:ℝ), ∀ w : X → Amb (d+1), ‖w‖ ≤ R →
      ‖g • outBase (readTail (w x)) g‖ < 1/4 := by
  let E := ℝ × (X → Amb (d+1))
  let q : E → ℝ × Amb d := fun p => (p.1,readTail (p.2 x))
  have hq : Continuous q := continuous_fst.prodMk
    ((read_tail_smooth (r := 0)).continuous.comp ((continuous_apply x).comp continuous_snd))
  have hf : Continuous (@outBaseJoint d) := (out_base_joint_smooth (r := 0)).continuous
  exact compact_scale_small (outBaseJoint ∘ q) (hf.comp hq) R (1/4) (by norm_num)

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem uniform_chart_small (R : ℝ) :
    ∀ᶠ g in 𝓝 (0:ℝ), ∀ w : X → Amb (d+1), ‖w‖ ≤ R →
      (∀ x, g^2*‖w x‖^2 ≤ 1/4) ∧
      (∀ x, g^2*‖readTail (w x)‖^2 ≤ 1/4) ∧
      (∀ x, ‖g • parentBase (v (I.parent x)) g (w x)‖ < 1/4) ∧
      (∀ x, ‖g • outBase (readTail (w x)) g‖ < 1/4) := by
  have h₁ (x : X) := compact_scale_small
    (fun p : ℝ × (X → Amb (d+1)) => p.2 x)
    ((continuous_apply x).comp continuous_snd) R (1/2) (by norm_num)
  have h₂ (x : X) := compact_scale_small
    (fun p : ℝ × (X → Amb (d+1)) => readTail (p.2 x))
    ((read_tail_smooth (r := 0)).continuous.comp
      ((continuous_apply x).comp continuous_snd)) R (1/2) (by norm_num)
  have h₃ := parent_small I v R
  have h₄ := out_small (X := X) (d := d) R
  filter_upwards [Filter.eventually_all.mpr h₁, Filter.eventually_all.mpr h₂,
    Filter.eventually_all.mpr h₃, Filter.eventually_all.mpr h₄] with g h₁ h₂ h₃ h₄
  intro w hw
  refine ⟨fun x => ?_,fun x => ?_,fun x => h₃ x w hw,fun x => h₄ x w hw⟩
  · have h := h₁ x w hw
    have hn : ‖g • w x‖^2 = g^2*‖w x‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    nlinarith [norm_nonneg (g • w x)]
  · have h := h₂ x w hw
    have hn : ‖g • readTail (w x)‖^2 = g^2*‖readTail (w x)‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    nlinarith [norm_nonneg (g • readTail (w x))]

end

end SigmaModel.DriftFoldedJets

