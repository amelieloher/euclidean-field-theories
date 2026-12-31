module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.FlowEnergy
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Reversible.Flow.ForcedLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Nonexplosive pathwise gradient flows

The equation with additive noise. Centering the forcing at time zero lets the same solution map accept every
continuous forcing path.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter InnerProductSpace MeasureTheory
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem semigroupForced_unique_on {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {K : ℝ} (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    {T : ℝ} {w y z : ℝ → E} (h₀ : y 0 = z 0)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-∇ Ψ (y t + w t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (-∇ Ψ (z t + w t)) (Icc 0 T) t) :
    EqOn y z (Icc 0 T) := by
  intro t ht
  have hs : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := semigroupSynchronous_norm_le hΨ hess ht.1 w y z
    (fun s hh => (hy s (hs hh)).mono hs) (fun s hh => (hz s (hs hh)).mono hs)
  rw [h₀, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

private theorem semigroupForced_integral {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {T : ℝ} {w y : ℝ → E} (hw : ContinuousOn w (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-∇ Ψ (y t + w t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = y 0 - ∫ u in (0 : ℝ)..t, ∇ Ψ (y u + w u) := by
  have hT : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn y (Icc 0 t) := fun s hs => (hy s (hT hs)).continuousWithinAt.mono hT
  have hΨ' := (Energy.contDiff_gradient hΨ (m := 1) (by norm_num)).continuous
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hc
    (fun s hs => ((hy s (hT (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
    ((hΨ'.comp_continuousOn (hc.add (hw.mono hT))).neg.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_neg] at hi
  calc
    y t = (y t - y 0) + y 0 := by abel
    _ = _ := by rw [← hi]; abel

private theorem semigroupForced_hasDerivWithinAt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (x : E) (w X : C(ℝ≥0, E))
    (hX : ∀ t, X t = x + (w t - w 0) - ∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (X u.toNNReal))
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u : ℝ => X u.toNNReal - (w u.toNNReal - w 0))
      (-∇ Ψ (X t.toNNReal)) (Icc 0 T) t := by
  let f (u : ℝ) := ∇ Ψ (X u.toNNReal)
  have hc : Continuous f :=
    (Energy.contDiff_gradient hΨ (m := 1) (by norm_num)).continuous.comp
      (X.continuous.comp continuous_real_toNNReal)
  have hp := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsum := (hasDerivAt_const t x).sub hp
  refine (zero_sub (f t) ▸ hsum.hasDerivWithinAt).congr (fun u hu => ?_) ?_
  · have h := hX u.toNNReal
    rw [Real.coe_toNNReal _ hu.1] at h
    rw [h]
    dsimp [f]
    abel
  · have h := hX t.toNNReal
    rw [Real.coe_toNNReal _ ht.1] at h
    rw [h]
    dsimp [f]
    abel

/-- Existence and uniqueness of the path, without explosion.
The driving path `w = √2 B` gives the variance rate two. The solution exists
on the entire half-line for every continuous additive driver. -/
theorem conditionalDerivativeFlow_path_existsUnique
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) :
    ∃! X : C(ℝ≥0, E), ∀ t,
      X t = x + (w t - w 0) - ∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (X u.toNNReal) := by
  let W (u : ℝ) := w u.toNNReal - w 0
  have hW : Continuous W := (w.continuous.comp continuous_real_toNNReal).sub continuous_const
  choose Y hY₀ hY using fun n : ℕ =>
    semigroupForcedFinite_exists hΨ hess (T := n) (Nat.cast_nonneg n) hW x
  have hagree {n m : ℕ} (hmn : n ≤ m) : EqOn (Y n) (Y m) (Icc 0 (n : ℝ)) := by
    have hs : Icc (0 : ℝ) (n : ℝ) ⊆ Icc 0 (m : ℝ) :=
      Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
    exact semigroupForced_unique_on hΨ hess ((hY₀ n).trans (hY₀ m).symm)
      (hY n) (fun u hu => (hY m u (hs hu)).mono hs)
  let Yglobal (t : ℝ≥0) : E := Y (Nat.ceil (t : ℝ)) t
  have heq (n : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ n) : Yglobal t = Y n t :=
    hagree (Nat.ceil_le.mpr ht) ⟨t.2, Nat.le_ceil _⟩
  have hYglobal : Continuous Yglobal := by
    apply continuous_iff_continuousAt.2
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have hloc : Yglobal =ᶠ[𝓝 t] fun u : ℝ≥0 => Y n u := by
      filter_upwards [continuous_subtype_val.continuousAt (Iio_mem_nhds hn)] with u hu
      exact heq n u hu.le
    have hc : ContinuousOn (Y n) (Icc 0 (n : ℝ)) :=
      fun u hu => (hY n u hu).continuousWithinAt
    have hu : ContinuousAt (fun u : ℝ≥0 => Y n u) t := by
      have ht' : ContinuousWithinAt (Y n) (Icc 0 (n : ℝ)) (t : ℝ) :=
        hc t ⟨t.2, hn.le⟩
      refine ht'.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        Subtype.val continuous_subtype_val.continuousAt ?_)
      filter_upwards [continuous_subtype_val.continuousAt (Iio_mem_nhds hn)] with u hu
      exact ⟨u.2, hu.le⟩
    exact hu.congr hloc.symm
  let X : C(ℝ≥0, E) := ⟨fun t => Yglobal t + (w t - w 0),
    hYglobal.add (w.continuous.sub continuous_const)⟩
  have hX (t : ℝ≥0) :
      X t = x + (w t - w 0) - ∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (X u.toNNReal) := by
    let n := Nat.ceil (t : ℝ)
    have ht : (t : ℝ) ∈ Icc 0 (n : ℝ) := ⟨t.2, Nat.le_ceil _⟩
    change Yglobal t + (w t - w 0) = _
    rw [heq n t ht.2, semigroupForced_integral hΨ hW.continuousOn (hY n) ht, hY₀ n]
    have hI :
        (∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (Y n u + W u)) =
          ∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (X u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) (t : ℝ) := by
        simpa only [uIcc_of_le (show (0 : ℝ) ≤ t from t.2)] using hu
      change ∇ Ψ (Y n u + W u) = ∇ Ψ (Yglobal u.toNNReal + W u)
      rw [heq n u.toNNReal (by rw [Real.coe_toNNReal _ hu'.1]; exact hu'.2.trans ht.2),
        Real.coe_toNNReal _ hu'.1]
    rw [hI]
    abel
  refine ⟨X, hX, fun Z hZ => ?_⟩
  ext t
  let y (s : ℝ) := X s.toNNReal - W s
  let z (s : ℝ) := Z s.toNNReal - W s
  have hinit : y 0 = z 0 := by
    simp only [y, z, Real.toNNReal_zero, hX 0, hZ 0, NNReal.coe_zero,
      intervalIntegral.integral_same]
  have hy (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      HasDerivWithinAt y (-∇ Ψ (y s + W s)) (Icc 0 (t : ℝ)) s := by
    simpa only [y, sub_add_cancel] using semigroupForced_hasDerivWithinAt hΨ x w X hX hs
  have hz (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      HasDerivWithinAt z (-∇ Ψ (z s + W s)) (Icc 0 (t : ℝ)) s := by
    simpa only [z, sub_add_cancel] using semigroupForced_hasDerivWithinAt hΨ x w Z hZ hs
  have h := semigroupForced_unique_on hΨ hess hinit hy hz (right_mem_Icc.mpr t.2)
  have he : X t - W t = Z t - W t := by simpa only [y, z, Real.toNNReal_coe] using h
  exact (add_right_cancel (by simpa only [sub_eq_add_neg] using he : X t + -W t = Z t + -W t)).symm

/-- The unique global pathwise solution to the additive-noise gradient equation. -/
@[expose] noncomputable def gradientDiffusionPath
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  Classical.choose (conditionalDerivativeFlow_path_existsUnique Ψ hΨ K hess x w)

/-- The integral equation characterizing the global diffusion path. -/
theorem gradientDiffusionPath_apply
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) (t : ℝ≥0) :
    gradientDiffusionPath Ψ hΨ K hess x w t = x + (w t - w 0) -
      ∫ u in (0 : ℝ)..(t : ℝ), ∇ Ψ (gradientDiffusionPath Ψ hΨ K hess x w u.toNNReal) :=
  (Classical.choose_spec (conditionalDerivativeFlow_path_existsUnique Ψ hΨ K hess x w)).1 t

/-- The absolutely continuous part of the diffusion path has derivative equal to its drift. -/
theorem gradientDiffusionPath_sub_forcing_hasDerivWithinAt
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    let X := gradientDiffusionPath Ψ hΨ K hess x w
    HasDerivWithinAt (fun s : ℝ => X s.toNNReal - (w s.toNNReal - w 0))
      (-∇ Ψ (X t.toNNReal)) (Icc 0 T) t :=
  semigroupForced_hasDerivWithinAt hΨ x w _ (gradientDiffusionPath_apply Ψ hΨ K hess x w) ht

/-- The synchronous comparison for the global gradient diffusion path. -/
theorem gradientDiffusionPath_sub_le
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x z : E) (w : C(ℝ≥0, E)) (t : ℝ≥0) :
    ‖gradientDiffusionPath Ψ hΨ K hess x w t - gradientDiffusionPath Ψ hΨ K hess z w t‖ ≤
      Real.exp (K * (t : ℝ)) * ‖x - z‖ := by
  let X := gradientDiffusionPath Ψ hΨ K hess x w
  let Z := gradientDiffusionPath Ψ hΨ K hess z w
  let W (s : ℝ) := w s.toNNReal - w 0
  let y (s : ℝ) := X s.toNNReal - W s
  let v (s : ℝ) := Z s.toNNReal - W s
  have hy (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      HasDerivWithinAt y (-∇ Ψ (y s + W s)) (Icc 0 (t : ℝ)) s := by
    simpa only [y, sub_add_cancel] using semigroupForced_hasDerivWithinAt hΨ x w X
      (gradientDiffusionPath_apply Ψ hΨ K hess x w) hs
  have hv (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      HasDerivWithinAt v (-∇ Ψ (v s + W s)) (Icc 0 (t : ℝ)) s := by
    simpa only [v, sub_add_cancel] using semigroupForced_hasDerivWithinAt hΨ z w Z
      (gradientDiffusionPath_apply Ψ hΨ K hess z w) hs
  have h₀x : X 0 = x := by rw [gradientDiffusionPath_apply]; simp
  have h₀z : Z 0 = z := by rw [gradientDiffusionPath_apply]; simp
  have h := semigroupSynchronous_norm_le hΨ hess t.2 W y v hy hv
  have hr (a b c : E) : a - c - (b - c) = a - b := by abel
  change ‖X t - Z t‖ ≤ _
  simp only [y, v, hr, Real.toNNReal_zero, h₀x, h₀z, neg_neg] at h
  convert h using 3
  · exact congrArg X (Real.toNNReal_coe (r := t)).symm
  · exact congrArg Z (Real.toNNReal_coe (r := t)).symm
  · rfl

end Phi44Eps.Proofs.Reversible.Flow
