module

public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
import Mathlib.Analysis.InnerProductSpace.Calculus
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# Scaled cutoff jets for SpinActionSmoothing

The derivatives of the product of the short-bond cutoffs in L3267–L3269
cost one inverse chord scale per derivative and polynomially many bond choices.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.SpinSmoothing

open Bg LocDerivative

@[expose] noncomputable def chordCutoff {n : ℕ} (v : Amb n) : ℝ :=
  descendingCutoff 1 2 (‖v‖ - 1)

private theorem profile_properties {n : ℕ} :
    ContDiff ℝ (⊤ : ENat) (chordCutoff (n := n)) ∧
      (∀ v : Amb n, 0 ≤ chordCutoff v ∧ chordCutoff v ≤ 1) ∧
      (∀ v : Amb n, 3 ≤ ‖v‖ → chordCutoff v = 0) := by
  obtain ⟨_, _, hcut⟩ := RescaledCutoff.proof 0
  obtain ⟨hs, hr, h₁, h₀, _⟩ := hcut 1 2 (by norm_num)
  refine ⟨?_, fun v => hr _, fun v hv => h₀ _ (by linarith)⟩
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    have he : chordCutoff =ᶠ[𝓝 (0 : Amb n)] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Amb n) (by norm_num : (0 : ℝ) < 1)] with z hz
      have hz' : ‖z‖ < 1 := by simpa using hz
      exact h₁ _ (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hs.contDiffAt.comp v ((contDiffAt_norm ℝ hv).sub contDiffAt_const)

private theorem profile_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Amb n, JetBound r chordCutoff v 1 C := by
  obtain ⟨hs, hr, h₀⟩ := profile_properties (n := n)
  have hcompact : HasCompactSupport (chordCutoff (n := n)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb n) 3)
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt (lt_of_not_ge fun h => (Function.mem_support.mp hv) (h₀ v h))
  obtain ⟨C, _, hC⟩ := hcompact.exists_bound_iteratedFDeriv hs r
  refine ⟨max 1 C, le_max_left _ _, fun v j hj => ?_⟩
  cases j with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hr v).1,
      pow_zero, mul_one] using (hr v).2
  | succ j =>
    rw [one_mul]
    exact (hC _ hj v).trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero _)))

private theorem product_jet {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {x : E} (S : Finset J) (f : J → E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j ∈ S, ContDiff ℝ (⊤ : ENat) (f j))
    (h : ∀ j ∈ S, JetBound r (f j) x 1 B) :
    JetBound r (fun y => ∏ j ∈ S, f j y) x 1 (S.card * B) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using JetBound.const (r := r) (x := x) 1 0 (by norm_num)
  | insert j S hj ih =>
    have hfS k hk := hf k (Finset.mem_insert_of_mem hk)
    have hs := ih hfS (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have ht := (h j (Finset.mem_insert_self j S)).mul hs
      (hf j (Finset.mem_insert_self j S)) (contDiff_prod hfS)
      zero_le_one zero_le_one hB (mul_nonneg (Nat.cast_nonneg _) hB)
    simpa only [Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      Nat.cast_succ, add_mul, one_mul, add_comm] using ht

theorem chord_product_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι J : Type*} [Fintype ι] (E : Finset J) (tip base : J → ι) (u : ℝ), 0 < u →
        let f := fun v : ι → Amb n => ∏ e ∈ E, chordCutoff (u⁻¹ • (v (tip e) - v (base e)))
        ContDiff ℝ (⊤ : ENat) f ∧ ∀ v, JetBound r f v 1 (2 * C * E.card / u) := by
  obtain ⟨C, hC, hjet⟩ := profile_jet n r
  refine ⟨C, hC, ?_⟩
  intro ι J _ E tip base u hu f
  let L (e : J) : (ι → Amb n) →L[ℝ] Amb n :=
    u⁻¹ • ((ContinuousLinearMap.proj (tip e) : (ι → Amb n) →L[ℝ] Amb n) -
      ContinuousLinearMap.proj (base e))
  have hL (e : J) : ‖L e‖ ≤ 2 / u := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖u⁻¹ • (v (tip e) - v (base e))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    calc
      _ ≤ u⁻¹ * (‖v (tip e)‖ + ‖v (base e)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hu.le)
      _ ≤ u⁻¹ * (‖v‖ + ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)) (inv_nonneg.mpr hu.le)
      _ = _ := by ring
  have hs (e : J) : ContDiff ℝ (⊤ : ENat) (chordCutoff ∘ L e) :=
    profile_properties.1.comp (L e).contDiff
  refine ⟨contDiff_prod fun e _ => hs e, fun v => ?_⟩
  have hb : 0 ≤ C * (2 / u) := by positivity
  have h := product_jet E (fun e => chordCutoff ∘ L e) hb (fun e _ => hs e)
    (r := r) (x := v) (B := C * (2 / u)) fun e _ j hj => by
      rw [(L e).iteratedFDeriv_comp_right profile_properties.1 _ (by simp), one_mul, mul_pow]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (by simpa using hjet (L e v) j hj)
        (pow_le_pow_left₀ (norm_nonneg _) (hL e) _) (by positivity) (by positivity)
  simpa [f, L, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

private theorem jet_mul_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f g : E → ℝ} {x : E} {a B D : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x)
    (hfJ : JetBound r f x a B) (hgJ : JetBound r g x 1 D) :
    JetBound r (fun y => f y * g y) x a (B + D) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  intro j hj
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (fun _ hy => (hv hy).1))
    (hgt.mono (fun _ hy => (hv hy).2)) hvo.uniqueDiffOn hxv (n := j) (by exact_mod_cast hj)
  simp only [iteratedFDerivWithin_of_isOpen _ hvo hxv] at h
  refine h.trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ ≤ (j.choose i : ℝ) * (a * B ^ i) * (1 * D ^ (j - i)) := by
      gcongr
      · exact hfJ i (hi'.trans hj)
      · exact hgJ (j - i) (by omega)
    _ = _ := by ring

theorem clipped_patch_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι J : Type*} [Fintype ι] (E : Finset J) (tip base : J → ι)
        (u a : ℝ) (F : Config ι n → ℝ) (q : Config ι n),
        0 < u → 0 ≤ a →
        ((∀ e ∈ E, ‖(q (tip e) : Amb n) - (q (base e) : Amb n)‖ < 4 * u) →
          ∃ f : (ι → Amb n) → ℝ, (∀ p, f (ambientConfig p) = F p) ∧
            ContDiffAt ℝ r f (ambientConfig q) ∧
            JetBound r f (ambientConfig q) a u⁻¹) →
        ∃ f : (ι → Amb n) → ℝ,
          (∀ p : Config ι n, f (ambientConfig p) = F p *
            ∏ e ∈ E, chordCutoff (u⁻¹ • ((p (tip e) : Amb n) - (p (base e) : Amb n)))) ∧
          ContDiffAt ℝ r f (ambientConfig q) ∧
          JetBound r f (ambientConfig q) a ((1 + 2 * C * E.card) / u) := by
  classical
  obtain ⟨C, hC, hcut⟩ := chord_product_jet n r
  refine ⟨C, hC, ?_⟩
  intro ι J _ E tip base u a F q hu ha hterm
  let mask (v : ι → Amb n) := ∏ e ∈ E, chordCutoff (u⁻¹ • (v (tip e) - v (base e)))
  obtain ⟨hs, hmask⟩ := hcut E tip base u hu
  by_cases hq : ∀ e ∈ E, ‖(q (tip e) : Amb n) - q (base e)‖ < 4 * u
  · obtain ⟨g, hg, hgc, hgj⟩ := hterm hq
    refine ⟨fun v => g v * mask v, fun p => by simp only [hg, mask, ambientConfig],
      hgc.mul (hs.of_le (by simp)).contDiffAt, ?_⟩
    have hb : 0 ≤ 2 * C * E.card / u := by positivity
    have h := jet_mul_at ha (by positivity) hb hgc (hs.of_le (by simp)).contDiffAt
      hgj (hmask (ambientConfig q))
    simpa only [mask, ← one_div u, ← add_div, add_assoc] using h
  · push Not at hq
    obtain ⟨e, he, h⟩ := hq
    let read (v : ι → Amb n) : Config ι n := fun x =>
      if hv : v x ∈ Metric.sphere (0 : Amb n) 1 then ⟨v x, hv⟩ else q x
    let f (v : ι → Amb n) : ℝ := F (read v) * mask v
    have hread (p : Config ι n) : read (ambientConfig p) = p := by
      funext x
      unfold read
      rw [dite_eq_left (show ambientConfig p x ∈ Metric.sphere 0 1 from (p x).property)]
      rfl
    have ht : Continuous (fun v : ι → Amb n => v (tip e)) := continuous_apply _
    have hb : Continuous (fun v : ι → Amb n => v (base e)) := continuous_apply _
    have hnorm : Continuous (fun v : ι → Amb n => ‖v (tip e) - v (base e)‖) :=
      (ht.sub hb).norm
    have hlarge : ∀ᶠ v in 𝓝 (ambientConfig q), 3 * u < ‖v (tip e) - v (base e)‖ :=
      (hnorm.continuousAt.eventually (lt_mem_nhds (by
        change 3 * u < ‖(q (tip e) : Amb n) - q (base e)‖
        linarith))).mono fun v hv => hv
    have hzero : f =ᶠ[𝓝 (ambientConfig q)] fun _ => 0 := by
      filter_upwards [hlarge] with v hv
      have hn : 3 ≤ ‖u⁻¹ • (v (tip e) - v (base e))‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), ← div_eq_inv_mul]
        exact (le_div_iff₀ hu).mpr hv.le
      change F (read v) * (∏ j ∈ E, chordCutoff (u⁻¹ • (v (tip j) - v (base j)))) = 0
      rw [Finset.prod_eq_zero he (profile_properties.2.2 _ hn), mul_zero]
    refine ⟨f, fun p => by simp only [f, hread, mask, ambientConfig],
      contDiffAt_const.congr_of_eventuallyEq hzero, fun j hj => ?_⟩
    have hB : 0 ≤ (1 + 2 * C * E.card) / u := by positivity
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
    have h0 := JetBound.const (r := r) (x := ambientConfig q) 0 _ hB j hj
    simp only [abs_zero, zero_mul] at h0
    exact h0.trans (mul_nonneg ha (pow_nonneg hB _))

end SigmaModel.SpinSmoothing
