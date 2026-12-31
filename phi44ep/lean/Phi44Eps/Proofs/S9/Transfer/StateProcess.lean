module

public import Phi44Eps.Proofs.S9.Transfer.Identities
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The process of the finitely many values

The values `ψ(k_r, w_{1,r},…,w_{l,r})` at the sites of a finite set, as functions of the time `t = b - r`, satisfy the hypotheses of Itô's formula on the process.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {l : ℕ} {Λ : Finset Site}

/-- The factor of the noise in each coordinate. -/
@[expose] def noiseFactor (Λ : Finset Site) (l : ℕ) (ψ : Site → ℝ) (p : Coord l Λ) : ℝ := match p.1 with
  | none => ψ p.2
  | some _ => 0

theorem abs_state_le {ψ : Site → ℝ} {S : ℝ} (hS : ∀ x ∈ Λ, |ψ x| * siteWeight x ≤ S) (hS0 : 0 ≤ S) {k : Field} {w : Fin l → Field} {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) (hk : ∀ x, |k x| ≤ C * A * siteWeight x) (hw : ∀ i x, |w i x| ≤ C) :
    ‖state Λ ψ k w‖ ≤ S * C * A := by
  have hA0 := zero_le_one.trans hA
  have hC0 := zero_le_one.trans hC
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hS0 hC0) hA0)).2 fun p => ?_
  obtain ⟨_ | j, x, hx⟩ := p
  · rw [Real.norm_eq_abs, state, abs_mul]
    calc |ψ x| * |k x| ≤ |ψ x| * (C * A * siteWeight x) := mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)
      _ = |ψ x| * siteWeight x * (C * A) := by ring
      _ ≤ S * (C * A) := mul_le_mul_of_nonneg_right (hS x hx) (mul_nonneg hC0 hA0)
      _ = _ := by ring
  · rw [Real.norm_eq_abs, state, abs_mul]
    calc |ψ x| * |w j x| ≤ (|ψ x| * siteWeight x) * (C * A) :=
          mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (one_le_weight x)) ((hw j x).trans (le_mul_of_one_le_right hC0 hA)) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (siteWeight_pos x).le)
      _ ≤ S * (C * A) := mul_le_mul_of_nonneg_right (hS x hx) (mul_nonneg hC0 hA0)
      _ = _ := by ring

theorem measurable_state {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ψ : Site → ℝ} {k : Ω' → Field} {w : Fin l → Ω' → Field} (hk : ∀ x, Measurable fun ω => k ω x) (hw : ∀ i x, Measurable fun ω => w i ω x) :
    Measurable fun ω => state Λ ψ (k ω) fun i => w i ω := by
  refine Measurable.of_eval fun p => ?_
  obtain ⟨_ | j, x⟩ := p
  · exact (hk x).const_mul _
  · exact (hw j x).const_mul _

theorem measurable_smul_state {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ψ : Site → ℝ} {k : Ω' → Field} {w : Fin l → Ω' → Field} (hk : ∀ x, Measurable fun ω => k ω x) (hw : ∀ i x, Measurable fun ω => w i ω x) (c : ℝ) :
    Measurable fun ω => c • state Λ ψ (k ω) fun i => w i ω :=
  (measurable_const_smul c).comp (measurable_state hk hw)

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {a b : ℝ} {Q : ℝ → Site → ℝ} {h : Field} {q : Fin l → Field} {𝓕 : Filtration ℝ m} {M k β : ℝ → Ω → Field} {w ρ : Fin l → ℝ → Ω → Field} {A : ℝ → Ω → ℝ}

theorem mem_reverse {t : ℝ} (ht : t ∈ Set.Icc 0 (b - a)) : b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem exists_weight_bound (ψ : Site → ℝ) (Λ : Finset Site) : ∃ S : ℝ, 0 ≤ S ∧ ∀ x ∈ Λ, |ψ x| * siteWeight x ≤ S := by
  have h0 (x : Site) : 0 ≤ |ψ x| * siteWeight x := mul_nonneg (abs_nonneg _) (siteWeight_pos x).le
  exact ⟨∑ x ∈ Λ, |ψ x| * siteWeight x, Finset.sum_nonneg fun x _ => h0 x, fun x hx => Finset.single_le_sum (f := fun x => |ψ x| * siteWeight x) (fun x _ => h0 x) hx⟩

/-- All moments of the state are bounded. -/
theorem TransferPath.moments_state (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ψ : Site → ℝ) (Λ : Finset Site) : BddMoments P (Set.Icc a b) fun r ω => state Λ ψ (k r ω) fun i => w i r ω := by
  obtain ⟨S, hS0, hS⟩ := exists_weight_bound ψ Λ
  obtain ⟨C, hC, hw⟩ := hX.decay 0
  have hC1 : 1 ≤ 1 + C := by linarith
  have mm (r : ℝ) (hr : r ∈ Set.Icc a b) : b - r ∈ Set.Icc 0 (b - a) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine (hX.moments.const_mul (S * (1 + C))).mono (fun r hr => ?_) fun r hr => .of_forall fun ω => ?_
  · refine (measurable_state (fun x => ?_) fun i x => ?_).aestronglyMeasurable
    · simpa using (hX.adapted_path _ (mm r hr) x).mono (𝓕.le _) le_rfl
    · simpa using (hX.adapted_tangent i _ (mm r hr) x).mono (𝓕.le _) le_rfl
  · have hA := hX.one_le r ω
    refine (abs_state_le hS hS0 hA hC1 (fun x => (hX.grows r hr ω x).trans ?_) fun i x => ?_).trans (le_abs_self _)
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hC1) (siteWeight_pos x).le
    · have := (hw r hr ω i x).1
      rw [pow_zero, inv_one, mul_one] at this
      linarith

/-- All moments of the drift of the state are bounded. -/
theorem TransferPath.moments_drift (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ψ : Site → ℝ) (Λ : Finset Site) : BddMoments P (Set.Icc a b) fun r ω => state Λ ψ (β r ω) fun i => ρ i r ω := by
  obtain ⟨S, hS0, hS⟩ := exists_weight_bound ψ Λ
  obtain ⟨C, hC, hw⟩ := hX.decay 0
  obtain ⟨C', hC', hd⟩ := hX.drift_le
  have hC1 : 1 ≤ 1 + C + C' := by linarith
  have mm (r : ℝ) (hr : r ∈ Set.Icc a b) : b - r ∈ Set.Icc 0 (b - a) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine (hX.moments.const_mul (S * (1 + C + C'))).mono (fun r hr => ?_) fun r hr => .of_forall fun ω => ?_
  · refine (measurable_state (fun x => ?_) fun i x => ?_).aestronglyMeasurable
    · simpa using (hX.adapted_drift _ (mm r hr) x).mono (𝓕.le _) le_rfl
    · simpa using (hX.adapted_response i _ (mm r hr) x).mono (𝓕.le _) le_rfl
  · have hA := hX.one_le r ω
    refine (abs_state_le hS hS0 hA hC1 (fun x => (hd r hr ω x).trans ?_) fun i x => ?_).trans (le_abs_self _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (siteWeight_pos x).le
    · have := (hw r hr ω i x).2
      rw [pow_zero, inv_one, mul_one] at this
      linarith

/-- The integral equation of the state. -/
theorem TransferPath.equation_state (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ha : 0 < a) (hab : a ≤ b) (ψ : Site → ℝ) (Λ : Finset Site) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun s => (b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) volume 0 (b - a) ∧
      ∀ t ∈ Set.Icc 0 (b - a), state Λ ψ (k (b - t) ω) (fun i => w i (b - t) ω) =
        state Λ ψ (k (b - 0) ω) (fun i => w i (b - 0) ω) + (∫ s in (0 : ℝ)..t, (b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) + fun p => noiseFactor Λ l ψ p * M (b - t) ω p.2 := by
  have hab' : 0 ≤ b - a := sub_nonneg.2 hab
  have hbb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hM0 (ω : Ω) (x : Site) : M b ω x = 0 := by
    have := congrFun ((hX.noise Unit (fun _ => x) fun _ => 1).zero ω) ()
    simpa using this
  have hrev {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun s => (b - s)⁻¹ * f (b - s)) volume 0 (b - a) := by
    have h1 : IntervalIntegrable (fun u => u⁻¹ * f u) volume a b := hf.continuousOn_mul (continuousOn_id.inv₀ fun u hu => by
      rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne')
    simpa using (h1.comp_sub_left b).symm
  have hint {f : ℝ → ℝ} (t : ℝ) : ∫ s in (0 : ℝ)..t, (b - s)⁻¹ * f (b - s) = ∫ u in (b - t)..b, f u / u := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u⁻¹ * f u) b, sub_zero]
    exact intervalIntegral.integral_congr fun u _ => inv_mul_eq_div _ _
  filter_upwards [hX.integrable_drift, hX.integrable_response, hX.path, hX.tangent] with ω h1 h2 h3 h4
  have hc (p : Coord l Λ) : IntervalIntegrable (fun s => ((b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) p) volume 0 (b - a) := by
    obtain ⟨_ | j, x⟩ := p
    · exact ((hrev (h1 x)).const_mul (ψ x)).congr_ae (.of_forall fun s => by simp only [state, Pi.smul_apply, smul_eq_mul]; ring)
    · exact ((hrev (h2 j x)).const_mul (ψ x)).congr_ae (.of_forall fun s => by simp only [state, Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨intervalIntegrable_iff.2 (Integrable.of_eval fun p => intervalIntegrable_iff.1 (hc p)), fun t ht => ?_⟩
  funext p
  have hsub : Set.uIoc 0 t ⊆ Set.uIoc 0 (b - a) := by
    rw [Set.uIoc_of_le ht.1, Set.uIoc_of_le hab']
    exact Set.Ioc_subset_Ioc_right ht.2
  have he : (∫ s in (0 : ℝ)..t, (b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) p = ∫ s in (0 : ℝ)..t, ((b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) p := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact eval_integral (fun p => by have := (intervalIntegrable_iff.1 (hc p)).mono_set hsub; rwa [Set.uIoc_of_le ht.1] at this) p
  rw [Pi.add_apply, Pi.add_apply, he, sub_zero]
  obtain ⟨_ | j, x⟩ := p
  · have e1 := h3 (b - t) (mem_reverse ht) x
    have e2 := h3 b hbb x
    rw [intervalIntegral.integral_same, add_zero, hM0, add_zero] at e2
    have e3 : ∫ s in (0 : ℝ)..t, ((b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) (none, x) = ψ x * ∫ u in (b - t)..b, β u ω x / u := by
      rw [← hint, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by simp only [state, Pi.smul_apply, smul_eq_mul]; ring
    rw [e3]
    simp only [state, noiseFactor]
    rw [e1, e2]
    ring
  · have e1 := h4 j (b - t) (mem_reverse ht) x
    have e2 := h4 j b hbb x
    rw [intervalIntegral.integral_same, add_zero] at e2
    have e3 : ∫ s in (0 : ℝ)..t, ((b - s)⁻¹ • state Λ ψ (β (b - s) ω) fun i => ρ i (b - s) ω) (some j, x) = ψ x * ∫ u in (b - t)..b, ρ j u ω x / u := by
      rw [← hint, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by simp only [state, Pi.smul_apply, smul_eq_mul]; ring
    rw [e3]
    simp only [state, noiseFactor]
    rw [e1, e2]
    ring

end Phi44Eps.Proofs.Transfer
