module

public import SigmaModel.Proofs.Step.Tail.MasksBudget
public import SigmaModel.Proofs.Step.Tail.SampleChart
public import SigmaModel.Proofs.Step.Tail.SpinPath
public import SigmaModel.Proofs.Exp.Integrands.Incoming

/-! Local mask germs and products of jet bounds, L1818–L1823. -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination Filter
open scoped Topology

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
  (V : D → Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
  (a : D) (f : Config G n → 𝕜)

omit [NormedSpace ℝ D] in
theorem moved_chart_germ (hK : 0 < X.Kc * X.u)
    (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hE : X.T.sites E ⊆ Q) (hf : DependsOn f (X.T.sites E : Set G))
    (h : ∀ y : angleSites X x Q,
      ContinuousAt (fun z => movedCoord X x Q (V z) Z y) a)
    (hs : ∀ y : angleSites X x Q, ‖movedCoord X x Q (V a) Z y‖ ≤ 1 / 3) :
    let w := fun z => movedCoord X x Q (V z) Z
    let q := fun z => chartConfig X x Q (V z) (w z)
    let mask := fun z => radialMask X x Q (w z) *
      X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
      X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E
    (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a]
      fun z => (mask z : 𝕜) * f (q z) := by
  classical
  dsimp only
  have hs' : ‖movedCoord X x Q (V a) Z‖ < 1 / 2 :=
    ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr hs).trans_lt (by norm_num)
  have hc : ContinuousAt (fun z => movedCoord X x Q (V z) Z) a := continuousAt_pi.mpr h
  filter_upwards [hc.norm.eventually_lt continuousAt_const hs'] with z hz
  rw [← chartIntegrand_eq X x Q V E f hE hf hK hcap z Z, chartIntegrand, ite_eq_left hz]
  simp only [RCLike.ofReal_mul, mul_assoc]

omit [NormedSpace ℝ D] in
theorem moved_radial_zero (hK : 0 < X.Kc * X.u)
    (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hE : X.T.sites E ⊆ Q) (hf : DependsOn f (X.T.sites E : Set G))
    (y : angleSites X x Q) (hy : 1 / 3 < ‖movedCoord X x Q (V a) Z y‖)
    (hs : ContinuousAt (fun z => movedCoord X x Q (V z) Z y) a) :
    (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a] fun _ => 0 := by
  classical
  filter_upwards [continuousAt_const.eventually_lt hs.norm hy] with z hz
  rw [← chartIntegrand_eq X x Q V E f hE hf hK hcap z Z]
  unfold chartIntegrand
  split_ifs
  · have h : radialMask X x Q (movedCoord X x Q (V z) Z) = 0 := by
      unfold radialMask
      apply Finset.prod_eq_zero (Finset.mem_univ y)
      exact IntegrandBounded.cutoff_zero (by norm_num)
        (by nlinarith [norm_nonneg (movedCoord X x Q (V z) Z y)])
    rw [h, RCLike.ofReal_zero, zero_mul]
  · rfl

omit [NormedSpace ℝ D] in
theorem graph_mask_zero_germ (hu : 0 < X.u)
    (q : D → Config G n)
    (hs : ∀ y ∈ X.T.sites E, ContinuousAt (fun z => (q z y : Amb n)) a)
    (h : ¬ ∀ e ∈ E, ‖X.T.diff (q a) e‖ < 4 * X.u) :
    (fun z => X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E) =ᶠ[𝓝 a]
      fun _ => 0 := by
  classical
  push Not at h
  obtain ⟨e, he, hlarge⟩ := h
  have h₁ := hs e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  have h₂ := hs (X.T.tip e) (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he))
  have hc : ContinuousAt (fun z => ‖X.T.diff (q z) e‖) a := (h₂.sub h₁).norm
  have hu' : X.u < ‖X.T.diff (q a) e‖ := by linarith
  filter_upwards [continuousAt_const.eventually_lt hc hu'] with z hz
  exact IntegrandBounded.graphMask_zero X _ _ _ hu (fun hshort => (not_le_of_gt hz) (hshort e he))

theorem cutoff_widths {u Kc : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1 / 4)
    (hKc : 1 ≤ Kc) :
    0 < u ^ 2 / 4 ∧ u ^ 2 / 4 ≤ 7 / 144 ∧
      u ^ 2 / 4 ≤ (3 * Kc * u) ^ 2 - (2 * Kc * u) ^ 2 ∧
      u ^ 2 / 4 ≤ u ^ 2 - (u / 2) ^ 2 := by
  have hs := pow_le_pow_left₀ hu.le hu₁ 2
  have hKsq : 1 ≤ Kc ^ 2 := one_le_pow₀ hKc
  refine ⟨by positivity, by linarith, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hKsq (sq_nonneg u), sq_nonneg u]
  · nlinarith only [sq_nonneg u]

theorem product_budget : ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ {𝕜 G D : Type} [RCLike 𝕜] [AddCommGroup G]
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
      (T : Periods G) (u : ℝ) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N B M : ℝ) (q : D → Config G n) (mask : D → ℝ) (a : D),
      0 < u → u ≤ 1 → 1 ≤ B → 0 ≤ N → r ≤ 8 → T.IsTermAt r u x Q E f N →
      LiftFlatScore.JetAt r mask a M →
      (∀ y ∈ T.sites E, LiftFlatScore.JetAt r (fun z => (q z y : Amb n)) a B) →
      (¬ (∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u) → mask =ᶠ[𝓝 a] fun _ => 0) →
      LiftFlatScore.JetAt r (fun z => (mask z : 𝕜) * f (q z)) a
        (2 ^ 8 * M * (C₃ * N * u⁻¹ ^ 8 * B ^ 8)) := by
  obtain ⟨C₃, hC₃, hterm⟩ := spin_path_jet
  refine ⟨C₃, hC₃, ?_⟩
  intro 𝕜 G D _ _ _ _ n r T u x Q E f N B M q mask a hu hu₁ hB hN hr hf hm hq hz
  have hM := hm.nonneg
  by_cases hgood : ∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u
  · have h := hm.smul_fun (hterm T u x Q E f N B q a hu hu₁ hB hr hf hgood hq)
    have h' := h.mono (show 2 ^ r * M * (C₃ * N * u⁻¹ ^ 8 * B ^ 8) ≤
        2 ^ 8 * M * (C₃ * N * u⁻¹ ^ 8 * B ^ 8) by gcongr; norm_num)
    simpa only [RCLike.real_smul_eq_coe_mul] using h'
  · have he : (fun z => (mask z : 𝕜) * f (q z)) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [hz hgood] with z hz'
      simp [hz']
    refine ((LiftFlatScore.JetAt.const r (0 : 𝕜) a).congr he).mono ?_
    rw [norm_zero]
    positivity

theorem budget_arithmetic {u R S N C₁ C₂ C₃ : ℝ} :
    let B := (C₁ + 1) * R ^ 8
    let t := u ^ 2 / 4
    2 ^ 8 * (C₂ * S ^ 24 * t⁻¹ ^ 192 * B ^ 384) *
      (C₃ * N * u⁻¹ ^ 8 * B ^ 8) =
      (2 ^ 8 * C₂ * C₃ * 4 ^ 192 * (C₁ + 1) ^ 392) * S ^ 24 *
        u⁻¹ ^ 392 * R ^ 3136 * N := by
  dsimp only
  rw [inv_div, div_eq_mul_inv, ← inv_pow, mul_pow, ← pow_mul]
  rw [show (2 : ℕ) * 192 = 384 by rfl]
  have hb : ((C₁ + 1) * R ^ 8) ^ 384 * ((C₁ + 1) * R ^ 8) ^ 8 =
      (C₁ + 1) ^ 392 * R ^ 3136 := by
    rw [← pow_add, mul_pow, ← pow_mul]
  calc
    _ = 2 ^ 8 * C₂ * C₃ * 4 ^ 192 * S ^ 24 *
        (u⁻¹ ^ 384 * u⁻¹ ^ 8) *
        (((C₁ + 1) * R ^ 8) ^ 384 * ((C₁ + 1) * R ^ 8) ^ 8) * N := by
      generalize (2 : ℝ) ^ 8 = a₂
      generalize (4 : ℝ) ^ 192 = a₄
      generalize S ^ 24 = s
      generalize u⁻¹ ^ 384 = u₁
      generalize u⁻¹ ^ 8 = u₂
      generalize ((C₁ + 1) * R ^ 8) ^ 384 = b₁
      generalize ((C₁ + 1) * R ^ 8) ^ 8 = b₂
      ring
    _ = _ := by
      rw [← pow_add, hb, show (384 : ℕ) + 8 = 392 by rfl]
      generalize (2 : ℝ) ^ 8 = a₂
      generalize (4 : ℝ) ^ 192 = a₄
      generalize S ^ 24 = s
      generalize u⁻¹ ^ 392 = v
      generalize (C₁ + 1) ^ 392 = c
      generalize R ^ 3136 = r
      ring

end SigmaModel.StepTail
