module

public import SigmaModel.Proofs.Stiff.Taylor.Setting

/-!
# General lemmas for SpinLiftJets (P2:L2465, L2643)

The jets through order eight of the coordinate cutoff, with their dependence on `τ`;
compositions of order zero in the sense of `ConditionalTaylor.JetData`; and the expansion over
the sites of a multilinear map on fields. No hypothesis of the target enters this file.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.SpinLiftJets

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor
open SigmaModel.ConditionalTaylor (JetData)

/-! ## The coordinate cutoff -/

theorem cutCoord_eq {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    cutCoord (d := d) χ τ = fun w => τ • cutMap χ (τ⁻¹ • w) := by
  funext w
  unfold cutCoord cutMap
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm, smul_smul τ,
    mul_inv_cancel₀ hτ.ne', one_smul]

theorem cutCoord_smooth {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ τ) := by
  rw [cutCoord_eq χ hτ]
  exact ((cutMap_smooth χ).comp (contDiff_id.const_smul _)).const_smul _

theorem cutMap_jets (d : ℕ) (χ : PassProfile (1/32) (1/16)) (N : ℕ) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ w : Amb d, ∀ a ≤ N, ‖iteratedFDeriv ℝ a (cutMap χ) w‖ ≤ Γ := by
  have h : ∀ a : ℕ, ∃ C : ℝ, ∀ w : Amb d, ‖iteratedFDeriv ℝ a (cutMap χ) w‖ ≤ C := fun a =>
    ((cutMap_support χ).iteratedFDeriv a).exists_bound_of_continuous
      ((cutMap_smooth χ).continuous_iteratedFDeriv (by exact_mod_cast le_top (a := (a : ℕ∞))))
  choose C hC using h
  refine ⟨∑ a ∈ Finset.range (N+1), |C a|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun w a ha => ?_⟩
  exact (hC a w).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |C a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))

/-- The derivative of order `a` of the coordinate cutoff costs at most `τ^(-a)`. -/
theorem cutCoord_jets (d : ℕ) (χ : PassProfile (1/32) (1/16)) (N : ℕ) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ w : Amb d, ∀ a ≤ N,
      ‖iteratedFDeriv ℝ a (cutCoord χ τ) w‖ ≤ Γ * (τ ^ a)⁻¹ := by
  obtain ⟨Γ, hΓ, h⟩ := cutMap_jets d χ N
  refine ⟨Γ, hΓ, fun τ hτ hτ1 w a ha => ?_⟩
  have hs : ContDiff ℝ (a : ℕ∞) (cutMap (d := d) χ) :=
    (cutMap_smooth χ).of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  let L : Amb d →L[ℝ] Amb d := τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)
  have hL : ‖L‖ ≤ τ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hτ.le) fun v => ?_
    change ‖τ⁻¹ • v‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le]
  have he : cutCoord (d := d) χ τ = fun w => τ • (cutMap χ ∘ L) w := by
    rw [cutCoord_eq χ hτ]
    rfl
  have hc : ContDiff ℝ (a : ℕ∞) (cutMap χ ∘ L) := hs.comp L.contDiff
  rw [he, iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    L.iteratedFDeriv_comp_right hs w le_rfl]
  have h1 : ‖(iteratedFDeriv ℝ a (cutMap χ) (L w)).compContinuousLinearMap fun _ => L‖ ≤
      Γ * (τ⁻¹) ^ a := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (h _ a ha) (pow_le_pow_left₀ (norm_nonneg _) hL _)
      (pow_nonneg (norm_nonneg _) _) hΓ
  rw [norm_smul, Real.norm_of_nonneg hτ.le]
  refine (mul_le_mul_of_nonneg_left h1 hτ.le).trans ?_
  rw [← inv_pow]
  exact mul_le_of_le_one_left (mul_nonneg hΓ (pow_nonneg (inv_nonneg.mpr hτ.le) _)) hτ1

/-- Near a point of the identity region the cutoff is the identity. -/
theorem cutCoord_jets_inner {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (w : Amb d) (hw : ‖w‖ < τ / 32) (a : ℕ) (ha : 1 ≤ a) :
    ‖iteratedFDeriv ℝ a (cutCoord χ τ) w‖ ≤ 1 := by
  have he : cutCoord (d := d) χ τ =ᶠ[𝓝 w] ⇑(ContinuousLinearMap.id ℝ (Amb d)) := by
    have h : ∀ᶠ y : Amb d in 𝓝 w, ‖y‖ < τ / 32 :=
      (continuous_norm.tendsto w).eventually (Iio_mem_nhds hw)
    filter_upwards [h] with y hy
    change χ.f (‖y‖ / τ) • y = y
    rw [χ.one, one_smul]
    rw [div_le_iff₀ hτ]
    linarith
  rw [(he.iteratedFDeriv ℝ a).self_of_nhds]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hd : fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (Amb d))) =
      fun _ => ContinuousLinearMap.id ℝ (Amb d) := by
    funext p
    exact ContinuousLinearMap.fderiv _
  rw [← norm_iteratedFDeriv_fderiv, hd]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-! ## Compositions of order zero -/

section Helpers

variable {E α F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Q : JetData E α} {z : α} {N : ℕ} {C C' : ℝ}

/-- Composition with a fixed smooth map bounded at the base value keeps order zero. -/
theorem bd_fixed {f : E → F} {g : F → G} {W : Set F} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) (hm : MapsTo f Q.U W) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hgb : ∀ k ≤ N, ‖iteratedFDeriv ℝ k g (f Q.p)‖ ≤ Γ) (hf : Q.Bd z N f 0 C 0) :
    Q.Bd z N (fun p => g (f p)) 0 (max Γ (JetData.compConst N Γ C)) 0 := by
  have h0 : ‖g (f Q.p)‖ ≤ Γ * Q.τ ^ (0 : ℤ) := by
    have h := hgb 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    simpa using h
  exact JetData.bd_comp hW hg hf.smooth hm hΓ hgb hf.toDJ hf.nonneg le_rfl h0 hΓ

theorem bd_mul0 {f : E → ℝ} {g : E → G} (hf : Q.Bd z N f 0 C 0) (hg : Q.Bd z N g 0 C' 0) :
    Q.Bd z N (fun p => f p • g p) 0 (2 ^ N * C * C') 0 :=
  (hf.smul_fun hg).mono le_rfl (by norm_num) le_rfl

theorem bd_inner0 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : E → V}
    (hf : Q.Bd z N f 0 C 0) (hg : Q.Bd z N g 0 C' 0) :
    Q.Bd z N (fun p => inner ℝ (f p) (g p)) 0 (2 ^ N * C * C') 0 :=
  (hf.inner hg).mono le_rfl (by norm_num) le_rfl

/-- A linear reading of norm one, supported at the labels of one point. -/
theorem bd_read (hr : ∀ y, Q.δ y y = 0) (L : E →L[ℝ] F)
    (hL : ∀ i, ‖L (Q.dir i)‖ ≤ 1 ∧ (L (Q.dir i) ≠ 0 → Q.lab i = z)) {B : ℝ}
    (hB : 1 ≤ B) (h0 : ‖L Q.p‖ ≤ B) : Q.Bd z N (fun p => L p) 0 B 0 := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine JetData.bd_of_DJ L.contDiff.contDiffOn hB0 (JetData.DJ_clm L hB0 fun i => ?_) ?_
  · have hτ : 1 ≤ Q.τ ^ ((0 : ℤ) - 1) := by
      rw [zero_sub, zpow_neg_one]
      exact (one_le_inv₀ Q.τ_pos).mpr Q.τ_le
    by_cases h : L (Q.dir i) = 0
    · rw [h, norm_zero]
      exact mul_nonneg (mul_nonneg hB0 (zero_le_one.trans hτ)) (Real.exp_nonneg _)
    · rw [(hL i).2 h, hr, mul_zero, Real.exp_zero, mul_one]
      exact (hL i).1.trans (one_le_mul_of_one_le_of_one_le hB hτ)
  · simpa using h0

end Helpers

/-! ## Multilinear maps on fields -/

/-- A multilinear map on fields, bounded on unit fields supported at one site, is bounded by the
sum over the sites of the components. -/
theorem norm_apply_le_sum_single {ι κ E G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : ContinuousMultilinearMap ℝ (fun _ : κ => ι → E) G)
    (B : (κ → ι) → ℝ)
    (h : ∀ (t : κ → ι) (v : κ → E), (∀ b, ‖v b‖ ≤ 1) →
      ‖f (fun b => Pi.single (t b) (v b))‖ ≤ B t) (u : κ → ι → E) :
    ‖f u‖ ≤ ∑ t : κ → ι, B t * ∏ b, ‖u b (t b)‖ := by
  have he : u = fun b => ∑ s, Pi.single s (u b s) := by
    funext b
    exact (Finset.univ_sum_single (u b)).symm
  conv_lhs => rw [he]
  rw [f.map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  let v : κ → E := fun b => ‖u b (t b)‖⁻¹ • u b (t b)
  have hv (b : κ) : ‖v b‖ ≤ 1 := by
    change ‖‖u b (t b)‖⁻¹ • u b (t b)‖ ≤ 1
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hs : (fun b => Pi.single (t b) (u b (t b))) =
      fun b => ‖u b (t b)‖ • (Pi.single (t b) (v b) : ι → E) := by
    funext b
    rw [← Pi.single_smul]
    congr 1
    by_cases h0 : u b (t b) = 0
    · simp [v, h0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  rw [hs, f.map_smul_univ, norm_smul,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h t v hv) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end SigmaModel.SpinLiftJets
