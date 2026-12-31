module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor03

/-!
# YMFlow.Lib.Taylor.Taylor04

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CovOps.Ad`
- `YMFlow.M2.Proofs.CriticalField.Line`
- `YMFlow.M2.Proofs.CriticalField.Series`
- `YMFlow.M2.Proofs.CriticalField.Taylor`
- `YMFlow.M2.Proofs.GaugeDiff.Curve`
- `YMFlow.M2.Proofs.JetForm.Taylor`
- `YMFlow.M2.Proofs.Localisation.Vanish`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem star_expSU_smul (s : ℝ) (X : Lie N) :
    star ((expSU (s • X) : SU N) : YMFlow.Lib.SUChart.Mat N) = NormedSpace.exp ((-s) • X.mat) := by
  rw [YMFlow.Lib.SUChart.expSU_coe, NormedSpace.star_exp, YMFlow.Lib.SUChart.mat_smul, star_smul, YMFlow.Lib.SUChart.lie_star, star_trivial, smul_neg, neg_smul]

/-- `s ↦ Ad(exp sX)Y` has the derivative `[X,Y]` at `0`. -/
theorem hasDerivAt_adSU_zero (X Y : Lie N) :
    HasDerivAt (fun s : ℝ => adSU (expSU (s • X)) Y) (YMFlow.Lib.SUChart.br_HSForm X Y) 0 := by
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X.mat (0 : ℝ)
  have hE' := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X.mat) (0 : ℝ)
  have hP := (hE.mul_const Y.mat).mul hE'
  have h1 : HasDerivAt (fun s : ℝ => YMFlow.Lib.SUChart.skewL N (NormedSpace.exp (s • X.mat) * Y.mat *
      NormedSpace.exp (s • -X.mat))) (YMFlow.Lib.SUChart.skewL N ((X.mat * NormedSpace.exp ((0 : ℝ) • X.mat)) * Y.mat *
      NormedSpace.exp ((0 : ℝ) • -X.mat) + NormedSpace.exp ((0 : ℝ) • X.mat) * Y.mat *
      (NormedSpace.exp ((0 : ℝ) • -X.mat) * -X.mat))) 0 :=
    (YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp_hasDerivAt _ hP
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at h1
  have h2 : YMFlow.Lib.SUChart.skewL N (X.mat * Y.mat + Y.mat * -X.mat) = YMFlow.Lib.SUChart.br_HSForm X Y := by
    rw [YMFlow.Lib.SUChart.skewL_apply_Mixed, mul_neg, ← sub_eq_add_neg]
    exact YMFlow.Lib.SUChart.skewPart_mat (YMFlow.Lib.SUChart.br_HSForm X Y)
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [YMFlow.Lib.SUChart.skewL_apply_Mixed, smul_neg, ← neg_smul]
  have : NormedSpace.exp (s • X.mat) * Y.mat * NormedSpace.exp ((-s) • X.mat) =
      (adSU (expSU (s • X)) Y).mat := by
    rw [YMFlow.Lib.SUChart.adSU_mat, star_expSU_smul, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.mat_smul]
  rw [this, YMFlow.Lib.SUChart.skewPart_mat]

theorem adLie_eq (X Y : Lie N) : adLie X Y = YMFlow.Lib.SUChart.br_HSForm X Y :=
  (hasDerivAt_adSU_zero X Y).deriv

theorem adMat_apply (X : Lie N) (α β : LieIdx N) :
    adMat X α β = inner ℝ (lieBasis N α) (YMFlow.Lib.SUChart.br_HSForm X (lieBasis N β)) := by
  rw [adMat, adLie_eq]

/-- `E(s) = Ad(exp sX)` in the basis `lieBasis`. -/
def Ead (X : Lie N) (s : ℝ) : LieEnd N := fun α β =>
  inner ℝ (lieBasis N α) (adSU (expSU (s • X)) (lieBasis N β))

/-- The coordinates of `Ad(exp sX)Y`. -/
theorem inner_adSU_expand (V : SU N) (α : LieIdx N) (Y : Lie N) :
    inner ℝ (lieBasis N α) (adSU V Y) =
      ∑ β, inner ℝ (lieBasis N α) (adSU V (lieBasis N β)) * inner ℝ (lieBasis N β) Y := by
  conv_lhs => rw [← (lieBasis N).sum_repr' Y]
  have : ∀ (s : Finset (LieIdx N)) (f : LieIdx N → Lie N), adSU V (∑ β ∈ s, f β) = ∑ β ∈ s, adSU V (f β) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply YMFlow.Lib.SUChart.lie_ext; simp [YMFlow.Lib.SUChart.adSU_mat, YMFlow.Lib.SUChart.mat_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, YMFlow.Lib.SUChart.adSU_add, ih]
  rw [this, inner_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [YMFlow.Lib.SUChart.adSU_smul, inner_smul_right, mul_comm]

theorem Ead_zero (X : Lie N) : Ead X 0 = 1 := by
  ext α β
  simp only [Ead, zero_smul, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.adSU_one, Matrix.one_apply]
  exact orthonormal_iff_ite.mp (lieBasis N).orthonormal α β

theorem Ead_add (X : Lie N) (s s' : ℝ) : Ead X (s + s') = Ead X s * Ead X s' := by
  ext α β
  simp only [Ead, Matrix.mul_apply]
  rw [← YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.adSU_mul, inner_adSU_expand]

theorem Ead_transpose (X : Lie N) (s : ℝ) : (Ead X s).transpose = Ead X (-s) := by
  ext α β
  simp only [Matrix.transpose_apply, Ead]
  rw [← YMFlow.Lib.SUChart.ad_inner (expSU (s • X)) (lieBasis N α), ← YMFlow.Lib.SUChart.adSU_mul, YMFlow.Lib.SUChart.expSU_mul_smul, add_neg_cancel,
    YMFlow.Lib.SUChart.expSU_smul_zero, YMFlow.Lib.SUChart.adSU_one, real_inner_comm]

theorem hasDerivAt_Ead (X : Lie N) (s : ℝ) (α β : LieIdx N) :
    HasDerivAt (fun r => Ead X r α β) ((Ead X s * adMat X) α β) s := by
  -- `E(r) = E(s) E(r - s)` and `E` has the derivative `ad` at `0`
  have h0 : HasDerivAt (fun r : ℝ => inner ℝ (lieBasis N α)
      (adSU (expSU (s • X)) (adSU (expSU ((r - s) • X)) (lieBasis N β))))
      (inner ℝ (lieBasis N α) (adSU (expSU (s • X)) (YMFlow.Lib.SUChart.br_HSForm X (lieBasis N β)))) s := by
    have hA := hasDerivAt_adSU_zero X (lieBasis N β)
    have hc : HasDerivAt (fun r : ℝ => adSU (expSU ((r - s) • X)) (lieBasis N β)) (YMFlow.Lib.SUChart.br_HSForm X (lieBasis N β)) s := by
      have := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact hA)
      simpa using this
    let L : Lie N →L[ℝ] ℝ :=
      (innerSL ℝ (lieBasis N α)).comp (LinearMap.toContinuousLinearMap
        { toFun := adSU (expSU (s • X)), map_add' := YMFlow.Lib.SUChart.adSU_add _, map_smul' := YMFlow.Lib.SUChart.adSU_smul _ })
    exact L.hasFDerivAt.comp_hasDerivAt s hc
  have hval : (Ead X s * adMat X) α β = inner ℝ (lieBasis N α) (adSU (expSU (s • X)) (YMFlow.Lib.SUChart.br_HSForm X (lieBasis N β))) := by
    rw [inner_adSU_expand]
    simp only [Matrix.mul_apply, Ead, adMat_apply]
  rw [hval]
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp only [Ead]
  rw [← YMFlow.Lib.SUChart.adSU_mul, YMFlow.Lib.SUChart.expSU_mul_smul, add_sub_cancel]

theorem adMat_mul_Ead (X : Lie N) (s : ℝ) : adMat X * Ead X s = Ead X s * adMat X := by
  -- both are the derivative of `E` at `s`: `E(s + r) = E(r) E(s) = E(s) E(r)`
  ext α β
  have h1 := hasDerivAt_Ead X s α β
  have h2 : HasDerivAt (fun r => Ead X r α β) ((adMat X * Ead X s) α β) s := by
    have hA : ∀ γ, HasDerivAt (fun r => Ead X (r - s) α γ) ((Ead X 0 * adMat X) α γ) s := by
      intro γ
      exact HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact hasDerivAt_Ead X 0 α γ)
    have hS : HasDerivAt (fun r => ∑ γ, Ead X (r - s) α γ * Ead X s γ β)
        (∑ γ, (Ead X 0 * adMat X) α γ * Ead X s γ β) s :=
      HasDerivAt.fun_sum fun γ _ => (hA γ).mul_const _
    rw [Ead_zero, Matrix.one_mul] at hS
    have hv : (adMat X * Ead X s) α β = ∑ γ, adMat X α γ * Ead X s γ β := Matrix.mul_apply
    rw [hv]
    refine hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only
    have := Ead_add X (r - s) s
    rw [sub_add_cancel] at this
    rw [this, Matrix.mul_apply]
  exact h2.unique h1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

theorem killL_apply {n : ℕ} (k : Fin n) (x : Fin n → ℝ) (i : Fin n) :
    YMFlow.Lib.Critical.offL k x i = if i = k then 0 else x i := by
  by_cases h : i = k <;> simp [YMFlow.Lib.Critical.offL, h]

/-- A field supported in `S` is the sum of its values at the links of `S`. -/
theorem eq_sum_atLink {M : Type} [AddCommMonoid M] (S : Finset (Link ℤ)) (B : Field ℤ M)
    (hB : ∀ f, f ∉ S → B f = 0) : B = ∑ l ∈ S, atLink l (B l) := by
  funext f
  rw [Finset.sum_apply]
  by_cases hf : f ∈ S
  · rw [Finset.sum_eq_single f]
    · simp [atLink]
    · intro l _ hl
      simp [atLink, Ne.symm hl]
    · intro h; exact absurd hf h
  · rw [hB f hf, Finset.sum_eq_zero]
    intro l hl
    have : f ≠ l := fun h => hf (h ▸ hl)
    simp [atLink, this]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Taylor coefficients of a series**: `[tⁿ] Σ_j f_j = Σ_j [tⁿ] f_j` for functions which are `C^n` on an open
interval `I ∋ 0` with summable bounds on their derivatives of order `≤ n` there. -/
theorem taylorCoeff_tsum {κ : Type} {f : κ → ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b) {n : ℕ}
    (hf : ∀ j, ContDiffOn ℝ n (f j) (Ioo a b)) (u : ℕ → κ → ℝ) (hu : ∀ i ≤ n, Summable (u i))
    (hfu : ∀ i ≤ n, ∀ j, ∀ x ∈ Ioo a b, |iteratedDeriv i (f j) x| ≤ u i j) :
    taylorCoeff n (fun x => ∑' j, f j x) = ∑' j, taylorCoeff n (f j) := by
  have hfu' : ∀ i ≤ n, ∀ j, ∀ x ∈ Ioo a b, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ u i j := by
    intro i hi j x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hfu i hi j x hx
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  obtain ⟨-, h⟩ := YMFlow.Lib.Series.contDiffOn_tsum' isOpen_Ioo isPreconnected_Ioo ⟨0, h0⟩ hf u hu hfu'
  have hs : Summable fun j => iteratedFDeriv ℝ n (f j) 0 :=
    Summable.of_norm_bounded (hu n le_rfl) fun j => hfu' n le_rfl j 0 h0
  unfold taylorCoeff
  simp only [iteratedDeriv_eq_iteratedFDeriv, div_eq_mul_inv]
  rw [h n le_rfl 0 h0, tsum_mul_right]
  congr 1
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ fun _ => 1).map_tsum hs)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Asymptotics Set
open YMFlow

theorem taylorCoeff_sub_CriticalField {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    taylorCoeff n (fun s => f s - g s) = taylorCoeff n f - taylorCoeff n g := by
  unfold taylorCoeff
  rw [show (fun s => f s - g s) = f - g from rfl, iteratedDeriv_sub hf hg, sub_div]

theorem taylorCoeff_pow_mul (n k : ℕ) (c : ℝ) :
    taylorCoeff n (fun s => s ^ k * c) = if n = k then c else 0 := by
  unfold taylorCoeff
  have h1 : (fun s : ℝ => s ^ k * c) = fun s => c * s ^ k := funext fun s => mul_comm _ _
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

theorem coeff_zero_of_littleO : ∀ (n : ℕ) (c : ℕ → ℝ),
    (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), c k * s ^ k) =o[𝓝[≠] 0] (fun s => s ^ n) →
      ∀ k ≤ n, c k = 0 := by
  intro n
  induction n with
  | zero =>
    intro c h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    have h1 := (isLittleO_one_iff ℝ).1 h
    have h2 : Tendsto (fun _ : ℝ => c 0) (𝓝[≠] 0) (𝓝 (c 0)) := tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  | succ n ih =>
    intro c h k hk
    have hs : (fun s : ℝ => s ^ (n + 1)) =o[𝓝[≠] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have := ((continuous_pow (n + 1)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    have h0 : c 0 = 0 := by
      have h1 := (isLittleO_one_iff ℝ).1 (h.trans hs)
      have h2 : Tendsto (fun s : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), c k * s ^ k) (𝓝[≠] 0)
          (𝓝 (∑ k ∈ Finset.range (n + 1 + 1), c k * (0 : ℝ) ^ k)) :=
        ((continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h3 := tendsto_nhds_unique h2 h1
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, mul_zero]) (by simp)] at h3
      simpa using h3
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact h0
    have hQ : (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), c (k + 1) * s ^ k) =o[𝓝[≠] 0] (fun s => s ^ n) := by
      have e : ∀ s : ℝ, s ≠ 0 → ∑ k ∈ Finset.range (n + 1), c (k + 1) * s ^ k =
          (∑ k ∈ Finset.range (n + 1 + 1), c k * s ^ k) * s⁻¹ := by
        intro s hs0
        rw [Finset.sum_range_succ' (fun k => c k * s ^ k), h0, zero_mul, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; field_simp
      have h1 : (fun s : ℝ => (∑ k ∈ Finset.range (n + 1 + 1), c k * s ^ k) * s⁻¹) =o[𝓝[≠] 0]
          (fun s => s ^ (n + 1) * s⁻¹) := h.mul_isBigO (isBigO_refl _ _)
      have h2 : (fun s : ℝ => s ^ (n + 1) * s⁻¹) =ᶠ[𝓝[≠] 0] fun s => s ^ n := by
        filter_upwards [self_mem_nhdsWithin] with s hs0
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ (hs0 : s ≠ 0), mul_one]
      refine (h1.trans_eventuallyEq h2).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with s hs0
      exact (e s hs0).symm
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ih (fun k => c (k + 1)) hQ j (by omega)

theorem iteratedDerivWithin_ball (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    iteratedDerivWithin k f (Metric.ball 0 δ) 0 = iteratedDeriv k f 0 :=
  iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ)

/-- **Uniqueness of the Taylor coefficients.** -/
theorem taylorCoeff_eq_zero_of_isBigO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0)
    (h : f =O[𝓝 0] fun s => s ^ (n + 1)) : ∀ k ≤ n, taylorCoeff k f = 0 := by
  obtain ⟨u, hu, huc⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hc : ContDiffOn ℝ n f (Metric.ball 0 δ) := huc.mono hball
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) hc
  rw [nhdsWithin_eq_nhds.2 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))] at hT
  simp only [sub_zero] at hT
  have hP : (fun s => taylorWithinEval f n (Metric.ball 0 δ) 0 s) =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), taylorCoeff k f * s ^ k := by
    funext s
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_ball f hδ k, sub_zero, smul_eq_mul, taylorCoeff]
    ring
  have hsn : (fun s : ℝ => s ^ (n + 1)) =o[𝓝 0] fun s => s ^ n := by
    have h1 : (fun s : ℝ => s) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]; exact tendsto_id
    have := h1.mul_isBigO (isBigO_refl (fun s : ℝ => s ^ n) (𝓝 0))
    refine (this.congr_left fun s => by ring).congr_right fun s => by ring
  have hPo : (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), taylorCoeff k f * s ^ k) =o[𝓝 0] fun s => s ^ n := by
    have := (h.trans_isLittleO hsn).sub hT
    refine this.congr_left fun s => ?_
    rw [← congrFun hP s]; ring
  exact coeff_zero_of_littleO n _ (hPo.mono nhdsWithin_le_nhds)

theorem taylorCoeffV_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) :
    taylorCoeffV 0 γ = γ 0 := by
  simp [taylorCoeffV]

/-- The Taylor polynomial of order `n` of a curve. -/
def tpoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (γ : ℝ → E) (s : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), s ^ k • taylorCoeffV k γ

theorem contDiff_tpoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (γ : ℝ → E)
    {m : WithTop ℕ∞} : ContDiff ℝ m (tpoly n γ) := by
  unfold tpoly
  exact ContDiff.sum fun k _ => (contDiff_id.pow k).smul contDiff_const

theorem tpoly_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (γ : ℝ → E) :
    tpoly n γ 0 = γ 0 := by
  unfold tpoly
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, zero_smul]) (by simp), pow_zero, one_smul,
    taylorCoeffV_zero]

/-- `γ - tpoly n γ = O(sⁿ⁺¹)`. -/
theorem sub_tpoly_isBigO {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {n : ℕ}
    (hγ : ContDiffAt ℝ (n + 1) γ 0) : (fun s => γ s - tpoly n γ s) =O[𝓝 0] fun s => s ^ (n + 1) := by
  obtain ⟨u, hu, huc⟩ := hγ.contDiffOn (m := n + 1) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hc : ContDiffOn ℝ (n + 1 : ℕ) γ (Metric.ball 0 δ) := by exact_mod_cast huc.mono hball
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) hc
  rw [nhdsWithin_eq_nhds.2 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))] at hT
  simp only [sub_zero] at hT
  have hW : ∀ k, iteratedDerivWithin k γ (Metric.ball 0 δ) 0 = iteratedDeriv k γ 0 := fun k =>
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hP : ∀ s, taylorWithinEval γ (n + 1) (Metric.ball 0 δ) 0 s =
      tpoly n γ s + s ^ (n + 1) • taylorCoeffV (n + 1) γ := by
    intro s
    rw [taylor_within_apply, Finset.sum_range_succ, tpoly]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hW k, sub_zero, taylorCoeffV, smul_smul, mul_comm]
    · rw [hW (n + 1), sub_zero, taylorCoeffV, smul_smul, mul_comm]
  have h2 : (fun s : ℝ => s ^ (n + 1) • taylorCoeffV (n + 1) γ) =O[𝓝 0] fun s => s ^ (n + 1) :=
    isBigO_iff.2 ⟨‖taylorCoeffV (n + 1) γ‖, Eventually.of_forall fun s => by
      rw [norm_smul, mul_comm]⟩
  have h3 := hT.isBigO.add h2
  refine h3.congr_left fun s => ?_
  rw [hP s]; abel

/-- **Jets of compositions**: `[sⁿ] Ψ(γ(s)) = [sⁿ] Ψ(tpoly n γ s)`. -/
theorem taylorCoeff_comp_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → ℝ} {γ : ℝ → E}
    {n : ℕ} (hΨ : ContDiffAt ℝ (n + 1) Ψ (γ 0)) (hγ : ContDiffAt ℝ (n + 1) γ 0) :
    taylorCoeff n (fun s => Ψ (γ s)) = taylorCoeff n (fun s => Ψ (tpoly n γ s)) := by
  have hΨ1 : ContDiffAt ℝ 1 Ψ (γ 0) := hΨ.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  obtain ⟨K, t, ht, hL⟩ := hΨ1.exists_lipschitzOnWith
  have hγc : ContinuousAt γ 0 := hγ.continuousAt
  have hpc : ContinuousAt (tpoly n γ) 0 := (contDiff_tpoly n γ (m := 0)).continuous.continuousAt
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ t := hγc.preimage_mem_nhds ht
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), tpoly n γ s ∈ t := hpc.preimage_mem_nhds (by rw [tpoly_zero]; exact ht)
  have hO : (fun s => Ψ (γ s) - Ψ (tpoly n γ s)) =O[𝓝 0] fun s => s ^ (n + 1) := by
    refine IsBigO.trans ?_ (sub_tpoly_isBigO hγ)
    refine isBigO_iff.2 ⟨K, ?_⟩
    filter_upwards [e1, e2] with s h1 h2
    rw [Real.norm_eq_abs, ← dist_eq_norm, ← Real.dist_eq]
    exact hL.dist_le_mul _ h1 _ h2
  have hc1 : ContDiffAt ℝ n (fun s => Ψ (γ s)) 0 :=
    (hΨ.comp 0 hγ).of_le (by exact_mod_cast Nat.le_succ n)
  have hc2 : ContDiffAt ℝ n (fun s => Ψ (tpoly n γ s)) 0 := by
    have : ContDiffAt ℝ (n + 1) Ψ (tpoly n γ 0) := by rw [tpoly_zero]; exact hΨ
    exact (this.comp 0 (contDiff_tpoly n γ).contDiffAt).of_le (by exact_mod_cast Nat.le_succ n)
  have h0 := taylorCoeff_eq_zero_of_isBigO (hc1.sub hc2) hO n le_rfl
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField hc1 hc2] at h0
  linarith

/-- **The linear part**: for `p(0) = 0` and `n ≥ 1`, `[sⁿ] Ψ(p(s) + sⁿ d) = [sⁿ] Ψ(p(s)) + DΨ(0) d`. -/
theorem taylorCoeff_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → ℝ} {p : ℝ → E} {n : ℕ}
    (hn : 1 ≤ n) (hΨ : ContDiffAt ℝ (n + 1) Ψ 0) (hp : ContDiff ℝ (n + 1) p) (hp0 : p 0 = 0) (d : E) :
    taylorCoeff n (fun s => Ψ (p s + s ^ n • d)) = taylorCoeff n (fun s => Ψ (p s)) + fderiv ℝ Ψ 0 d := by
  -- `DΨ` is Lipschitz near `0`
  have hΨ2 : ContDiffAt ℝ 2 Ψ 0 := hΨ.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ Ψ) 0 := hΨ2.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hL⟩ := hD.exists_lipschitzOnWith
  obtain ⟨u, hu, huc⟩ := hΨ2.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hu)
  have hdiff : ∀ z ∈ Metric.ball (0 : E) δ, HasFDerivAt Ψ (fderiv ℝ Ψ z) z := fun z hz =>
    ((huc z (hball hz).2).differentiableWithinAt (by norm_num)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun w hw => (hball hw).2) |>.hasFDerivAt
  have hlip : ∀ z ∈ Metric.ball (0 : E) δ, ‖fderiv ℝ Ψ z - fderiv ℝ Ψ 0‖ ≤ K * ‖z‖ := fun z hz => by
    have := hL.dist_le_mul z (hball hz).1 0 (mem_of_mem_nhds ht)
    rwa [dist_eq_norm, dist_eq_norm, sub_zero] at this
  -- the curves stay in the ball
  have hpc : Tendsto p (𝓝 0) (𝓝 0) := by
    have := hp.continuous.tendsto 0; rwa [hp0] at this
  have hqc : Tendsto (fun s : ℝ => p s + s ^ n • d) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ n • d) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pow n).smul continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ => s ^ n • d)
      simpa [zero_pow (by omega : n ≠ 0)] using this
    simpa using hpc.add h1
  have hb : Metric.ball (0 : E) δ ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hδ
  -- `p = O(s)`
  have hpO : p =O[𝓝 0] fun s => s := by
    have hd : HasDerivAt p (deriv p 0) 0 :=
      ((hp.differentiable (by exact_mod_cast Nat.succ_ne_zero n)) 0).hasDerivAt
    have := hd.isBigO_sub
    simpa [hp0] using this
  -- the remainder
  have hO : (fun s => Ψ (p s + s ^ n • d) - Ψ (p s) - s ^ n * fderiv ℝ Ψ 0 d) =O[𝓝 0]
      fun s => s ^ (n + 1) := by
    have hseg : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ Metric.ball (0 : E) δ ∧ p s + s ^ n • d ∈ Metric.ball (0 : E) δ :=
      (hpc.eventually hb).and (hqc.eventually hb)
    obtain ⟨Cp, hCp⟩ := hpO.bound
    have hb2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
    refine isBigO_iff.2 ⟨K * (|Cp| + ‖d‖) * ‖d‖, ?_⟩
    filter_upwards [hseg, hCp, hb2] with s ⟨h1, h2⟩ h3 h4
    -- mean value inequality on the segment from `p s` to `p s + sⁿ d`
    set R := (|Cp| + ‖d‖) * |s| with hR
    have hsn : |s| ^ n ≤ |s| := by
      calc |s| ^ n ≤ |s| ^ 1 := pow_le_pow_of_le_one (abs_nonneg s) h4 hn
        _ = |s| := pow_one _
    have hpn : ‖p s‖ ≤ R := by
      rw [Real.norm_eq_abs] at h3
      calc ‖p s‖ ≤ Cp * |s| := h3
        _ ≤ |Cp| * |s| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ ≤ R := by rw [hR]; nlinarith [abs_nonneg s, norm_nonneg d]
    have hhn : ‖s ^ n • d‖ = |s| ^ n * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hqn : ‖p s + s ^ n • d‖ ≤ R := by
      refine (norm_add_le _ _).trans ?_
      rw [hhn]
      rw [Real.norm_eq_abs] at h3
      have : Cp * |s| ≤ |Cp| * |s| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      rw [hR]; nlinarith [abs_nonneg s, norm_nonneg d, mul_le_mul_of_nonneg_right hsn (norm_nonneg d)]
    set seg := segment ℝ (p s) (p s + s ^ n • d)
    have hsub : seg ⊆ Metric.ball (0 : E) δ := (convex_ball 0 δ).segment_subset h1 h2
    have hsubR : seg ⊆ Metric.closedBall (0 : E) R :=
      (convex_closedBall 0 R).segment_subset (mem_closedBall_zero_iff.2 hpn) (mem_closedBall_zero_iff.2 hqn)
    have hmv := (convex_segment (p s) (p s + s ^ n • d)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Ψ) (f' := fderiv ℝ Ψ) (φ := fderiv ℝ Ψ 0) (C := K * R)
      (fun z hz => (hdiff z (hsub hz)).hasFDerivWithinAt)
      (fun z hz => (hlip z (hsub hz)).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 (hsubR hz)) (by
          have := hL.dist_le_mul 0 (mem_of_mem_nhds ht) 0 (mem_of_mem_nhds ht)
          exact NNReal.coe_nonneg K)))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, hhn] at hmv
    rw [map_smul, smul_eq_mul] at hmv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc |Ψ (p s + s ^ n • d) - Ψ (p s) - s ^ n * (fderiv ℝ Ψ 0) d| ≤ K * R * (|s| ^ n * ‖d‖) := by
          rw [← Real.norm_eq_abs]; exact hmv
      _ = K * (|Cp| + ‖d‖) * ‖d‖ * (|s| * |s| ^ n) := by rw [hR]; ring
      _ = K * (|Cp| + ‖d‖) * ‖d‖ * |s| ^ (n + 1) := by rw [pow_succ, mul_comm (|s| ^ n)]
  have hc1 : ContDiffAt ℝ n (fun s => Ψ (p s + s ^ n • d)) 0 := by
    have hq : ContDiff ℝ (n + 1) (fun s : ℝ => p s + s ^ n • d) := hp.add ((contDiff_id.pow n).smul contDiff_const)
    have : ContDiffAt ℝ (n + 1) Ψ (p 0 + (0 : ℝ) ^ n • d) := by
      rw [hp0, zero_pow (by omega : n ≠ 0), zero_smul, add_zero]; exact hΨ
    exact (this.comp 0 hq.contDiffAt).of_le (by exact_mod_cast Nat.le_succ n)
  have hc2 : ContDiffAt ℝ n (fun s => Ψ (p s)) 0 := by
    have : ContDiffAt ℝ (n + 1) Ψ (p 0) := by rw [hp0]; exact hΨ
    exact (this.comp 0 hp.contDiffAt).of_le (by exact_mod_cast Nat.le_succ n)
  have hc3 : ContDiffAt ℝ n (fun s : ℝ => s ^ n * fderiv ℝ Ψ 0 d) 0 :=
    ((contDiff_id.pow n).mul contDiff_const).contDiffAt
  have h0 := taylorCoeff_eq_zero_of_isBigO ((hc1.sub hc2).sub hc3) hO n le_rfl
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField (hc1.sub hc2) hc3, YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField hc1 hc2, taylorCoeff_pow_mul, if_pos rfl] at h0
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The product `exp(zu) exp(za) exp(zv)⁻¹` of `gaugeLie`. -/
noncomputable def gV (u a v : Lie N) (z : ℝ) : SU N :=
  expSU (z • u) * expSU (z • a) * (expSU (z • v))⁻¹

theorem gaugeLie_smul_apply (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (z : ℝ) (e : Link ℤ) :
    gaugeLie (z • A) (z • φ) e = logSU (gV (φ e.1) (A e) (φ e.tgt) z) := rfl

theorem gV_zero (u a v : Lie N) : gV u a v 0 = 1 := by
  simp [gV, YMFlow.Lib.SUChart.expSU_zero']

theorem logSU_gV_zero (u a v : Lie N) : logSU (gV u a v 0) = 0 := by
  rw [gV_zero, YMFlow.Lib.SUChart.logSU_one]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Asymptotics Polynomial
open scoped Topology

/-- A polynomial which tends to `0` on the punctured neighbourhood of `0` has constant term `0`. -/
theorem coeff_zero_eq_zero_of_tendsto (R : ℝ[X])
    (h : Tendsto (fun x : ℝ => R.eval x) (𝓝[≠] (0 : ℝ)) (𝓝 0)) : R.coeff 0 = 0 := by
  have h2 : Tendsto (fun x : ℝ => R.eval x) (𝓝[≠] (0 : ℝ)) (𝓝 (R.eval 0)) :=
    (R.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [coeff_zero_eq_eval_zero]
  exact tendsto_nhds_unique h2 h

/-- A polynomial which is `o(x^n)` on the punctured neighbourhood of `0` has no coefficient of
degree `≤ n`. -/
theorem coeff_eq_zero_of_isLittleO : ∀ (n : ℕ) (R : ℝ[X]),
    (fun x : ℝ => R.eval x) =o[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x ^ n) → ∀ k ≤ n, R.coeff k = 0 := by
  intro n
  induction n with
  | zero =>
    intro R h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine coeff_zero_eq_zero_of_tendsto R ?_
    have := h
    simp only [pow_zero] at this
    exact (isLittleO_one_iff ℝ).1 this
  | succ n ih =>
    intro R h k hk
    have h0 : R.coeff 0 = 0 := by
      refine coeff_zero_eq_zero_of_tendsto R ?_
      have ht : Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have := ((continuous_pow (n + 1)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using this
      exact h.trans_tendsto ht
    have hR : ∀ x : ℝ, R.eval x = (divX R).eval x * x := by
      intro x
      conv_lhs => rw [← divX_mul_X_add R]
      simp [h0]
    have h' : (fun x : ℝ => (divX R).eval x) =o[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x ^ n) := by
      refine isLittleO_iff.2 fun c hc => ?_
      filter_upwards [isLittleO_iff.1 h hc, self_mem_nhdsWithin] with x hx hx0
      have hx0' : x ≠ 0 := hx0
      rw [hR x, norm_mul, pow_succ, norm_mul] at hx
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0'
      nlinarith [norm_nonneg ((divX R).eval x), norm_nonneg (x ^ n)]
    rcases k with _ | k
    · exact h0
    · rw [← coeff_divX]
      exact ih (divX R) h' k (by omega)

/-- The Taylor polynomial of order `n` at `0`. -/
def tp (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (taylorCoeff k f) * X ^ k

theorem tp_coeff (f : ℝ → ℝ) {n k : ℕ} (hk : k ≤ n) : (tp f n).coeff k = taylorCoeff k f := by
  simp only [tp, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff.2 hk]

theorem tp_eval (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (tp f n).eval x = ∑ k ∈ Finset.range (n + 1), taylorCoeff k f * x ^ k := by
  simp [tp, eval_finsetSum]

/-- Taylor's theorem: `f - tp f n = o(x^n)` at `0` for a function `C^n` near `0`. -/
theorem tp_isLittleO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    (fun x => f x - (tp f n).eval x) =o[𝓝 (0 : ℝ)] fun x => x ^ n := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hs : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have h := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hfu.mono hball)
  rw [nhdsWithin_eq_nhds.2 hs] at h
  have he : ∀ x, taylorWithinEval f n (Metric.ball (0 : ℝ) δ) 0 x = (tp f n).eval x := by
    intro x
    rw [taylor_within_apply, tp, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ)]
    simp only [eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul, taylorCoeff]
    ring
  simpa [he] using h

/-- **Uniqueness of the Taylor coefficients**: an expansion `f = P + o(x^n)` gives the coefficients
of order `≤ n`. -/
theorem taylorCoeff_eq_of_isLittleO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (P : ℝ[X])
    (h : (fun x => f x - P.eval x) =o[𝓝 (0 : ℝ)] fun x => x ^ n) {k : ℕ} (hk : k ≤ n) :
    taylorCoeff k f = P.coeff k := by
  have h1 : (fun x : ℝ => (tp f n - P).eval x) =o[𝓝[≠] (0 : ℝ)] fun x => x ^ n := by
    have := (h.sub (tp_isLittleO hf)).mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine this.congr_left fun x => ?_
    simp only [eval_sub]
    ring
  have h2 := coeff_eq_zero_of_isLittleO n _ h1 k hk
  rw [coeff_sub, tp_coeff f hk] at h2
  linarith

/-- **The product rule** for Taylor coefficients. -/
theorem taylorCoeff_mul_JetForm {f g : ℝ → ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    taylorCoeff k (fun x => f x * g x) =
      ∑ p ∈ Finset.antidiagonal k, taylorCoeff p.1 f * taylorCoeff p.2 g := by
  have hO : (fun x => f x * g x - (tp f k * tp g k).eval x) =o[𝓝 (0 : ℝ)] fun x => x ^ k := by
    have hg1 : g =O[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hg.continuousAt.tendsto.isBigO_one ℝ
    have hp1 : (fun x => (tp f k).eval x) =O[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) :=
      ((tp f k).continuous.tendsto 0).isBigO_one ℝ
    have hA := (tp_isLittleO hf).mul_isBigO hg1
    have hB := hp1.mul_isLittleO (tp_isLittleO hg)
    simp only [mul_one, one_mul] at hA hB
    have h1 := hA.add hB
    refine h1.congr_left fun x => ?_
    simp only [eval_mul]
    ring
  rw [taylorCoeff_eq_of_isLittleO (hf.mul hg) _ hO le_rfl, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp' : p.1 ≤ k := by omega
  have hp'' : p.2 ≤ k := by omega
  rw [tp_coeff f hp', tp_coeff g hp'']

/-- The Taylor coefficients of `s ↦ F(s²)`. -/
theorem taylorCoeff_comp_sq {F : ℝ → ℝ} {k : ℕ} (hF : ContDiffAt ℝ (2 * k) F 0) :
    taylorCoeff k (fun s => F (s ^ 2)) = if 2 ∣ k then taylorCoeff (k / 2) F else 0 := by
  have hF' : ContDiffAt ℝ k F 0 := hF.of_le (by exact_mod_cast (by omega : k ≤ 2 * k))
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hO : (fun s => F (s ^ 2) - (expand ℝ 2 (tp F k)).eval s) =o[𝓝 (0 : ℝ)]
      fun s => s ^ (2 * k) := by
    have h1 := (tp_isLittleO hF').comp_tendsto hsq
    refine (h1.congr_left fun s => ?_).congr_right fun s => ?_
    · simp [expand_eval]
    · simp [← pow_mul]
  have hk : k ≤ 2 * k := by omega
  have hc' : ContDiffAt ℝ (2 * k) (fun s => F (s ^ 2)) 0 := by
    have h2 : ContDiffAt ℝ ((2 * k : ℕ)) F ((0 : ℝ) ^ 2) := by simpa using hF
    exact h2.comp (0 : ℝ) (f := fun s : ℝ => s ^ 2) (by fun_prop)
  have := taylorCoeff_eq_of_isLittleO hc' _ hO hk
  rw [this, coeff_expand two_pos]
  split_ifs with h2
  · exact tp_coeff F (by omega)
  · rfl

/-- `y ↦ y^m` (an integer power) is smooth away from `0`. -/
theorem contDiffAt_zpow' (m : ℤ) {y : ℝ} (hy : y ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x : ℝ => x ^ m) y := by
  rcases m with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow m).contDiffAt
  · simp only [zpow_negSucc]
    exact ((contDiff_id.pow (m + 1)).contDiffAt).inv (pow_ne_zero _ hy)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem fderiv_apply_eq_zero_of_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {v x : E}
    (hG : ∀ s : ℝ, G (x + s • v) = G x) : fderiv ℝ G x v = 0 := by
  by_cases hd : DifferentiableAt ℝ G x
  · have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h1 : HasDerivAt (fun s : ℝ => G (x + s • v)) (fderiv ℝ G x v) 0 := by
      exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 : HasDerivAt (fun s : ℝ => G (x + s • v)) 0 0 := by
      simp_rw [hG]; exact hasDerivAt_const _ _
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- If `g` is constant along `v`, its iterated derivatives vanish when one of the directions is `v`. -/
theorem iteratedFDeriv_eq_zero_of_invariant_Localisation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {v : E} (hg : ∀ (x : E) (s : ℝ), g (x + s • v) = g x) :
    ∀ (n : ℕ) (x : E) (m : Fin n → E) (i : Fin n), m i = v → iteratedFDeriv ℝ n g x m = 0
  | 0, _, _, i, _ => i.elim0
  | n + 1, x, m, i, hi => by
    rw [iteratedFDeriv_succ_apply_left]
    have hinv : ∀ y (s : ℝ), iteratedFDeriv ℝ n g (y + s • v) = iteratedFDeriv ℝ n g y := by
      intro y s
      rw [← iteratedFDeriv_comp_add_right]
      congr 1
      funext z
      exact hg z s
    induction i using Fin.cases with
    | zero =>
      rw [hi, fderiv_apply_eq_zero_of_const (hinv x)]
      rfl
    | succ j =>
      have hz : ∀ y, iteratedFDeriv ℝ n g y (Fin.tail m) = 0 := fun y =>
        YMFlow.Lib.Taylor.iteratedFDeriv_eq_zero_of_invariant_Localisation hg n y (Fin.tail m) j hi
      by_cases hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) x
      · rw [← fderiv_continuousMultilinear_apply_const_apply hd]
        simp_rw [hz]
        simp
      · rw [fderiv_zero_of_not_differentiableAt hd]
        rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

/-- The field `A + Σ_k s_k (X_k at e_k)` of `dirDeriv`. -/
theorem slice_add_single {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) (s : Fin j → ℝ) (r : ℝ) (i : Fin j) :
    A + ∑ k, (s + r • (Pi.single i 1 : Fin j → ℝ)) k • atLink (es k) (Xs k) =
      (A + ∑ k, s k • atLink (es k) (Xs k)) + r • atLink (es i) (Xs i) := by
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_eq_mul]
  rw [add_assoc]
  congr 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- The derivative of a term with respect to a link outside its support vanishes. -/
theorem dirDeriv_term_eq_zero {j : ℕ} (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (i : Fin j) (hi : es i ∉ YMFlow.Lib.Misc.supp t) :
    dirDeriv (R.term t) A es Xs = 0 := by
  unfold dirDeriv
  refine YMFlow.Lib.Taylor.iteratedFDeriv_eq_zero_of_invariant_Localisation (v := (Pi.single i 1 : Fin j → ℝ)) ?_ j 0 _ i rfl
  intro s r
  rw [slice_add_single]
  apply YMFlow.Lib.Misc.term_congr
  intro f hf
  have hne : f ≠ es i := fun h => hi (h ▸ hf)
  simp [atLink, Pi.single_apply, hne]

/-- The size of the derivative of a term with respect to a link outside its support vanishes. -/
theorem dirDerivSup_term_eq_zero {j : ℕ} (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (i : Fin j) (hi : es i ∉ YMFlow.Lib.Misc.supp t) :
    dirDerivSup (R.term t) A es = 0 := by
  unfold dirDerivSup
  refine le_antisymm (iSup₂_le fun Xs _ => ?_) zero_le
  rw [dirDeriv_term_eq_zero R t A es Xs i hi]
  simp

/-- The derivatives of a term agree at two fields which agree on its support. -/
theorem dirDeriv_term_congr {j : ℕ} (t : Pt ℤ × Finset (Link ℤ)) {A A' : Field ℤ (Lie N)}
    (h : ∀ f ∈ YMFlow.Lib.Misc.supp t, A f = A' f) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv (R.term t) A es Xs = dirDeriv (R.term t) A' es Xs := by
  unfold dirDeriv
  have hfg : (fun s : Fin j → ℝ => R.term t (A + ∑ i, s i • atLink (es i) (Xs i))) =
      fun s => R.term t (A' + ∑ i, s i • atLink (es i) (Xs i)) :=
    funext fun s => YMFlow.Lib.Misc.term_congr R t fun f hf => by simp [h f hf]
  rw [hfg]

theorem enorm_dirDeriv_le {j : ℕ} (F : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv F A es Xs‖ₑ ≤ dirDerivSup F A es :=
  le_iSup₂ (f := fun (Xs : Fin j → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
    (‖dirDeriv F A es Xs‖₊ : ℝ≥0∞)) Xs hX

theorem coordDerivMax_deriv_le {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) :
    coordDerivMax (fun Xs => R.deriv A es Xs) ≤ ∑' t, dirDerivSup (R.term t) A es := by
  unfold coordDerivMax WeaklyLocal.deriv
  refine iSup_le fun as => ?_
  refine (enorm_tsum_le_tsum_enorm (f := fun t => dirDeriv (R.term t) A es
    (fun i => lieBasis N (as i)))).trans (ENNReal.tsum_le_tsum fun t => ?_)
  exact enorm_dirDeriv_le _ _ _ _ fun i => (YMFlow.Lib.SUChart.norm_lieBasis (as i)).le

/-- `‖D^l𝓡(A)‖_{e,D}` is at most the termwise row sum over all terms. -/
theorem wlRowNorm_le_termRowSum (l' : ℕ) (A : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) :
    YMFlow.M2.wlRowNorm R l' A e D ≤ YMFlow.M2.termRowSum R Set.univ l' A e D := by
  unfold YMFlow.M2.wlRowNorm YMFlow.M2.coefRowNorm YMFlow.M2.termRowSum
  refine ENNReal.tsum_le_tsum fun es => ?_
  gcongr
  rw [tsum_univ (f := fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ))]
  exact coordDerivMax_deriv_le R A _

/-- Absolute convergence of the derivative series where the sum of the sizes is finite. -/
theorem summable_dirDeriv {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1)
    (hfin : ∑' t, dirDerivSup (R.term t) A es ≠ ∞) :
    Summable fun t => dirDeriv (R.term t) A es Xs := by
  have h1 : ∑' t, (‖dirDeriv (R.term t) A es Xs‖₊ : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun t => enorm_dirDeriv_le _ _ _ _ hX)
  have h2 := ENNReal.tsum_coe_ne_top_iff_summable.1 h1
  exact Summable.of_nnnorm h2

/-- The difference of the derivatives at two fields which agree on `Y_m(e)` is bounded by the sums
over the far terms. -/
theorem enorm_deriv_sub_le {j : ℕ} {A A' : Field ℤ (Lie N)} (e : Link ℤ)
    (hA : ∀ f ∈ nearLinks β e, A f = A' f) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N)
    (h1 : Summable fun t => dirDeriv (R.term t) A es Xs)
    (h2 : Summable fun t => dirDeriv (R.term t) A' es Xs) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖R.deriv A es Xs - R.deriv A' es Xs‖ₑ ≤
      (∑' t : YMFlow.M2.farTerms β e, dirDerivSup (R.term t) A es) +
        ∑' t : YMFlow.M2.farTerms β e, dirDerivSup (R.term t) A' es := by
  unfold WeaklyLocal.deriv
  rw [← h1.tsum_sub h2, ← ENNReal.tsum_add,
    tsum_subtype (YMFlow.M2.farTerms β e) fun t => dirDerivSup (R.term t) A es + dirDerivSup (R.term t) A' es]
  refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun t => ?_)
  by_cases ht : t ∈ YMFlow.M2.farTerms β e
  · rw [Set.indicator_of_mem ht]
    exact (enorm_sub_le).trans (add_le_add (enorm_dirDeriv_le _ _ _ _ hX)
      (enorm_dirDeriv_le _ _ _ _ hX))
  · rw [Set.indicator_of_notMem ht]
    have hs : (YMFlow.Lib.Misc.supp t : Set (Link ℤ)) ⊆ nearLinks β e := by
      simpa [YMFlow.M2.farTerms] using ht
    rw [dirDeriv_term_congr R t (fun f hf => hA f (hs hf)) es Xs, sub_self]
    simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- `dirDeriv` vanishes when one direction is `0` (the slice does not depend on that variable). -/
theorem dirDeriv_zero_dir (G : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {n : ℕ} (fs : Fin n → Link ℤ)
    (Ys : Fin n → Lie N) (k : Fin n) (hk : Ys k = 0)
    (hG : ContDiffAt ℝ n (fun t : Fin n → ℝ => G (B + ∑ i, t i • atLink (fs i) (Ys i))) 0) :
    dirDeriv G B fs Ys = 0 := by
  set φ := fun t : Fin n → ℝ => G (B + ∑ i, t i • atLink (fs i) (Ys i))
  have hφ : ∀ t, φ (0 + YMFlow.Lib.Critical.offL k t) = φ t := fun t => by
    simp only [φ, zero_add]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [killL_apply]
    by_cases h : i = k
    · subst h; simp [hk, atLink]
    · simp [h]
  have e : φ = fun t => φ (0 + YMFlow.Lib.Critical.offL k t) := funext fun t => (hφ t).symm
  unfold dirDeriv
  change iteratedFDeriv ℝ n φ 0 _ = 0
  rw [e, iteratedFDeriv_comp_affine (YMFlow.Lib.Critical.offL k) (by simpa using hG)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine (iteratedFDeriv ℝ n φ (0 + YMFlow.Lib.Critical.offL k 0)).map_coord_zero k ?_
  funext i
  rw [killL_apply]
  by_cases h : i = k
  · simp [h]
  · simp [h]

end YMFlow.Lib.Taylor
