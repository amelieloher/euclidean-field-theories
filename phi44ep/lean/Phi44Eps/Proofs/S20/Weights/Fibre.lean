module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Profile.Weights
import Mathlib.Analysis.PSeries

/-!
# Functions on `ℤ³` and their sums over the images

`IsPeriodisation a A` says that the function `A` on the torus is the sum of `a` over the sites of `ℤ³` with a given projection. The projection does not increase the distance to the origin. So weighted sums on the torus are at most those on `ℤ³` (`wsum_le_tsum`), and a
polynomial decay at a length `r ≤ N` is inherited by the torus with the loss of six powers (`exists_decay`). The periodisation of a convolution is the convolution of the periodisations (`IsPeriodisation.conv`). These facts are used for (e.lower.Thetazero), line 8810
of `paper/phi44eps.tex`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.MovingWeights

open LowerKernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `A(x)` is the sum of `a` over the sites with the projection `x`. -/
@[expose] def IsPeriodisation (a : Site → ℝ) (A : TorusField N) : Prop := ∀ x, HasSum (fun z : Site => if torusProj N z = x then a z else 0) (A x)

omit [NeZero N] in
theorem IsPeriodisation.sub {a b : Site → ℝ} {A B : TorusField N} (ha : IsPeriodisation a A) (hb : IsPeriodisation b B) :
    IsPeriodisation (fun z => a z - b z) fun x => A x - B x := fun x =>
  ((ha x).sub (hb x)).congr_fun fun z => by split_ifs <;> simp

omit [NeZero N] in
theorem IsPeriodisation.const_mul {a : Site → ℝ} {A : TorusField N} (c : ℝ) (ha : IsPeriodisation a A) : IsPeriodisation (fun z => c * a z) fun x => c * A x := fun x =>
  ((ha x).mul_left c).congr_fun fun z => by split_ifs <;> simp

private theorem hasSum_ite {a : Site → ℝ} (ha : Summable a) (p : Site → Prop) [DecidablePred p] : HasSum (fun z => if p z then a z else 0) (∑' z, if p z then a z else 0) :=
  (Summable.of_norm_bounded ha.abs fun z => by split_ifs <;> simp).hasSum

omit [NeZero N] in
theorem exists_isPeriodisation {a : Site → ℝ} (ha : Summable a) : ∃ A : TorusField N, IsPeriodisation a A :=
  ⟨fun x => ∑' z : Site, if torusProj N z = x then a z else 0, fun x => hasSum_ite ha fun z => torusProj N z = x⟩

/-! ### Weighted sums -/

theorem wsum_le_tsum {a : Site → ℝ} {A : TorusField N} (h : IsPeriodisation a A) {r : ℝ} (hr : 0 < r) (M : ℕ)
    (hs : Summable fun z => |a z| * (1 + siteNorm z / r) ^ M) : wsum r M A ≤ ∑' z, |a z| * (1 + siteNorm z / r) ^ M := by
  classical
  have h1 (x : TorusSite N) : HasSum (fun z : Site => if torusProj N z = x then |a z| * (1 + siteNorm z / r) ^ M else 0)
      (∑' z : Site, if torusProj N z = x then |a z| * (1 + siteNorm z / r) ^ M else 0) := hasSum_ite hs fun z => torusProj N z = x
  rw [(Periodisation.hasSum_of_fibres N h1).tsum_eq]
  refine sum_le_sum fun x _ => ?_
  have hw := pow_pos (wt_pos hr x) M
  refine ((h x).mul_right (wt r x ^ M)).norm_le_of_bounded (h1 x) (fun z => ?_) |>.trans' (le_of_eq ?_)
  · split_ifs with hz
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hr x).le ?_ M) (abs_nonneg _)
      rw [← hz, wt]
      gcongr
      exact torusNorm_torusProj_le z
    · simp
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]

/-! ### Pointwise decay -/

private noncomputable def lineWeight (n : ℤ) : ℝ := ((1 + ‖n‖) ^ 2)⁻¹

private theorem lineWeight_nonneg (n : ℤ) : 0 ≤ lineWeight n := inv_nonneg.2 (sq_nonneg _)

private theorem summable_lineWeight : Summable lineWeight := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => 1 / (n : ℝ) ^ 2) (Real.summable_one_div_int_pow.2 one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (lineWeight_nonneg m), one_div, ← sq_abs (m : ℝ), lineWeight, Int.norm_eq_abs]
  gcongr
  linarith

private theorem summable_siteWeight : Summable fun x : Site => ((1 + siteNorm x) ^ 6)⁻¹ := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg) lineWeight_nonneg
    fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective (i := fun m : Site => (m 0, m 1, m 2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2)
  have h0 (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  refine Summable.of_nonneg_of_le (fun x => by have := h0 x; positivity) (fun x => ?_) h
  simp only [Function.comp_apply, lineWeight, ← mul_inv, Int.norm_eq_abs]
  have h1 := KernelBounds.abs_coord_le_siteNorm x
  calc ((1 + siteNorm x) ^ 6)⁻¹ = ((1 + siteNorm x) ^ 2 * ((1 + siteNorm x) ^ 2 * (1 + siteNorm x) ^ 2))⁻¹ := by ring
    _ ≤ _ := by
      gcongr
      · exact h1 0
      · exact h1 1
      · exact h1 2

omit [NeZero N] in
private theorem torusProj_image (x : TorusSite N) (w : Site) : torusProj N (torusRep x + (N : ℤ) • w) = x := by
  refine Eq.trans ?_ (torusProj_torusRep x)
  funext k
  simp [torusProj]

/-- The images of a site have distances from the origin at least a sixth of `N` times their index. -/
private theorem image_index_le (x : TorusSite N) (w : Site) : (N : ℝ) * siteNorm w ≤ 6 * siteNorm (torusRep x + (N : ℤ) • w) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set z := torusRep x + (N : ℤ) • w with hz
  have hk (k : Fin 3) : (N : ℝ) * |(w k : ℝ)| ≤ 2 * siteNorm z := by
    have h1 := KernelBounds.abs_coord_le_siteNorm z k
    have h2 := two_mul_abs_torusRep_le x k
    have h3 : (N : ℝ) * w k = z k - torusRep x k := by simp [hz]
    have h4 : (N : ℝ) * |(w k : ℝ)| ≤ |(z k : ℝ)| + |(torusRep x k : ℝ)| := by
      calc (N : ℝ) * |(w k : ℝ)| = |(N : ℝ) * w k| := by rw [abs_mul, abs_of_nonneg hN]
        _ ≤ _ := by rw [h3]; exact abs_sub _ _
    rcases eq_or_ne (w k) 0 with h0 | h0
    · rw [h0, Int.cast_zero, abs_zero, mul_zero]
      exact mul_nonneg zero_le_two (norm_nonneg _)
    · have h5 : (1 : ℝ) ≤ |(w k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      nlinarith [mul_le_mul_of_nonneg_left h5 hN]
  calc (N : ℝ) * siteNorm w ≤ N * ∑ k, |(w k : ℝ)| := mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum w) hN
    _ = ∑ k, (N : ℝ) * |(w k : ℝ)| := mul_sum _ _ _
    _ ≤ ∑ _k : Fin 3, 2 * siteNorm z := sum_le_sum fun k _ => hk k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- A polynomial decay at the length `r ≤ N` is inherited by the periodisation, with the loss of six powers and with an absolute constant. -/
theorem exists_decay : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 0 < r → r ≤ N → ∀ (M : ℕ) (a : Site → ℝ) (A : TorusField N) (D : ℝ), 0 ≤ D →
    IsPeriodisation a A → (∀ z, |a z| ≤ D * ((1 + siteNorm z / r) ^ (M + 6))⁻¹) → ∀ x, |A x| ≤ C * D * (wt r x ^ M)⁻¹ := by
  obtain ⟨T, hT⟩ := summable_siteWeight
  have hT0 : 0 ≤ T := hT.nonneg fun x => inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) 6)
  refine ⟨6 ^ 6 * (T + 1), by positivity, fun N _ r hr hrN M a A D hD h ha x => ?_⟩
  have hN : (0 : ℝ) < N := hr.trans_le hrN
  have hw := pow_pos (wt_pos hr x) M
  have h1 := (Periodisation.hasSum_images_iff N x _ _).mpr (h x)
  have h2 := hT.mul_left (D * (wt r x ^ M)⁻¹ * 6 ^ 6)
  have h3 := h1.norm_le_of_bounded h2 fun w => by
    rw [Real.norm_eq_abs]
    refine (ha _).trans ?_
    have h4 := image_index_le x w
    have h5 := torusNorm_torusProj_le (N := N) (torusRep x + (N : ℤ) • w)
    rw [torusProj_image] at h5
    set z := torusRep x + (N : ℤ) • w
    have hz : 0 ≤ siteNorm z := norm_nonneg _
    have hw0 : 0 ≤ siteNorm w := norm_nonneg _
    have h6 : wt r x ≤ 1 + siteNorm z / r := by rw [wt]; gcongr
    have h7 : (1 + siteNorm w) / 6 ≤ 1 + siteNorm z / r := by
      have h8 : siteNorm w / 6 ≤ siteNorm z / N := by rw [div_le_div_iff₀ (by norm_num) hN]; linarith
      have h9 : siteNorm z / N ≤ siteNorm z / r := div_le_div_of_nonneg_left hz hr hrN
      linarith
    have h10 : wt r x ^ M * ((1 + siteNorm w) / 6) ^ 6 ≤ (1 + siteNorm z / r) ^ (M + 6) := by
      rw [pow_add]
      have := wt_pos hr x
      gcongr
    calc _ ≤ D * (wt r x ^ M * ((1 + siteNorm w) / 6) ^ 6)⁻¹ := by gcongr
      _ = _ := by rw [div_pow]; field_simp
  rw [Real.norm_eq_abs] at h3
  refine h3.trans ?_
  calc D * (wt r x ^ M)⁻¹ * 6 ^ 6 * T ≤ D * (wt r x ^ M)⁻¹ * 6 ^ 6 * (T + 1) := by gcongr; linarith
    _ = _ := by ring

/-! ### Convolutions -/

/-- The periodisation of a convolution is the convolution of the periodisations. -/
theorem IsPeriodisation.conv {k a : Site → ℝ} {K A : TorusField N} (hk : IsPeriodisation k K) (ha : IsPeriodisation a A) (sk : Summable k) (sa : Summable a) :
    IsPeriodisation (siteConv k a) fun x => ∑ y, K (x - y) * A y := by
  intro x
  have hadd (u w : Site) : torusProj N (u + w) = torusProj N u + torusProj N w := by funext i; simp [torusProj]
  let F : Site × Site → ℝ := fun p => if torusProj N p.1 + torusProj N p.2 = x then k p.1 * a p.2 else 0
  have hF : Summable F := by
    refine Summable.of_norm_bounded (sk.abs.mul_of_nonneg sa.abs (fun _ => abs_nonneg _) fun _ => abs_nonneg _) fun p => ?_
    simp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
    · rw [norm_zero]; positivity
  have h1 : HasSum (fun w => K (x - torusProj N w) * a w) (∑' p, F p) := by
    refine ((Equiv.prodComm Site Site).hasSum_iff.mpr hF.hasSum).prod_fiberwise fun w => ?_
    refine ((hk (x - torusProj N w)).mul_right (a w)).congr_fun fun u => ?_
    by_cases h : torusProj N u + torusProj N w = x
    · simp [F, h, eq_sub_iff_add_eq]
    · simp [F, h, eq_sub_iff_add_eq]
  have h2 : HasSum (fun w => K (x - torusProj N w) * a w) (∑ y, K (x - y) * A y) := by
    refine Periodisation.hasSum_of_fibres N (F := fun y => K (x - y) * A y) fun y => ?_
    refine ((ha y).mul_left (K (x - y))).congr_fun fun w => ?_
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  change HasSum _ (∑ y, K (x - y) * A y)
  rw [h2.unique h1]
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine (e.hasSum_iff.mpr hF.hasSum).prod_fiberwise fun z => ?_
  have h3 (y : Site) : F (e (z, y)) = if torusProj N z = x then k y * a (z - y) else 0 := by
    simp only [F, e, Equiv.coe_fn_mk, ← hadd, add_sub_cancel]
  simp only [Function.comp_apply, h3]
  split_ifs with hz
  · exact (Comparison.summable_conv_term sk sa z).hasSum
  · exact hasSum_zero

end Phi44Eps.Proofs.MovingWeights
