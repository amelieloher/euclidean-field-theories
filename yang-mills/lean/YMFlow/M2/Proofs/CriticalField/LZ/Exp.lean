module

public import YMFlow.M2.Proofs.CriticalField.LZ.Hs
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# l.criticalfield, helper: the resolvent along a curve of kernels, to second order

For real kernels `H(s)` with `H(s) = H(0) + s h₁ + s² h₂ + O(s³)` entrywise, all bounded by `K e^{-c d}`, the operators
on `ℓ∞` satisfy `opR H(s) = opR H(0) + s opR h₁ + s² opR h₂ + E`, `‖E‖ ≤ K S_d(c)|s|³` (`opR_expand`), and the resolvent
of `opR H(s)` is `resP R A₁ A₂ s` up to `O(|s|³)` uniformly in `z` (`res_curve`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {ι : Type}

/-! ## Linearity of `opK` -/

theorem rs_add {k k' : ι → ι → ℂ} {S S' : ℝ} (h : Lib.Resolvent.RS k S) (h' : Lib.Resolvent.RS k' S') :
    Lib.Resolvent.RS (fun p q => k p q + k' p q) (S + S') := by
  have hs : ∀ p, Summable fun q => ‖k p q + k' p q‖ := fun p =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_add_le _ _) ((h.summ p).add (h'.summ p))
  refine ⟨add_nonneg h.nonneg h'.nonneg, hs, fun p => ?_⟩
  refine ((hs p).tsum_le_tsum (fun q => norm_add_le _ _) ((h.summ p).add (h'.summ p))).trans ?_
  rw [(h.summ p).tsum_add (h'.summ p)]
  exact add_le_add (h.rows p) (h'.rows p)

theorem rs_smul (c : ℂ) {k : ι → ι → ℂ} {S : ℝ} (h : Lib.Resolvent.RS k S) : Lib.Resolvent.RS (fun p q => c * k p q) (‖c‖ * S) := by
  have e : ∀ p, (fun q => ‖c * k p q‖) = fun q => ‖c‖ * ‖k p q‖ := fun p => funext fun q => norm_mul _ _
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg, fun p => ?_, fun p => ?_⟩
  · rw [e]; exact (h.summ p).mul_left _
  · rw [e, tsum_mul_left]; exact mul_le_mul_of_nonneg_left (h.rows p) (norm_nonneg _)

theorem opK_add' {k k' : ι → ι → ℂ} {S S' : ℝ} (h : Lib.Resolvent.RS k S) (h' : Lib.Resolvent.RS k' S') :
    Lib.Resolvent.opK (fun p q => k p q + k' p q) = Lib.Resolvent.opK k + Lib.Resolvent.opK k' := by
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
  rw [Lib.Resolvent.opK_apply (rs_add h h')]
  change _ = Lib.Resolvent.opK k y p + Lib.Resolvent.opK k' y p
  rw [Lib.Resolvent.opK_apply h, Lib.Resolvent.opK_apply h', ← (h.summable_apply y p).of_norm.tsum_add (h'.summable_apply y p).of_norm]
  exact tsum_congr fun q => add_mul _ _ _

theorem opK_smul' (c : ℂ) {k : ι → ι → ℂ} {S : ℝ} (h : Lib.Resolvent.RS k S) :
    Lib.Resolvent.opK (fun p q => c * k p q) = c • Lib.Resolvent.opK k := by
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
  rw [Lib.Resolvent.opK_apply (rs_smul c h)]
  change _ = c * Lib.Resolvent.opK k y p
  rw [Lib.Resolvent.opK_apply h, ← tsum_mul_left]
  exact tsum_congr fun q => mul_assoc _ _ _

/-! ## The expansion of the operators -/

variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ}

theorem kdec_of_abs {h : ι → ι → ℝ} {K c : ℝ} (hb : ∀ p q, |h p q| ≤ K * Real.exp (-(c * d p q))) :
    Lib.Resolvent.KDec d (fun p q => (h p q : ℂ)) K c := fun p q => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb p q

/-- **The operators along the curve**, to second order. -/
theorem opR_expand (hS : Lib.Resolvent.ERows d Sd) {H : ℝ → ι → ι → ℝ} {h1 h2 : ι → ι → ℝ} {K c δ : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (h0b : ∀ p q, |H 0 p q| ≤ K * Real.exp (-(c * d p q)))
    (h1b : ∀ p q, |h1 p q| ≤ K * Real.exp (-(c * d p q))) (h2b : ∀ p q, |h2 p q| ≤ K * Real.exp (-(c * d p q)))
    (hrem : ∀ s, |s| < δ → ∀ p q,
      |H s p q - (H 0 p q + h1 p q * s + h2 p q * s ^ 2)| ≤ K * Real.exp (-(c * d p q)) * |s| ^ 3)
    {s : ℝ} (hs : |s| < δ) :
    ∃ E : Lib.Resolvent.AK ι, Lib.Resolvent.opR (H s) = Lib.Resolvent.opR (H 0) + ((s : ℂ) • Lib.Resolvent.opR h1 + (s : ℂ) ^ 2 • Lib.Resolvent.opR h2 + E) ∧
      ‖E‖ ≤ K * Sd c * ‖(s : ℂ)‖ ^ 3 := by
  set e : ι → ι → ℂ := fun p q => ((H s p q - (H 0 p q + h1 p q * s + h2 p q * s ^ 2) : ℝ) : ℂ)
  have hs3 : 0 ≤ |s| ^ 3 := pow_nonneg (abs_nonneg s) 3
  have he : Lib.Resolvent.RS e (K * |s| ^ 3 * Sd c) :=
    Lib.Resolvent.KDec.rs hS (k := e) (κ := K * |s| ^ 3) (fun p q => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (hrem s hs p q).trans (le_of_eq ?_); ring) (mul_nonneg hK hs3) hc
  have h0 := (kdec_of_abs h0b).rs hS hK hc
  have r1 := (kdec_of_abs h1b).rs hS hK hc
  have r2 := (kdec_of_abs h2b).rs hS hK hc
  have r1' := rs_smul (s : ℂ) r1
  have r2' := rs_smul ((s : ℂ) ^ 2) r2
  refine ⟨Lib.Resolvent.opK e, ?_, ?_⟩
  · have ek : (fun p q => (H s p q : ℂ)) = fun p q => (H 0 p q : ℂ) +
        (((s : ℂ) * (h1 p q : ℂ) + (s : ℂ) ^ 2 * (h2 p q : ℂ)) + e p q) := by
      funext p q; simp only [e]; push_cast; ring
    unfold Lib.Resolvent.opR
    rw [ek, opK_add' h0 (rs_add (rs_add r1' r2') he), opK_add' (rs_add r1' r2') he, opK_add' r1' r2',
      opK_smul' _ r1, opK_smul' _ r2]
  · refine (Lib.Resolvent.norm_opK_le he).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; ring

section Gen

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

theorem norm_pert_le {A₁ A₂ E : 𝔄} {s L : ℝ} (hL : 0 ≤ L) (hs1 : |s| ≤ 1) (hA1 : ‖A₁‖ ≤ L) (hA2 : ‖A₂‖ ≤ L)
    (hEn : ‖E‖ ≤ L * ‖(s : ℂ)‖ ^ 3) : ‖(s : ℂ) • A₁ + (s : ℂ) ^ 2 • A₂ + E‖ ≤ 3 * L * |s| := by
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hs2 : |s| ^ 2 ≤ |s| := by nlinarith
  have hs3 : |s| ^ 3 ≤ |s| := by nlinarith
  have t1 : ‖(s : ℂ) • A₁‖ ≤ L * |s| := by
    rw [norm_smul, hsn, mul_comm]; exact mul_le_mul_of_nonneg_right hA1 hs0
  have t2 : ‖(s : ℂ) ^ 2 • A₂‖ ≤ L * |s| := by
    rw [norm_smul, norm_pow, hsn]
    calc |s| ^ 2 * ‖A₂‖ ≤ |s| * L := mul_le_mul hs2 hA2 (norm_nonneg _) hs0
      _ = L * |s| := mul_comm _ _
  have t3 : ‖E‖ ≤ L * |s| := by
    rw [hsn] at hEn; exact hEn.trans (mul_le_mul_of_nonneg_left hs3 hL)
  calc ‖(s : ℂ) • A₁ + (s : ℂ) ^ 2 • A₂ + E‖ ≤ ‖(s : ℂ) • A₁‖ + ‖(s : ℂ) ^ 2 • A₂‖ + ‖E‖ := norm_add₃_le
    _ ≤ L * |s| + L * |s| + L * |s| := add_le_add (add_le_add t1 t2) t3
    _ = 3 * L * |s| := by ring

omit [NormedAlgebra ℂ 𝔄] in
theorem sub_eq_of_eq_add_g {a b c : 𝔄} (h : a = b + c) : a - b = c := by
  rw [h, add_sub_cancel_left]

theorem alg_sub_eq {z : ℂ} {A A' D : 𝔄} (h : A' - A = D) :
    algebraMap ℂ 𝔄 z - A = algebraMap ℂ 𝔄 z - A' + D := by
  rw [← h]; abel

end Gen

/-- **The resolvent along the curve**, to second order, uniformly in `z`. -/
theorem res_curve (hS : Lib.Resolvent.ERows d Sd) {H : ℝ → ι → ι → ℝ} {h1 h2 : ι → ι → ℝ} {K c δ : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (h0b : ∀ p q, |H 0 p q| ≤ K * Real.exp (-(c * d p q)))
    (h1b : ∀ p q, |h1 p q| ≤ K * Real.exp (-(c * d p q))) (h2b : ∀ p q, |h2 p q| ≤ K * Real.exp (-(c * d p q)))
    (hrem : ∀ s, |s| < δ → ∀ p q,
      |H s p q - (H 0 p q + h1 p q * s + h2 p q * s ^ 2)| ≤ K * Real.exp (-(c * d p q)) * |s| ^ 3)
    {z : ℂ} (hz : z ∈ resolventSet ℂ (Lib.Resolvent.opR (H 0))) {B : ℝ} (hB : ‖resolvent (Lib.Resolvent.opR (H 0)) z‖ ≤ B)
    {s : ℝ} (hs : |s| < δ) (hs1 : |s| ≤ 1) (hsB : 3 * (K * Sd c) * |s| * B ≤ 1 / 2) :
    z ∈ resolventSet ℂ (Lib.Resolvent.opR (H s)) ∧ ‖resolvent (Lib.Resolvent.opR (H s)) z‖ ≤ 2 * B ∧
      ‖resolvent (Lib.Resolvent.opR (H s)) z - resP (resolvent (Lib.Resolvent.opR (H 0)) z) (Lib.Resolvent.opR h1) (Lib.Resolvent.opR h2) (s : ℂ)‖ ≤
        (B ^ 2 * (K * Sd c) + 2 * B ^ 3 * (3 * (K * Sd c)) ^ 2 + 2 * B ^ 4 * (3 * (K * Sd c)) ^ 3) * ‖(s : ℂ)‖ ^ 3 := by
  obtain ⟨E, hE, hEn⟩ := opR_expand hS hc hK h0b h1b h2b hrem hs
  have hL : 0 ≤ K * Sd c := mul_nonneg hK (hS c hc).1
  have hA1 : ‖Lib.Resolvent.opR h1‖ ≤ K * Sd c := Lib.Resolvent.norm_opK_le ((kdec_of_abs h1b).rs hS hK hc)
  have hA2 : ‖Lib.Resolvent.opR h2‖ ≤ K * Sd c := Lib.Resolvent.norm_opK_le ((kdec_of_abs h2b).rs hS hK hc)
  have hD := norm_pert_le hL hs1 hA1 hA2 hEn
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hdiff := sub_eq_of_eq_add_g hE
  have hpert : ‖Lib.Resolvent.opR (H s) - Lib.Resolvent.opR (H 0)‖ * B ≤ 1 / 2 := by
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_right hD hB0).trans hsB
  obtain ⟨hz', hX⟩ := res_pert ContinuousLinearMap.norm_id_le hz hB hpert
  refine ⟨hz', hX, ?_⟩
  exact res_expand_le (Ring.inverse_mul_cancel _ hz') (Ring.mul_inverse_cancel _ hz) (alg_sub_eq hdiff) hB hX
    (by rw [hsn]; exact hs1) hA1 hA2 hEn

end YMFlow.M2.Proofs.CriticalField
