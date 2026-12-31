module

public import YMFlow.Paper.Defs.S13
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# x.filters: the forms `K_m` as operators on `ℓ²`

For a kernel of the class (e.class) (`InClass c ν K`, read from l.km (ii)): the rows and columns, the
Schur bound `‖K‖ ≤ c⁻¹` on the square summable fields (so `λ_* < ∞`, 13:162), `‖K_0‖ > 0` (so `λ_* > 0`),
the positivity of the finite sections, and their bound by the operator norm.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

variable {K : Kern} {c ν : ℝ}

/-- The weighted rows of a form of the class, from `‖K‖_ν ≤ c⁻¹`. -/
theorem inClass_wrow (h : InClass c ν K) (e : Link ℤ) :
    ∑' f, ENNReal.ofReal (Real.exp (ν * ldist e f)) * ‖K e f‖ₑ ≤ ENNReal.ofReal c⁻¹ := by
  refine le_trans ?_ (le_trans (le_iSup _ e) h.wnorm_le)
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  exact tsum_congr fun f => by rw [enorm_eq_nnnorm]

theorem inClass_wcol (h : InClass c ν K) (f : Link ℤ) :
    ∑' e, ENNReal.ofReal (Real.exp (ν * ldist e f)) * ‖K e f‖ₑ ≤ ENNReal.ofReal c⁻¹ := by
  refine le_trans ?_ (le_trans (le_iSup _ f) h.wnorm_le)
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  exact tsum_congr fun e => by rw [enorm_eq_nnnorm]

theorem inClass_row (h : InClass c ν K) (hν : 0 ≤ ν) (e : Link ℤ) :
    ∑' f, ‖K e f‖ₑ ≤ ENNReal.ofReal c⁻¹ := by
  refine le_trans (ENNReal.tsum_le_tsum fun f => ?_) (inClass_wrow h e)
  refine le_mul_of_one_le_left (by simp) ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

/-- Real rows from rows in `ℝ≥0∞`. -/
theorem real_of_enorm {α : Type} {g : α → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (h : ∑' a, ‖g a‖ₑ ≤ ENNReal.ofReal S) : Summable (fun a => |g a|) ∧ ∑' a, |g a| ≤ S := by
  have hne : ∑' a, ‖g a‖ₑ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable fun a => |g a| := by
    have := ENNReal.summable_toReal hne
    simpa only [toReal_enorm, Real.norm_eq_abs] using this
  refine ⟨hs, ?_⟩
  have e : ENNReal.ofReal (∑' a, |g a|) = ∑' a, ‖g a‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a => abs_nonneg _) hs]
    exact tsum_congr fun a => by rw [← Real.norm_eq_abs, ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal_iff hS).mp (e ▸ h)

theorem entry_le_of_enorm {α : Type} {g : α → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (h : ∑' a, ‖g a‖ₑ ≤ ENNReal.ofReal S) (a : α) : |g a| ≤ S := by
  obtain ⟨hs, ht⟩ := real_of_enorm hS h
  exact (hs.le_tsum a fun _ _ => abs_nonneg _).trans ht

/-! ## The Schur bound -/

/-- A symmetric kernel with rows of absolute sum at most `S`. -/
structure SchurK (K : Kern) (S : ℝ) : Prop where
  symm : ∀ e f, K e f = K f e
  row : ∀ e, ∑' f, ‖K e f‖ₑ ≤ ENNReal.ofReal S
  pos : 0 < S

variable {S : ℝ}

theorem SchurK.col (h : SchurK K S) (f : Link ℤ) : ∑' e, ‖K e f‖ₑ ≤ ENNReal.ofReal S := by
  calc ∑' e, ‖K e f‖ₑ = ∑' e, ‖K f e‖ₑ := tsum_congr fun e => by rw [h.symm e f]
    _ ≤ _ := h.row f

/-- `(KA)_e² ≤ S Σ_f |K(e,f)| A_f²` and `Σ_e (KA)_e² ≤ S² Σ A²` for square summable `A`. -/
theorem SchurK.act_l2 (h : SchurK K S) {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    (∀ e, Summable fun f => K e f * A f) ∧ Memℓ2 (K.act A) ∧ l2sq (K.act A) ≤ S ^ 2 * l2sq A := by
  have hrow := fun e => real_of_enorm h.pos.le (h.row e)
  have hent := fun e f => entry_le_of_enorm h.pos.le (h.row e) f
  have hsab : ∀ e, Summable fun f => |K e f| * A f ^ 2 := fun e =>
    Summable.of_nonneg_of_le (fun f => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun f => mul_le_mul_of_nonneg_right (hent e f) (sq_nonneg _)) (hA.mul_left S)
  -- Cauchy–Schwarz on the rows: Hölder (Mathlib) for `√|K(e,f)|` and `√|K(e,f)| |A_f|`
  have hcs : ∀ e, Summable (fun f => |K e f| * |A f|) ∧
      (∑' f, |K e f| * |A f|) ^ 2 ≤ (∑' f, |K e f|) * ∑' f, |K e f| * A f ^ 2 := fun e => by
    have e1 : ∀ f, Real.sqrt |K e f| ^ (2 : ℝ) = |K e f| := fun f => by
      rw [Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
    have e2 : ∀ f, (Real.sqrt |K e f| * |A f|) ^ (2 : ℝ) = |K e f| * A f ^ 2 := fun f => by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    have e3 : ∀ f, Real.sqrt |K e f| * (Real.sqrt |K e f| * |A f|) = |K e f| * |A f| := fun f => by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (f := fun f => Real.sqrt |K e f|) (g := fun f => Real.sqrt |K e f| * |A f|)
      (fun f => Real.sqrt_nonneg _) (fun f => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (by simpa only [e1] using (hrow e).1) (by simpa only [e2] using hsab e)
    simp only [e1, e2, e3] at hs hle
    refine ⟨hs, ?_⟩
    have h0 : 0 ≤ ∑' f, |K e f| * |A f| := tsum_nonneg fun f => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have ha : 0 ≤ ∑' f, |K e f| := tsum_nonneg fun f => abs_nonneg _
    have hb : 0 ≤ ∑' f, |K e f| * A f ^ 2 := tsum_nonneg fun f => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha] at hle
    calc (∑' f, |K e f| * |A f|) ^ 2 ≤ Real.sqrt ((∑' f, |K e f|) * ∑' f, |K e f| * A f ^ 2) ^ 2 :=
          pow_le_pow_left₀ h0 hle 2
      _ = _ := Real.sq_sqrt (mul_nonneg ha hb)
  have hsum : ∀ e, Summable fun f => K e f * A f := fun e =>
    Summable.of_norm ((hcs e).1.congr fun f => by rw [Real.norm_eq_abs, abs_mul])
  -- pointwise bound
  have hpt : ∀ e, (K.act A e) ^ 2 ≤ S * ∑' f, |K e f| * A f ^ 2 := fun e => by
    have h1 : |K.act A e| ≤ ∑' f, |K e f| * |A f| := by
      rw [← Real.norm_eq_abs]
      simp only [Kern.act, smul_eq_mul]
      have hs : Summable fun f => ‖K e f * A f‖ :=
        (hcs e).1.congr fun f => by rw [Real.norm_eq_abs, abs_mul]
      refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun f => ?_))
      rw [Real.norm_eq_abs, abs_mul]
    calc (K.act A e) ^ 2 = |K.act A e| ^ 2 := (sq_abs _).symm
      _ ≤ (∑' f, |K e f| * |A f|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑' f, |K e f|) * ∑' f, |K e f| * A f ^ 2 := (hcs e).2
      _ ≤ S * ∑' f, |K e f| * A f ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow e).2 (tsum_nonneg fun f => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  -- the sum over `e`, in `ℝ≥0∞`
  have hE : ∑' e, ENNReal.ofReal ((K.act A e) ^ 2) ≤ ENNReal.ofReal (S ^ 2 * l2sq A) := by
    calc ∑' e, ENNReal.ofReal ((K.act A e) ^ 2)
        ≤ ∑' e, ENNReal.ofReal S * ∑' f, ‖K e f‖ₑ * ENNReal.ofReal (A f ^ 2) := by
          refine ENNReal.tsum_le_tsum fun e => (ENNReal.ofReal_le_ofReal (hpt e)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul h.pos.le, ENNReal.ofReal_tsum_of_nonneg
            (fun f => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hsab e)]
          congr 1
          exact tsum_congr fun f => by
            rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      _ = ENNReal.ofReal S * ∑' f, (∑' e, ‖K e f‖ₑ) * ENNReal.ofReal (A f ^ 2) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
          simp only [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal S * ∑' f, ENNReal.ofReal S * ENNReal.ofReal (A f ^ 2) := by
          gcongr with f; exact h.col f
      _ = ENNReal.ofReal (S ^ 2 * l2sq A) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, l2sq, ENNReal.ofReal_mul (sq_nonneg S),
            ENNReal.ofReal_tsum_of_nonneg (fun f => sq_nonneg _) hA, sq, ENNReal.ofReal_mul h.pos.le]
  have hne : ∑' e, ENNReal.ofReal ((K.act A e) ^ 2) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hm : Memℓ2 (K.act A) := by
    show Summable fun e => (K.act A e) ^ 2
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using this
  refine ⟨hsum, hm, ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg S) (tsum_nonneg fun f => sq_nonneg (A f)))).mp ?_
  rw [show l2sq (K.act A) = ∑' e, (K.act A e) ^ 2 from rfl,
    ENNReal.ofReal_tsum_of_nonneg (fun e => sq_nonneg _) hm]
  exact hE

/-- **The Schur bound**: `‖K‖ ≤ S` on the square summable fields. -/
theorem SchurK.opNorm_le (h : SchurK K S) : K.opNormL2 ≤ ENNReal.ofReal S := by
  unfold Kern.opNormL2
  refine iSup₂_le fun A hA => ?_
  obtain ⟨h1, h2, h3⟩ := h.act_l2 hA.1
  rw [if_pos ⟨h1, h2⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_left h.pos.le]
  have : S ^ 2 * l2sq A ≤ S ^ 2 := by
    have := hA.2; nlinarith [sq_nonneg S]
  linarith

/-! ## The finite sections -/

/-- Positivity of the finite sections: `Σ_{e,f ∈ s} v_e K(e,f) v_f ≥ 0`. -/
theorem inClass_psd (h : InClass c ν K) (hc : 0 < c) (s : Finset (Link ℤ)) (v : Link ℤ → ℝ) :
    0 ≤ ∑ e ∈ s, ∑ f ∈ s, v e * K e f * v f := by
  classical
  let A : Link ℤ →₀ ℝ := Finsupp.onFinset s (fun e => if e ∈ s then v e else 0)
    (fun e he => by by_contra h'; exact he (if_neg h'))
  have hA : ∀ e, A e = if e ∈ s then v e else 0 := fun e => rfl
  have hq := (h.quad_bounds A).1
  have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ K.quad A := le_trans (mul_nonneg hc.le hcs) hq
  have hsub : A.support ⊆ s := fun e he => by
    by_contra h'; exact (Finsupp.mem_support_iff.mp he) (by rw [hA, if_neg h'])
  have : K.quad A = ∑ e ∈ s, ∑ f ∈ s, v e * K e f * v f := by
    unfold Kern.quad
    rw [Finset.sum_subset hsub fun e _ he => by
      rw [Finsupp.notMem_support_iff.mp he]; simp]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_subset hsub fun f _ hf => by rw [Finsupp.notMem_support_iff.mp hf]; simp]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hA, hA, if_pos he, if_pos hf]
  rw [← this]; exact hq0

/-- The finite sections are bounded by the operator norm: `Σ_{e∈s} (Σ_{f∈s} K(e,f) v_f)² ≤ ‖K‖² Σ_{e∈s} v_e²`. -/
theorem sec_bound_of_opNorm (hK : K.opNormL2 ≠ ⊤) (s : Finset (Link ℤ)) (v : Link ℤ → ℝ) :
    ∑ e ∈ s, (∑ f ∈ s, K e f * v f) ^ 2 ≤ K.opNormL2.toReal ^ 2 * ∑ e ∈ s, v e ^ 2 := by
  classical
  set Q := ∑ e ∈ s, v e ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hQ0.eq_or_lt with hQz | hQp
  · have hz : ∀ f ∈ s, v f = 0 := fun f hf => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hQz.symm f hf
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
    have : ∀ e, ∑ f ∈ s, K e f * v f = 0 := fun e =>
      Finset.sum_eq_zero fun f hf => by rw [hz f hf, mul_zero]
    rw [Finset.sum_eq_zero (fun e _ => by rw [this e]; ring)]
    exact mul_nonneg (sq_nonneg _) hQ0
  set t := (Real.sqrt Q)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hQp)
  let A : Field ℤ ℝ := fun f => if f ∈ s then t * v f else 0
  have hAs : ∀ f, f ∉ s → A f = 0 := fun f hf => if_neg hf
  have hm : Memℓ2 A := by
    unfold Memℓ2; exact summable_of_ne_finset_zero (s := s) fun f hf => by rw [hAs f hf]; ring
  have hl2 : l2sq A = t ^ 2 * Q := by
    unfold l2sq
    rw [tsum_eq_sum (s := s) fun f hf => by rw [hAs f hf]; ring, hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f hf => by simp only [A, if_pos hf]; ring
  have htQ : t ^ 2 * Q = 1 := by
    rw [inv_pow, Real.sq_sqrt hQ0, inv_mul_cancel₀ hQp.ne']
  have hle := le_iSup₂ (f := fun (A : Field ℤ ℝ) (_ : Memℓ2 A ∧ l2sq A ≤ 1) =>
    haveI := Classical.propDecidable
    if (∀ e, Summable fun f => K e f * A f) ∧ Memℓ2 (K.act A) then
      ENNReal.ofReal (Real.sqrt (l2sq (K.act A))) else ⊤) A ⟨hm, by rw [hl2, htQ]⟩
  have hcond : (∀ e, Summable fun f => K e f * A f) ∧ Memℓ2 (K.act A) := by
    by_contra hn
    simp only [if_neg hn] at hle
    exact hK (top_le_iff.mp (hle.trans (le_of_eq rfl)))
  simp only [if_pos hcond] at hle
  have hle' : Real.sqrt (l2sq (K.act A)) ≤ K.opNormL2.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hK).mp hle
  have hKA : ∀ e, K.act A e = t * ∑ f ∈ s, K e f * v f := fun e => by
    simp only [Kern.act, smul_eq_mul]
    rw [tsum_eq_sum (s := s) fun f hf => by rw [hAs f hf, mul_zero], Finset.mul_sum]
    exact Finset.sum_congr rfl fun f hf => by simp only [A, if_pos hf]; ring
  have h1 : ∑ e ∈ s, (K.act A e) ^ 2 ≤ l2sq (K.act A) :=
    hcond.2.sum_le_tsum s fun _ _ => sq_nonneg _
  have h2 : l2sq (K.act A) ≤ K.opNormL2.toReal ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle' 2
    rwa [Real.sq_sqrt (show 0 ≤ l2sq (K.act A) from tsum_nonneg fun _ => sq_nonneg _)] at this
  simp only [hKA, mul_pow] at h1
  rw [← Finset.mul_sum] at h1
  have h3 : t ^ 2 * ∑ e ∈ s, (∑ f ∈ s, K e f * v f) ^ 2 ≤ t ^ 2 * (K.opNormL2.toReal ^ 2 * Q) := by
    calc _ ≤ K.opNormL2.toReal ^ 2 := h1.trans h2
      _ = t ^ 2 * (K.opNormL2.toReal ^ 2 * Q) := by rw [mul_left_comm, htQ, mul_one]
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- A form of the class has `‖K‖ > 0` on `ℓ²` (13:162: `λ_* > 0`). -/
theorem inClass_opNorm_pos (h : InClass c ν K) (hc : 0 < c) : 0 < K.opNormL2 := by
  classical
  -- `K(e,e) = ⟨1_e, K 1_e⟩ ≥ c ‖curl 1_e‖² > 0` for `e = (0, 0)`
  set e : Link ℤ := (0, 0)
  let q : Plaq ℤ := (0, ⟨(0, 1), by decide⟩)
  have hcurl : curl (unitField e) q = 1 := by
    have h1 : unitField e (q.1, q.2.1.1) = 1 := by simp [unitField_apply, q, e]
    have h2 : unitField e (q.1 + unit q.2.1.1, q.2.1.2) = 0 := by simp [unitField_apply, q, e]
    have h3 : unitField e (q.1 + unit q.2.1.2, q.2.1.1) = 0 := by
      rw [unitField_apply, if_neg]
      intro hh
      have := congrFun (congrArg Prod.fst hh) 1
      simp [q, e, unit] at this
    have h4 : unitField e (q.1, q.2.1.2) = 0 := by simp [unitField_apply, q, e]
    simp only [curl, h1, h2, h3, h4]; ring
  have hmem : q ∈ plaqAround {e} := by
    by_contra hn; have := curl_unitField_eq_zero hn; rw [hcurl] at this; exact one_ne_zero this
  let A : Link ℤ →₀ ℝ := Finsupp.single e 1
  have hAf : (⇑A : Field ℤ ℝ) = unitField e := by
    funext x; rw [unitField_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hsupp : A.support = {e} := Finsupp.support_single _ one_ne_zero
  have hcs : 0 < curlSq A := by
    unfold curlSq
    rw [hsupp, hAf]
    exact lt_of_lt_of_le (by rw [hcurl]; norm_num) (Finset.single_le_sum (f := fun p => curl (unitField e) p ^ 2)
      (fun _ _ => sq_nonneg _) hmem)
  have hquad : K.quad A = K e e := by
    unfold Kern.quad; rw [hsupp]; simp [A]
  have hKee : 0 < K e e := by
    rw [← hquad]; exact lt_of_lt_of_le (mul_pos hc hcs) (h.quad_bounds A).1
  -- the test field `1_e`
  let B : Field ℤ ℝ := unitField e
  have hBs : ∀ f, f ≠ e → B f = 0 := fun f hf => by simp [B, unitField_apply, hf]
  have hm : Memℓ2 B := by
    unfold Memℓ2
    exact summable_of_ne_finset_zero (s := {e}) fun f hf => by
      rw [hBs f (Finset.notMem_singleton.mp hf)]; ring
  have hl2 : l2sq B = 1 := by
    unfold l2sq
    rw [tsum_eq_single e fun f hf => by rw [hBs f hf]; ring]
    simp [B, unitField_apply]
  have hle := le_iSup₂ (f := fun (A : Field ℤ ℝ) (_ : Memℓ2 A ∧ l2sq A ≤ 1) =>
    haveI := Classical.propDecidable
    if (∀ e, Summable fun f => K e f * A f) ∧ Memℓ2 (K.act A) then
      ENNReal.ofReal (Real.sqrt (l2sq (K.act A))) else ⊤) B ⟨hm, hl2.le⟩
  refine lt_of_lt_of_le ?_ (hle.trans (le_of_eq rfl))
  split_ifs with hcond
  · refine ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ?_)
    have hKB : K.act B e = K e e := by
      simp only [Kern.act, smul_eq_mul]
      rw [tsum_eq_single e fun f hf => by rw [hBs f hf, mul_zero]]
      simp [B, unitField_apply]
    have := hcond.2.le_tsum e fun _ _ => sq_nonneg _
    unfold l2sq
    rw [hKB] at this
    exact lt_of_lt_of_le (by positivity) this
  · exact ENNReal.zero_lt_top

end YMFlow.M456.Proofs.Filters
