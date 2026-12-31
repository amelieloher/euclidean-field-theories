module

public import YMFlow.M3.Proofs.Kernels.ClInf
public import YMFlow.Lib.Resolvent.PK1

/-!
# l.kernels, helper: members of the classes at infinity

Linear maps (`S^{1,0}`), `|x|²` (`S^{2,0}`), inverses (as `IsSy.inv`), `|x|⁻²` (`S^{-2,0}`), `log|x|²` (`S^{0,1}`, from
its derivative `|x|⁻²D|x|²`) and the Gaussian `e^{-|x|²/4}` (`S^{s,0}` for every `s`, by induction on the order with
`D e^{-|x|²/4} = -¼e^{-|x|²/4}D|x|²`).
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma IsCl.sum {κ : Type*} (t : Finset κ) {s : ℝ} {m : ℕ} {f : κ → (Dir → ℝ) → F}
    (h : ∀ i ∈ t, IsCl s m (f i)) : IsCl s m fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isCl_zero (F := F) s m
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A continuous linear map is in `S^{1,0}`. -/
lemma isCl_clm (L : (Dir → ℝ) →L[ℝ] F) : IsCl 1 0 fun x => L x := by
  refine ⟨L.contDiff.contDiffOn, fun q => ⟨‖L‖ * 4, fun x hx => ?_⟩⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rw [iteratedFDerivWithin_Uo q (mem_Uo hx)]
  rcases q with _ | _ | q
  · rw [norm_iteratedFDeriv_zero]
    simp only [wt, CharP.cast_eq_zero, sub_zero, Real.rpow_one, pow_zero, mul_one]
    nlinarith [L.le_opNorm x, norm_nonneg L]
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    norm_num [wt]
    nlinarith [norm_nonneg L]
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => L x) = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (wt_nonneg _ _ _)

lemma isCl_coord (i : Dir) : IsCl 1 0 fun x : Dir → ℝ => x i :=
  isCl_clm (ContinuousLinearMap.proj i)

end Space

/-- `|x|² ∈ S^{2,0}`. -/
lemma isCl_esq : IsCl 2 0 fun x => esq x := by
  have h : ∀ i : Dir, IsCl 2 0 fun x : Dir → ℝ => x i * x i := fun i => by
    have := (isCl_coord i).mul (isCl_coord i)
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this
  refine (IsCl.sum Finset.univ fun i _ => h i).congr fun x _ => ?_
  simp [esq, sq]

lemma esq_pos_of_Uo {x : Dir → ℝ} (hx : x ∈ Uo) : 0 < esq x :=
  lt_of_lt_of_le (pow_pos (pos_of_Uo hx) 2) (Lib.Resolvent.sq_norm_le_esq x)

section Alg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma contDiffOn_inverse_Uo {f : (Dir → ℝ) → A} (hf : ContDiffOn ℝ ∞ f Uo) (hu : ∀ x ∈ Uo, IsUnit (f x)) :
    ContDiffOn ℝ ∞ (fun x => Ring.inverse (f x)) Uo := fun x hx => by
  have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) (hu x hx).unit
  rw [IsUnit.unit_spec] at h
  exact h.comp_contDiffWithinAt x (hf x hx)

lemma fderivWithin_inverse_Uo {f : (Dir → ℝ) → A} (hf : ContDiffOn ℝ ∞ f Uo) (hu : ∀ x ∈ Uo, IsUnit (f x))
    {x : Dir → ℝ} (hx : x ∈ Uo) :
    fderivWithin ℝ (fun x => Ring.inverse (f x)) Uo x =
      -(bL A (Ring.inverse (f x)) (bR A (fderivWithin ℝ f Uo x) (Ring.inverse (f x)))) := by
  rw [fderivWithin_of_isOpen isOpen_Uo hx, fderivWithin_of_isOpen isOpen_Uo hx]
  have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.differentiableOn (by simp) x hx).differentiableAt (isOpen_Uo.mem_nhds hx)).hasFDerivAt
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu x hx).unit
  rw [IsUnit.unit_spec] at hinv
  have := hinv.comp x hfd
  rw [show (fun x => Ring.inverse (f x)) = Ring.inverse ∘ f from rfl, this.fderiv, bL_bR_apply]
  have e : (((hu x hx).unit⁻¹ : Aˣ) : A) = Ring.inverse (f x) := by
    rw [← Ring.inverse_unit, IsUnit.unit_spec]
  rw [e, ContinuousLinearMap.neg_comp]

/-- **Inverses** in the classes at infinity (no logarithms). -/
theorem IsCl.inv {a : ℝ} {f : (Dir → ℝ) → A} (hf : IsCl a 0 f) (hu : ∀ x ∈ Uo, IsUnit (f x))
    (hb : ∃ C0 : ℝ, ∀ x, 1 / 4 ≤ ‖x‖ → ‖Ring.inverse (f x)‖ ≤ C0 * ‖x‖ ^ (-a)) :
    IsCl (-a) 0 fun x => Ring.inverse (f x) := by
  have hg := contDiffOn_inverse_Uo hf.1 hu
  have hdf : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f Uo x) Uo := hf.1.fderivWithin uniqueDiffOn_Uo (by simp)
  have hdfb := hf.fderiv
  suffices h : ∀ n, ∀ q ≤ n, ClB (-a) 0 (fun x => Ring.inverse (f x)) q from ⟨hg, fun q => h q q le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro q hq
    obtain rfl : q = 0 := by omega
    obtain ⟨C0, hC0⟩ := hb
    exact ⟨C0, fun x hx => by simpa [wt] using hC0 x hx⟩
  | succ n ih =>
    intro q hq
    rcases Nat.lt_or_ge q (n + 1) with h | h
    · exact ih q (by omega)
    obtain rfl : q = n + 1 := by omega
    have h1 := clB_bilin hdf hg (bR A) (a := a - 1) (b := -a) (m := 0) (m' := 0) (n := n) (fun q _ => hdfb.2 q) ih
    have hR : ContDiffOn ℝ ∞ (fun x => bR A (fderivWithin ℝ f Uo x) (Ring.inverse (f x))) Uo :=
      (bR A).isBoundedBilinearMap.contDiff.comp_contDiffOn (hdf.prodMk hg)
    have h2 := clB_bilin hg hR (bL A) (a := -a) (b := a - 1 + -a) (m := 0) (m' := 0 + 0) (n := n) ih h1
    obtain ⟨C, hC⟩ := h2 n le_rfl
    refine ⟨C, fun x hx => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Uo (mem_Uo hx)]
    rw [iteratedFDerivWithin_congr (fun x hx => fderivWithin_inverse_Uo hf.1 hu hx) (mem_Uo hx),
      show (fun x => -(bL A (Ring.inverse (f x)) (bR A (fderivWithin ℝ f Uo x) (Ring.inverse (f x))))) =
        -(fun x => bL A (Ring.inverse (f x)) (bR A (fderivWithin ℝ f Uo x) (Ring.inverse (f x)))) from rfl,
      iteratedFDerivWithin_neg_apply uniqueDiffOn_Uo (mem_Uo hx), norm_neg]
    refine (hC x hx).trans (le_of_eq ?_)
    congr 2; push_cast; ring

end Alg

/-- `|x|⁻² ∈ S^{-2,0}`. -/
lemma isCl_inv_esq : IsCl (-2) 0 fun x => (esq x)⁻¹ := by
  refine (isCl_esq.inv (fun x hx => (esq_pos_of_Uo hx).ne'.isUnit) ⟨1, fun x hx => ?_⟩).congr fun x _ => ?_
  · have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
    rw [Ring.inverse_eq_inv', Real.norm_eq_abs, abs_inv, abs_of_pos (esq_pos_of_Uo (mem_Uo hx)), one_mul,
      Real.rpow_neg hx0.le, Real.rpow_two]
    exact inv_anti₀ (pow_pos hx0 2) (Lib.Resolvent.sq_norm_le_esq x)
  · simp [Ring.inverse_eq_inv']

lemma differentiableAt_of_Uo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {m : ℕ}
    {f : (Dir → ℝ) → F} (hf : IsCl s m f) {x : Dir → ℝ} (hx : x ∈ Uo) : DifferentiableAt ℝ f x :=
  (hf.1.differentiableOn (by simp) x hx).differentiableAt (isOpen_Uo.mem_nhds hx)

lemma abs_log_esq_le {x : Dir → ℝ} (hx : 1 / 4 ≤ ‖x‖) : |Real.log (esq x)| ≤ 4 * Lg x := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have he := Lib.Resolvent.sq_norm_le_esq x
  have he' := Lib.Poly.esq_le x
  have hep : 0 < esq x := lt_of_lt_of_le (pow_pos hx0 2) he
  have hL := log_two_le_Lg x
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt 1 (esq x) with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have : Real.log (esq x) ≤ Real.log ((2 + ‖x‖) ^ 2 * 4) :=
      Real.log_le_log hep (by nlinarith [norm_nonneg x])
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    unfold Lg at hL ⊢
    push_cast at this
    linarith
  · rw [abs_of_neg (Real.log_neg hep h1)]
    have : Real.log (1 / 16) ≤ Real.log (esq x) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    rw [show (1 / 16 : ℝ) = (2 ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith

/-- `log|x|² ∈ S^{0,1}`. -/
lemma isCl_log_esq : IsCl 0 1 fun x => Real.log (esq x) := by
  have hd : IsCl (-1) 0 fun x => (esq x)⁻¹ • fderivWithin ℝ (fun x => esq x) Uo x := by
    have := isCl_inv_esq.smul isCl_esq.fderiv
    rw [show (-2 : ℝ) + (2 - 1) = -1 by norm_num] at this
    exact this
  have hd2 : IsCl (0 - 1) 1 fun x => fderivWithin ℝ (fun x => Real.log (esq x)) Uo x := by
    rw [show (0 : ℝ) - 1 = -1 by norm_num]
    refine (hd.mono le_rfl (Nat.zero_le 1)).congr fun x hx => ?_
    have hd' := (differentiableAt_of_Uo isCl_esq hx).hasFDerivAt.log (esq_pos_of_Uo hx).ne'
    simp only
    rw [fderivWithin_of_isOpen isOpen_Uo hx, fderivWithin_of_isOpen isOpen_Uo hx, hd'.fderiv]
  refine IsCl.of_fderiv ?_ ⟨4, fun x hx => ?_⟩ hd2
  · exact isCl_esq.1.log fun x hx => (esq_pos_of_Uo hx).ne'
  · rw [Real.norm_eq_abs]
    simpa [wt] using abs_log_esq_le hx

/-! ## The Gaussian -/

/-- `g(x) = e^{-|x|²/4}`. -/
def gau (x : Dir → ℝ) : ℝ := Real.exp (-(esq x / 4))

lemma exp_neg_le_pow (M : ℕ) {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ M.factorial * t ^ (-(M : ℝ)) := by
  have h := Real.pow_div_factorial_le_exp (x := t) ht.le M
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, Real.exp_neg]
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have hp : 0 < t ^ M := pow_pos ht M
  rw [div_le_iff₀ hf] at h
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  calc (Real.exp t)⁻¹ * t ^ M ≤ (Real.exp t)⁻¹ * (Real.exp t * M.factorial) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = M.factorial := by field_simp

lemma gau_le (M : ℕ) {x : Dir → ℝ} (hx : 1 / 4 ≤ ‖x‖) :
    gau x ≤ (M.factorial * 4 ^ M * Real.exp (1 / 16)) * ‖x‖ ^ (-(M : ℝ)) := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have he := Lib.Resolvent.sq_norm_le_esq x
  have h1 : gau x ≤ Real.exp (1 / 16) * Real.exp (-(‖x‖ / 4)) := by
    rw [gau, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
  have h2 := exp_neg_le_pow M (show 0 < ‖x‖ / 4 by positivity)
  have e : (‖x‖ / 4) ^ (-(M : ℝ)) = ‖x‖ ^ (-(M : ℝ)) * 4 ^ M := by
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast,
      div_inv_eq_mul]
  rw [e] at h2
  calc gau x ≤ Real.exp (1 / 16) * (M.factorial * (‖x‖ ^ (-(M : ℝ)) * 4 ^ M)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    _ = _ := by ring

lemma hasFDerivAt_gau (x : Dir → ℝ) (hx : x ∈ Uo) :
    HasFDerivAt gau (gau x • (-(1 / 4 : ℝ)) • fderiv ℝ (fun x => esq x) x) x := by
  have h := (((differentiableAt_of_Uo isCl_esq hx).hasFDerivAt).const_mul (1 / 4 : ℝ)).neg.exp
  have e : gau = fun y => Real.exp (-((1 / 4 : ℝ) * esq y)) := by
    funext y; simp only [gau]; ring_nf
  have h' : HasFDerivAt (fun y => Real.exp (-((1 / 4 : ℝ) * esq y)))
      (Real.exp (-((1 / 4 : ℝ) * esq x)) • -((1 / 4 : ℝ) • fderiv ℝ (fun x => esq x) x)) x := h
  rw [e]
  refine h'.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Gaussian** is in every class. -/
lemma isCl_gau (s : ℝ) : IsCl s 0 gau := by
  have hc : ContDiffOn ℝ ∞ gau Uo := ((isCl_esq.1.div_const 4).neg).exp
  have hdE : ContDiffOn ℝ ∞ (fun x => (-(1 / 4 : ℝ)) • fderivWithin ℝ (fun x => esq x) Uo x) Uo :=
    (isCl_esq.1.fderivWithin uniqueDiffOn_Uo (by simp)).const_smul _
  have hdEb : IsCl 1 0 fun x => (-(1 / 4 : ℝ)) • fderivWithin ℝ (fun x => esq x) Uo x := by
    have := isCl_esq.fderiv.const_smul (-(1 / 4 : ℝ))
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at this
  suffices h : ∀ n, ∀ s : ℝ, ∀ q ≤ n, ClB s 0 gau q from ⟨hc, fun q => h q s q le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro s q hq
    obtain rfl : q = 0 := by omega
    obtain ⟨M, hM⟩ : ∃ M : ℕ, -s ≤ M := exists_nat_ge (-s)
    refine ⟨M.factorial * 4 ^ M * Real.exp (1 / 16) * (4 : ℝ) ^ (s - -(M : ℝ)), fun x hx => ?_⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_pos (show 0 < gau x from Real.exp_pos _)]
    have h1 := gau_le M hx
    have h2 := wt_mono_s hx (show -(M : ℝ) ≤ s by linarith) 0
    simp only [wt, pow_zero, mul_one, CharP.cast_eq_zero, sub_zero] at h2 ⊢
    calc gau x ≤ (M.factorial * 4 ^ M * Real.exp (1 / 16)) * ‖x‖ ^ (-(M : ℝ)) := h1
      _ ≤ (M.factorial * 4 ^ M * Real.exp (1 / 16)) * ((4 : ℝ) ^ (s - -(M : ℝ)) * ‖x‖ ^ s) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  | succ n ih =>
    intro s q hq
    rcases Nat.lt_or_ge q (n + 1) with h | h
    · exact ih s q (by omega)
    obtain rfl : q = n + 1 := by omega
    have h1 := clB_bilin hc hdE (ContinuousLinearMap.lsmul ℝ ℝ) (a := s - 2) (b := 1) (m := 0) (m' := 0)
      (n := n) (ih (s - 2)) (fun q _ => hdEb.2 q)
    obtain ⟨C, hC⟩ := h1 n le_rfl
    refine ⟨C, fun x hx => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Uo (mem_Uo hx)]
    have e : EqOn (fderivWithin ℝ gau Uo)
        (fun x => (ContinuousLinearMap.lsmul ℝ ℝ) (gau x) ((-(1 / 4 : ℝ)) • fderivWithin ℝ (fun x => esq x) Uo x))
        Uo := fun y hy => by
      beta_reduce
      rw [fderivWithin_of_isOpen isOpen_Uo hy, (hasFDerivAt_gau y hy).fderiv,
        fderivWithin_of_isOpen isOpen_Uo hy, ContinuousLinearMap.lsmul_apply]
    rw [iteratedFDerivWithin_congr e (mem_Uo hx)]
    refine (hC x hx).trans (le_of_eq ?_)
    congr 2; push_cast; ring

end YMFlow.M3.Proofs.Kernels
