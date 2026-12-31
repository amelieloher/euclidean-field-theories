module

public import YMFlow.M3.Proofs.Kernels.PadSym
public import YMFlow.M3.Proofs.Kernels.FTH3

/-!
# l.kernels, helper: the lattice extensions near and far from `k = 0`

* `near_ext`: for `f ∈ S^{-2n}` (`n ≤ 2`) the extension of `χ̃f` is a function of `S^{2n-4,1}` plus a polynomial
  (x.extension);
* `ann_ext`: the extension of a smooth symbol supported in an annulus is a polynomial plus a rapidly decaying
  function;
* `far_ext`: the extension of `(1-χ̃)σ`, `σ` an entry of a quasi-periodic symbol, is on the coset a polynomial plus
  a rapidly decaying function.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {χ : ℝ → ℝ}

lemma one_le_enorm4_of_notMem_Box {k : Dir → ℝ} (hk : k ∉ Box) : 1 ≤ enorm4 k := by
  have h1 : Real.pi < ‖k‖ := by rw [mem_Box] at hk; linarith
  have h2 : ‖k‖ ≤ enorm4 k := Real.le_sqrt_of_sq_le (Lib.Resolvent.sq_norm_le_esq k)
  linarith [Real.pi_gt_three]

lemma isSy_chiTC (hχ : IsCutoff χ) : IsSy 0 fun k => (chiT χ k : ℂ) := (isSy_chiT hχ).clm ofRealCLM

/-- **Near `0`**. -/
lemma near_ext (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) {n : ℕ} (hn : n ≤ 2) {f : (Dir → ℝ) → ℂ}
    (hf : IsSy (-(2 * n : ℝ)) f) : ∃ F, ContDiff ℝ ∞ F ∧ IsCl (2 * n - 4) 1 F ∧
      EqP univ (ext χ 3 fun k => (chiT χ k : ℂ) * f k) F := by
  set g : (Dir → ℝ) → ℂ := fun k => (chiT χ k : ℂ) * f k
  have hg : IsSy (-((2 * n : ℕ) : ℝ)) g := ((isSy_chiTC hχ).mul hf).cast (by push_cast; ring)
  have hz : ∀ k, 1 ≤ enorm4 k → g k = 0 := fun k hk => by
    show (chiT χ k : ℂ) * f k = 0
    rw [chiT_eq_zero hχ hk]; simp
  obtain ⟨h1, h2, h3⟩ := ext_app hE hχ (a := 2 * n) (by omega) hg hz
  refine ⟨fun x => ((2 * Real.pi) ^ 4 : ℝ) • M3.Extension.fourierExt χ (2 * n) g x, h2.const_smul _,
    (h3.const_smul _).mono (by push_cast; linarith) le_rfl, ?_⟩
  have hbd : SymBd (-(2 * n : ℤ)) g := by
    refine IsSy.symBd (hg.cast ?_)
    push_cast; ring
  have hm : (0 : ℤ) < -(2 * n : ℤ) + ((2 * n - 3 : ℕ) : ℤ) + 4 := by omega
  refine (eqP_ext_mono hχ hbd (n := 3) (n' := 2 * n - 3) (by push_cast; omega) hm).trans (EqP.of_eq fun d _ => ?_)
  rw [M3.Extension.fourierExt, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, ext,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by rw [hz k (one_le_enorm4_of_notMem_Box hk), zero_mul])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  show g k * bk χ (2 * n - 3) k d = M3.Extension.extIntegrand χ (2 * n) g d k
  rw [Lib.Taylor.extIntegrand_eq, smul_eq_mul, mul_comm]
  congr 1
  unfold bk Lib.Taylor.br Lib.Taylor.nT
  congr 3
  omega

/-! ## Symbols away from `0` -/

lemma symBd_of_small {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om) (h0 : ∀ k, ‖k‖ < 1 / 4 → σ k = 0) (a : ℤ) :
    SymBd a σ := by
  refine ⟨hσ, ?_⟩
  have hK : IsCompact {k : Dir → ℝ | 1 / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 1} := by
    have : {k : Dir → ℝ | 1 / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 1} = closedBall 0 1 ∩ {k | 1 / 4 ≤ ‖k‖} := by
      ext k; simp [and_comm]
    rw [this]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : {k : Dir → ℝ | 1 / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 1} ⊆ Om := fun k hk =>
    ⟨fun h => by rw [h] at hk; norm_num at hk, lt_of_le_of_lt hk.2 (by norm_num)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hσ.mono hsub)
  refine ⟨max C 0 * 4 ^ |(a : ℝ)|, fun k hk hk1 => ?_⟩
  rcases lt_or_ge ‖k‖ (1 / 4) with h | h
  · rw [h0 k h, norm_zero]; positivity
  · have h1 := rpow_ge_quarter h hk1 (a : ℝ)
    calc ‖σ k‖ ≤ max C 0 * 1 := by rw [mul_one]; exact (hC k ⟨h, hk1⟩).trans (le_max_left _ _)
      _ = max C 0 * 4 ^ |(a : ℝ)| * (4 : ℝ) ^ (-|(a : ℝ)|) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := by gcongr

/-- Away from `0` the extension is the plain transform modulo polynomials. -/
lemma ext_eq_latT (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om) (h0 : ∀ k, ‖k‖ < 1 / 4 → σ k = 0)
    (n : ℕ) (L : Set (Dir → ℝ)) : EqP L (ext χ n σ) (latT σ) := by
  refine (eqP_ext_mono hχ (symBd_of_small hσ h0 0) (n := n) (n' := 0) (by omega) (by norm_num)).trans
    (EqP.of_eq fun d _ => ?_)
  unfold ext latT
  simp only [bk_zero]

/-- A smooth function with compact support is rapidly decaying. -/
lemma rapid_of_compact {φ : (Dir → ℝ) → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : Rapid φ := by
  refine ⟨h, fun p q => ?_⟩
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_norm.pow p).mul (h.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  · exact (hc.iteratedFDeriv q).norm.mul_left

/-- **An annulus.** -/
lemma ann_ext (hχ : IsCutoff χ) {φ : (Dir → ℝ) → ℂ} (h : ContDiff ℝ ∞ φ) (h0 : ∀ k, ‖k‖ < 1 / 4 → φ k = 0)
    (h1 : ∀ k, Real.pi < ‖k‖ → φ k = 0) (n : ℕ) (L : Set (Dir → ℝ)) :
    ∃ F, ContDiff ℝ ∞ F ∧ (∀ s, IsCl s 0 F) ∧ EqP L (ext χ n φ) F := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 Real.pi) fun k hk => by
    refine h1 k ?_
    rw [mem_closedBall_zero_iff, not_le] at hk; exact hk
  have hR := rapid_of_compact h hc
  refine ⟨ftC φ, hR.contDiff_ftC, hR.isCl, (ext_eq_latT hχ h.continuous.continuousOn h0 n L).trans
    (EqP.of_eq fun d _ => ?_)⟩
  rw [latT, setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by
    rw [h1 k (by rw [mem_Box, not_le] at hk; exact hk), zero_mul]), ftC]
  simp only [mul_comm]

/-- Extension by zero of a symbol smooth on `Om`, cut off away from `0` and from the boundary. -/
lemma contDiff_cut {σ η : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om) (hη : ContDiff ℝ ∞ η)
    (h0 : ∀ k, ‖k‖ < 1 / 4 → η k = 0) (h1 : ∀ k, 3 < ‖k‖ → η k = 0) : ContDiff ℝ ∞ fun k => η k * σ k := by
  rw [contDiff_iff_contDiffAt]
  intro k
  rcases lt_or_ge ‖k‖ (1 / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with k' hk'
    rw [h0 k' hk', zero_mul]
  rcases lt_or_ge 3 ‖k‖ with h' | h'
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h'] with k' hk'
    rw [h1 k' hk', zero_mul]
  · have hk : k ∈ Om := ⟨fun e => by rw [e] at h; norm_num at h, by linarith⟩
    exact hη.contDiffAt.mul (hσ.contDiffAt (isOpen_Om.mem_nhds hk))

/-- The second cutoff `χ(|k|²)`: one for `|k| ≤ 1`, zero for `|k| ≥ 2`. -/
def chi1 (χ : ℝ → ℝ) (k : Dir → ℝ) : ℝ := χ (esq k)

lemma contDiff_chi1 (hχ : IsCutoff χ) : ContDiff ℝ ∞ (chi1 χ) := hχ.1.comp contDiff_esq

lemma chi1_eq_zero (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : 2 ≤ ‖k‖) : chi1 χ k = 0 :=
  hχ.2.2.2 _ (by nlinarith [Lib.Resolvent.sq_norm_le_esq k])

lemma chi1_eq_one (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : esq k ≤ 1) : chi1 χ k = 1 :=
  hχ.2.2.1 _ (Lib.Misc.esq_nonneg k) hk

lemma pd_iter_congr {σ τ : (Dir → ℝ) → ℂ} {U : Set (Dir → ℝ)} (hU : IsOpen U) (h : EqOn σ τ U) (b : Dir) (j : ℕ) :
    EqOn ((pd b)^[j] σ) ((pd b)^[j] τ) U := by
  induction j generalizing σ τ with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ, Function.comp]
    refine ih fun k hk => ?_
    simp only [pd]
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hk) h).fderiv_eq]

lemma pd_iter_shift {σ : (Dir → ℝ) → ℂ} {v : Dir → ℝ} {ζ : ℂ} (h : ∀ k, σ (k + v) = ζ * σ k) (b : Dir) (j : ℕ) :
    ∀ k, (pd b)^[j] σ (k + v) = ζ * (pd b)^[j] σ k := by
  induction j generalizing σ with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ, Function.comp]
    exact ih (pd_shift h b)

/-- **Far from `0`**: the rapidly decaying part on a coset. -/
lemma far_ext (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om) (o o' : Option Dir)
    (hq : ∀ b k, σ (k + Pi.single b (2 * Real.pi)) = sgO b o * sgO b o' * σ k) (n : ℕ) :
    ∃ F, ContDiff ℝ ∞ F ∧ (∀ s, IsCl s 0 F) ∧
      EqP (cosU o o') (ext χ n fun k => (1 - (chiT χ k : ℂ)) * σ k) F := by
  have hc1 : ContDiff ℝ ∞ fun k => (chi1 χ k : ℂ) := ofRealCLM.contDiff.comp (contDiff_chi1 hχ)
  have hc0 : ContDiff ℝ ∞ fun k => (chiT χ k : ℂ) := ofRealCLM.contDiff.comp (contDiff_chiT hχ)
  have e14 : ∀ k : Dir → ℝ, ‖k‖ < 1 / 4 → esq k ≤ 1 / 4 := fun k hk => by
    have := Lib.Poly.esq_le k; nlinarith [norm_nonneg k]
  -- the annulus
  set η : (Dir → ℝ) → ℂ := fun k => (chi1 χ k : ℂ) - (chiT χ k : ℂ)
  have hη0 : ∀ k, ‖k‖ < 1 / 4 → η k = 0 := fun k hk => by
    show (chi1 χ k : ℂ) - (chiT χ k : ℂ) = 0
    rw [chi1_eq_one hχ (by linarith [e14 k hk]), chiT_eq_one hχ hk.le, sub_self]
  have hη1 : ∀ k, 2 ≤ ‖k‖ → η k = 0 := fun k hk => by
    show (chi1 χ k : ℂ) - (chiT χ k : ℂ) = 0
    have : 1 ≤ enorm4 k := by
      have h2 : ‖k‖ ≤ enorm4 k := Real.le_sqrt_of_sq_le (Lib.Resolvent.sq_norm_le_esq k)
      linarith
    rw [chi1_eq_zero hχ hk, chiT_eq_zero hχ this, sub_self]
  have hA := contDiff_cut hσ (hc1.sub hc0) hη0 (fun k hk => hη1 k (by linarith))
  obtain ⟨F1, c1, d1, e1⟩ := ann_ext hχ hA (fun k hk => by rw [show _ - _ = η k from rfl, hη0 k hk, zero_mul])
    (fun k hk => by rw [show _ - _ = η k from rfl, hη1 k (by linarith [Real.pi_gt_three]), zero_mul]) n
    (cosU o o')
  -- the far part
  set τ : (Dir → ℝ) → ℂ := fun k => (1 - (chi1 χ k : ℂ)) * σ k
  have hτ : ContDiffOn ℝ ∞ τ Om := (contDiff_const.sub hc1).contDiffOn.mul hσ
  have hV : VanishB τ := fun k hk => by
    show (1 - (chi1 χ k : ℂ)) * σ k = 0
    rw [chi1_eq_one hχ hk.le]; simp
  have hτ0 : ∀ k, ‖k‖ < 1 / 4 → τ k = 0 := fun k hk => hV k (by linarith [e14 k hk])
  have hU : IsOpen {k : Dir → ℝ | 2 < ‖k‖} := isOpen_lt continuous_const continuous_norm
  have hτσ : EqOn τ σ {k : Dir → ℝ | 2 < ‖k‖} := fun k hk => by
    show (1 - (chi1 χ k : ℂ)) * σ k = σ k
    rw [chi1_eq_zero hχ (le_of_lt hk)]; simp
  have hface : ∀ d ∈ cosU o o', ∀ b j, Face ((pd b)^[j] τ) b d := by
    rintro _ ⟨z, rfl⟩ b j
    have hf : Face ((pd b)^[j] σ) b (uU o o' z) := face_of_shift fun k => by
      rw [pd_iter_shift (hq b) b j k, exp_uU]
    intro y
    have hn : ∀ x : ℝ, |x| = Real.pi → lineB b y x ∈ {k : Dir → ℝ | 2 < ‖k‖} := fun x hx => by
      have := norm_le_pi_norm (lineB b y x) b
      rw [lineB_apply_same, Real.norm_eq_abs, hx] at this
      exact lt_of_lt_of_le (by linarith [Real.pi_gt_three]) this
    have hc := pd_iter_congr hU hτσ b j
    rw [hc (hn _ (abs_of_pos Real.pi_pos)), hc (hn _ (by rw [abs_neg, abs_of_pos Real.pi_pos]))]
    exact hf y
  set δ : Dir → ℝ := offU o - offU o'
  have huU : ∀ z, uU o o' z = ptR z + δ := fun z => by
    show ptR z + offU o - offU o' = ptR z + (offU o - offU o')
    abel
  set c : Pt ℤ → ℂ := fun z => latT τ (ptR z + δ)
  have hc : ∀ M : ℕ, ∃ C, ∀ z, ‖c z‖ * (1 + ‖ptR z + δ‖) ^ M ≤ C := fun M => by
    obtain ⟨C, hC⟩ := latT_decay hχ hτ hV (cosU o o') hface M
    exact ⟨C, fun z => hC _ ⟨z, (huU z).symm⟩⟩
  have e2 : EqP (cosU o o') (ext χ n τ) (interp δ c) := by
    refine (ext_eq_latT hχ hτ.continuousOn hτ0 n _).trans (EqP.of_eq ?_)
    rintro _ ⟨z, rfl⟩
    rw [show uY padL padL o o' z = ptR z + δ from huU z, interp_apply]
  refine ⟨fun x => F1 x + interp δ c x, c1.add (contDiff_interp δ c), fun s => (d1 s).add (isCl_interp δ c hc s), ?_⟩
  refine EqP.trans (EqP.of_eq fun d _ => ?_) (e1.add e2)
  rw [← ext_add hχ (symBd_of_small hA.continuous.continuousOn (fun k hk => by
    rw [show _ - _ = η k from rfl, hη0 k hk, zero_mul]) 0)
    (symBd_of_small hτ.continuousOn hτ0 0) (by omega) (by omega)]
  refine congrArg (fun f => ext χ n f d) (funext fun k => ?_)
  show (1 - (chiT χ k : ℂ)) * σ k = ((chi1 χ k : ℂ) - (chiT χ k : ℂ)) * σ k + (1 - (chi1 χ k : ℂ)) * σ k
  ring

end YMFlow.M3.Proofs.Kernels
