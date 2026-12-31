module

public import YMFlow.M3.Proofs.Kernels.AsyNear

/-!
# l.kernels, helper: the explicit radial symbols

Modulo polynomials and the classes at infinity, the extensions of `χ̃|k|^{-2}`, `χ̃|k|^{-4}`, `χ̃|k|^{-6}`,
`χ̃𝔮|k|^{-8}` are `4π²|d|^{-2}`, `-π² log|d|²`, `(π²/8)|d|² log|d|²`, `(π²/24)𝔮(d) log|d|²`. The last two follow from the
second one by two integrations by parts: `∂_b²|k|^{-4} = -4|k|^{-6} + 24k_b²|k|^{-8}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {χ : ℝ → ℝ} {L : Set (Dir → ℝ)}

/-- `ext σ = Φ + (class s) + polynomial` on `L`. -/
def AsyP (χ : ℝ → ℝ) (L : Set (Dir → ℝ)) (s : ℝ) (σ Φ : (Dir → ℝ) → ℂ) : Prop :=
  ∃ F h, IsCl s 1 F ∧ IsPoly h ∧ ∀ d ∈ L, ext χ 3 σ d = Φ d + F d + h d

lemma AsyP.add (hχ : IsCutoff χ) {s : ℝ} {σ τ Φ Ψ : (Dir → ℝ) → ℂ} {a b : ℤ} (ha : SymBd a σ) (hb : SymBd b τ)
    (ha3 : 0 < a + 3 + 4) (hb3 : 0 < b + 3 + 4) (h1 : AsyP χ L s σ Φ) (h2 : AsyP χ L s τ Ψ) :
    AsyP χ L s (fun k => σ k + τ k) fun d => Φ d + Ψ d := by
  obtain ⟨F, h, hF, hh, e⟩ := h1
  obtain ⟨F', h', hF', hh', e'⟩ := h2
  refine ⟨fun d => F d + F' d, fun d => h d + h' d, hF.add hF', hh.add hh', fun d hd => ?_⟩
  rw [ext_add hχ ha hb (by exact_mod_cast ha3) (by exact_mod_cast hb3), e d hd, e' d hd]
  ring

lemma IsCl.const_mulC {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → ℂ} (hf : IsCl s m f) (c : ℂ) : IsCl s m fun x => c * f x :=
  hf.clm ((ContinuousLinearMap.mul ℝ ℂ) c)

lemma AsyP.const_mul {s : ℝ} {σ Φ : (Dir → ℝ) → ℂ} (h1 : AsyP χ L s σ Φ) (c : ℂ) :
    AsyP χ L s (fun k => c * σ k) fun d => c * Φ d := by
  obtain ⟨F, h, hF, hh, e⟩ := h1
  refine ⟨fun d => c * F d, fun d => c * h d, hF.const_mulC c, hh.const_mul c, fun d hd => ?_⟩
  rw [ext_const_mul, e d hd]
  ring

lemma AsyP.congr {s : ℝ} {σ τ Φ Ψ : (Dir → ℝ) → ℂ} (h1 : AsyP χ L s σ Φ) (hs : EqOn σ τ Om) (hP : ∀ d, Φ d = Ψ d) :
    AsyP χ L s τ Ψ := by
  obtain ⟨F, h, hF, hh, e⟩ := h1
  refine ⟨F, h, hF, hh, fun d hd => ?_⟩
  rw [← hP, ← e d hd]
  exact ext_congr χ 3 (fun k hk => (hs hk).symm) d

lemma AsyP.mono {s s' : ℝ} {σ Φ : (Dir → ℝ) → ℂ} (h1 : AsyP χ L s σ Φ) (hs : s ≤ s') {L' : Set (Dir → ℝ)}
    (hL : L' ⊆ L) : AsyP χ L' s' σ Φ := by
  obtain ⟨F, h, hF, hh, e⟩ := h1
  exact ⟨F, h, hF.mono hs le_rfl, hh, fun d hd => e d (hL hd)⟩

lemma AsyP.of_eqP {s : ℝ} {σ F Φ : (Dir → ℝ) → ℂ} (h : EqP L (ext χ 3 σ) F) (hF : IsCl s 1 fun d => F d - Φ d) :
    AsyP χ L s σ Φ := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, g, hF, hg, fun d hd => by rw [e d hd]; ring⟩

lemma AsyP.zero {s : ℝ} : AsyP χ L s (fun _ => 0) fun _ => 0 :=
  ⟨fun _ => 0, fun _ => 0, isCl_zero _ _, isPoly_zero, fun d _ => by simp [ext]⟩

lemma AsyP.sum (hχ : IsCutoff χ) {s : ℝ} {ι : Type*} (t : Finset ι) {σ Φ : ι → (Dir → ℝ) → ℂ} {a : ℤ}
    (ha : ∀ i ∈ t, SymBd a (σ i)) (ha3 : 0 < a + 3 + 4) (h : ∀ i ∈ t, AsyP χ L s (σ i) (Φ i)) :
    AsyP χ L s (fun k => ∑ i ∈ t, σ i k) fun d => ∑ i ∈ t, Φ i d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using AsyP.zero
  | insert i t hi ih =>
    have h1 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 := (h i (Finset.mem_insert_self i t)).add hχ (ha i (Finset.mem_insert_self i t))
      (SymBd.sum t fun j hj => ha j (Finset.mem_insert_of_mem hj)) ha3 ha3 h1
    simp only [Finset.sum_insert hi]
    exact h2

/-! ## Derivatives of radial functions -/

/-- `χ̃` as a complex function. -/
def chC (χ : ℝ → ℝ) (k : Dir → ℝ) : ℂ := (chiT χ k : ℂ)

lemma contDiff_chC (hχ : IsCutoff χ) : ContDiff ℝ ∞ (chC χ) := ofRealCLM.contDiff.comp (contDiff_chiT hχ)

lemma pd_mul_at {f g : (Dir → ℝ) → ℂ} {k : Dir → ℝ} (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k)
    (b : Dir) : pd b (fun k => f k * g k) k = pd b f k * g k + f k * pd b g k := by
  simp only [pd]
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm]
  ring

lemma pd_add_at {f g : (Dir → ℝ) → ℂ} {k : Dir → ℝ} (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k)
    (b : Dir) : pd b (fun k => f k + g k) k = pd b f k + pd b g k := by
  simp only [pd]
  rw [fderiv_fun_add hf hg]
  rfl

lemma hasFDerivAt_esq (k : Dir → ℝ) (b : Dir) : fderiv ℝ (fun k : Dir → ℝ => esq k) k (Pi.single b 1) = 2 * k b := by
  have h : HasFDerivAt (fun k : Dir → ℝ => esq k)
      (∑ i, (2 * k i) • (ContinuousLinearMap.proj i : (Dir → ℝ) →L[ℝ] ℝ)) k := by
    unfold esq
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) i).hasFDerivAt (x := k)).pow 2
    simpa using this
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma pd_comp_esq {φ : ℝ → ℝ} {φ' : ℝ} {k : Dir → ℝ} (h : HasDerivAt φ φ' (esq k)) (b : Dir) :
    pd b (fun k => ((φ (esq k) : ℝ) : ℂ)) k = ((φ' * (2 * k b) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun k : Dir → ℝ => esq k) (fderiv ℝ (fun k : Dir → ℝ => esq k) k) k :=
    ((contDiff_esq.differentiable (by norm_num)) k).hasFDerivAt
  have h2 := ofRealCLM.hasFDerivAt.comp k (h.comp_hasFDerivAt k h1)
  simp only [pd]
  rw [show (fun k => ((φ (esq k) : ℝ) : ℂ)) = ofRealCLM ∘ (φ ∘ fun k => esq k) from rfl, h2.fderiv]
  simp [hasFDerivAt_esq]

/-- `|k|^{-2j}` as a complex function. -/
def rad (j : ℕ) (k : Dir → ℝ) : ℂ := ((((esq k)⁻¹) ^ j : ℝ) : ℂ)

lemma isSy_rad (j : ℕ) : IsSy (-(2 * j : ℝ)) (rad j) := by
  have h : IsSy (-(2 * j : ℝ)) fun k : Dir → ℝ => ((esq k)⁻¹) ^ j := by
    induction j with
    | zero => simpa using isSy_const (1 : ℝ)
    | succ j ih =>
      simp only [pow_succ]
      exact (ih.mul isSy_inv_esqR).cast (by push_cast; ring)
  exact h.clm ofRealCLM

lemma pd_rad (j : ℕ) {k : Dir → ℝ} (hk : k ∈ Om) (b : Dir) : pd b (rad j) k = -(2 * j : ℂ) * (k b : ℂ) * rad (j + 1) k := by
  have he : esq k ≠ 0 := (Lib.Misc.esq_pos hk.1).ne'
  have h : HasDerivAt (fun s : ℝ => (s⁻¹) ^ j) (-(j : ℝ) * ((esq k)⁻¹) ^ (j + 1)) (esq k) := by
    have := (hasDerivAt_inv he).pow j
    refine this.congr_deriv ?_
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, ← inv_pow]
      push_cast
      ring
  rw [show rad j = fun k => ((((fun s : ℝ => (s⁻¹) ^ j) (esq k)) : ℝ) : ℂ) from rfl, pd_comp_esq h]
  unfold rad
  push_cast
  ring

lemma pd_coord (b c : Dir) (k : Dir → ℝ) : pd c (fun k => (k b : ℂ)) k = if b = c then 1 else 0 := by
  have : (fun k : Dir → ℝ => (k b : ℂ)) = (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) b)) :=
    rfl
  rw [pd, this, ContinuousLinearMap.fderiv]
  by_cases h : b = c
  · subst h; simp
  · simp [h]

lemma differentiableAt_rad (j : ℕ) {k : Dir → ℝ} (hk : k ∈ Om) : DifferentiableAt ℝ (rad j) k :=
  (isSy_rad j).differentiableAt hk

lemma differentiable_coordC (b : Dir) : Differentiable ℝ fun k : Dir → ℝ => (k b : ℂ) :=
  (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) b)).differentiable

lemma pd_congr {f g : (Dir → ℝ) → ℂ} (h : EqOn f g Om) (b : Dir) : EqOn (pd b f) (pd b g) Om := fun k hk => by
  simp only [pd]
  rw [(Filter.eventuallyEq_of_mem (isOpen_Om.mem_nhds hk) h).fderiv_eq]

/-- `∂_b²|k|^{-4} = -4|k|^{-6} + 24k_b²|k|^{-8}`. -/
lemma pd2_rad2 (b : Dir) : EqOn (pd b (pd b (rad 2)))
    (fun k => -4 * rad 3 k + 24 * ((k b : ℂ) * (k b : ℂ) * rad 4 k)) Om := by
  intro k hk
  have h1 : EqOn (pd b (rad 2)) (fun k => -4 * ((k b : ℂ) * rad 3 k)) Om := fun k hk => by
    rw [pd_rad 2 hk]; push_cast; ring
  rw [pd_congr h1 b hk]
  have hd : DifferentiableAt ℝ (fun k : Dir → ℝ => (k b : ℂ) * rad 3 k) k :=
    ((differentiable_coordC b) k).mul (differentiableAt_rad 3 hk)
  rw [pd_const_mul hd, pd_mul_at ((differentiable_coordC b) k) (differentiableAt_rad 3 hk), pd_coord, if_pos rfl,
    pd_rad 3 hk]
  push_cast
  ring

/-! ## The extensions -/

lemma isSy_chC (hχ : IsCutoff χ) : IsSy 0 (chC χ) := isSy_chiTC hχ

lemma isSy_chC_mul (hχ : IsCutoff χ) {a : ℝ} {f : (Dir → ℝ) → ℂ} (hf : IsSy a f) : IsSy a fun k => chC χ k * f k :=
  ((isSy_chC hχ).mul hf).cast (zero_add a)

lemma chC_eq_zero (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : 1 ≤ ‖k‖) : chC χ k = 0 := by
  have h2 : ‖k‖ ≤ enorm4 k := Real.le_sqrt_of_sq_le (Lib.Resolvent.sq_norm_le_esq k)
  rw [chC, chiT_eq_zero hχ (hk.trans h2), ofReal_zero]

lemma ext_rad1 (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) : EqP L (ext χ 3 fun k => chC χ k * rad 1 k) (H1 χ) := by
  have hb : SymBd (-2) fun k => chC χ k * rad 1 k :=
    IsSy.symBd ((isSy_chC_mul hχ (isSy_rad 1)).cast (by norm_num))
  refine (eqP_ext_mono hχ hb (n := 3) (n' := 0) (by norm_num) (by norm_num)).trans (EqP.of_eq fun d _ => ?_)
  rw [ext, H1, setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by
    rw [chC_eq_zero hχ (by rw [mem_Box, not_le] at hk; linarith [Real.pi_gt_three])]; simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  beta_reduce
  rw [bk_zero]
  simp [chC, rad]

lemma ext_rad2 (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) : EqP L (ext χ 1 fun k => chC χ k * rad 2 k) (H2 χ) := by
  refine EqP.of_eq fun d _ => ?_
  rw [ext, H2, setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by
    rw [chC_eq_zero hχ (by rw [mem_Box, not_le] at hk; linarith [Real.pi_gt_three])]; simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  beta_reduce
  rw [bk_eq]
  simp [chC, rad, ek, Lib.Taylor.texp, chiT, pow_two]

/-- The cut-off symbol `χ̃|k|^{-4}` satisfies the hypotheses of the integration by parts for every `d`. -/
lemma good_rad2 (hχ : IsCutoff χ) : Good (-4) (fun k => chC χ k * rad 2 k) univ := by
  have hs : IsSy ((-4 : ℤ) : ℝ) fun k => chC χ k * rad 2 k :=
    (isSy_chC_mul hχ (isSy_rad 2)).cast (by push_cast; norm_num)
  have hpd : ∀ {a : ℤ} {f : (Dir → ℝ) → ℂ}, IsSy (a : ℝ) f → ∀ b, IsSy ((a - 1 : ℤ) : ℝ) (pd b f) := fun {a f} hf b => by
    refine ((hf.pdir (Pi.single b 1)).cast (by push_cast; ring)).congr fun k hk => ?_
    simp only [pd]
    rw [fderivWithin_of_isOpen isOpen_Om hk]
  have hU : IsOpen {k : Dir → ℝ | 1 < ‖k‖} := isOpen_lt continuous_const continuous_norm
  have hz : EqOn (fun k => chC χ k * rad 2 k) (fun _ => 0) {k : Dir → ℝ | 1 < ‖k‖} := fun k hk => by
    show chC χ k * rad 2 k = 0
    rw [chC_eq_zero hχ (le_of_lt hk), zero_mul]
  have hzf : ∀ b, EqOn (pd b fun k => chC χ k * rad 2 k) (fun _ => 0) {k : Dir → ℝ | 1 < ‖k‖} := fun b k hk => by
    simp only [pd]
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hk) hz).fderiv_eq]
    simp
  have hn : ∀ (b : Dir) (y : Fin 3 → ℝ) (x : ℝ), |x| = Real.pi → lineB b y x ∈ {k : Dir → ℝ | 1 < ‖k‖} :=
    fun b y x hx => by
      have := norm_le_pi_norm (lineB b y x) b
      rw [lineB_apply_same, Real.norm_eq_abs, hx] at this
      exact lt_of_lt_of_le (by linarith [Real.pi_gt_three]) this
  have h1 : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
  have h2 : |-Real.pi| = Real.pi := by rw [abs_neg, h1]
  refine ⟨hs.1, hs.symBd, fun b => (hpd hs b).symBd, fun b c => ?_, fun b d _ y => ?_, fun b c d _ y => ?_⟩
  · have h := (hpd (hpd hs b) c).symBd
    simpa [sub_sub] using h
  · have e1 := hz (hn b y _ h1)
    have e2 := hz (hn b y _ h2)
    beta_reduce at e1 e2 ⊢
    rw [e1, e2, zero_mul]
  · rw [hzf b (hn c y _ h1), hzf b (hn c y _ h2), zero_mul]

/-- **Two integrations by parts.** -/
lemma ext_pd2 (hχ : IsCutoff χ) (b : Dir) : ∃ F, (∀ s, IsCl s 0 F) ∧
    EqP univ (ext χ 3 fun k => chC χ k * pd b (pd b (rad 2)) k) fun d => -((d b : ℂ) * ((d b : ℂ) * H2 χ d)) + F d := by
  have hG := good_rad2 hχ
  have h1 := hG.coord2 hχ (n := 1) (by norm_num) (F := H2 χ) (s := 1)
    ((ext_rad2 hχ univ).symm.trans (EqP.of_eq fun d _ => (one_mul _).symm)) b b
  have hc := contDiff_chC hχ
  have hpc : ∀ {f : (Dir → ℝ) → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (pd b f) := fun {f} hf =>
    (hf.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const
  set c1 := pd b (chC χ)
  set c2 := pd b c1
  have hc1 : ContDiff ℝ ∞ c1 := hpc hc
  have hc2 : ContDiff ℝ ∞ c2 := hpc hc1
  have hnear : ∀ k : Dir → ℝ, ‖k‖ < 1 / 4 → (fun k => chC χ k) =ᶠ[nhds k] fun _ => 1 := fun k hk => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with k' hk'
    rw [chC, chiT_eq_one hχ (le_of_lt hk'), ofReal_one]
  have hfar : ∀ k : Dir → ℝ, 1 < ‖k‖ → (fun k => chC χ k) =ᶠ[nhds k] fun _ => 0 := fun k hk => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hk] with k' hk'
    exact chC_eq_zero hχ (le_of_lt hk')
  have hpz : ∀ {f : (Dir → ℝ) → ℂ} {z : ℂ} {k : Dir → ℝ}, f =ᶠ[nhds k] (fun _ => z) → pd b f =ᶠ[nhds k] fun _ => 0 :=
    fun {f z k} hf => by
      filter_upwards [hf.eventually_nhds] with k' hk'
      simp only [pd]
      rw [Filter.EventuallyEq.fderiv_eq hk']
      simp
  have h10 : ∀ k, ‖k‖ < 1 / 4 → c1 k = 0 := fun k hk => (hpz (hnear k hk)).self_of_nhds
  have h20 : ∀ k, ‖k‖ < 1 / 4 → c2 k = 0 := fun k hk => (hpz (hpz (hnear k hk))).self_of_nhds
  have h11 : ∀ k, 1 < ‖k‖ → c1 k = 0 := fun k hk => (hpz (hfar k hk)).self_of_nhds
  have h21 : ∀ k, 1 < ‖k‖ → c2 k = 0 := fun k hk => (hpz (hpz (hfar k hk))).self_of_nhds
  have hr := (isSy_rad 2).1
  have hr1 : ContDiffOn ℝ ∞ (pd b (rad 2)) Om := contDiffOn_pd hr b
  have hd1 : ContDiff ℝ ∞ fun k => 2 * (c1 k * pd b (rad 2) k) :=
    contDiff_const.mul (contDiff_cut hr1 hc1 h10 fun k hk => h11 k (by linarith))
  have hd2 := contDiff_cut hr hc2 h20 fun k hk => h21 k (by linarith)
  obtain ⟨F, _, hF, eF⟩ := ann_ext hχ (hd1.add hd2) (fun k hk => by rw [h10 k hk, h20 k hk]; simp)
    (fun k hk => by rw [h11 k (by linarith [Real.pi_gt_three]), h21 k (by linarith [Real.pi_gt_three])]; simp) 3 univ
  have hprod : EqOn (pd b (pd b fun k => chC χ k * rad 2 k))
      (fun k => chC χ k * pd b (pd b (rad 2)) k + (2 * (c1 k * pd b (rad 2) k) + c2 k * rad 2 k)) Om := by
    intro k hk
    have dc := fun k => (hc.differentiable (by norm_num)) k
    have dc1 := fun k => (hc1.differentiable (by norm_num)) k
    have dr := fun {k} (hk : k ∈ Om) => hr.differentiableOn (by norm_num) |>.differentiableAt (isOpen_Om.mem_nhds hk)
    have dr1 := hr1.differentiableOn (by norm_num) |>.differentiableAt (isOpen_Om.mem_nhds hk)
    have e1 : EqOn (pd b fun k => chC χ k * rad 2 k) (fun k => c1 k * rad 2 k + chC χ k * pd b (rad 2) k) Om :=
      fun k hk => pd_mul_at (dc k) (dr hk) b
    rw [pd_congr e1 b hk]
    have e2 : pd b (fun k => c1 k * rad 2 k + chC χ k * pd b (rad 2) k) k =
        pd b (fun k => c1 k * rad 2 k) k + pd b (fun k => chC χ k * pd b (rad 2) k) k :=
      pd_add_at ((dc1 k).mul (dr hk)) ((dc k).mul dr1) b
    rw [e2, pd_mul_at (dc1 k) (dr hk), pd_mul_at (dc k) dr1]
    show c2 k * rad 2 k + c1 k * pd b (rad 2) k + (c1 k * pd b (rad 2) k + _) = _
    ring
  refine ⟨fun d => -F d, fun s => (hF s).neg, ?_⟩
  have hbA : SymBd (-6) fun k => chC χ k * pd b (pd b (rad 2)) k := by
    refine (IsSy.symBd (a := -6) ?_)
    have h2 : IsSy (-6) fun k => -4 * rad 3 k + 24 * ((k b : ℂ) * (k b : ℂ) * rad 4 k) := by
      have hk1 : IsSy 1 fun k : Dir → ℝ => (k b : ℂ) :=
        isSy_clm (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) b))
      have a1 := ((isSy_const (-4 : ℂ)).mul (isSy_rad 3)).cast (b := -6) (by norm_num)
      have a2 := ((isSy_const (24 : ℂ)).mul ((hk1.mul hk1).mul (isSy_rad 4))).cast (b := -6) (by norm_num)
      exact a1.add a2
    have h3 := isSy_chC_mul hχ (h2.congr fun k hk => (pd2_rad2 b hk).symm)
    exact h3.cast (by norm_num)
  have hbR : SymBd 0 fun k => 2 * (c1 k * pd b (rad 2) k) + c2 k * rad 2 k :=
    symBd_of_small (hd1.add hd2).continuous.continuousOn (fun k hk => by rw [h10 k hk, h20 k hk]; simp) 0
  have e3 : ∀ d, ext χ 3 (pd b (pd b fun k => chC χ k * rad 2 k)) d =
      ext χ 3 (fun k => chC χ k * pd b (pd b (rad 2)) k) d +
        ext χ 3 (fun k => 2 * (c1 k * pd b (rad 2) k) + c2 k * rad 2 k) d := fun d => by
    rw [← ext_add hχ hbA hbR (by norm_num) (by norm_num)]
    exact ext_congr χ 3 hprod d
  obtain ⟨p1, hp1, e1⟩ := h1
  obtain ⟨p2, hp2, e2⟩ := eF
  refine ⟨fun d => p1 d - p2 d, hp1.sub hp2, fun d hd => ?_⟩
  have e4 := e1 d hd
  have e5 := e2 d hd
  beta_reduce at e4 e5 ⊢
  rw [e4]
  have e6 := e3 d
  rw [e5] at e6
  rw [show (1 + 2 : ℕ) = 3 from rfl, e6]
  linear_combination (ext χ 3 (fun k => chC χ k * pd b (pd b (rad 2)) k) d + (F d + p2 d)) * I_mul_I

end YMFlow.M3.Proofs.Kernels
