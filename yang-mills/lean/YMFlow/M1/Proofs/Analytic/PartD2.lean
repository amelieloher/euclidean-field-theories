module

public import YMFlow.M1.Proofs.Analytic.PartD
public import YMFlow.M1.Proofs.Analytic.RealSym
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor20

/-!
# Part (d) of Statement 4.11 (helper of Analytic)

At real points the patched symbol is `K̂_m`: on `A_{ϱ/2}` by (e.kcheck) of part (o) and
periodicity, near `2πℤ⁴ \ 2πℤ⁴` by part (c), and at `2πℤ⁴` by continuity of `K̂_m` and of `Ǩ^Δ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix Filter Topology

theorem realK_add_shv (x : Dir → ℝ) (n : Pt ℤ) : realK (x + Lib.Misc.shv n) = realK x + shc n := by
  funext α; simp [realK, Lib.Misc.shv, shc]

theorem realK_zero : realK 0 = 0 := by funext α; simp [realK]

theorem zero_not_awayA {a : ℝ} (ha : 0 ≤ a) : (0 : Dir → ℂ) ∉ awayA a := by
  rintro ⟨α, hα⟩
  have := hα 0
  simp at this
  linarith

theorem awayA_mono {a a' : ℝ} (h : a' ≤ a) {k : Dir → ℂ} (hk : k ∈ awayA a) : k ∈ awayA a' := by
  obtain ⟨α, hα⟩ := hk
  exact ⟨α, fun n => h.trans_lt (hα n)⟩

theorem realK_strip {W : ℝ} (hW : 0 < W) (x : Dir → ℝ) : realK x ∈ stripS W := fun α => by
  simp [realK, hW]

variable {p : BlockParams} {m : ℕ}

theorem realpt_A (hO : _root_.YMFlow.Analytic.PartO p m) {x : Dir → ℝ} (hx : x ∈ kbox)
    (hx0 : x ≠ 0) : KhA p.b p.r m (realK x) = (Kseq p m).symbolK x := by
  unfold KhA KA
  rw [← (hO.1 x hx hx0).2.2.1, uncheck_checkMat]

theorem realpt_D (hb : Odd p.b) (hb3 : 3 ≤ p.b) (hr : 1 ≤ p.r)
    (hO : _root_.YMFlow.Analytic.PartO p m) {x : Dir → ℝ} (hx : realK x ∈ DeltaR (rhoC p.r))
    (hx0 : x ≠ 0) : KhD p.b p.r m (realK x) = (Kseq p m).symbolK x := by
  obtain ⟨-, hρ1, -⟩ := rhoC_facts p.r
  have hbox : x ∈ kbox := by
    have hpi := Real.pi_gt_three
    have h : ∀ α, |x α| ≤ Real.pi := fun α => by
      have := norm_le_pi_norm (realK x) α
      simp only [realK, Complex.norm_real, Real.norm_eq_abs] at this
      have hx' : ‖realK x‖ < rhoC p.r := hx
      linarith
    exact ⟨fun α => (abs_le.1 (h α)).1, fun α => (abs_le.1 (h α)).2⟩
  rw [← realpt_A hO hbox hx0]
  unfold KhD KhA
  rw [KA_eq_KDelta hb hb3 hr m hx (hO.1 x hbox hx0).1]

theorem realpt_0 (hb : Odd p.b) (hb3 : 3 ≤ p.b) (hr : 1 ≤ p.r)
    (hO : _root_.YMFlow.Analytic.PartO p m) (hc : Continuous (Kseq p m).symbolK) :
    KhD p.b p.r m 0 = (Kseq p m).symbolK 0 := by
  obtain ⟨hρ0, -, -⟩ := rhoC_facts p.r
  set e : Dir → ℝ := Pi.single 0 1
  have hcont : Continuous fun t : ℝ => realK (t • e) :=
    continuous_pi fun α => Complex.continuous_ofReal.comp
      ((continuous_apply α).comp (continuous_id.smul continuous_const))
  have h0 : (0 : Dir → ℂ) ∈ DeltaR (rhoC p.r) := by show ‖(0 : Dir → ℂ)‖ < _; simpa using hρ0
  have hH := (KhD_facts hb hb3 hr m h0).1
  have hKc : ContinuousAt (KhD p.b p.r m) 0 :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hH i j).continuousAt
  have h1 : Tendsto (fun t : ℝ => KhD p.b p.r m (realK (t • e))) (𝓝[>] 0)
      (𝓝 (KhD p.b p.r m 0)) := by
    have : Tendsto (fun t : ℝ => realK (t • e)) (𝓝 0) (𝓝 0) := by
      have := hcont.tendsto 0; simpa [realK_zero] using this
    exact (hKc.tendsto.comp this).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => (Kseq p m).symbolK (t • e)) (𝓝[>] 0)
      (𝓝 ((Kseq p m).symbolK 0)) := by
    have hs : Continuous fun t : ℝ => t • e := continuous_id.smul continuous_const
    have := (hc.comp hs).tendsto (0 : ℝ)
    simp only [Function.comp_def, zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev : (fun t : ℝ => KhD p.b p.r m (realK (t • e))) =ᶠ[𝓝[>] 0]
      fun t => (Kseq p m).symbolK (t • e) := by
    filter_upwards [Ioo_mem_nhdsGT hρ0] with t ht
    refine realpt_D hb hb3 hr hO ?_ ?_
    · show ‖realK (t • e)‖ < rhoC p.r
      rw [pi_norm_lt_iff hρ0]
      intro α
      simp only [realK, Pi.smul_apply, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, e]
      by_cases hα : α = 0
      · subst hα; simp [abs_of_pos ht.1, ht.2]
      · simp [hα, hρ0]
    · intro h
      have := congrFun h 0
      simp [e] at this
      exact ht.1.ne' this
  exact tendsto_nhds_unique (h1.congr' ev) h2

theorem realpt (hb : Odd p.b) (hb3 : 3 ≤ p.b) (hr : 1 ≤ p.r)
    (hO : _root_.YMFlow.Analytic.PartO p m) (hc : Continuous (Kseq p m).symbolK)
    (x : Dir → ℝ) : Kpatch p.b p.r m (realK x) = (Kseq p m).symbolK x := by
  obtain ⟨hρ0, hρ1, -⟩ := rhoC_facts p.r
  unfold Kpatch
  split_ifs with h
  · obtain ⟨n, hn⟩ := Lib.Misc.exists_reduce x
    have ex : x = (x - Lib.Misc.shv n) + Lib.Misc.shv n := by abel
    have hx0 : x - Lib.Misc.shv n ≠ 0 := by
      intro h0
      rw [ex, realK_add_shv, awayA_shift, h0, realK_zero] at h
      exact zero_not_awayA (by positivity) h
    rw [ex, realK_add_shv, KhA_shift hb, Lib.Taylor.symbolK_add_int, realpt_A hO hn hx0]
  · set n := nr (realK x)
    have hq := branch2_mem hρ0 (W := rhoC p.r / 16) (by linarith) h
      (realK_strip (by positivity) x)
    have e1 : realK x - shc n = realK (x - Lib.Misc.shv n) := by
      rw [show realK x = realK ((x - Lib.Misc.shv n) + Lib.Misc.shv n) by congr 1; abel, realK_add_shv]; abel
    have ex : x = (x - Lib.Misc.shv n) + Lib.Misc.shv n := by abel
    rw [e1] at hq ⊢
    conv_rhs => rw [ex, Lib.Taylor.symbolK_add_int]
    by_cases hx0 : x - Lib.Misc.shv n = 0
    · rw [hx0, realK_zero]; exact realpt_0 hb hb3 hr hO hc
    · exact realpt_D hb hb3 hr hO hq hx0

theorem checkMat_eq_uncheck (Y : Matrix Dir Dir ℂ) (k : Dir → ℂ) : checkMat Y k = uncheck Y (-k) := by
  ext i j
  simp only [checkMat, uncheck, Matrix.of_apply, Pi.neg_apply]
  congr 2; ring

theorem mnorm_checkMat_le {k : Dir → ℂ} (hk : ∀ α, |(k α).im| ≤ 1) (Y : Matrix Dir Dir ℂ) :
    mnorm (checkMat Y k) ≤ 3 * mnorm Y := by
  rw [checkMat_eq_uncheck]
  exact mnorm_uncheck_le (fun α => by simpa using hk α) Y

theorem HoloAt.checkMat {F : (Dir → ℂ) → Matrix Dir Dir ℂ} {k : Dir → ℂ} (hF : HoloAt F k) :
    HoloAt (fun k => _root_.YMFlow.checkMat (F k) k) k := fun i i' => by
  simp only [_root_.YMFlow.checkMat, Matrix.of_apply]
  refine DifferentiableAt.mul ?_ (hF i i')
  refine DifferentiableAt.cexp ?_
  have h1 : DifferentiableAt ℂ (fun k : Dir → ℂ => Complex.I * (k i - k i')) k :=
    (((Lib.Misc.differentiable_coord i) k).sub ((Lib.Misc.differentiable_coord i') k)).const_mul Complex.I
  simp only [div_eq_mul_inv]
  exact (h1.mul_const _).neg

/-- `ν = w₃/4`. -/
def nuc (r : ℕ) (c CK : ℝ) : ℝ := w3c r c CK (rhoC r) / 4

/-- The constant of (d). -/
def CD (r : ℕ) (c CK : ℝ) : ℝ := 3 * max (BK c (s0c CK (rhoC r))) (3 * 522)

theorem nuc_facts (r : ℕ) {c CK : ℝ} (hc : 0 < c) (hCK : 0 < CK) :
    0 < nuc r c CK ∧ 4 * nuc r c CK ≤ rhoC r / 16 ∧ 4 * nuc r c CK ≤ w2c r c (rhoC r) := by
  obtain ⟨hρ0, hρ1, -⟩ := rhoC_facts r
  have hw2 := w2c_pos (r := r) hc hρ0
  have hw2le := w2c_le (r := r) (c := c) (ρ := rhoC r)
  have hs0 : 0 < s0c CK (rhoC r) := by have := Real.pi_pos; unfold s0c; positivity
  have hM2 : 0 < M2c c := by unfold M2c; positivity
  have h1 : w3c r c CK (rhoC r) ≤ w2c r c (rhoC r) / 2 := min_le_left _ _
  have h0 : 0 < w3c r c CK (rhoC r) := by unfold w3c; positivity
  unfold nuc
  refine ⟨by positivity, by linarith, by linarith⟩

/-- Part (d) of Statement 4.11 at the scale `m`. -/
theorem partD (hb : Odd p.b) (hb3 : 3 ≤ p.b) (hr : 1 ≤ p.r)
    (hO : _root_.YMFlow.Analytic.PartO p m) (hcont : Continuous (Kseq p m).symbolK)
    {c CK : ℝ} (hc : 0 < c) (hCK : 0 < CK) (hG : RealDiag p.b p.r m c CK) {C : ℝ}
    (hC : CD p.r c CK ≤ C) :
    ∃ Kc Kh : (Dir → ℂ) → Matrix Dir Dir ℂ,
      _root_.YMFlow.Analytic.HoloOn Kc (stripS (4 * nuc p.r c CK)) ∧
      _root_.YMFlow.Analytic.HoloOn Kh (stripS (4 * nuc p.r c CK)) ∧
      (∀ k ∈ stripS (4 * nuc p.r c CK), mnorm (Kc k) ≤ C ∧ mnorm (Kh k) ≤ C) ∧
      (∀ α, ∀ k ∈ stripS (4 * nuc p.r c CK),
        Kh (_root_.YMFlow.Analytic.shift2pi α k) = Kh k) ∧
      ∀ k : Dir → ℝ, Kh (realK k) = (Kseq p m).symbolK k ∧
        Kc (realK k) = checkMat ((Kseq p m).symbolK k) (realK k) := by
  obtain ⟨hρ0, hρ1, -⟩ := rhoC_facts p.r
  obtain ⟨hν, hW16, hW2⟩ := nuc_facts p.r hc hCK
  set W := 4 * nuc p.r c CK with hWd
  have hW3 : W = w3c p.r c CK (rhoC p.r) := by rw [hWd]; unfold nuc; ring
  have hs0 : 0 < s0c CK (rhoC p.r) := by have := Real.pi_pos; unfold s0c; positivity
  have hA : ∀ k ∈ awayA (rhoC p.r / 2) ∩ stripS W, HoloAt (KhA p.b p.r m) k ∧
      mnorm (KhA p.b p.r m k) ≤ BK c (s0c CK (rhoC p.r)) := fun k hk => by
    have hD := (partE hb hb3 hr (a := rhoC p.r / 2) (by positivity) (by linarith) m
      ⟨hk.1, fun β => by have := hk.2 β; linarith⟩).1
    have hg := step1 hb hb3 hr m hc hρ0 (by linarith) hG
      ⟨awayA_mono (by linarith) hk.1, fun β => by have := hk.2 β; linarith⟩
    have hs := step2 hb hb3 hr m hc hCK hρ0 (by linarith) hG ⟨hk.1, by rw [← hW3]; exact hk.2⟩
    exact KhA_facts hc hs0 hD hg hs fun α => by have := hk.2 α; linarith
  have hmax : 0 ≤ max (BK c (s0c CK (rhoC p.r))) (3 * 522) := le_max_of_le_right (by norm_num)
  have hCD : CD p.r c CK = 3 * max (BK c (s0c CK (rhoC p.r))) (3 * 522) := rfl
  refine ⟨fun k => checkMat (Kpatch p.b p.r m k) k, Kpatch p.b p.r m,
    holoOn_of_holoAt fun k hk => HoloAt.checkMat (Kpatch_facts hb hb3 hr m hW16 hA hk).1,
    holoOn_of_holoAt fun k hk => (Kpatch_facts hb hb3 hr m hW16 hA hk).1,
    fun k hk => ?_, fun α k _ => ?_, fun x => ⟨realpt hb hb3 hr hO hcont x, ?_⟩⟩
  · have hB := (Kpatch_facts hb hb3 hr m hW16 hA hk).2
    have him : ∀ α, |(k α).im| ≤ 1 := fun α => by have := hk α; linarith
    have h3 := mnorm_checkMat_le him (Kpatch p.b p.r m k)
    constructor <;> linarith
  · rw [shift2pi_eq]; exact Kpatch_shift hb p.r m k _
  · show checkMat (Kpatch p.b p.r m (realK x)) (realK x) = _
    rw [realpt hb hb3 hr hO hcont x]

end YMFlow.M1.Analytic
