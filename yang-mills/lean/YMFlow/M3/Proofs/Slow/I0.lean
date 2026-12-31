module

public import YMFlow.M3.Proofs.Slow.Adj

/-!
# l.slow, helper: `Ĩ₀` reproduces the affine functions (B:468)

For an affine `φ`, `ψ = Ĩ₀φ - φ_f` has `𝒟_f ψ = 𝒟_f Ĩ₀ φ - b⁻¹d = Ĩ 𝒟 φ - b⁻¹d = 0` (x.joint: `𝒟_f Ĩ₀ = Ĩ𝒟`, and `Ĩ`
reproduces the constant fields), so `ψ` is constant; it vanishes at the coarse points (`Ĩ₀ = 1` there).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem shift_int {V : Type} (ψ : Pt ℤ → V) (h : ∀ x i, ψ (x + unit i) = ψ x) (i : Dir) (y : Pt ℤ) (n : ℤ) :
    ψ (y + n • unit i) = ψ y := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, h, ih]
  | pred n ih =>
    have e : y + (-(n : ℤ) - 1) • unit i + unit i = y + (-(n : ℤ)) • unit i := by
      rw [sub_smul, one_smul]; abel
    rw [← ih, ← e]
    exact (h _ i).symm

/-- A function on `ℤ⁴` with vanishing differences is constant. -/
theorem const_of_grad {V : Type} (ψ : Pt ℤ → V) (h : ∀ x i, ψ (x + unit i) = ψ x) (x : Pt ℤ) : ψ x = ψ 0 := by
  have hx : x = ∑ i, x i • unit i := by
    funext k
    simp [unit, Finset.sum_apply, Pi.single_apply]
  have key : ∀ s : Finset Dir, ∀ y, ψ (y + ∑ i ∈ s, x i • unit i) = ψ y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | @insert a s ha ih =>
      intro y
      rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, shift_int ψ h, ih]
  calc ψ x = ψ (0 + ∑ i, x i • unit i) := by rw [zero_add, ← hx]
    _ = ψ 0 := key _ 0

theorem app_Dk (Y : Lie N) (f : Pt ℤ → Lie N) (e : Link ℤ) : Lib.Resolvent.app (Dker0 Y 0) f e = f e.tgt - f e.1 := by
  have h : ∀ x, matAct (Dker0 Y 0 e x) (f x) = (if x = e.tgt then f e.tgt else 0) - (if x = e.1 then f e.1 else 0) :=
    fun x => by
      rw [Dker0_zero, Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one]
      simp only [YMFlow.Lib.Taylor.sg]
      split_ifs <;> simp_all
  unfold Lib.Resolvent.app
  simp only [h]
  rw [Summable.tsum_sub (hasSum_ite_eq _ _).summable (hasSum_ite_eq _ _).summable, tsum_ite_eq, tsum_ite_eq]

theorem app_Dk_affine (Y : Lie N) (p : Pt ℤ → Dir → ℝ) (r : ℝ)
    (hp : ∀ x i k, p (x + unit i) k - p x k = if k = i then r else 0) (c : Lie N) (d : Dir → Lie N) (e : Link ℤ) :
    Lib.Resolvent.app (Dker0 Y 0) (affineFun p c d) e = r • d e.2 := by
  rw [app_Dk]
  simp only [affineFun, Link.tgt]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, hp, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Dk_RB (Y : Lie N) {p : Link ℤ → Dir → ℝ} {p' : Pt ℤ → Dir → ℝ} (hp' : Count p')
    (h : ∀ e x, e ∈ YMFlow.Lib.Misc.sL x → ‖p e - p' x‖ ≤ 1) : Lib.Resolvent.RB p p' (Dker0 Y 0) := by
  refine RB_of_range hp' (C := ‖(1 : LieEnd N)‖) (r := 1) (fun e x => ?_) fun e x hx => ?_
  · rw [Dker0_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (YMFlow.Lib.Laplace.abs_sg_le _ _)
  · rw [Dker0_zero]
    rw [YMFlow.Lib.Taylor.sg_eq_zero fun hs => not_le.mpr hx (h e x hs), zero_smul]

theorem count_ptSites : Count ptSites.pos := by
  have := count_pt (r := 1) one_pos
  simp only [one_smul] at this
  exact this

theorem Dc_RB (X : Lie N) : Lib.Resolvent.RB linkSites.pos ptSites.pos (Dker0 X 0) :=
  Dk_RB X count_ptSites fun e x hx => norm_midpt_sub_end e x hx

theorem Df_RB (K : Construction N ε) (X : Lie N) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (finePtSites K.b).pos (Dker0 (fineX K.b X) 0) :=
  Dk_RB _ (count_pt (binv_pos K)) fun e x hx => by
    show ‖(K.b : ℝ)⁻¹ • midpt e - (K.b : ℝ)⁻¹ • ptR x‖ ≤ 1
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_binv_le K) (norm_nonneg _) (norm_midpt_sub_end e x hx)

/-- **`Ĩ₀` reproduces the affine functions.** -/
theorem I0_app_affine (K : Construction N ε) (X : Lie N) {It : TKer N (Link ℤ) (Link ℤ)}
    {I0 : TKer N (Pt ℤ) (Pt ℤ)} (hIt : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos (It 0))
    (hrep : ∀ c d, Lib.Resolvent.app (It 0) (affineField linkSites.pos (fun _ => 1) Prod.snd c d) =
      affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d)
    (hI0 : Lib.Resolvent.RB (finePtSites K.b).pos ptSites.pos (I0 0))
    (hcz : ∀ (n : Fin 3) (y y' : Pt ℤ), I0 n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0)
    (hDI : (Dker0 (fineX K.b X)).mul I0 = It.mul (Dker0 X)) (c : Lie N) (d : Dir → Lie N) :
    Lib.Resolvent.app (I0 0) (affineFun ptSites.pos c d) = affineFun (finePtSites K.b).pos c d := by
  set φ := affineFun ptSites.pos c d
  set φf := affineFun (finePtSites K.b).pos c d
  have hφ : Lib.Resolvent.Lin ptSites.pos φ := lin_affineFun _ c d
  have hφf : Lib.Resolvent.Lin (finePtSites K.b).pos φf := lin_affineFun _ c d
  have hDf := Df_RB K X
  have hDc := Dc_RB X
  have hDI0 : Lib.Resolvent.pp (Dker0 (fineX K.b X) 0) (I0 0) = Lib.Resolvent.pp (It 0) (Dker0 X 0) := by
    have := congrFun hDI 0; rwa [Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero] at this
  have hpc : ∀ x i k, ptSites.pos (x + unit i) k - ptSites.pos x k = if k = i then (1 : ℝ) else 0 :=
    fun x i k => by
      simp only [ptSites, ptR, unit, Pi.add_apply, Pi.single_apply, Int.cast_add]
      split_ifs <;> simp
  have hpf : ∀ x i k, (finePtSites K.b).pos (x + unit i) k - (finePtSites K.b).pos x k =
      if k = i then (K.b : ℝ)⁻¹ else 0 := fun x i k => by
    simp only [finePtSites, ptR, unit, Pi.smul_apply, Pi.add_apply, Pi.single_apply, Int.cast_add, smul_eq_mul]
    split_ifs <;> simp [mul_add]
  have hc : Lib.Resolvent.app (Dker0 X 0) φ = affineField linkSites.pos (fun _ => 1) Prod.snd d 0 := funext fun g => by
    rw [app_Dk_affine X ptSites.pos 1 hpc c d g]; simp [affineField]
  have hf : Lib.Resolvent.app (Dker0 (fineX K.b X) 0) φf =
      affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd d 0 := funext fun e => by
    rw [app_Dk_affine _ _ _ hpf c d e]; simp [affineField]
  have hψ : Lib.Resolvent.app (Dker0 (fineX K.b X) 0) (Lib.Resolvent.app (I0 0) φ - φf) = 0 := by
    rw [app_sub_fld hDf (app_lin hI0 hφ) hφf, ← app_mul hDf hI0 hφ, hDI0, app_mul hIt hDc hφ, hc, hrep, hf,
      sub_self]
  set ψ := Lib.Resolvent.app (I0 0) φ - φf
  have hgrad : ∀ x i, ψ (x + unit i) = ψ x := fun x i => by
    have := congrFun hψ (x, i)
    rw [app_Dk] at this
    exact sub_eq_zero.mp this
  have e : ∀ y', matAct (I0 0 (coarseZ K.b 0) y') (φ y') = if y' = 0 then φ 0 else 0 := fun y' => by
    rw [hcz]
    by_cases h : y' = 0
    · simp [h, Lib.SUChart.matAct_one]
    · simp [h, Ne.symm h, Lib.Ward.zero_matAct]
  have h0 : ψ (coarseZ K.b 0) = 0 := by
    simp only [ψ, Pi.sub_apply, Lib.Resolvent.app, e, tsum_ite_eq]
    simp [φ, φf, affineFun, ptSites, finePtSites, ptR, coarseZ]
  funext x
  rw [← sub_eq_zero]
  change ψ x = 0
  rw [const_of_grad ψ hgrad x, ← const_of_grad ψ hgrad (coarseZ K.b 0), h0]

end YMFlow.M3.Proofs.Slow
