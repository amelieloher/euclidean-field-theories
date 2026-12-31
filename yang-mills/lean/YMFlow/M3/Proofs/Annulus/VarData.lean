module

public import YMFlow.M3.Proofs.Annulus.VarSupp
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Ward.PH1
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor37

/-!
# l.annulus, helper: the line data of the varied line (B:952, B:865-868)

On the region of a line, `[tʲ]V_x(e,f) = [tʲ]G̊^χ_x(m_e - m_f) + FI_j(m_e - m_f)` (`agree_Vk`), `FI` the remainder of
l.insert; the data have `BdT OL (-2) 1` (`bdT_FV`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The remainders of l.insert (`𝒢^χ - G̊^χ` in transport frames). -/
abbrev FGIns (N : ℕ) : Type := ℝ → Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- The line data of `V_x`: `[tʲ]G̊^χ_x(y) + FI_j(y)`. -/
def FVd (χ : ℝ → ℝ) (X : Lie N) (FI : FGIns N) (i i' : Dir) (R : ℝ) (w : (Dir → ℝ) × (Dir → ℝ))
    (γ ρ : LieIdx N) : Lib.Ward.T3 :=
  Lib.Ward.T3.mk fun j => taylorCoeff j (fun t => GchiLine χ X t R w.1 i i' w.2 γ ρ) + FI R j i i' γ ρ w.2

/-- The line data of the varied graph with the varied line at `b`. -/
def FV (b : Fin 3) (χ : ℝ → ℝ) (X : Lie N) (FI : FGIns N) (FG : FGRem N) : LineDataD N :=
  fun i i' c R w γ ρ => lst b (FVd χ X FI i i' R w γ ρ) (FGmain X FG i i' c R w γ ρ) c

lemma cd_t_Gdot (X : Lie N) (i j : Dir) (y : Dir → ℝ) (γ ρ : LieIdx N) :
    ContDiff ℝ ∞ (fun t => Gdot X t i j y γ ρ) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (sm_Gdot X i j ((t, 0, y) : P3) γ ρ).comp t (f := fun t : ℝ => ((t, 0, y) : P3)) (by fun_prop)

lemma cd_t_GchiCirc (hχ : IsCutoff χ) (X : Lie N) (R : ℝ) (i j : Dir) {y : Dir → ℝ} (hy : y ≠ 0)
    (γ ρ : LieIdx N) : ContDiff ℝ ∞ (fun t => GchiCirc χ X t R i j y γ ρ) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (sm_GchiCirc hχ.1 X R i j (p := ((t, 0, y) : P3)) hy γ ρ).comp t (f := fun t : ℝ => ((t, 0, y) : P3))
      (by fun_prop)

lemma frame_Vk (X : Lie N) (R : ℝ) (x : Dir → ℝ) (t : ℝ) (e f : Link ℤ) :
    (Vk χ X R x).frame X linkSites linkSites t e f =
      (chiR χ R x - chiR χ R (midpt e - midpt f)) • (GdotKer X).frame X linkSites linkSites t e f +
        (GchiKer χ X R).frame X linkSites linkSites t e f := by
  unfold TKer.frame TKer.eval
  have h : ∑ n : Fin 3, t ^ (n : ℕ) • Vk χ X R x n e f = (chiR χ R x - chiR χ R (midpt e - midpt f)) •
      ∑ n : Fin 3, t ^ (n : ℕ) • GdotKer X n e f + ∑ n : Fin 3, t ^ (n : ℕ) • GchiKer χ X R n e f := by
    simp only [Vk, smul_add, sum_add_distrib, smul_sum]
    congr 1
    exact sum_congr rfl fun n _ => smul_comm _ _ _
  rw [h, Matrix.mul_add, Matrix.mul_smul]

lemma tc_frame_Gdot (X : Lie N) (e f : Link ℤ) (γ ρ : LieIdx N) (j : Fin 3) :
    taylorCoeff j (fun t => (GdotKer X).frame X linkSites linkSites t e f γ ρ) =
      taylorCoeff j (fun t => Gdot X t e.2 f.2 (midpt e - midpt f) γ ρ) := by
  have := YMFlow.Lib.Taylor.tcM_frame_ofFrame X linkSites linkSites
    (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e')) e f
    (fun a c => (cd_t_Gdot X e.2 f.2 _ a c).of_le (WithTop.coe_le_coe.2 le_top)) j
  exact congrFun (congrFun this γ) ρ

/-- The first clause of l.insert at one `R`. -/
def InsAgree (χ : ℝ → ℝ) (X : Lie N) (FI : FGIns N) (R : ℝ) : Prop :=
  ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
    taylorCoeff j (fun t => ((GchiKer χ X R).frame X linkSites linkSites t e e' -
      extZero (GchiCirc χ X t R e.2 e'.2) (midpt e - midpt e')) α β) = FI R j e.2 e'.2 α β (midpt e - midpt e')

/-- **Agreement of the varied line with its data** off the coincidence of the midpoints. -/
lemma agree_Vk (hχ : IsCutoff χ) {X : Lie N} {FI : FGIns N} {R : ℝ} (hI : InsAgree χ X FI R) (x : Dir → ℝ)
    {e f : Link ℤ} (hy : midpt e - midpt f ≠ 0) (γ ρ : LieIdx N) :
    Lib.Ward.tT (fun t => (Vk χ X R x).frame X linkSites linkSites t e f γ ρ) =
      FVd χ X FI e.2 f.2 R (x, midpt e - midpt f) γ ρ := by
  refine Lib.Ward.T3.ext fun j => ?_
  have hj : (j : ℕ) ≤ 2 := by omega
  set a := chiR χ R x - chiR χ R (midpt e - midpt f)
  have h1 : (fun t => (Vk χ X R x).frame X linkSites linkSites t e f γ ρ) = fun t =>
      a * (GdotKer X).frame X linkSites linkSites t e f γ ρ + (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ :=
    funext fun t => by rw [frame_Vk]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rfl
  have h2 : (fun t => GchiLine χ X t R x e.2 f.2 (midpt e - midpt f) γ ρ) = fun t =>
      GchiCirc χ X t R e.2 f.2 (midpt e - midpt f) γ ρ + a * Gdot X t e.2 f.2 (midpt e - midpt f) γ ρ :=
    funext fun t => by simp only [GchiLine, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, a]
  have h3 := hI j e f γ ρ
  simp only [extZero, if_neg hy, Matrix.sub_apply] at h3
  have cF := fun (F : TKer N (Link ℤ) (Link ℤ)) => YMFlow.Lib.Ward.contDiff_frame (n := 2) X linkSites linkSites F e f γ ρ
  have cQ := (cd_t_GchiCirc hχ X R e.2 f.2 hy γ ρ).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have cP := (cd_t_Gdot X e.2 f.2 (midpt e - midpt f) γ ρ).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub (cF _) cQ hj] at h3
  rw [Lib.Ward.tT_apply, h1, YMFlow.Lib.Taylor.taylorCoeff_add (contDiff_const.mul (cF _)) (cF _) hj,
    YMFlow.Lib.Taylor.taylorCoeff_const_mul, tc_frame_Gdot]
  simp only [FVd, Lib.Ward.T3.mk_apply]
  rw [h2, YMFlow.Lib.Taylor.taylorCoeff_add cQ (contDiff_const.mul cP) hj, YMFlow.Lib.Taylor.taylorCoeff_const_mul,
    ← h3]
  ring

/-! ## Bounds of the line data -/

lemma hasCompactSupport_chiR (hχ : IsCutoff χ) : HasCompactSupport (chiR χ 1) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Dir → ℝ) 3) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact chiR_out hχ one_pos (by linarith [YMFlow.Lib.Poly.norm_le_enorm4 y])

lemma bdR_chiR_fst (hχ : IsCutoff χ) : BdR OL 0 0 (fun R w => chiR χ R w.1) := by
  have := BdR.scaled (O := OL) ((cd_chiR hχ.1 1).of_le (WithTop.coe_le_coe.2 le_top)) (hasCompactSupport_chiR hχ)
    (ContinuousLinearMap.fst ℝ (Dir → ℝ) (Dir → ℝ)) (fun R _ => isOpen_OL R)
  refine this.congr fun R hR w _ => ?_
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have e : w.1 = R • (R⁻¹ • w.1) := by rw [smul_smul, mul_inv_cancel₀ hR0, one_smul]
  simp only [ContinuousLinearMap.coe_fst']
  conv_rhs => rw [e]
  rw [chiR_smul χ hR0]

lemma bdR_GchiLine (hχ : IsCutoff χ) (X : Lie N) (i i' : Dir) (n : Fin 3) (γ ρ : LieIdx N) :
    BdR OL (-2 + 2 * (n : ℤ)) 0 (fun R w => taylorCoeff n (fun t => GchiLine χ X t R w.1 i i' w.2 γ ρ)) := by
  have h1 := (BdR.lineM (L := fun t R y => GchiCirc χ X t R i i' y - chiR χ R y • Gdot X t i i' y) (m := 2)
    (fun t R w hR _ => by
      rw [GchiCirc_scale χ X t hR, chiR_smul χ hR.ne', Gdot_scale X t hR, smul_comm, smul_sub])
    (fun _ hp => SmE.sub (sm_GchiCirc hχ.1 X 1 i i' hp)
      (SmE.smul ((cd_chiR hχ.1 1).comp cd_y).contDiffAt (sm_Gdot X i i' _)))
    (a := 1 / 23) (b := 10) (by norm_num) n γ ρ).snd ⟨rfl, rfl⟩
  have h3 := (BdR.lineM (L := fun t _ y => Gdot X t i i' y) (m := 2) (fun t R w hR _ => Gdot_scale X t hR i i' w)
    (fun p _ => sm_Gdot X i i' p) (a := 1 / 23) (b := 10) (by norm_num) n γ ρ).snd ⟨rfl, rfl⟩
  have h23 := ((bdR_chiR_fst hχ).mul h3).mono (e' := -2 + 2 * ((n : ℕ) : ℤ)) (k' := 0) (by omega) (by norm_num)
  refine (h1.add h23).congr fun R hR w hw => ?_
  have hy : w.2 ≠ 0 := ne_zero_of_enorm4 (lt_trans (by linarith) hw.2.2.1)
  have e : (fun t => GchiLine χ X t R w.1 i i' w.2 γ ρ) = fun t =>
      (GchiCirc χ X t R i i' w.2 - chiR χ R w.2 • Gdot X t i i' w.2) γ ρ + chiR χ R w.1 * Gdot X t i i' w.2 γ ρ :=
    funext fun t => by
      simp only [GchiLine, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have c1 : ContDiff ℝ 2 (fun t => (GchiCirc χ X t R i i' w.2 - chiR χ R w.2 • Gdot X t i i' w.2) γ ρ) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((cd_t_GchiCirc hχ X R i i' hy γ ρ).sub (contDiff_const.mul (cd_t_Gdot X i i' w.2 γ ρ))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have cP := (cd_t_Gdot X i i' w.2 γ ρ).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_add c1 (contDiff_const.mul cP) (by omega),
    YMFlow.Lib.Taylor.taylorCoeff_const_mul]

/-- The bounds of the remainders of l.insert. -/
def InsBd (FI : FGIns N) (Cd : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) (i i' : Dir) (α β : LieIdx N) (x : Dir → ℝ),
    ‖iteratedFDeriv ℝ m (FI R j i i' α β) x‖ ≤ Cd m * R ^ (-4 + 2 * (j : ℝ) - m)

lemma bdR_FI {FI : FGIns N} (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β)) {Cd : ℕ → ℝ}
    (hb : InsBd FI Cd) (i i' : Dir) (n : Fin 3) (γ ρ : LieIdx N) :
    BdR OL (-4 + 2 * ((n : ℕ) : ℤ)) 0 (fun R w => FI R n i i' γ ρ w.2) :=
  (BdR.global (fun R _ => (hcd R n i i' γ ρ).of_le (WithTop.coe_le_coe.2 le_top))
    (fun q R hR z => by have := hb q R (by linarith) n i i' γ ρ z; push_cast; exact this)
    (1 / 23) 10).snd ⟨rfl, rfl⟩

lemma bdT_FVd (hχ : IsCutoff χ) (X : Lie N) {FI : FGIns N} (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β))
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd) (i i' : Dir) (γ ρ : LieIdx N) :
    BdT OL (-2) 1 (fun R w => FVd χ X FI i i' R w γ ρ) := fun n =>
  (((bdR_GchiLine hχ X i i' n γ ρ).mono le_rfl (Nat.zero_le 1)).add
    ((bdR_FI hcd hb i i' n γ ρ).mono (e' := -2 + 2 * ((n : ℕ) : ℤ)) (by omega) (Nat.zero_le 1))).congr
    fun _ _ _ _ => rfl

lemma bdT_FV (hχ : IsCutoff χ) (X : Lie N) {FI : FGIns N} (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β))
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd) {FG : FGRem N}
    (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β)) (b : Fin 3) (i i' : Dir) (c : Fin 3)
    (γ ρ : LieIdx N) : BdT OL (-2) 1 (fun R w => FV b χ X FI FG i i' c R w γ ρ) := by
  by_cases hc : c = b
  · subst hc
    exact (bdT_FVd hχ X hcd hb i i' γ ρ).congr fun R _ w _ => by simp only [FV, lst_self]
  · exact (bdT_FGmain X hFG i i' c γ ρ).congr fun R _ w _ => by simp only [FV, lst_ne hc]

/-- **Agreement of the varied lines with their data.** -/
lemma agree_V (hχ : IsCutoff χ) {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {FG : FGRem N} {R : ℝ}
    (hG : AgreeR X R (fun _ _ => G R) (FGmain X FG)) {FI : FGIns N} (hI : InsAgree χ X FI R) (hR : 32 ≤ R)
    (b : Fin 3) : AgreeR X R (fun x => lst b (Vk χ X R x) (G R)) (FV b χ X FI FG) := by
  intro x c e f γ ρ hO
  by_cases hc : c = b
  · subst hc
    have hy : midpt e - midpt f ≠ 0 := ne_zero_of_enorm4 (lt_trans (by linarith) hO.2.2.1)
    simp only [lst_self, FV]
    exact agree_Vk hχ hI x hy γ ρ
  · simp only [lst_ne hc, FV]
    exact hG x c e f γ ρ hO

end YMFlow.M3.Proofs.Annulus
