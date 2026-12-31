module

public import YMFlow.M3.Proofs.Joint.Rot
public import YMFlow.Lib.OneStep.OneStep02

/-!
# x.joint, helper: the derivative of `Q` in the coordinates of l.fixedfield

`q̃ = T_cQ'T*` as kernels from the fine links to the coarse links (`qtL_eq`), by the gauge covariance of `q_i`
(`dqE_gauge`), and `𝒦 = T_c𝒦_cT_c*` (`KcL_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (contDiffAt_qEntry eventually_differentiableAt_Lq eventually_hq qMat qMat_tcM)

variable {N : ℕ} {ε : ℝ}

/-- The second derivative `𝒦` of Section 11 on the coarse lattice as a kernel on the links. -/
def KcL {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e e' =>
  tcM n fun t => hessM W (magField X t) e e'

theorem KcL_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    KcL W X = (rot X theta).mul ((Kker W X).mul (rot X (-theta))) := by
  funext n e e'
  rw [rot_conj X theta (-theta) (G := fun t e e' => Kt W X t e e')]
  · unfold KcL
    congr 1
    funext t
    show _ = Ex X (theta e * t) * (Kt W X t e e' * Ex X ((-theta) e' * t))
    rw [Kt_hessM W hX, Th_eq, Th_eq, Ex_transpose, Pi.neg_apply, neg_mul]
    set H := hessM W (magField X t) e e'
    calc H = (Ex X (theta e * t) * Ex X (-(theta e * t))) * (H * (Ex X (theta e' * t) * Ex X (-(theta e' * t)))) := by
          rw [Ex_mul_neg, Ex_mul_neg, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro e e' α β
    simp only [Kt_eq_frK W hX]
    exact (((smM_Upsilon _ _ _).mul (smM_frK W hX e e')) α β).contDiffAt
  · exact fun n e e' => Kker_eq W hX n e e'

variable (K : Construction N ε) (X : Lie N)

/-- The derivative `Q'` of Section 11 as a kernel from the fine links to the coarse links. -/
def qtL : TKer N (Link ℤ) (Link ℤ) := fun n f e α β => Tq K X n f α e (lieBasis N β)

theorem phB_coarse (b : ℕ) (y x : Pt ℤ) :
    phB b (coarseZ b y) = 0 ∧ phB b (x - coarseZ b y + coarseZ b y) = phB b x := by
  refine ⟨?_, by rw [sub_add_cancel]⟩
  have : ((b : ℤ) * y 1) % (b : ℤ) = 0 := Int.mul_emod_right _ _
  simp [phB, coarseZ, this]

theorem translate_tilde (t : ℝ) (v : Pt ℤ) : translate v (magTilde K.b X t) =
    gaugeAct (fun x => expSU ((t / (K.b : ℝ) ^ 2 * phB K.b (x + v)) • X)) (translate v (Ub K X t)) := by
  rw [magTilde_gauge]
  funext e
  show _ * _ * (expSU ((_ * phB K.b (e.1 + v + unit e.2)) • X))⁻¹ =
    _ * _ * (expSU ((_ * phB K.b (e.1 + unit e.2 + v)) • X))⁻¹
  rw [add_right_comm]
  rfl

/-- The matrix of `qDerivAt` at `Ũ^{(t)}`. -/
theorem qDerivAt_dqE {t : ℝ} (ht : YMFlow.Lib.SUChart.Good K X t) (f e : Link ℤ) (α β : LieIdx N) :
    inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) f e (lieBasis N β)) =
      dqE K (translate (coarseZ K.b f.1) (magTilde K.b X t)) f.2 (relL K.b f e) α β := by
  unfold YMFlow.Lib.SUChart.Good at ht
  rw [← magTilde_eq_CovOps] at ht
  have hq := ht.2 f.1 f.2
  have hs : ∀ p, absSU (hol (translate (coarseZ K.b f.1) (magTilde K.b X t)) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.OneStep.hol_translate]
    exact (ht.1 _).le
  have h2 := hasDerivAt_dq K _ hs f.2 (atLink (relL K.b f e) (lieBasis N β))
  unfold dqE qDerivAt
  congr 1
  refine Eq.trans ?_ h2.deriv
  congr 1
  funext s
  have e1 : YMFlow.Lib.Misc.tl (coarseZ K.b f.1) (relL K.b f e) = e :=
    Prod.ext (sub_add_cancel e.1 _) rfl
  have e2 : translate (coarseZ K.b f.1) (atLink e (lieBasis N β)) = atLink (relL K.b f e) (lieBasis N β) := by
    conv_lhs => rw [← e1]
    exact translate_atLink _ _ _
  rw [hq, ← e2]
  rfl

theorem qt_frame (hX : ‖X‖ = 1) (f e : Link ℤ) : ∀ᶠ t in 𝓝 (0 : ℝ),
    dqE K (translate (coarseZ K.b f.1) (magTilde K.b X t)) f.2 (relL K.b f e) =
      Ex X (theta f * t) * (qMat K X f e t * Ex X ((-rF K.b) e * t)) := by
  filter_upwards [eventually_goodT K X hX, eventually_hq K X hX f, eventually_differentiableAt_Lq K X f] with t h1 h2 h3
  rw [qMat_eq K X h1 f e h2 h3, translate_tilde, dqE_gauge K _ (h1.small _)]
  have hp := phB_coarse K.b f.1 e.1
  have e0 : (0 : Pt ℤ) + coarseZ K.b f.1 = coarseZ K.b f.1 := zero_add _
  rw [e0, hp.1, mul_zero, Ex_zero, Matrix.one_mul]
  have e3 : Upsilon X t (midpt f) (ptR f.1) = Ex X (-(theta f * t)) := by
    rw [← Ex_transpose, ← Upsilon_x_m, YMFlow.Lib.Misc.Upsilon_transpose]
  have e4 : Upsilon (fineX K.b X) t (ptR e.1) (midpt e) = Ex X (theta e * t / (K.b : ℝ) ^ 2) := by
    rw [Upsilon_x_m, Ex_fineX']
  have e5 : Ex X (-(t / (K.b : ℝ) ^ 2 * phB K.b (e.1 - coarseZ K.b f.1 + coarseZ K.b f.1))) =
      Ex X (theta e * t / (K.b : ℝ) ^ 2) * Ex X ((-rF K.b) e * t) := by
    rw [hp.2, ← Ex_add]
    congr 1
    rw [Pi.neg_apply]; unfold rF; ring
  rw [e3, e4]
  show dqE K _ f.2 _ * Ex X (-(t / (K.b : ℝ) ^ 2 * phB K.b (e.1 - coarseZ K.b f.1 + coarseZ K.b f.1))) = _
  rw [e5]
  set D := dqE K (translate (coarseZ K.b f.1) (Ub K X t)) f.2 (relL K.b f e)
  calc D * (Ex X (theta e * t / (K.b : ℝ) ^ 2) * Ex X ((-rF K.b) e * t))
      = (Ex X (theta f * t) * Ex X (-(theta f * t))) *
          (D * (Ex X (theta e * t / (K.b : ℝ) ^ 2) * Ex X ((-rF K.b) e * t))) := by rw [Ex_mul_neg, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem qtL_eq (hX : ‖X‖ = 1) (hI : M2.Image.Stmt N ε K) :
    qtL K X = (rot X theta).mul ((QprimeKer K X).mul (rot X (-rF K.b))) := by
  funext n f e
  rw [rot_conj X theta (-rF K.b) (G := fun t f e => qMat K X f e t)
    (fun f e α β => contDiffAt_qEntry K X f e _ _ 2) (fun n f e => qMat_tcM K X n f e)]
  rw [← YMFlow.Lib.Resolvent.tcM_congr (qt_frame K X hX f e) n]
  ext α β
  show taylorCoeff n _ = taylorCoeff n _
  refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ n
  filter_upwards [eventually_good K hI X hX] with t ht
  exact qDerivAt_dqE K X ht f e α β

end YMFlow.M3.Proofs.Joint
