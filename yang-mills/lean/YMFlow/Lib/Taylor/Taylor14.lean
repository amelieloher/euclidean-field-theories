module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor11

/-!
# YMFlow.Lib.Taylor.Taylor14

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Extension.Cutoff`
- `YMFlow.M3.Proofs.Spin.Local`
- `YMFlow.M3.Proofs.Spin.Tc`
- `YMFlow.M3.Proofs.Spin.Term`
- `YMFlow.M3.Proofs.Ward.Gen`
- `YMFlow.M3.Proofs.Extension.Core`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma gterm_le {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f)
    (hL : 0 ≤ L) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : a + p ≤ 5) {k : Dir → ℝ}
    (hk1 : 1 / r ≤ ‖k‖) (hk2 : ‖k‖ ≤ 1) {i : ℕ} (hi : i ≤ p) :
    ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.psi_Extension r) k‖ * ‖iteratedFDeriv ℝ (p - i) f k‖ ≤
      Mpsi i * |B (p - i)| * (‖k‖ ^ (-(5 : ℝ)) * Mlog L r ^ C) := by
  have hk : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk1
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk
  have h1 := norm_iteratedFDeriv_psi_le hr i hk0
  have h2 := hf.2.2 (p - i) k hk0 hk2
  have hl0 : 0 ≤ lam L k ^ C := Real.rpow_nonneg (by linarith [one_le_lam hL k]) _
  have hl : lam L k ^ C ≤ Mlog L r ^ C :=
    Real.rpow_le_rpow (by linarith [one_le_lam hL k]) (lam_le_Mlog hr hk1 hk2) hC
  have h2' : ‖iteratedFDeriv ℝ (p - i) f k‖ ≤
      |B (p - i)| * ‖k‖ ^ (-(a : ℝ) - ((p - i : ℕ) : ℝ)) * Mlog L r ^ C :=
    h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hl hl0
      (by positivity))
  have he : ‖k‖ ^ (-(i : ℝ)) * ‖k‖ ^ (-(a : ℝ) - ((p - i : ℕ) : ℝ)) ≤ ‖k‖ ^ (-(5 : ℝ)) := by
    rw [← Real.rpow_add hk]
    apply Real.rpow_le_rpow_of_exponent_ge hk hk2
    rw [Nat.cast_sub hi]
    have : ((a + p : ℤ) : ℝ) ≤ 5 := by exact_mod_cast hp
    push_cast at this
    linarith
  calc _ ≤ (Mpsi i * ‖k‖ ^ (-(i : ℝ))) *
        (|B (p - i)| * ‖k‖ ^ (-(a : ℝ) - ((p - i : ℕ) : ℝ)) * Mlog L r ^ C) :=
        mul_le_mul h1 h2' (norm_nonneg _) (by have := Mpsi_pos i; positivity)
    _ = Mpsi i * |B (p - i)| * ((‖k‖ ^ (-(i : ℝ)) * ‖k‖ ^ (-(a : ℝ) - ((p - i : ℕ) : ℝ))) *
        Mlog L r ^ C) := by ring
    _ ≤ _ := by
        have := Mpsi_pos i
        have : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith [one_le_Mlog hL hr.le]) _
        gcongr

/-- `‖D^p(ψ f)(k)‖ ≤ K_p M^C ‖k‖^{-5}` on `1/(2r) < ‖k‖ ≤ 1`, zero elsewhere (`a + p ≤ 5`). -/
lemma norm_iteratedFDeriv_gpsi_le {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E}
    (hf : IsSym a C L B f) (hL : 0 ≤ L) (hC : 0 ≤ C) {r : ℝ} (hr : 1 / 2 ≤ r) {p : ℕ}
    (hp : a + p ≤ 5) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ p (gpsi r f) k‖ ≤ Kg B p * Mlog L r ^ C * ann (1 / (2 * r)) 1 5 k := by
  have hr0 : 0 < r := by linarith
  have hM : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith [one_le_Mlog hL hr0.le]) _
  have hR : 0 ≤ Kg B p * Mlog L r ^ C * ann (1 / (2 * r)) 1 5 k :=
    mul_nonneg (mul_nonneg (Kg_nonneg B p) hM) (ann_nonneg _ _ _ _)
  rcases lt_or_ge ‖k‖ (1 / r) with hk1 | hk1
  · rw [iteratedFDeriv_eq_zero_of_eventually (gpsi_eventually_zero_small hr0 f hk1), norm_zero]
    exact hR
  rcases lt_or_ge 1 ‖k‖ with hk2 | hk2
  · rw [iteratedFDeriv_eq_zero_of_eventually (gpsi_eventually_zero_large hf r hk2), norm_zero]
    exact hR
  have hk : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk1
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk
  have hs := isOpen_ne_zero
  have hl := norm_iteratedFDerivWithin_smul_le ((contDiff_psi r).contDiffOn) hf.1 hs.uniqueDiffOn
    hk0 (n := p) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen p hs hk0] at hl
  have hann : ann (1 / (2 * r)) 1 5 k = ‖k‖ ^ (-(5 : ℝ)) := by
    refine ann_of_mem ?_ hk2
    refine lt_of_lt_of_le ?_ hk1
    rw [one_div_lt_one_div (by positivity) hr0]; linarith
  rw [hann]
  refine hl.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) *
        (Mpsi i * |B (p - i)| * (‖k‖ ^ (-(5 : ℝ)) * Mlog L r ^ C)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hip : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hs hk0, iteratedFDerivWithin_of_isOpen (p - i) hs hk0,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (gterm_le hf hL hC hr0 hp hk1 hk2 hip) (by positivity)
    _ = _ := by
        rw [Kg, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cNorm_mono (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {j k : ℕ} (hjk : j ≤ k) :
    cNorm f X j ≤ cNorm f X k := by
  unfold cNorm
  exact iSup₂_mono' fun i hi => ⟨i, Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega), le_rfl⟩

theorem pdist_le_dOrigin {X : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ X) : pdist e.1 0 ≤ dOrigin X :=
  (Finset.le_sup (f := fun e => pdist e.1 0) he).trans (le_max_right _ _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open YMFlow
variable {N : ℕ}

/-- Entrywise `C²` matrix functions. -/
def SmoothM (F : ℝ → LieEnd N) : Prop := ∀ α β, ContDiff ℝ 2 fun t => F t α β

/-- The entrywise Taylor coefficient. -/
def tcM (j : ℕ) (F : ℝ → LieEnd N) : LieEnd N := fun α β => taylorCoeff j fun t => F t α β

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SmoothM

open Matrix Filter Topology
open YMFlow
variable {N : ℕ}

theorem mul {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) : SmoothM fun t => F t * G t :=
  fun α β => by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun γ _ => (hF α γ).mul (hG γ β)

theorem add {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) : SmoothM fun t => F t + G t :=
  fun α β => by simpa using (hF α β).add (hG α β)

theorem transpose {F : ℝ → LieEnd N} (hF : SmoothM F) : SmoothM fun t => (F t).transpose :=
  fun α β => hF β α

theorem const (M : LieEnd N) : SmoothM fun _ => M := fun _ _ => contDiff_const

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → LieEnd N} (hF : ∀ i ∈ s, SmoothM (F i)) :
    SmoothM fun t => ∑ i ∈ s, F i t := fun α β => by
  simp only [Matrix.sum_apply]
  exact ContDiff.sum fun i hi => hF i hi α β

theorem smul {F : ℝ → LieEnd N} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hF : SmoothM F) :
    SmoothM fun t => g t • F t := fun α β => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hg.mul (hF α β)

end YMFlow.Lib.Taylor.SmoothM

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open YMFlow
variable {N : ℕ}

theorem SmoothM.at {F : ℝ → LieEnd N} (hF : SmoothM F) {j : ℕ} (hj : j ≤ 2) (α β : LieIdx N) :
    ContDiffAt ℝ j (fun t => F t α β) 0 :=
  ((hF α β).of_le (by exact_mod_cast hj)).contDiffAt

theorem tcM_mul {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) {j : ℕ} (hj : j ≤ 2) :
    tcM j (fun t => F t * G t) = ∑ a ∈ Finset.range (j + 1), tcM a F * tcM (j - a) G := by
  ext α β
  simp only [tcM, Matrix.mul_apply, Matrix.sum_apply]
  rw [(YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun γ _ => ((hF α γ).mul (hG γ β)).contDiffAt.of_le (by exact_mod_cast hj))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact YMFlow.Lib.Misc.taylorCoeff_mul (hF.at hj α γ) (hG.at hj γ β)

theorem tcM_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → LieEnd N} (hF : ∀ i ∈ s, SmoothM (F i)) {j : ℕ}
    (hj : j ≤ 2) : tcM j (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, tcM j (F i) := by
  ext α β
  simp only [tcM, Matrix.sum_apply]
  exact (YMFlow.Lib.Taylor.taylorCoeff_sum_Output s _ _ fun i hi => (hF i hi).at hj α β)

theorem tcM_transpose (F : ℝ → LieEnd N) (j : ℕ) : tcM j (fun t => (F t).transpose) = (tcM j F).transpose := by
  ext α β; rfl

theorem tcM_const (M : LieEnd N) (j : ℕ) : tcM j (fun _ => M) = if j = 0 then M else 0 := by
  ext α β
  simp only [tcM, YMFlow.Lib.Misc.tc_const]
  split_ifs <;> rfl

theorem tcM_congr {F G : ℝ → LieEnd N} (h : ∀ᶠ t in 𝓝 0, F t = G t) (j : ℕ) : tcM j F = tcM j G := by
  ext α β
  exact YMFlow.Lib.Misc.taylorCoeff_congr (h.mono fun t ht => by rw [ht]) j

theorem hasDerivAt_Ex_entry (X : Lie N) (α β : LieIdx N) (r : ℝ) :
    HasDerivAt (fun s => YMFlow.Lib.SUChart.Ex X s α β) ((adMat X * YMFlow.Lib.SUChart.Ex X r) α β) r := by
  have h := YMFlow.Lib.SUChart.hasDerivAt_adSUMat_entry X α β r
  simp only [YMFlow.Lib.SUChart.adSUMat_expSU] at h
  exact h

theorem hasDerivAt_mul_Ex_entry (X : Lie N) (M : LieEnd N) (α β : LieIdx N) (r : ℝ) :
    HasDerivAt (fun s => (M * YMFlow.Lib.SUChart.Ex X s) α β) ((M * adMat X * YMFlow.Lib.SUChart.Ex X r) α β) r := by
  have e : (M * adMat X * YMFlow.Lib.SUChart.Ex X r) α β = ∑ γ, M α γ * (adMat X * YMFlow.Lib.SUChart.Ex X r) γ β := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
  show HasDerivAt (fun s => ∑ γ, M α γ * YMFlow.Lib.SUChart.Ex X s γ β) _ r
  rw [e]
  exact HasDerivAt.fun_sum fun γ _ => (hasDerivAt_Ex_entry X γ β r).const_mul (M α γ)

theorem contDiff_mul_Ex_entry (X : Lie N) (α β : LieIdx N) (n : ℕ) :
    ∀ M : LieEnd N, ContDiff ℝ n fun s => (M * YMFlow.Lib.SUChart.Ex X s) α β := by
  induction n with
  | zero =>
    intro M
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hasDerivAt_mul_Ex_entry X M α β s).continuousAt)
  | succ n ih =>
    intro M
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_mul_Ex_entry X M α β s).differentiableAt, by simp, ?_⟩
    have : deriv (fun s => (M * YMFlow.Lib.SUChart.Ex X s) α β) = fun s => (M * adMat X * YMFlow.Lib.SUChart.Ex X s) α β :=
      funext fun s => (hasDerivAt_mul_Ex_entry X M α β s).deriv
    rw [this]
    exact ih (M * adMat X)

theorem iteratedDeriv_mul_Ex_entry (X : Lie N) (α β : LieIdx N) (k : ℕ) :
    ∀ M : LieEnd N, iteratedDeriv k (fun s => (M * YMFlow.Lib.SUChart.Ex X s) α β) = fun s => (M * adMat X ^ k * YMFlow.Lib.SUChart.Ex X s) α β := by
  induction k with
  | zero => intro M; simp
  | succ k ih =>
    intro M
    rw [iteratedDeriv_succ', ]
    have : deriv (fun s => (M * YMFlow.Lib.SUChart.Ex X s) α β) = fun s => (M * adMat X * YMFlow.Lib.SUChart.Ex X s) α β :=
      funext fun s => (hasDerivAt_mul_Ex_entry X M α β s).deriv
    rw [this, ih (M * adMat X), pow_succ', Matrix.mul_assoc M]

theorem contDiff_Ex_entry (X : Lie N) (α β : LieIdx N) (c : ℝ) (n : ℕ) :
    ContDiff ℝ n fun t => YMFlow.Lib.SUChart.Ex X (c * t) α β := by
  have h := contDiff_mul_Ex_entry X α β n 1
  simp only [Matrix.one_mul] at h
  exact h.comp (contDiff_const.mul contDiff_id)

theorem smoothM_Ex (X : Lie N) (c : ℝ) : SmoothM fun t => YMFlow.Lib.SUChart.Ex X (c * t) :=
  fun α β => contDiff_Ex_entry X α β c 2

theorem tcM_Ex (X : Lie N) (c : ℝ) (k : ℕ) :
    tcM k (fun t => YMFlow.Lib.SUChart.Ex X (c * t)) = ((c ^ k / k.factorial : ℝ)) • adMat X ^ k := by
  ext α β
  simp only [tcM, taylorCoeff, Matrix.smul_apply, smul_eq_mul]
  have h := contDiff_mul_Ex_entry X α β k 1
  simp only [Matrix.one_mul] at h
  have e := iteratedDeriv_comp_const_mul h c
  have e2 := iteratedDeriv_mul_Ex_entry X α β k 1
  simp only [Matrix.one_mul] at e2
  rw [show (fun t => YMFlow.Lib.SUChart.Ex X (c * t) α β) = fun x => (fun s => YMFlow.Lib.SUChart.Ex X s α β) (c * x) from rfl, e, e2]
  simp only [mul_zero, YMFlow.Lib.SUChart.Ex_zero, Matrix.mul_one]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}

/-- `‖D^i g(U)‖ ≤ ‖g‖_{C^j}` for `i ≤ j` when the norm is finite. -/
theorem norm_derivX_le_cNorm (g : Field ℤ (SU N) → ℝ) (T : Finset (Link ℤ)) {j : ℕ}
    (hfin : cNorm g T j ≠ ⊤) (U : Field ℤ (SU N)) {i : ℕ} (hij : i ≤ j) :
    ‖derivX g T U i‖ ≤ (cNorm g T j).toReal := by
  have h1 : (‖derivX g T U i‖₊ : ℝ≥0∞) ≤ cNorm g T j :=
    ((le_iSup (fun U => (‖derivX g T U i‖₊ : ℝ≥0∞)) U : _ ≤ supDeriv g T i)).trans
      (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv g T i) i
        (Finset.mem_range.2 (by omega)))
  have h2 := ENNReal.toReal_mono hfin h1
  simpa using h2

theorem norm_iteratedFDeriv_pi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {Z : E → ι → Lie N} {x : E} {n : ℕ} (hZ : ContDiffAt ℝ n Z x) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ f, ‖iteratedFDeriv ℝ n (fun y => Z y f) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n Z x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB0 fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f => ?_
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie N) f).iteratedFDeriv_comp_left
    hZ (i := n) le_rfl
  have e : (iteratedFDeriv ℝ n Z x m) f =
      iteratedFDeriv ℝ n (fun y => Z y f) x m := by
    have : (fun y => Z y f) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie N) f) ∘ Z := rfl
    rw [this, h]
    rfl
  rw [e]
  exact ((iteratedFDeriv ℝ n (fun y => Z y f) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (hB f) (by positivity))

/-- `(t, s) ↦ (s₀a + s₁b, t y)`. -/
def linF (a b y : Lie N) : E3 →L[ℝ] Lie N × Lie N :=
  ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight a) +
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight b)).prod
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight y)

theorem linF_apply (a b y : Lie N) (x : E3) : linF a b y x = (x.2 0 • a + x.2 1 • b, x.1 • y) := rfl

theorem norm_linF_le (a b y : Lie N) : ‖linF a b y‖ ≤ ‖a‖ + ‖b‖ + ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [linF_apply, Prod.norm_def]
  have h0 : |x.2 0| ≤ ‖x‖ := by
    have := norm_le_pi_norm x.2 0
    rw [Real.norm_eq_abs] at this
    exact this.trans (norm_snd_le x)
  have h1 : |x.2 1| ≤ ‖x‖ := by
    have := norm_le_pi_norm x.2 1
    rw [Real.norm_eq_abs] at this
    exact this.trans (norm_snd_le x)
  have h2 : |x.1| ≤ ‖x‖ := by
    have := norm_fst_le x
    rwa [Real.norm_eq_abs] at this
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hy := norm_nonneg y
  refine max_le ?_ ?_
  · calc ‖x.2 0 • a + x.2 1 • b‖ ≤ |x.2 0| * ‖a‖ + |x.2 1| * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖x‖ * ‖a‖ + ‖x‖ * ‖b‖ := by gcongr
      _ ≤ (‖a‖ + ‖b‖ + ‖y‖) * ‖x‖ := by nlinarith [norm_nonneg x]
  · calc ‖x.1 • y‖ = |x.1| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x‖ * ‖y‖ := by gcongr
      _ ≤ (‖a‖ + ‖b‖ + ‖y‖) * ‖x‖ := by nlinarith [norm_nonneg x]

/-- The constant of `Γ`: `Γ_c ≥ 1` and `Γ_c ≥ ‖D^iΓ(0)‖` for `i ≤ 4`. -/
def gamC (N : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range 5, ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖

theorem one_le_gamC : 1 ≤ gamC N := by
  unfold gamC
  have : 0 ≤ ∑ i ∈ Finset.range 5, ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem norm_iteratedFDeriv_Gam_le {i : ℕ} (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖ ≤ gamC N := by
  unfold gamC
  have := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega : i < 5))
  linarith

/-- One link: `‖D^i(Γ ∘ L)(0)‖ ≤ (Γ_c ℓ)^i` for `1 ≤ i ≤ 4`. -/
theorem norm_iteratedFDeriv_Gam_lin_le (a b y : Lie N) {ℓ : ℝ} (hℓ : ‖a‖ + ‖b‖ + ‖y‖ ≤ ℓ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (fun x => YMFlow.Lib.SUChart.Gam (linF a b y x)) 0‖ ≤ (gamC N * ℓ) ^ i := by
  have hG := (YMFlow.Lib.SUChart.contDiffAt_Gam (N := N)).of_le (YMFlow.Lib.Taylor.le_smooth 4)
  have h := iteratedFDeriv_slice (a := (0 : Lie N × Lie N)) (n := 4) hG (linF a b y) hi
  simp only [zero_add] at h
  rw [h]
  have hℓ0 : 0 ≤ ℓ := (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖ + ‖y‖).trans hℓ
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := norm_iteratedFDeriv_Gam_le (N := N) hi
  have h2 : ‖linF a b y‖ ^ i ≤ ℓ ^ i := pow_le_pow_left₀ (by positivity) ((norm_linF_le a b y).trans hℓ) i
  have h3 : gamC N ≤ gamC N ^ i := le_self_pow₀ one_le_gamC (by omega)
  calc ‖iteratedFDeriv ℝ i YMFlow.Lib.SUChart.Gam 0‖ * ‖linF a b y‖ ^ i ≤ gamC N ^ i * ℓ ^ i := by
        apply mul_le_mul (h1.trans h3) h2 (by positivity)
          (pow_nonneg (by linarith [one_le_gamC (N := N)]) _)
    _ = (gamC N * ℓ) ^ i := (mul_pow _ _ _).symm

/-- `F(t,s) = g(exp(s₀v + s₁w) exp(tY) V₀)`. -/
def jointF (g : Field ℤ (SU N) → ℝ) (V0 : Field ℤ (SU N)) (Y v w : Field ℤ (Lie N)) (x : E3) : ℝ :=
  g (expMul (x.2 0 • v + x.2 1 • w) (expMul (x.1 • Y) V0))

/-- The link variables `Γ(s₀v_f + s₁w_f, σY_f)` near `(t₀, 0)`. -/
def zLinks (T : Finset (Link ℤ)) (Y v w : Field ℤ (Lie N)) (x : E3) : T → Lie N :=
  fun f => YMFlow.Lib.SUChart.Gam (linF (v f) (w f) (Y f) x)

theorem zLinks_zero (T : Finset (Link ℤ)) (Y v w : Field ℤ (Lie N)) : zLinks T Y v w 0 = 0 := by
  funext f
  simp only [zLinks, map_zero, Pi.zero_apply]
  exact YMFlow.Lib.SUChart.Gam_zero

theorem contDiffAt_zLinks (T : Finset (Link ℤ)) (Y v w : Field ℤ (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (zLinks T Y v w) 0 := by
  refine contDiffAt_pi' fun f => ?_
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.Gam (N := N)) (linF (v f) (w f) (Y f) 0) := by
    rw [map_zero]; exact YMFlow.Lib.SUChart.contDiffAt_Gam
  exact h.comp 0 (linF (v f) (w f) (Y f)).contDiff.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

theorem SmL_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Ix → Lie N) → ℝ} {B : Ix → Lie N}
    {l : List (Ix × Lie N)} (h : ∀ j ∈ s, SmL n (F j) B l) : SmL n (fun B => ∑ j ∈ s, F j B) B l := by
  unfold SmL at *
  have : sliceX (fun B => ∑ j ∈ s, F j B) B (fieldsL l) = fun y => ∑ j ∈ s, sliceX (F j) B (fieldsL l) y :=
    rfl
  rw [this]
  exact ContDiffAt.sum h

/-- `dD` of a finite sum. -/
theorem dD_sum {ι : Type*} (s : Finset ι) (F : ι → (Ix → Lie N) → ℝ) :
    ∀ (l : List (Ix × Lie N)) (B : Ix → Lie N), (∀ j ∈ s, SmL l.length (F j) B l) →
      dD (fun B => ∑ j ∈ s, F j B) B l = ∑ j ∈ s, dD (F j) B l
  | [], B, _ => by simp [dD_nil]
  | a :: l, B, h => by
    have h1 := hasDerivAt_dD_cons (fun B => ∑ j ∈ s, F j B) B a l (SmL_sum s h)
    have h2 : HasDerivAt (fun r : ℝ => ∑ j ∈ s, dD (F j) (B + r • atI a.1 a.2) l)
        (∑ j ∈ s, dD (F j) B (a :: l)) 0 :=
      HasDerivAt.fun_sum fun j hj => hasDerivAt_dD_cons (F j) B a l (h j hj)
    have hall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j ∈ s, SmL l.length (F j) (B + r • atI a.1 a.2) l := by
      rw [Filter.eventually_all_finset]
      intro j hj
      filter_upwards [SmL_shift (h j hj)] with r hr
      exact hr.of_le (by simp)
    have hev : (fun r : ℝ => dD (fun B => ∑ j ∈ s, F j B) (B + r • atI a.1 a.2) l) =ᶠ[𝓝 0]
        fun r => ∑ j ∈ s, dD (F j) (B + r • atI a.1 a.2) l := by
      filter_upwards [hall] with r hr
      exact dD_sum s F l _ hr
    exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- A set of fields is a neighbourhood of `B` in every slice. -/
def SliceNhd (S : Set (Ix → Lie N)) (B : Ix → Lie N) : Prop :=
  ∀ (k : ℕ) (X : Fin k → (Ix → Lie N)), ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), B + ∑ i, y i • X i ∈ S

omit [DecidableEq Ix] in
/-- The fields which are small at the sites of a finite set form a neighbourhood of `0` in every slice. -/
theorem sliceNhd_small (Y : Finset Ix) {δ : ℝ} (hδ : 0 < δ) :
    SliceNhd {B : Ix → Lie N | ∀ e ∈ Y, ‖B e‖ < δ} 0 := by
  intro k X
  have hc : ∀ e, Continuous fun y : Fin k → ℝ => (0 + ∑ i, y i • X i) e := by
    intro e
    simp only [zero_add, Finset.sum_apply, Pi.smul_apply]
    fun_prop
  have : ∀ e ∈ Y, ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), ‖(0 + ∑ i, y i • X i) e‖ < δ := by
    intro e _
    have h0 : (0 + ∑ i, (0 : Fin k → ℝ) i • X i) e = 0 := by simp
    have := ((hc e).norm.tendsto 0)
    rw [h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  rw [← Filter.eventually_all_finset] at this
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SliceNhd

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

omit [DecidableEq Ix] in
theorem inter {S S' : Set (Ix → Lie N)} {B : Ix → Lie N} (h : SliceNhd S B) (h' : SliceNhd S' B) :
    SliceNhd (S ∩ S') B := fun k X => (h k X).and (h' k X)

end YMFlow.Lib.Taylor.SliceNhd

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- A function which vanishes on a slice neighbourhood of `B` has vanishing derivatives at `B`. -/
theorem dD_eq_zero_of_sliceNhd {F : (Ix → Lie N) → ℝ} {B : Ix → Lie N} {S : Set (Ix → Lie N)}
    (hS : SliceNhd S B) (hF : ∀ B' ∈ S, F B' = 0) (l : List (Ix × Lie N)) : dD F B l = 0 := by
  have hev : sliceX F B (fieldsL l) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hS _ (fieldsL l)] with y hy
    exact hF _ hy
  rw [dD_eq, ((hev.iteratedFDeriv ℝ l.length).eq_of_nhds : _)]
  simp

/-- The extension by zero of a function on a finite set of sites. -/
def extK (K : Finset Ix) (b : K → Lie N) : Ix → Lie N := fun i => if h : i ∈ K then b ⟨i, h⟩ else 0

theorem extK_add (K : Finset Ix) (b b' : K → Lie N) : extK K (b + b') = extK K b + extK K b' := by
  funext i
  unfold extK
  by_cases h : i ∈ K <;> simp [h]

theorem extK_smul (K : Finset Ix) (r : ℝ) (b : K → Lie N) : extK K (r • b) = r • extK K b := by
  funext i
  unfold extK
  by_cases h : i ∈ K <;> simp [h]

theorem extK_zero (K : Finset Ix) : extK K (0 : K → Lie N) = 0 := by
  funext i
  unfold extK
  by_cases h : i ∈ K <;> simp [h]

/-- `extK` as a continuous linear map. -/
def extKL (K : Finset Ix) : (K → Lie N) →L[ℝ] (Ix → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := extK K
      map_add' := extK_add K
      map_smul' := extK_smul K }

theorem extK_single (K : Finset Ix) (k : K) (Y : Lie N) : extK K (Pi.single k Y) = atI k.1 Y := by
  funext i
  unfold extK atI
  by_cases h : i = k.1
  · subst h
    simp
  · have : ∀ h' : i ∈ K, (⟨i, h'⟩ : K) ≠ k := fun h' e => h (congrArg Subtype.val e)
    split_ifs with h'
    · rw [Pi.single_eq_of_ne (this h'), Pi.single_eq_of_ne h]
    · rw [Pi.single_eq_of_ne h]

/-- The expansion of a vector of `K → Lie N` in the basis `u_γ 1_k`. -/
theorem eq_sum_single (K : Finset Ix) (w : K → Lie N) :
    w = ∑ k : K, ∑ γ : LieIdx N, inner ℝ (lieBasis N γ) (w k) • Pi.single k (lieBasis N γ) := by
  funext k'
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single k']
  · simp only [Pi.single_eq_same]
    exact ((lieBasis N).sum_repr' (w k')).symm
  · intro k _ hk
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Pi.single_eq_of_ne (Ne.symm hk), smul_zero]
  · simp

/-- The derivative along one direction is the Fréchet derivative of the restriction to `K`. -/
theorem dD_single_eq_fderiv (T : (Ix → Lie N) → ℝ) (B : Ix → Lie N) (K : Finset Ix)
    (hT : ContDiffAt ℝ 1 (fun b : K → Lie N => T (B + extK K b)) 0) (k : K) (Y : Lie N) :
    dD T B [(k.1, Y)] = fderiv ℝ (fun b : K → Lie N => T (B + extK K b)) 0 (Pi.single k Y) := by
  set g := fun b : K → Lie N => T (B + extK K b)
  have hL : HasDerivAt (fun r : ℝ => r • (Pi.single k Y : K → Lie N)) (Pi.single k Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k Y : K → Lie N)
  have hcomp : HasDerivAt (fun r : ℝ => g (r • Pi.single k Y)) (fderiv ℝ g 0 (Pi.single k Y)) 0 :=
    (hT.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hsm : SmL ([] : List (Ix × Lie N)).length.succ T B [(k.1, Y)] := by
    unfold SmL
    have hlin : sliceX T B (fieldsL [(k.1, Y)]) =
        g ∘ (fun y : Fin 1 → ℝ => y 0 • (Pi.single k Y : K → Lie N)) := by
      funext y
      simp only [sliceX, Function.comp_apply, g, extK_smul, extK_single]
      rw [show (∑ i, y i • fieldsL [(k.1, Y)] i) = y 0 • atI k.1 Y from by
        show (∑ i : Fin 1, y i • fieldsL [(k.1, Y)] i) = _
        rw [Fin.sum_univ_one]; rfl]
    rw [hlin]
    have hl : ContDiff ℝ 1 (fun y : Fin 1 → ℝ => y 0 • (Pi.single k Y : K → Lie N)) := by fun_prop
    have h0 : (fun y : Fin 1 → ℝ => y 0 • (Pi.single k Y : K → Lie N)) 0 = 0 := by simp
    refine ContDiffAt.comp (0 : Fin 1 → ℝ) ?_ hl.contDiffAt
    simp only [Pi.zero_apply, zero_smul]
    exact_mod_cast hT
  have h1 := hasDerivAt_dD_cons T B (k.1, Y) [] hsm
  have hev : (fun r : ℝ => dD T (B + r • atI (k.1, Y).1 (k.1, Y).2) []) = fun r => g (r • Pi.single k Y) := by
    funext r
    simp only [dD_nil, g, extK_smul, extK_single]
  rw [hev] at h1
  exact h1.unique hcomp

/-- **The orbit identity.** If `T` is constant along a curve through `B` which moves the sites of `K` only, with
velocity `v` at `0`, then `Σ_{k∈K} Σ_γ ∂_{(k,γ)}T(B) ⟨u_γ, v_k⟩ = 0`. -/
theorem orbit_sum_eq_zero (T : (Ix → Lie N) → ℝ) (B : Ix → Lie N) (K : Finset Ix)
    (hT : ContDiffAt ℝ 1 (fun b : K → Lie N => T (B + extK K b)) 0) (c : ℝ → K → Lie N) (v : Ix → Lie N)
    (hc0 : c 0 = 0) (hc : HasDerivAt c (fun k : K => v k.1) 0)
    (hinv : ∀ᶠ s in 𝓝 (0 : ℝ), T (B + extK K (c s)) = T B) :
    ∑ k ∈ K, ∑ γ : LieIdx N, dD T B [(k, lieBasis N γ)] * inner ℝ (lieBasis N γ) (v k) = 0 := by
  set g := fun b : K → Lie N => T (B + extK K b)
  have hd : HasDerivAt (fun s => g (c s)) (fderiv ℝ g 0 (fun k : K => v k.1)) 0 := by
    have := (hT.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hc0] at this
    have h2 := this.comp_hasDerivAt (0 : ℝ) hc
    rwa [hc0] at h2
  have hconst : HasDerivAt (fun s => g (c s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (T B)).congr_of_eventuallyEq ?_
    filter_upwards [hinv] with s hs
    exact hs
  have h0 : fderiv ℝ g 0 (fun k : K => v k.1) = 0 := hd.unique hconst
  rw [eq_sum_single K (fun k : K => v k.1), map_sum] at h0
  simp only [map_sum, map_smul, smul_eq_mul] at h0
  rw [← h0, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [dD_single_eq_fderiv T B K hT k, mul_comm]

/-- If `H = Σ_{k,γ} ∂_{(k,γ)}T · G_{kγ}` vanishes on a slice neighbourhood of `B`, then for every list `l` the sum
over the splittings `(p,q)` of `l` of `∂_{p,(k,γ)}T(B) ∂_qG_{kγ}(B)` vanishes. -/
theorem orbit_dD_eq_zero (T : (Ix → Lie N) → ℝ) (B : Ix → Lie N) (K : Finset Ix)
    (G : Ix → LieIdx N → (Ix → Lie N) → ℝ) {S : Set (Ix → Lie N)} (hS : SliceNhd S B)
    (hH : ∀ B' ∈ S, ∑ k ∈ K, ∑ γ : LieIdx N, dD T B' [(k, lieBasis N γ)] * G k γ B' = 0)
    (l : List (Ix × Lie N)) (hT : ∀ k ∈ K, ∀ γ, SmL (l.length + 1) T B (l ++ [(k, lieBasis N γ)]))
    (hG : ∀ k ∈ K, ∀ γ, SmL l.length (G k γ) B l) :
    ∑ k ∈ K, ∑ γ : LieIdx N, ((YMFlow.Lib.Graphs.split l).map fun pq =>
      dD T B (pq.1 ++ [(k, lieBasis N γ)]) * dD (G k γ) B pq.2).sum = 0 := by
  have hF : ∀ k ∈ K, ∀ γ, SmL l.length (fun B' => dD T B' [(k, lieBasis N γ)]) B l := by
    intro k hk γ
    exact SmL_dD T B l [(k, lieBasis N γ)] (hT k hk γ) (by simp)
  have hz := dD_eq_zero_of_sliceNhd hS hH l
  rw [dD_sum K _ l B fun k hk => SmL_sum _ fun γ _ => SmL_mul (hF k hk γ) (hG k hk γ)] at hz
  rw [← hz]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [dD_sum _ _ l B fun γ _ => SmL_mul (hF k hk γ) (hG k hk γ)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [dD_mul _ _ l B (hF k hk γ) (hG k hk γ)]
  congr 1
  refine List.map_congr_left fun pq hpq => ?_
  have hp := YMFlow.Lib.Graphs.perm_of_mem_split l hpq
  have hlen : pq.1.length + pq.2.length = l.length := by simpa using hp.length_eq
  congr 1
  refine dD_append T pq.1 B [(k, lieBasis N γ)] ?_
  refine SmL_sub ((hT k hk γ).of_le (by simp; omega)) fun x hx => ?_
  simp only [List.mem_append, List.mem_singleton] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hp.mem_iff.1 (List.mem_append_left _ hx))
  · exact Or.inr hx

/-- The splittings of a list of two. -/
theorem split_two {α : Type} (i j : α) :
    YMFlow.Lib.Graphs.split [i, j] = [([i, j], []), ([i], [j]), ([j], [i]), ([], [i, j])] := by
  simp [YMFlow.Lib.Graphs.split]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The bilinear form with `𝐞(-Lb k x) = e^{ik·x}`. -/
def Lb : (Dir → ℝ) →L[ℝ] (Dir → ℝ) →L[ℝ] ℝ := (-(2 * π)⁻¹) • dotL

lemma Lb_apply (k x : Dir → ℝ) : Lb k x = -(2 * π)⁻¹ * M3.Extension.kdot k x := by
  simp [Lb, dotL_apply]

lemma fourierChar_Lb (k x : Dir → ℝ) :
    ((Real.fourierChar (-(Lb k x)) : Circle) : ℂ) =
      Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) := by
  rw [Real.fourierChar_apply, Lb_apply]
  congr 1
  have : (2 * π * -(-(2 * π)⁻¹ * M3.Extension.kdot k x)) = M3.Extension.kdot k x := by
    field_simp
  rw [this, mul_comm]

lemma fourierIntegral_Lb (g : (Dir → ℝ) → E) (x : Dir → ℝ) :
    VectorFourier.fourierIntegral Real.fourierChar volume Lb.toLinearMap₁₂ g x =
      ∫ k, Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • g k := by
  unfold VectorFourier.fourierIntegral
  congr 1
  ext k
  rw [Circle.smul_def]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply]
  rw [fourierChar_Lb]

lemma exists_norm_eq_abs (x : Dir → ℝ) : ∃ j, ‖x‖ = |x j| := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun b => ‖x b‖₊)
  refine ⟨j, ?_⟩
  have : ‖x‖₊ = ‖x j‖₊ := by rw [Pi.nnnorm_def, hj]
  rw [← Real.norm_eq_abs, ← coe_nnnorm, this, coe_nnnorm]

lemma kdot_single (j : Dir) (x : Dir → ℝ) : M3.Extension.kdot (Pi.single j 1) x = x j := by
  simp [M3.Extension.kdot, Pi.single_apply]

/-- Decay of the Fourier transform of a smooth function with integrable derivatives:
`‖x‖^N ‖∫ e^{ik·x} g‖ ≤ (4π)^N (N+1) Q` when `∫ ‖D^p g‖ ≤ Q`, `p ≤ N`. -/
lemma fourier_decay [CompleteSpace E] {g : (Dir → ℝ) → E} (hg : ContDiff ℝ ∞ g) (N : ℕ)
    (hint : ∀ p ≤ N, Integrable fun k => ‖iteratedFDeriv ℝ p g k‖) {Q : ℝ}
    (hQ : ∀ p ≤ N, ∫ k, ‖iteratedFDeriv ℝ p g k‖ ≤ Q) (x : Dir → ℝ) :
    ‖x‖ ^ N * ‖∫ k, Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • g k‖ ≤
      (4 * π) ^ N * ((N + 1) * Q) := by
  obtain ⟨j, hj⟩ := exists_norm_eq_abs x
  have h := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (μ := volume) (K := 0)
    (N := (N : ℕ∞)) Lb (f := g) (hg.of_le (by exact_mod_cast le_top))
    (fun k n hk hn => by
      have hk0 : k = 0 := by exact_mod_cast le_antisymm hk bot_le
      subst hk0
      simpa using hint n (by exact_mod_cast hn))
    (k := 0) (n := N) le_rfl le_rfl (Pi.single j 1) x
  rw [norm_iteratedFDeriv_zero, fourierIntegral_Lb, Lb_apply, kdot_single, Pi.norm_single,
    norm_one, one_pow, one_mul, pow_zero, one_mul] at h
  have hsum : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (N + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ ≤ (N + 1) * Q := by
    have : ∀ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (N + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ ≤ Q := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have h1 : p.1 = 0 := by omega
      simp only [h1, pow_zero, one_mul]
      exact hQ p.2 (by omega)
    refine (Finset.sum_le_card_nsmul _ _ Q this).trans (le_of_eq ?_)
    simp
  have hpi : 0 < π := Real.pi_pos
  have e1 : |-(2 * π)⁻¹ * x j| ^ N = ((2 * π)⁻¹) ^ N * ‖x‖ ^ N := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), hj, mul_pow]
  rw [e1] at h
  have h2 : ((2 * π)⁻¹) ^ N * (‖x‖ ^ N *
      ‖∫ k, Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • g k‖) ≤
      ((2 * π)⁻¹) ^ N * ((4 * π) ^ N * ((N + 1) * Q)) := by
    rw [← mul_assoc]
    refine h.trans ?_
    have : ((2 * π)⁻¹) ^ N * (4 * π) ^ N = 2 ^ N := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [← mul_assoc, this]
    simp only [CharP.cast_eq_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma natCast_toNat_five_sub {a : ℤ} (ha : a ≤ 5) : (((5 - a).toNat : ℕ) : ℝ) = 5 - a := by
  have : (((5 - a).toNat : ℕ) : ℤ) = 5 - a := Int.toNat_of_nonneg (by omega)
  have h : ((((5 - a).toNat : ℕ) : ℤ) : ℝ) = ((5 - a : ℤ) : ℝ) := by rw [this]
  push_cast at h
  exact h

/-- The oscillating high part: `‖∫ e^{ik·x} ψ f‖ ≤ K M^C r^{a-4}`. -/
lemma H1_part [CompleteSpace E] {a : ℤ} (ha : a ≤ 5) {C : ℝ} (hC : 0 ≤ C) (B : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → ∀ f : (Dir → ℝ) → E, IsSym a C L B f →
      ∀ x : Dir → ℝ, 1 / 2 ≤ ‖x‖ →
        ‖∫ k, Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • gpsi ‖x‖ f k‖ ≤
          K * Mlog L ‖x‖ ^ C * ‖x‖ ^ ((a : ℝ) - 4) := by
  set N := (5 - a).toNat
  have hN : (N : ℝ) = 5 - a := natCast_toNat_five_sub ha
  set KS := ∑ p ∈ Finset.range (N + 1), Kg B p
  have hKS : 0 ≤ KS := Finset.sum_nonneg fun p _ => Kg_nonneg B p
  have hc4 := c4_nonneg
  refine ⟨(4 * π) ^ N * ((N + 1) * (KS * c4 * 2)), by positivity, fun L hL f hf x hx => ?_⟩
  set r := ‖x‖ with hr
  have hr0 : 0 < r := by linarith
  have hM : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith [one_le_Mlog hL hr0.le]) _
  have hp : ∀ p ≤ N, a + p ≤ 5 := fun p hp => by
    have : (p : ℤ) ≤ N := by exact_mod_cast hp
    have h2 : (N : ℤ) = 5 - a := Int.toNat_of_nonneg (by omega)
    omega
  have hg := contDiff_gpsi hf hr0
  have hann := ann_integrable (ρ₁ := 1 / (2 * r)) (ρ₂ := 1) (s := 5) (Or.inl (by positivity))
  have hint : ∀ p ≤ N, Integrable fun k => ‖iteratedFDeriv ℝ p (gpsi r f) k‖ := by
    intro p hpN
    refine (hann.const_mul (Kg B p * Mlog L r ^ C)).mono'
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.aestronglyMeasurable ?_
    filter_upwards with k
    rw [norm_norm]
    exact norm_iteratedFDeriv_gpsi_le hf hL hC hx (hp p hpN) k
  have hQ : ∀ p ≤ N, ∫ k, ‖iteratedFDeriv ℝ p (gpsi r f) k‖ ≤
      KS * Mlog L r ^ C * (c4 * (2 * r)) := by
    intro p hpN
    have h1 : ∫ k, ‖iteratedFDeriv ℝ p (gpsi r f) k‖ ≤
        ∫ k, Kg B p * Mlog L r ^ C * ann (1 / (2 * r)) 1 5 k :=
      integral_mono (hint p hpN) (hann.const_mul _)
        fun k => norm_iteratedFDeriv_gpsi_le hf hL hC hx (hp p hpN) k
    rw [integral_const_mul] at h1
    have h2 := ann_integral_five (ρ := 1 / (2 * r)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    rw [inv_div, div_one] at h2
    have h3 : Kg B p ≤ KS :=
      Finset.single_le_sum (f := fun p => Kg B p) (fun i _ => Kg_nonneg B i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hpN))
    refine h1.trans ?_
    have := Kg_nonneg B p
    calc Kg B p * Mlog L r ^ C * ∫ k, ann (1 / (2 * r)) 1 5 k ≤
        Kg B p * Mlog L r ^ C * (c4 * (2 * r)) := by gcongr
      _ ≤ _ := by gcongr
  have hd := fourier_decay hg N hint hQ x
  have hpow : r ^ ((a : ℝ) - 4) * r ^ N = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0, hN]
    norm_num
  have key : r ^ N * ‖∫ k, Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • gpsi r f k‖ ≤
      r ^ N * ((4 * π) ^ N * ((N + 1) * (KS * c4 * 2)) * Mlog L r ^ C * r ^ ((a : ℝ) - 4)) := by
    refine hd.trans (le_of_eq ?_)
    rw [show r ^ N * ((4 * π) ^ N * ((N + 1) * (KS * c4 * 2)) * Mlog L r ^ C * r ^ ((a : ℝ) - 4)) =
      (4 * π) ^ N * ((N + 1) * (KS * c4 * 2)) * Mlog L r ^ C * (r ^ ((a : ℝ) - 4) * r ^ N) by ring,
      hpow]
    ring
  exact le_of_mul_le_mul_left key (pow_pos hr0 N)

lemma norm_texp_le' (n : ℕ) (t : ℝ) (B : ℝ) (hB : 1 ≤ B) (ht : |t| ≤ B) :
    ‖texp n (Complex.I * t)‖ ≤ n * B ^ (n - 1) := by
  unfold texp
  calc ‖∑ d ∈ Finset.range n, (Complex.I * t) ^ d / (d.factorial : ℂ)‖
      ≤ ∑ d ∈ Finset.range n, ‖(Complex.I * t) ^ d / (d.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.range n, B ^ (n - 1) := by
        gcongr with d hd
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
        calc |t| ^ d / d.factorial ≤ |t| ^ d := div_le_self (by positivity) h1
          _ ≤ B ^ d := pow_le_pow_left₀ (abs_nonneg _) ht d
          _ ≤ B ^ (n - 1) := pow_le_pow_right₀ hB (by have := Finset.mem_range.1 hd; omega)
    _ = n * B ^ (n - 1) := by simp

lemma log_two_mul_le_Mlog {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    Real.log (2 * r) ≤ Mlog L r := by
  unfold Mlog
  have h1 : Real.log (2 * r) ≤ Real.log (2 * (2 + r)) := Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (2 * (2 + r)) = Real.log 2 + Real.log (2 + r) :=
    Real.log_mul (by norm_num) (by linarith)
  have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

lemma H2_pointwise {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ} {B : ℕ → ℝ}
    {f : (Dir → ℝ) → E} (hf : IsSym a C L B f) (hL : 0 ≤ L) (hC : 0 ≤ C) {x : Dir → ℝ}
    (hx : 1 / 2 ≤ ‖x‖) (k : Dir → ℝ) :
    ‖((χ (4 * esq k) : ℂ) * texp (nT a) (Complex.I * (M3.Extension.kdot k x : ℂ))) •
        gpsi ‖x‖ f k‖ ≤
      (nT a * 4 ^ (nT a - 1) * |B 0|) * Mlog L ‖x‖ ^ C * ‖x‖ ^ (nT a - 1) *
        ann (1 / (2 * ‖x‖)) 1 4 k := by
  set r := ‖x‖ with hr
  set e := nT a
  have hr0 : 0 < r := by linarith
  have hM : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith [one_le_Mlog hL hr0.le]) _
  have hR : 0 ≤ (e * 4 ^ (e - 1) * |B 0|) * Mlog L r ^ C * r ^ (e - 1) *
      ann (1 / (2 * r)) 1 4 k := by
    have := ann_nonneg (1 / (2 * r)) 1 4 k; positivity
  rcases le_or_gt ‖k‖ (1 / r) with hk1 | hk1
  · rw [gpsi_eq_zero_small hr0 f hk1, smul_zero, norm_zero]; exact hR
  rcases lt_or_ge 1 ‖k‖ with hk2 | hk2
  · rw [show gpsi r f k = 0 by simp [gpsi, hf.2.1 k hk2.le], smul_zero, norm_zero]; exact hR
  have hk : 0 < ‖k‖ := lt_trans (by positivity) hk1
  have hann : ann (1 / (2 * r)) 1 4 k = ‖k‖ ^ (-(4 : ℝ)) := by
    refine ann_of_mem (lt_trans ?_ hk1) hk2
    rw [one_div_lt_one_div (by positivity) hr0]; linarith
  rw [hann, norm_smul, norm_mul]
  have hχ1 : ‖(χ (4 * esq k) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := hχ.2.1 (4 * esq k) (by unfold esq; positivity)
    constructor <;> linarith
  have hBt : 1 ≤ 4 * (r * ‖k‖) := by
    rw [one_div, inv_lt_iff_one_lt_mul₀ hr0] at hk1; linarith
  have ht : |M3.Extension.kdot k x| ≤ 4 * (r * ‖k‖) := by
    have := abs_kdot_le k x; rw [hr]; linarith [mul_comm ‖k‖ ‖x‖]
  have h1 := norm_texp_le' e _ _ hBt ht
  have h2 : ‖gpsi r f k‖ ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) * Mlog L r ^ C := by
    unfold gpsi
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_psi_le r k)).trans ?_
    exact norm_f_le hf hL hC hr0 hk1.le hk2
  have h3 : ‖k‖ ^ (e - 1) * ‖k‖ ^ (-(a : ℝ)) ≤ ‖k‖ ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk]
    apply Real.rpow_le_rpow_of_exponent_ge hk hk2
    have := exponent_nT a
    rcases Nat.eq_zero_or_pos e with he | he
    · rw [he]
      have : a ≤ 3 := by
        have : (a - 3).toNat = 0 := he
        omega
      have : (a : ℝ) ≤ 3 := by exact_mod_cast this
      simp; linarith
    · rw [Nat.cast_sub he]
      have : (e : ℤ) = a - 3 := by
        have : 0 < (a - 3).toNat := he
        show ((a - 3).toNat : ℤ) = a - 3
        omega
      have : (e : ℝ) = a - 3 := by exact_mod_cast this
      push_cast; linarith
  calc ‖(χ (4 * esq k) : ℂ)‖ * ‖texp e (Complex.I * (M3.Extension.kdot k x : ℂ))‖ * ‖gpsi r f k‖
      ≤ 1 * (e * (4 * (r * ‖k‖)) ^ (e - 1)) * (|B 0| * ‖k‖ ^ (-(a : ℝ)) * Mlog L r ^ C) := by
        gcongr
    _ = (e * 4 ^ (e - 1) * |B 0|) * Mlog L r ^ C * r ^ (e - 1) *
        (‖k‖ ^ (e - 1) * ‖k‖ ^ (-(a : ℝ))) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- The Taylor terms on the high part: `‖∫ χ T(ik·x) ψ f‖ ≤ K M^{C+1} r^{a-4}`. -/
lemma H2_part [CompleteSpace E] {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (B : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → ∀ f : (Dir → ℝ) → E, IsSym a C L B f →
      ∀ x : Dir → ℝ, 1 / 2 ≤ ‖x‖ →
        ‖∫ k, ((χ (4 * esq k) : ℂ) * texp (nT a) (Complex.I * (M3.Extension.kdot k x : ℂ))) •
          gpsi ‖x‖ f k‖ ≤ K * Mlog L ‖x‖ ^ (C + 1) * ‖x‖ ^ ((a : ℝ) - 4) := by
  set e := nT a
  have hc4 := c4_nonneg
  refine ⟨e * 4 ^ (e - 1) * |B 0| * c4, by positivity, fun L hL f hf x hx => ?_⟩
  set r := ‖x‖ with hr
  have hr0 : 0 < r := by linarith
  have hM1 : 1 ≤ Mlog L r := one_le_Mlog hL hr0.le
  have hM : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith) _
  have hann := ann_integrable (ρ₁ := 1 / (2 * r)) (ρ₂ := 1) (s := 4) (Or.inl (by positivity))
  have h1 := norm_integral_le_of_norm_le (hann.const_mul ((e * 4 ^ (e - 1) * |B 0|) *
    Mlog L r ^ C * r ^ (e - 1))) (Filter.Eventually.of_forall (H2_pointwise hχ hf hL hC hx))
  rw [integral_const_mul, ann_integral_four (by positivity)
    (by rw [div_le_one (by positivity)]; linarith), one_div_one_div] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [he]; simp
  have hpow : r ^ (e - 1) = r ^ ((a : ℝ) - 4) := by
    rw [← Real.rpow_natCast, Nat.cast_sub he]
    have : (e : ℤ) = a - 3 := by
      have : 0 < (a - 3).toNat := he
      show ((a - 3).toNat : ℤ) = a - 3
      omega
    have : (e : ℝ) = a - 3 := by exact_mod_cast this
    rw [this]; ring_nf
  rw [hpow, Real.rpow_add_one (by linarith)]
  have hl := log_two_mul_le_Mlog hL hr0
  have : 0 ≤ r ^ ((a : ℝ) - 4) := by positivity
  calc e * 4 ^ (e - 1) * |B 0| * Mlog L r ^ C * r ^ ((a : ℝ) - 4) * (c4 * Real.log (2 * r))
      ≤ e * 4 ^ (e - 1) * |B 0| * Mlog L r ^ C * r ^ ((a : ℝ) - 4) * (c4 * Mlog L r) := by
        gcongr
    _ = _ := by ring

lemma low_lam_le {L r : ℝ} (hr : 0 < r) {k : Dir → ℝ} (ht : 0 < ‖k‖) (ht1 : ‖k‖ ≤ 1) :
    lam L k ≤ Mlog L r + Real.log (2 / (r * ‖k‖)) := by
  unfold lam Mlog
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), Real.log_div (by norm_num) (by positivity),
    Real.log_mul hr.ne' ht.ne']
  have h1 : Real.log r ≤ Real.log (2 * (2 + r)) := Real.log_le_log hr (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith

lemma low_rpow_eq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (e : ℕ) (a : ℝ) :
    (2 * r * t) ^ e * t ^ (-a) * (2 / (r * t)) ^ (1 / 2 : ℝ) =
      2 ^ e * 2 ^ (1 / 2 : ℝ) * r ^ ((e : ℝ) - 1 / 2) * t ^ (-(a - e + 1 / 2)) := by
  have hu : (2 / (r * t)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, mul_inv, Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr.le, Real.inv_rpow ht.le,
      Real.rpow_neg hr.le, Real.rpow_neg ht.le]
    ring
  have hr' : r ^ e * r ^ (-(1 / 2 : ℝ)) = r ^ ((e : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; ring_nf
  have ht' : t ^ e * t ^ (-a) * t ^ (-(1 / 2 : ℝ)) = t ^ (-(a - e + 1 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
  rw [hu, mul_pow, mul_pow, ← hr', ← ht']
  ring

end YMFlow.Lib.Taylor
