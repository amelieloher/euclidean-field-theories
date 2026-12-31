import YMFlowBridge.Statements.Hessian
import YMFlowBridge.Statements.Group
import YMFlow.Proofs.Convergence
import YM.Push.STATIONARY_UNIFORM.Travel
import YM.Work.F02.Path

/-!
# Proof of T10.2b1

The translation in each Hessian summand gives the difference of the two link bases.
-/

noncomputable section

namespace Bridge.T10_2b1

open YMFlow

private theorem phase_sub (k : Dir → ℝ) (x y : Pt ℤ) :
    Complex.exp (Complex.I * ∑ a, (k a : ℂ) * ((y - x) a : ℂ)) =
      Complex.exp (-(Complex.I * ∑ a, (k a : ℂ) * (x a : ℂ))) *
        Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (y a : ℂ)) := by
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_neg_add, Complex.exp_add]

open YM YM.Lattice YM.Wilson
open scoped Matrix.Norms.Frobenius

private def walkSum {E : Type} [AddCommGroup E] (A : Edge Cover → E)
    (x : Cover) : Walk → E
  | [] => 0
  | d :: w => (if d.neg then - A (d.used x) else A (d.used x)) +
      walkSum A (x + d.vec) w

private theorem travel_one {Gg : Gauge} (x : Cover) (w : Walk) :
    travel (1 : CoverConfig Gg) x w = 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => simp [travel, ih, Step.read]

private theorem travel_deriv {Gg : Gauge} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → CoverConfig Gg) (hU : U 0 = 1)
    (A : Edge Cover → E →L[ℝ] Gg.Mat)
    (hA : ∀ (d : Step) (x : Cover),
      HasFDerivAt (fun a => Gg.mat (d.read (U a) x))
        (if d.neg then - A (d.used x) else A (d.used x)) 0)
    (x : Cover) (w : Walk) :
    HasFDerivAt (fun a => Gg.mat (travel (U a) x w)) (walkSum A x w) 0 := by
  induction w generalizing x with
  | nil => simpa [travel, walkSum] using
      (hasFDerivAt_const (𝕜 := ℝ) (1 : Gg.Mat) (0 : E))
  | cons d w ih =>
    have hread : d.read (1 : CoverConfig Gg) x = 1 := by simp [Step.read]
    simpa only [travel, walkSum, Gauge.mat_mul, hread, hU, travel_one, Gauge.mat_one,
      one_smul, MulOpposite.op_one, add_comm] using! (hA d x).mul' (ih (x + d.vec))

private theorem square_deriv {Gg : Gauge} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → CoverConfig Gg) (hU : U 0 = 1)
    (A : Edge Cover → E →L[ℝ] Gg.Mat)
    (hA : ∀ (d : Step) (x : Cover),
      HasFDerivAt (fun a => Gg.mat (d.read (U a) x))
        (if d.neg then - A (d.used x) else A (d.used x)) 0)
    (p : Plaq ℤ) :
    HasFDerivAt (fun a => Gg.mat (faceValue (U a) p)) (curl A p) 0 := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hs : walkSum A x (square i j) = curl A (x, ⟨(i, j), hij⟩) := by
    change A (x, i) + (A (x + step i, j) +
      (-A (x + step i + step j - step i, i) +
        (-A (x + step i + step j + -step i - step j, j) + 0))) = _
    rw [show x + step i + step j - step i = x + step j from by abel,
      show x + step i + step j + -step i - step j = x from by abel]
    change _ = A (x, i) + A (x + step i, j) - A (x + step j, i) - A (x, j)
    abel
  rw [← hs]
  exact travel_deriv U hU A hA x (square i j)

private theorem curvature_deriv {Gg : Gauge} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → Gg.El) (D : E →L[ℝ] Gg.Color)
    (hV : HasFDerivAt (fun a => Gg.mat (V a))
      (Gg.colorMat.toContinuousLinearMap.comp D) 0) :
    HasFDerivAt (fun a => Gg.curvature (V a)) D 0 := by
  have hskew : HasFDerivAt (fun a => star (Gg.mat (V a)))
      (-(Gg.colorMat.toContinuousLinearMap.comp D)) 0 := by
    convert! hV.star using 1
    ext1 a
    exact (Gg.colorMat_skew (D a)).symm
  have h := (hV.sub hskew).const_smul (1 / 2 : ℝ)
  have hc := Gg.projectColor.toContinuousLinearMap.hasFDerivAt.comp (0 : E) h
  simp only [Function.comp_def] at hc
  unfold Gauge.curvature
  simp only [Gauge.mat_inv]
  convert! hc using 1
  ext1 a
  change D a = Gg.projectColor ((1 / 2 : ℝ) • (Gg.colorMat (D a) - -Gg.colorMat (D a)))
  rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

open YM.RG

private theorem slot_deriv {Gg : Gauge} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → CoverConfig Gg) (hU : U 0 = 1)
    (A : Edge Cover → E →L[ℝ] Gg.Color)
    (hA : ∀ (d : Step) (x : Cover),
      HasFDerivAt (fun a => Gg.mat (d.read (U a) x))
        (let L := Gg.colorMat.toContinuousLinearMap.comp (A (d.used x))
         if d.neg then -L else L) 0)
    (s : Slot) :
    HasFDerivAt (fun a => s.eval (U a)) (curl A (s.offset, s.plaq)) 0 := by
  let M := Gg.colorMat.toContinuousLinearMap
  let B : Edge Cover → E →L[ℝ] Gg.Mat := fun e => M.comp (A e)
  let D := curl A ((s.offset, s.plaq) : Plaq ℤ)
  let V := fun a => faceValue (U a) (s.offset, s.plaq)
  let T := fun a => Gg.mat (travel (U a) 0 s.walk)
  have hT := travel_deriv U hU B hA 0 s.walk
  have ht : T 0 = 1 := by simp [T, hU, travel_one]
  change HasFDerivAt T (walkSum B 0 s.walk) 0 at hT
  have hs : curl B (s.offset, s.plaq) = M.comp D := by
    ext1 a
    simp [curl, B, D]
  have hV : HasFDerivAt (fun a => Gg.mat (V a)) (M.comp D) 0 := by
    rw [← hs]
    exact square_deriv U hU B hA _
  have hC := M.hasFDerivAt.comp (0 : E) (curvature_deriv V D hV)
  have hmul := (hT.mul' hC).mul' hT.star
  have h := Gg.projectColor.toContinuousLinearMap.hasFDerivAt.comp (0 : E) hmul
  unfold Slot.eval Gauge.adjoint Gauge.conjugate
  convert! h using 1
  ext1 a
  change D a = _
  simp [T, V, hU, faceValue, travel_one, M]
  exact (Gg.project_colorMat (D a)).symm

/-! ## Calculus lemmas -/

section Calculus

open Filter Topology

variable {E F₁ F₂ H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem two_apply_eq {φ : E → H} (hφ : ContDiffAt ℝ 2 φ 0) (v w : E) :
    iteratedFDeriv ℝ 2 φ 0 ![v, w] =
      fderiv ℝ (fun a => fderiv ℝ φ a w) 0 v := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : E))).fderiv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [this]
  simp

/-- The second derivative at `0` of a bilinear expression of two `C²` functions which vanish at `0`. -/
theorem hessian_bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] H) {S₁ : E → F₁} {S₂ : E → F₂}
    (h₁ : ContDiffAt ℝ 2 S₁ 0) (h₂ : ContDiffAt ℝ 2 S₂ 0) (z₁ : S₁ 0 = 0) (z₂ : S₂ 0 = 0)
    (v w : E) :
    iteratedFDeriv ℝ 2 (fun a => B (S₁ a) (S₂ a)) 0 ![v, w] =
      B (fderiv ℝ S₁ 0 v) (fderiv ℝ S₂ 0 w) + B (fderiv ℝ S₁ 0 w) (fderiv ℝ S₂ 0 v) := by
  have hφ : ContDiffAt ℝ 2 (fun a => B (S₁ a) (S₂ a)) 0 :=
    (B.contDiff.contDiffAt.comp 0 h₁).clm_apply h₂
  rw [two_apply_eq hφ]
  have hd₁ : ∀ᶠ a in 𝓝 (0 : E), DifferentiableAt ℝ S₁ a :=
    (h₁.eventually (by simp)).mono fun a ha => ha.differentiableAt (by norm_num)
  have hd₂ : ∀ᶠ a in 𝓝 (0 : E), DifferentiableAt ℝ S₂ a :=
    (h₂.eventually (by simp)).mono fun a ha => ha.differentiableAt (by norm_num)
  have heq : (fun a => fderiv ℝ (fun a => B (S₁ a) (S₂ a)) a w) =ᶠ[𝓝 0]
      fun a => B (S₁ a) (fderiv ℝ S₂ a w) + B (fderiv ℝ S₁ a w) (S₂ a) := by
    filter_upwards [hd₁, hd₂] with a ha₁ ha₂
    have := (B.hasFDerivAt_of_bilinear ha₁.hasFDerivAt ha₂.hasFDerivAt).fderiv
    rw [this]
    simp
  rw [heq.fderiv_eq]
  have e₁ : HasFDerivAt S₁ (fderiv ℝ S₁ 0) 0 :=
    (h₁.differentiableAt (by norm_num)).hasFDerivAt
  have e₂ : HasFDerivAt S₂ (fderiv ℝ S₂ 0) 0 :=
    (h₂.differentiableAt (by norm_num)).hasFDerivAt
  have f₁ : HasFDerivAt (fun a => fderiv ℝ S₁ a w) ((fderiv ℝ (fderiv ℝ S₁) 0).flip w) 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ S₁) 0 :=
      (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : E))
  have f₂ : HasFDerivAt (fun a => fderiv ℝ S₂ a w) ((fderiv ℝ (fderiv ℝ S₂) 0).flip w) 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ S₂) 0 :=
      (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : E))
  have := ((B.hasFDerivAt_of_bilinear e₁ f₂).add (B.hasFDerivAt_of_bilinear f₁ e₂)).fderiv
  change fderiv ℝ ((fun y => B (S₁ y) (fderiv ℝ S₂ y w)) + fun y => B (fderiv ℝ S₁ y w) (S₂ y)) 0 v = _
  rw [this]
  simp [z₁, z₂]

/-- Termwise second derivative of a series whose terms have summable `C¹` and `C²` bounds on a ball. -/
theorem iteratedFDeriv_two_tsum {ι : Type*} (g : ι → E → ℝ) (r : ℝ) (hr : 0 < r) (u : ι → ℝ)
    (hu : Summable u)
    (hg : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ContDiffAt ℝ 2 (g t) a)
    (h0 : ∀ t, ‖g t 0‖ ≤ u t)
    (h1 : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ‖fderiv ℝ (g t) a‖ ≤ u t)
    (h2 : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ‖fderiv ℝ (fderiv ℝ (g t)) a‖ ≤ u t) (v w : E) :
    iteratedFDeriv ℝ 2 (fun a => ∑' t, g t a) 0 ![v, w] =
      ∑' t, iteratedFDeriv ℝ 2 (g t) 0 ![v, w] := by
  have hs : IsOpen (Metric.ball (0 : E) r) := Metric.isOpen_ball
  have hc : IsPreconnected (Metric.ball (0 : E) r) := (convex_ball (0 : E) r).isPreconnected
  have h00 : (0 : E) ∈ Metric.ball (0 : E) r := Metric.mem_ball_self hr
  have hd : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, HasFDerivAt (g t) (fderiv ℝ (g t) a) a :=
    fun t a ha => ((hg t a ha).differentiableAt (by norm_num)).hasFDerivAt
  have hsum0 : Summable fun t => g t 0 := Summable.of_norm_bounded hu h0
  have first : ∀ a ∈ Metric.ball (0 : E) r,
      HasFDerivAt (fun y => ∑' t, g t y) (∑' t, fderiv ℝ (g t) a) a := fun a ha =>
    hasFDerivAt_tsum_of_isPreconnected hu hs hc hd h1 h00 hsum0 ha
  have hdd : ∀ t, ∀ a ∈ Metric.ball (0 : E) r,
      HasFDerivAt (fderiv ℝ (g t)) (fderiv ℝ (fderiv ℝ (g t)) a) a := fun t a ha =>
    (((hg t a ha).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsum1 : Summable fun t => fderiv ℝ (g t) 0 :=
    Summable.of_norm_bounded hu (fun t => h1 t 0 h00)
  have second := hasFDerivAt_tsum_of_isPreconnected hu hs hc hdd h2 h00 hsum1 h00
  have heq : fderiv ℝ (fun y => ∑' t, g t y) =ᶠ[nhds (0 : E)] fun a => ∑' t, fderiv ℝ (g t) a := by
    filter_upwards [hs.mem_nhds h00] with a ha using (first a ha).fderiv
  have e1 : fderiv ℝ (fderiv ℝ (fun y => ∑' t, g t y)) 0 = ∑' t, fderiv ℝ (fderiv ℝ (g t)) 0 :=
    heq.fderiv_eq.trans second.fderiv
  -- evaluate at `w` in the second slot, using only series in `E →L[ℝ] ℝ`
  have hψt : ∀ t, ∀ a ∈ Metric.ball (0 : E) r,
      HasFDerivAt (fun a => fderiv ℝ (g t) a w) ((fderiv ℝ (fderiv ℝ (g t)) a).flip w) a := by
    intro t a ha
    simpa using (hdd t a ha).clm_apply (hasFDerivAt_const w a)
  have hψb : ∀ t, ∀ a ∈ Metric.ball (0 : E) r,
      ‖(fderiv ℝ (fderiv ℝ (g t)) a).flip w‖ ≤ u t * ‖w‖ := by
    intro t a ha
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((ContinuousLinearMap.opNorm_nonneg _).trans (h2 t a ha)) (norm_nonneg w))
      fun x => ?_
    have := (fderiv ℝ (fderiv ℝ (g t)) a).le_opNorm₂ x w
    calc ‖(fderiv ℝ (fderiv ℝ (g t)) a).flip w x‖ ≤ ‖fderiv ℝ (fderiv ℝ (g t)) a‖ * ‖x‖ * ‖w‖ := this
      _ ≤ u t * ‖x‖ * ‖w‖ := by
        have := h2 t a ha
        gcongr
      _ = u t * ‖w‖ * ‖x‖ := by ring
  have hψ0 : Summable fun t => fderiv ℝ (g t) 0 w := by
    refine Summable.of_norm_bounded (hu.mul_right ‖w‖) fun t => ?_
    calc ‖fderiv ℝ (g t) 0 w‖ ≤ ‖fderiv ℝ (g t) 0‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ u t * ‖w‖ := mul_le_mul_of_nonneg_right (h1 t 0 h00) (norm_nonneg _)
  have third := hasFDerivAt_tsum_of_isPreconnected (hu.mul_right ‖w‖) hs hc hψt hψb h00 hψ0 h00
  have hfun : (fun a => fderiv ℝ (fun y => ∑' t, g t y) a w) =ᶠ[nhds (0 : E)]
      fun a => ∑' t, fderiv ℝ (g t) a w := by
    filter_upwards [hs.mem_nhds h00] with a ha
    have hsa : Summable fun t => fderiv ℝ (g t) a :=
      Summable.of_norm_bounded hu (fun t => h1 t a ha)
    rw [(first a ha).fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ w).map_tsum hsa
  have fourth : HasFDerivAt (fun a => fderiv ℝ (fun y => ∑' t, g t y) a w)
      (∑' t, (fderiv ℝ (fderiv ℝ (g t)) 0).flip w) 0 := third.congr_of_eventuallyEq hfun
  have fifth : HasFDerivAt (fun a => fderiv ℝ (fun y => ∑' t, g t y) a w)
      ((fderiv ℝ (fderiv ℝ (fun y => ∑' t, g t y)) 0).flip w) 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => ∑' t, g t y)) 0 :=
      (heq.differentiableAt_iff).2 second.differentiableAt
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : E))
  have hsame := fifth.unique fourth
  have hsw : Summable fun t => (fderiv ℝ (fderiv ℝ (g t)) 0).flip w := by
    refine Summable.of_norm_bounded (hu.mul_right ‖w‖) fun t => hψb t 0 h00
  have hv := (ContinuousLinearMap.apply ℝ ℝ v).map_tsum hsw
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hl : fderiv ℝ (fderiv ℝ (fun y => ∑' t, g t y)) 0 v w =
      ((fderiv ℝ (fderiv ℝ (fun y => ∑' t, g t y)) 0).flip w) v := rfl
  rw [hl, hsame]
  simp only [ContinuousLinearMap.apply_apply] at hv
  rw [hv]
  refine tsum_congr fun t => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

theorem iteratedFDeriv_two_tsum' {ι : Type*} (g : ι → E → ℝ) (r : ℝ) (hr : 0 < r) (u : ι → ℝ)
    (hu : Summable u)
    (hg : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ContDiffAt ℝ 2 (g t) a)
    (h0 : ∀ t, ‖g t 0‖ ≤ u t)
    (h1 : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ 1 (g t) a‖ ≤ u t)
    (h2 : ∀ t, ∀ a ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ 2 (g t) a‖ ≤ u t) (v w : E) :
    iteratedFDeriv ℝ 2 (fun a => ∑' t, g t a) 0 ![v, w] =
      ∑' t, iteratedFDeriv ℝ 2 (g t) 0 ![v, w] := by
  refine iteratedFDeriv_two_tsum g r hr u hu hg h0 (fun t a ha => ?_) (fun t a ha => ?_) v w
  · rw [← norm_iteratedFDeriv_one]
    exact h1 t a ha
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2 t a ha

end Calculus

/-! ## Reduction of the cover to a torus, and jets of the slots -/

section Torus

open YM.Push.Uniform YM.Work.F02
open scoped Matrix.Norms.Frobenius ContDiff

variable {Gg : YM.Gauge}

/-- The side `2 L + 1` of the torus which contains the box of radius `L`. -/
def sd (L : ℕ) : YM.Lattice.Side := ⟨2 * L + 1, Nat.succ_pos _⟩

/-- The restriction of a cover field to the torus of side `2 L + 1` (centred box). -/
def restr (L : ℕ) (U : CoverConfig Gg) : YM.Wilson.Config Gg (sd L) := fun e => U (YM.Lattice.lift e.1, e.2)

theorem lift_wrap_box (L : ℕ) (x : Cover) (hx : ∀ j, (x j).natAbs ≤ L) :
    lift (wrap (sd L) x) = x := by
  refine lift_eq_iff.mpr ⟨rfl, fun j => ?_⟩
  have := hx j
  change -((2 * L + 1 : ℕ) : ℤ) < 2 * x j ∧ 2 * x j ≤ ((2 * L + 1 : ℕ) : ℤ)
  push_cast
  omega

theorem expandAt_restr (L : ℕ) (U : CoverConfig Gg) (e : Edge Cover) (he : ∀ j, (e.1 j).natAbs ≤ L) :
    expandAt (0 : YM.Lattice.Site (sd L)) (restr L U) e = U e := by
  change U (lift (wrap (sd L) e.1 + 0), e.2) = U e
  rw [add_zero, lift_wrap_box L _ he]

theorem vec_natAbs_le (d : Step) (j : Axis) : (((d.vec : Cover) j)).natAbs ≤ 1 := by
  unfold Step.vec
  by_cases h : j = d.dir <;> by_cases hn : d.neg = true <;> simp [step_apply, h, hn]

theorem add_vec_natAbs_le (x : Cover) (d : Step) (j : Axis) :
    ((x + (d.vec : Cover)) j).natAbs ≤ (x j).natAbs + 1 := by
  have := vec_natAbs_le d j
  simp only [Pi.add_apply]
  omega

theorem visits_bound (w : Walk) (x : Cover) (j : Axis) :
    ∀ y ∈ visits x w, (y j).natAbs ≤ (x j).natAbs + w.length := by
  induction w generalizing x with
  | nil => intro y hy; simp [visits] at hy; subst hy; simp
  | cons d w ih =>
    intro y hy
    simp only [visits, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · have h1 := ih (x + (d.vec : Cover)) y hy
      have h2 := add_vec_natAbs_le x d j
      simp only [List.length_cons]
      omega

theorem stop_bound (w : Walk) (x : Cover) (j : Axis) :
    ((YM.Lattice.stop x w) j).natAbs ≤ (x j).natAbs + w.length := by
  induction w generalizing x with
  | nil => simp [YM.Lattice.stop]
  | cons d w ih =>
    have h1 := ih (x + (d.vec : Cover))
    have h2 := add_vec_natAbs_le x d j
    simp only [YM.Lattice.stop, List.length_cons]
    omega

theorem travel_restr (L : ℕ) (U : CoverConfig Gg) (w : Walk) (hw : w.length ≤ L) :
    travel (restr L U) (0 : YM.Lattice.Site (sd L)) w = travel U 0 w := by
  have h1 : travel (expandAt (0 : YM.Lattice.Site (sd L)) (restr L U)) 0 w = travel (restr L U) (0 : YM.Lattice.Site (sd L)) w := by
    rw [travel_at]; simp
  rw [← h1]
  refine travel_local 0 w _ _ fun e he _ => ?_
  refine expandAt_restr L U e fun j => ?_
  have := visits_bound w 0 j e.1 he
  simp at this
  omega

theorem eval_restr (L : ℕ) (a : Slot) (U : CoverConfig Gg) (hL : a.length ≤ L) :
    a.eval U = a.atSite (restr L U) (0 : YM.Lattice.Site (sd L)) := by
  unfold Slot.atSite
  refine (a.covered _ U fun e he _ => expandAt_restr L U e fun j => ?_).symm
  have hs : ∀ y ∈ a.stencil, (y j).natAbs ≤ a.length := by
    intro y hy
    unfold Slot.stencil at hy
    simp only [Finset.mem_union, List.mem_toFinset] at hy
    have hoff : ((a.offset) j).natAbs ≤ a.walk.length := by
      have := stop_bound a.walk 0 j
      simpa [Slot.offset] using this
    unfold Slot.length
    rcases hy with hy | hy
    · have := visits_bound a.walk 0 j y hy
      simp at this
      omega
    · have := visits_bound (square a.plaq.val.1 a.plaq.val.2) a.offset j y hy
      simp [square] at this
      omega
  have := hs e.1 he
  omega

theorem faceValue_restr (L : ℕ) (U : CoverConfig Gg) (q : PlaqAxes) (hL : 4 ≤ L) :
    faceValue U ((0 : Cover), q) = faceValue (restr L U) ((0 : YM.Lattice.Site (sd L)), q) := by
  unfold faceValue
  have := travel_restr L U (square q.val.1 q.val.2) (by simpa [square] using hL)
  simpa using this.symm

/-- The constant of the jets of a slot. -/
def slotK (Gg : YM.Gauge) (σ C : ℝ) : ℝ :=
  ‖colorReal Gg‖ * composeCost 2 (slotConst Gg * (1 + (2 : ℝ) ^ 2 / radius σ) ^ 2) C

theorem slot_allows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) {C : ℝ}
    (U : E → CoverConfig Gg) (x : E) (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) (a : Slot) :
    Allows 2 (fun y => a.eval (U y)) x (slotK Gg σ C * Real.exp (σ * a.length)) := by
  have hŪ : ∀ i : Edge (YM.Lattice.Site (sd a.length)),
      Allows 2 (fun y => Gg.mat (restr a.length (U y) i)) x C := fun i => hU (YM.Lattice.lift i.1, i.2)
  have hamb := allows_ambient hŪ
  have hent := slotExt_contDiff (G := Gg) a (0 : YM.Lattice.Site (sd a.length))
  have hbd : ∀ M ∈ Metric.ball (physical (restr a.length (U x))) (radius σ),
      ‖slotExt a (0 : YM.Lattice.Site (sd a.length)) M‖ ≤ slotConst Gg * Real.exp (σ * a.length) :=
    fun M hM => slotExt_bound _ hσ M (Metric.ball_subset_closedBall hM) a 0
  have h1 := allows_real_of_entire 2 hent (radius_pos hσ) hbd
  have h2 := Allows.comp (f := fun y => physical (restr a.length (U y))) h1 hamb
  have h3 := h2.linear (colorReal Gg) (le_refl _)
  refine (h3.germ (Filter.Eventually.of_forall fun y => ?_)).mono ?_
  · change colorReal Gg (slotExt a 0 (physical (restr a.length (U y)))) = a.eval (U y)
    rw [slotExt_physical, colorReal_up, eval_restr a.length a (U y) le_rfl]
  · unfold slotK composeCost
    apply le_of_eq
    ring

end Torus

/-! ## The chart family of links -/

section Letters

open YM.Push.Uniform YM.Work.F02
open scoped Matrix.Norms.Frobenius ContDiff

variable {n : ℕ}

/-- The matrix of a Lie algebra element, as a continuous linear map. -/
def lieMatL (n : ℕ) : Lie (n + 2) →L[ℝ] (G n).Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Lie.mat X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The matrix of the exponential chart. -/
def expMat (n : ℕ) (Z : Lie (n + 2)) : (G n).Mat := NormedSpace.exp (lieMatL n Z)

theorem mat_toEl_expSU (Z : Lie (n + 2)) : (G n).mat (toEl (expSU Z)) = expMat n Z := rfl

theorem expMat_contDiffAt (Z : Lie (n + 2)) : ContDiffAt ℝ ω (expMat n) Z := by
  have h1 : AnalyticAt ℝ (NormedSpace.exp (𝔸 := (G n).Mat)) (lieMatL n Z) := NormedSpace.exp_analytic _
  exact (h1.comp ((lieMatL n).analyticAt Z)).contDiffAt

/-- The coordinate at the link `e` of a field supported in `X` (zero if `e ∉ X`). -/
def projL (n : ℕ) (X : Finset (Link ℤ)) (e : Link ℤ) : (X → Lie (n + 2)) →L[ℝ] Lie (n + 2) :=
  if h : e ∈ X then ContinuousLinearMap.proj ⟨e, h⟩ else 0

theorem extendZero_eq_projL (X : Finset (Link ℤ)) (y : X → Lie (n + 2)) (e : Link ℤ) :
    extendZero X y e = projL n X e y := by
  unfold extendZero projL
  split_ifs <;> rfl

theorem norm_projL_le (X : Finset (Link ℤ)) (e : Link ℤ) (y : X → Lie (n + 2)) :
    ‖projL n X e y‖ ≤ ‖y‖ := by
  unfold projL
  split_ifs with h
  · exact norm_le_pi_norm y ⟨e, h⟩
  · simp

theorem opNorm_projL_le (X : Finset (Link ℤ)) (e : Link ℤ) : ‖projL n X e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simpa using norm_projL_le X e y

/-- The field `exp(extend y) · 1` read on the cover. -/
def baseField (n : ℕ) (X : Finset (Link ℤ)) (y : X → Lie (n + 2)) : CoverConfig (G n) :=
  fun e => toEl (expSU (projL n X e y))

theorem read_expMul_one (X : Finset (Link ℤ)) (y : X → Lie (n + 2)) :
    read (expMul (extendZero X y) (1 : Field ℤ (SU (n + 2)))) = baseField n X y := by
  funext e
  change toEl (expSU (extendZero X y e) * 1) = _
  rw [mul_one, extendZero_eq_projL]
  rfl

/-- Uniform jets of the matrices of the links of the chart family. -/
theorem baseField_allows (n : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (X : Finset (Link ℤ)) (x : X → Lie (n + 2)), ‖x‖ ≤ 1 →
    ∀ e : Edge Cover, Allows 2 (fun y => (G n).mat (baseField n X y e)) x C₀ := by
  obtain ⟨K, hK0, hK⟩ := exists_allows (E := Lie (n + 2)) (f := expMat n)
    (isCompact_closedBall (0 : Lie (n + 2)) 1) (fun z _ => expMat_contDiffAt z) 2
  refine ⟨composeCost 2 K 1, by unfold composeCost; positivity, fun X x hx e => ?_⟩
  have hf : Allows 2 (fun y : X → Lie (n + 2) => projL n X e y) x 1 :=
    allows_linear (opNorm_projL_le X e) ((norm_projL_le X e x).trans hx)
  have hg := hK (projL n X e x) (by
    rw [mem_closedBall_zero_iff]; exact (norm_projL_le X e x).trans hx)
  exact Allows.comp (f := fun y : X → Lie (n + 2) => projL n X e y) hg hf

theorem pull_allows {Gg : YM.Gauge} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {C : ℝ}
    {W : E → CoverConfig Gg} (hW : ∀ e, Allows 2 (fun y => Gg.mat (W y e)) x C) (s : Signed) :
    ∀ e, Allows 2 (fun y => Gg.mat (pull s 0 (W y) e)) x C := by
  intro e
  unfold pull Step.read
  by_cases hd : ((posDir e.2).rotate s).neg = true
  · simp only [hd, if_true]
    exact Allows.inverse (f := fun y => W y (((posDir e.2).rotate s).used (affine s 0 e.1))) (hW _)
  · simp only [hd]
    exact hW _

section AllowsLemmas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem allows_prod : ∀ {k : ℕ} {f : Fin k → E → ℝ} {B : Fin k → ℝ}, (∀ j, Allows 2 (f j) x (B j)) →
    Allows 2 (fun y => ∏ j, f j y) x (4 ^ k * ∏ j, B j)
  | 0, f, B, _ => by
    simpa using allows_const (n := 2) x (v := (1 : ℝ)) (C := 1) (by simp)
  | k + 1, f, B, h => by
    have h1 := Allows.bilinear (ContinuousLinearMap.mul ℝ ℝ) (h 0)
      (allows_prod (f := fun j => f j.succ) (B := fun j => B j.succ) fun j => h j.succ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    refine (h1.germ (Filter.Eventually.of_forall fun y => ?_)).mono (le_of_eq ?_)
    · simp [Fin.prod_univ_succ]
    · simp only [Fin.prod_univ_succ]
      ring

/-- The `j`-th coordinate of a colour vector as a linear map of norm one. -/
def coordL (Gg : YM.Gauge) (j : Gg.ColorIndex) : Gg.Color →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun Gg.ColorIndex ℝ j)

theorem coordL_apply {Gg : YM.Gauge} (j : Gg.ColorIndex) (c : Gg.Color) : coordL Gg j c = c j := by
  simp [coordL, EuclideanSpace.inner_single_left]

theorem norm_coordL_le (Gg : YM.Gauge) (j : Gg.ColorIndex) : ‖coordL Gg j‖ ≤ 1 := by
  simp [coordL]

end AllowsLemmas

section AtomAllows

open YM.Push.Uniform YM.Work.F02

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {Gg : YM.Gauge}

theorem atom_allows {σ C : ℝ} (hσ : 0 < σ) {k : ℕ} (a : Atom Gg k) (U : E → CoverConfig Gg)
    (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) :
    Allows 2 (fun y => a.poly fun j => (a.leg j).eval (U y)) x
      (4 ^ k * slotK Gg σ C ^ k * a.budget σ) := by
  have hl : ∀ (b : Fin k → Gg.ColorIndex) (i : Fin k),
      Allows 2 (fun y => coordL Gg (b i) ((a.leg i).eval (U y))) x
        (1 * (slotK Gg σ C * Real.exp (σ * (a.leg i).length))) := fun b i =>
    Allows.linear (coordL Gg (b i)) (slot_allows hσ U x hU (a.leg i)) (norm_coordL_le Gg (b i))
  have hsum := allows_sum (s := Finset.univ) (n := 2) (x := x)
    (f := fun b y => a.coeff b * ∏ i, coordL Gg (b i) ((a.leg i).eval (U y)))
    (C := fun b => |a.coeff b| * (4 ^ k * ∏ i, (1 * (slotK Gg σ C * Real.exp (σ * (a.leg i).length)))))
    fun b _ => (allows_prod (hl b)).smul (a.coeff b)
  refine (hsum.germ (Filter.Eventually.of_forall fun y => ?_)).mono (le_of_eq ?_)
  · simp only [Atom.poly, coordL_apply]
  · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
      ← Real.exp_sum, ← Finset.mul_sum, Atom.budget, Atom.magnitude, Atom.length]
    rw [← Finset.sum_mul]
    push_cast
    ring

theorem face_mat_allows {C : ℝ} (U : E → CoverConfig Gg)
    (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) (q : PlaqAxes) :
    Allows 2 (fun y => Gg.mat (faceValue (U y) ((0 : Cover), q))) x (travelCost Gg 2 4 C) := by
  have hŪ : ∀ i : Edge (YM.Lattice.Site (sd 4)),
      Allows 2 (fun y => Gg.mat (restr 4 (U y) i)) x C := fun i => hU (YM.Lattice.lift i.1, i.2)
  have ht := travel_jets (n := sd 4) (N := 2) hŪ (w := square q.val.1 q.val.2)
    (0 : YM.Lattice.Site (sd 4)) (a := 4) (by simp [square])
  refine ht.germ (Filter.Eventually.of_forall fun y => ?_)
  show Gg.mat (faceValue (restr 4 (U y)) ((0 : YM.Lattice.Site (sd 4)), q)) = _
  rw [← faceValue_restr 4 (U y) q le_rfl]

theorem face_price_allows {C : ℝ} (U : E → CoverConfig Gg)
    (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) (q : PlaqAxes) :
    Allows 2 (fun y => Gg.price (faceValue (U y) ((0 : Cover), q))) x
      (priceCost Gg (travelCost Gg 2 4 C)) :=
  Allows.price (f := fun y => faceValue (U y) ((0 : Cover), q)) (face_mat_allows U hU q)

/-- The term of kind `k`, as a function of the (already pulled) cover field. -/
def wBody (R : PathData Gg) (c : Clip) (α : ℝ) : WKind → CoverConfig Gg → ℝ
  | .plaq q, V => (Fintype.card Signed : ℝ)⁻¹ * (c.direct * Gg.chord (faceValue V (0, q)) ^ 2 / 2)
  | .row q i i', V => (Fintype.card Signed : ℝ)⁻¹ *
      ((R.row q i).1 * (R.row q i').1 *
        inner ℝ ((R.row q i).2.eval V) ((R.row q i').2.eval V) / 2)
  | .cubic k, V => (Fintype.card Signed : ℝ)⁻¹ *
      (R.cubic k).poly fun j => ((R.cubic k).leg j).eval V
  | .quartic k, V => (Fintype.card Signed : ℝ)⁻¹ *
      (R.quartic k).poly fun j => ((R.quartic k).leg j).eval V
  | .loop k, V => (Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
      (R.loop k).poly fun j => ((R.loop k).leg j).eval V

theorem wTerm_eq (R : PathData Gg) (c : Clip) (α : ℝ) (t : Signed × WKind) (V : CoverConfig Gg) :
    wTerm R c α t V = wBody R c α t.2 (pull t.1 0 V) := by
  rcases t with ⟨s, k⟩
  cases k <;> rfl

/-- The summable majorant of the jets of the terms. -/
def termBound (R : PathData Gg) (c : Clip) (α σ C : ℝ) : WKind → ℝ
  | .plaq _ => |(Fintype.card Signed : ℝ)⁻¹ * c.direct| * priceCost Gg (travelCost Gg 2 4 C)
  | .row q i i' => |(Fintype.card Signed : ℝ)⁻¹| * (2 * slotK Gg σ C ^ 2) *
      ((|(R.row q i).1| * Real.exp (σ * (R.row q i).2.length)) *
        (|(R.row q i').1| * Real.exp (σ * (R.row q i').2.length)))
  | .cubic k => |(Fintype.card Signed : ℝ)⁻¹| * (4 ^ 3 * slotK Gg σ C ^ 3 * (R.cubic k).budget σ)
  | .quartic k => |(Fintype.card Signed : ℝ)⁻¹| * (4 ^ 4 * slotK Gg σ C ^ 4 * (R.quartic k).budget σ)
  | .loop k => |(Fintype.card Signed : ℝ)⁻¹ * α⁻¹| * (4 ^ 2 * slotK Gg σ C ^ 2 * (R.loop k).budget σ)

theorem wBody_allows (R : PathData Gg) (c : Clip) (α : ℝ) {σ C : ℝ} (hσ : 0 < σ) (k : WKind)
    (U : E → CoverConfig Gg) (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) :
    Allows 2 (fun y => wBody R c α k (U y)) x (termBound R c α σ C k) := by
  cases k with
  | plaq q =>
    have h := (face_price_allows U hU q).smul ((Fintype.card Signed : ℝ)⁻¹ * c.direct)
    refine (h.germ (Filter.Eventually.of_forall fun y => ?_)).mono (le_of_eq rfl)
    simp only [wBody, Gauge.chord_price]
    ring
  | row q i i' =>
    have h1 := slot_allows hσ U x hU (R.row q i).2
    have h2 := slot_allows hσ U x hU (R.row q i').2
    have h := (Allows.bilinear (innerSL ℝ : Gg.Color →L[ℝ] Gg.Color →L[ℝ] ℝ) h1 h2
      (norm_innerSL_le (𝕜 := ℝ))).smul ((Fintype.card Signed : ℝ)⁻¹ * ((R.row q i).1 * (R.row q i').1 / 2))
    refine (h.germ (Filter.Eventually.of_forall fun y => ?_)).mono (le_of_eq ?_)
    · simp only [wBody, smul_eq_mul]
      change _ = _ * (_ * _ * inner ℝ _ _ / 2)
      rw [show ((innerSL ℝ) ((R.row q i).2.eval (U y))) ((R.row q i').2.eval (U y)) =
        inner ℝ ((R.row q i).2.eval (U y)) ((R.row q i').2.eval (U y)) from rfl]
      ring
    · simp only [termBound, abs_mul, abs_div, abs_two]
      ring
  | cubic k =>
    have h := (atom_allows hσ (R.cubic k) U hU (x := x)).smul (Fintype.card Signed : ℝ)⁻¹
    exact (h.germ (Filter.Eventually.of_forall fun y => rfl)).mono (le_of_eq (by simp [termBound]))
  | quartic k =>
    have h := (atom_allows hσ (R.quartic k) U hU (x := x)).smul (Fintype.card Signed : ℝ)⁻¹
    exact (h.germ (Filter.Eventually.of_forall fun y => rfl)).mono (le_of_eq (by simp [termBound]))
  | loop k =>
    have h := (atom_allows hσ (R.loop k) U hU (x := x)).smul ((Fintype.card Signed : ℝ)⁻¹ * α⁻¹)
    refine (h.germ (Filter.Eventually.of_forall fun y => ?_)).mono (le_of_eq (by simp [termBound]))
    simp only [wBody]
    ring

end AtomAllows

end Letters

/-! ## Sums over the kinds of terms -/

/-- The inverse of `wkindEquiv`. -/
def wkindInv : PlaqAxes ⊕ ((PlaqAxes × ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) → WKind
  | Sum.inl q => .plaq q
  | Sum.inr (Sum.inl p) => .row p.1 p.2.1 p.2.2
  | Sum.inr (Sum.inr (Sum.inl k)) => .cubic k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .quartic k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .loop k

/-- The kinds of terms as a nested sum of types. -/
def wkindEquiv : WKind ≃ PlaqAxes ⊕ ((PlaqAxes × ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) where
  toFun
    | .plaq q => Sum.inl q
    | .row q i i' => Sum.inr (Sum.inl (q, i, i'))
    | .cubic k => Sum.inr (Sum.inr (Sum.inl k))
    | .quartic k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .loop k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun := wkindInv
  left_inv k := by cases k <;> rfl
  right_inv k := by
    rcases k with q | p | k | k | k <;> rfl

theorem summable_wkind {E : Type} [NormedAddCommGroup E] {g : WKind → E}
    (h1 : Summable fun p : PlaqAxes × ℕ × ℕ => g (.row p.1 p.2.1 p.2.2))
    (h2 : Summable fun k : ℕ => g (.cubic k)) (h3 : Summable fun k : ℕ => g (.quartic k))
    (h4 : Summable fun k : ℕ => g (.loop k)) : Summable g := by
  have h34 : Summable ((g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) := Summable.sum _ h3 h4
  have h234 : Summable ((g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr) := Summable.sum _ h2 h34
  have h1234 : Summable ((g ∘ wkindInv) ∘ Sum.inr) := Summable.sum _ h1 h234
  have := Summable.sum (g ∘ wkindInv) (Summable.of_finite) h1234
  exact (wkindEquiv.symm.summable_iff).1 this

theorem tsum_wkind {E : Type} [NormedAddCommGroup E] {g : WKind → E}
    (h1 : Summable fun p : PlaqAxes × ℕ × ℕ => g (.row p.1 p.2.1 p.2.2))
    (h2 : Summable fun k : ℕ => g (.cubic k)) (h3 : Summable fun k : ℕ => g (.quartic k))
    (h4 : Summable fun k : ℕ => g (.loop k)) :
    ∑' k, g k = ∑ q : PlaqAxes, g (.plaq q) + ∑' p : PlaqAxes × ℕ × ℕ, g (.row p.1 p.2.1 p.2.2) +
      ∑' k : ℕ, g (.cubic k) + ∑' k : ℕ, g (.quartic k) + ∑' k : ℕ, g (.loop k) := by
  have h34 : Summable ((g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) := Summable.sum _ h3 h4
  have h234 : Summable ((g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr) := Summable.sum _ h2 h34
  have h1234 : Summable ((g ∘ wkindInv) ∘ Sum.inr) := Summable.sum _ h1 h234
  have t0 : ∑' k, g k = ∑' c, (g ∘ wkindInv) c := (wkindEquiv.symm.tsum_eq g).symm
  have t1 := Summable.tsum_sum (f := g ∘ wkindInv) Summable.of_finite h1234
  have t2 := Summable.tsum_sum (f := (g ∘ wkindInv) ∘ Sum.inr) h1 h234
  have t3 := Summable.tsum_sum (f := (g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr) h2 h34
  have t4 := Summable.tsum_sum (f := (g ∘ wkindInv) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) h3 h4
  have t5 : ∑' q : PlaqAxes, (g ∘ wkindInv) (Sum.inl q) = ∑ q : PlaqAxes, g (.plaq q) := tsum_fintype _
  rw [t0, t1, t5]
  simp only [Function.comp_apply] at t2 t3 t4 ⊢
  rw [t2, t3, t4]
  simp only [add_assoc]
  rfl

theorem termBound_summable {Gg : YM.Gauge} (R : PathData Gg) (c : Clip) (α σ C Cb Λ : ℝ)
    (hB : R.Bounds c σ Cb Λ) : Summable (termBound R c α σ C) := by
  have hrow : Summable fun p : PlaqAxes × ℕ × ℕ => termBound R c α σ C (.row p.1 p.2.1 p.2.2) := by
    let b : PlaqAxes → ℕ → ℝ := fun q i => |(R.row q i).1| * Real.exp (σ * (R.row q i).2.length)
    let K : ℝ := |(Fintype.card Signed : ℝ)⁻¹| * (2 * slotK Gg σ C ^ 2)
    have hb : ∀ q i, 0 ≤ b q i := fun q i => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hq : ∀ q, Summable (b q) := fun q => (hB.rows q).2.1
    have h1 : ∀ q, Summable fun x : ℕ × ℕ => K * (b q x.1 * b q x.2) := fun q =>
      (Summable.mul_of_nonneg (hq q) (hq q) (fun i => hb q i) (fun i => hb q i)).mul_left K
    have hK : 0 ≤ K := by positivity
    refine (summable_prod_of_nonneg (f := fun p : PlaqAxes × ℕ × ℕ => K * (b p.1 p.2.1 * b p.1 p.2.2))
      (fun p => mul_nonneg hK (mul_nonneg (hb _ _) (hb _ _)))).2 ⟨h1, Summable.of_finite⟩
  refine summable_wkind hrow ?_ ?_ ?_
  · refine (hB.three.2.1.mul_left (|(Fintype.card Signed : ℝ)⁻¹| * (4 ^ 3 * slotK Gg σ C ^ 3))).congr
      fun k => ?_
    simp only [termBound]
    ring
  · refine (hB.four.2.1.mul_left (|(Fintype.card Signed : ℝ)⁻¹| * (4 ^ 4 * slotK Gg σ C ^ 4))).congr
      fun k => ?_
    simp only [termBound]
    ring
  · refine (hB.two.2.1.mul_left (|(Fintype.card Signed : ℝ)⁻¹ * α⁻¹| * (4 ^ 2 * slotK Gg σ C ^ 2))).congr
      fun k => ?_
    simp only [termBound]
    ring

/-! ## The termwise second derivative of the fibre sum -/

section Fibre

open YM.Push.Uniform YM.Work.F02
open scoped Matrix.Norms.Frobenius ContDiff

variable {n : ℕ}

theorem slotK_nonneg {Gg : YM.Gauge} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ C : ℝ}
    (hσ : 0 < σ) (U : E → CoverConfig Gg) (x : E) (hU : ∀ e, Allows 2 (fun y => Gg.mat (U y e)) x C) :
    0 ≤ slotK Gg σ C := by
  have h := (slot_allows hσ U x hU ⟨[], ⟨(0, 1), by decide⟩⟩).nonneg
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h

theorem termBound_nonneg {Gg : YM.Gauge} (R : PathData Gg) (c : Clip) (α σ C Cb Λ : ℝ)
    (hB : R.Bounds c σ Cb Λ) (hC : 0 ≤ C) (hK : 0 ≤ slotK Gg σ C) (k : WKind) :
    0 ≤ termBound R c α σ C k := by
  cases k with
  | plaq q =>
    simp only [termBound]
    have : 0 ≤ priceCost Gg (travelCost Gg 2 4 C) := by
      unfold priceCost travelCost composeCost
      positivity
    positivity
  | row q i i' =>
    simp only [termBound]
    have := Real.exp_pos (σ * (R.row q i).2.length)
    have := Real.exp_pos (σ * (R.row q i').2.length)
    positivity
  | cubic k =>
    simp only [termBound]
    have := hB.three.1 k
    positivity
  | quartic k =>
    simp only [termBound]
    have := hB.four.1 k
    positivity
  | loop k =>
    simp only [termBound]
    have := hB.two.1 k
    positivity

/-- The chart at the flat field of one term of `W`, read on the cover. -/
def gT (R : PathData (G n)) (c : Clip) (α : ℝ) (X : Finset (Link ℤ)) (t : Signed × WKind)
    (y : X → Lie (n + 2)) : ℝ :=
  wBody R c α t.2 (pull t.1 0 (baseField n X y))

theorem chart_aCore (R : PathData (G n)) (c : Clip) (α : ℝ) (X : Finset (Link ℤ)) :
    chart (aCore R c α X) X (1 : Field ℤ (SU (n + 2))) =
      fun y => ∑' t : {t : Signed × WKind // wSupport R t = X}, gT R c α X t.1 y := by
  funext y
  unfold chart aCore aX
  rw [read_expMul_one]
  refine tsum_congr fun t => ?_
  rw [wTerm_eq]
  rfl

theorem summable_termBoundT {Gg : YM.Gauge} (R : PathData Gg) (c : Clip) (α σ C Cb Λ : ℝ)
    (hB : R.Bounds c σ Cb Λ) (hC : 0 ≤ C) (hK : 0 ≤ slotK Gg σ C) :
    Summable fun t : Signed × WKind => termBound R c α σ C t.2 := by
  refine (summable_prod_of_nonneg (fun t => termBound_nonneg R c α σ C Cb Λ hB hC hK t.2)).2
    ⟨fun s => termBound_summable R c α σ C Cb Λ hB, Summable.of_finite⟩

theorem fibre_hess (R : PathData (G n)) (c : Clip) (α σ Cb Λ : ℝ) (hB : R.Bounds c σ Cb Λ)
    (X : Finset (Link ℤ)) (v w : X → Lie (n + 2)) :
    iteratedFDeriv ℝ 2 (chart (aCore R c α X) X (1 : Field ℤ (SU (n + 2)))) 0 ![v, w] =
      ∑' t : {t : Signed × WKind // wSupport R t = X}, iteratedFDeriv ℝ 2 (gT R c α X t.1) 0 ![v, w] := by
  obtain ⟨C₀, hC₀, hbase⟩ := baseField_allows n
  have hσ := hB.width
  have hAll : ∀ t : Signed × WKind, ∀ a : X → Lie (n + 2), ‖a‖ ≤ 1 →
      Allows 2 (gT R c α X t) a (termBound R c α σ C₀ t.2) := fun t a ha =>
    wBody_allows R c α hσ t.2 (fun y => pull t.1 0 (baseField n X y)) (pull_allows (hbase X a ha) t.1)
  have hK : 0 ≤ slotK (G n) σ C₀ :=
    slotK_nonneg hσ (fun y => baseField n X y) (0 : X → Lie (n + 2)) (hbase X 0 (by simp))
  have hsum := (summable_termBoundT R c α σ C₀ Cb Λ hB hC₀ hK).subtype
    {t : Signed × WKind | wSupport R t = X}
  have hb : ∀ a ∈ Metric.ball (0 : X → Lie (n + 2)) 1, ‖a‖ ≤ 1 := fun a ha => by
    rw [mem_ball_zero_iff] at ha
    exact ha.le
  rw [chart_aCore]
  exact iteratedFDeriv_two_tsum' (fun t : {t : Signed × WKind // wSupport R t = X} => gT R c α X t.1) 1
    one_pos (fun t => termBound R c α σ C₀ t.1.2) hsum
    (fun t a ha => (hAll t.1 a (hb a ha)).analytic.of_le le_top)
    (fun t => (hAll t.1 0 (by simp)).value)
    (fun t a ha => (hAll t.1 a (hb a ha)).norm_le 1 (by norm_num))
    (fun t a ha => (hAll t.1 a (hb a ha)).norm_le 2 (by norm_num)) v w

end Fibre

/-! ## Letters of the pulled field -/

section Pulled

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem inv_toEl_expSU (Z : Lie (n + 2)) : (toEl (expSU Z))⁻¹ = toEl (expSU (-Z)) := by
  apply (G n).mat_injective
  rw [Gauge.mat_inv, mat_toEl_expSU]
  change star (expMat n Z) = expMat n (-Z)
  unfold expMat
  rw [map_neg, NormedSpace.star_exp]
  congr 1
  exact Z.2.1

/-- The signed permutation of OpenAI for one of the Core (the flip flag is moved from the image axis to the
input axis). -/
def psi (σ : SignedPerm) : Signed := ⟨σ.1, fun i => σ.2 (σ.1 i)⟩

theorem act_psi (σ : SignedPerm) (x : Cover) : (psi σ).act x = σ.toSym.apply x := by
  funext k
  simp only [Signed.act, psi, Equiv.apply_symm_apply, Sym.apply, Sym.sgn, SignedPerm.toSym]
  split_ifs <;> simp

theorem psi_perm (σ : SignedPerm) : (psi σ).perm = σ.1 := rfl

theorem psi_flip (σ : SignedPerm) (i : Dir) : (psi σ).flip i = σ.2 (σ.1 i) := rfl

theorem pull_psi {K : Type} [Group K] (σ : SignedPerm) (V : YM.Lattice.Links ℤ K) (e : Link ℤ) :
    pull (psi σ) 0 V e = σ.toSym.pull V e := by
  obtain ⟨x, i⟩ := e
  simp only [pull, Step.read, Step.used, Step.rotate, affine, act_psi, add_zero, Sym.pull, Sym.applyLink,
    psi_perm, psi_flip, SignedPerm.toSym, posDir]
  by_cases h : σ.2 (σ.1 i) = true <;> simp [h, unit, step]

end Pulled

/-! ## Derivatives of the letters -/

section Letters2

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- A signed pull of a linear field. -/
def pullAdd {M : Type*} [AddCommGroup M] (σ : SignedPerm) (A : Link ℤ → M) : Link ℤ → M :=
  fun e => if (σ.toSym.applyLink e).2 then A (σ.toSym.applyLink e).1 else -A (σ.toSym.applyLink e).1

/-- The links `exp (B e y)`. -/
def Ufield {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (B : Link ℤ → E →L[ℝ] Lie (n + 2)) (y : E) : CoverConfig (G n) :=
  fun e => toEl (expSU (B e y))

theorem pull_baseField (σ : SignedPerm) (X : Finset (Link ℤ)) (y : X → Lie (n + 2)) :
    pull (psi σ) 0 (baseField n X y) = Ufield n (pullAdd σ (projL n X)) y := by
  funext e
  rw [pull_psi]
  unfold Sym.pull pullAdd Ufield baseField
  by_cases h : (σ.toSym.applyLink e).2 = true
  · simp [h]
  · simp [h, inv_toEl_expSU]

theorem expMat_hasFDerivAt : HasFDerivAt (expMat n) (lieMatL n) 0 := by
  have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := (G n).Mat)).comp (0 : Lie (n + 2))
    (lieMatL n).hasFDerivAt
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
  exact h

theorem ufield_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Link ℤ → E →L[ℝ] Lie (n + 2)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hε : ∀ c, (ε c).mat = (G n).colorMat c) (d : Step) (x : Cover) :
    HasFDerivAt (fun a => (G n).mat (d.read (Ufield n B a) x))
      (let L := (G n).colorMat.toContinuousLinearMap.comp
          ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B (d.used x)))
       if d.neg then -L else L) 0 := by
  have hL : ∀ (B' : E →L[ℝ] Lie (n + 2)), (lieMatL n).comp B' =
      (G n).colorMat.toContinuousLinearMap.comp ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp B') := by
    intro B'
    ext1 a
    simp only [ContinuousLinearMap.comp_apply]
    have := hε (ε.symm (B' a))
    rw [ε.apply_symm_apply] at this
    exact this
  have key : ∀ B' : E →L[ℝ] Lie (n + 2),
      HasFDerivAt (fun a => expMat n (B' a)) ((G n).colorMat.toContinuousLinearMap.comp
        ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp B')) 0 := by
    intro B'
    rw [← hL]
    have h0 : HasFDerivAt (expMat n) (lieMatL n) (B' 0) := by
      rw [map_zero]
      exact expMat_hasFDerivAt
    exact h0.comp (0 : E) B'.hasFDerivAt
  by_cases hd : d.neg = true
  · simp only [Step.read, hd, if_true, Ufield, inv_toEl_expSU, mat_toEl_expSU]
    have h := key (-(B (d.used x)))
    simpa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp] using h
  · simp only [Step.read, hd, Ufield]
    exact key _

end Letters2

/-! ## The first derivative of a slot -/

section SlotD

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem expSU_zero' (n : ℕ) : expSU (0 : Lie (n + 2)) = 1 := by
  apply Subtype.ext
  simp [expSU, show (0 : Lie (n + 2)).mat = 0 from rfl]

theorem ufield_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Link ℤ → E →L[ℝ] Lie (n + 2)) : Ufield n B 0 = 1 := by
  funext e
  simp [Ufield, expSU_zero', toEl_one]

theorem slot_eval_one {Gg : Gauge} (sl : Slot) : sl.eval (1 : CoverConfig Gg) = 0 := by
  simp [Slot.eval, faceValue, travel_one, Gauge.curvature, Gauge.adjoint, Gauge.conjugate]

theorem slot_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Link ℤ → E →L[ℝ] Lie (n + 2)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hε : ∀ c, (ε c).mat = (G n).colorMat c) (sl : Slot) :
    HasFDerivAt (fun y => sl.eval (Ufield n B y))
      (curl (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e)) (sl.offset, sl.plaq)) 0 :=
  slot_deriv (Ufield n B) (ufield_zero B)
    (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e))
    (fun d x => ufield_hasFDerivAt B ε hε d x) sl

end SlotD

/-! ## Second derivatives of the three shapes of terms -/

section Shapes

open scoped Matrix.Norms.Frobenius

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hess_bil {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] (B : F₁ →L[ℝ] F₂ →L[ℝ] ℝ) {S₁ : E → F₁} {S₂ : E → F₂}
    (h₁ : ContDiffAt ℝ 2 S₁ 0) (h₂ : ContDiffAt ℝ 2 S₂ 0) (z₁ : S₁ 0 = 0) (z₂ : S₂ 0 = 0)
    {D₁ : E →L[ℝ] F₁} {D₂ : E →L[ℝ] F₂} (d₁ : HasFDerivAt S₁ D₁ 0) (d₂ : HasFDerivAt S₂ D₂ 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun a => B (S₁ a) (S₂ a)) 0 ![v, w] =
      B (D₁ v) (D₂ w) + B (D₁ w) (D₂ v) := by
  rw [hessian_bilinear B h₁ h₂ z₁ z₂ v w, d₁.fderiv, d₂.fderiv]

attribute [local instance] YM.Gauge.frobInner

theorem frob_inner_colorMat {Gg : YM.Gauge} (a b : Gg.Color) :
    inner ℝ (Gg.colorMat a) (Gg.colorMat b) = (Gg.repDim : ℝ) * inner ℝ a b := by
  rw [← Gg.trace_color]
  change (Gg.colorMat a * star (Gg.colorMat b)).trace.re = _
  rw [Gg.colorMat_skew b]
  simp

theorem hess_chord {Gg : YM.Gauge} (κ : ℝ) (F : E → Gg.Mat) (hF : ContDiffAt ℝ 2 F 0) (F0 : F 0 = 1)
    (Dc : E →L[ℝ] Gg.Color)
    (hD : HasFDerivAt F (Gg.colorMat.toContinuousLinearMap.comp Dc) 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => κ * (‖F y - 1‖ / Real.sqrt Gg.repDim) ^ 2) 0 ![v, w] =
      κ * (2 * inner ℝ (Dc v) (Dc w)) := by
  have hr : (0 : ℝ) < Gg.repDim := by exact_mod_cast Gg.dimPos
  let B := (κ / (Gg.repDim : ℝ)) • innerSL ℝ (E := Gg.Mat)
  have hB : ∀ a b, B a b = (κ / (Gg.repDim : ℝ)) * inner ℝ a b := fun _ _ => rfl
  have hfun : (fun y => κ * (‖F y - 1‖ / Real.sqrt Gg.repDim) ^ 2) =
      fun a => B (F a - 1) (F a - 1) := by
    funext y
    rw [hB, real_inner_self_eq_norm_sq, div_pow, Real.sq_sqrt hr.le]
    ring
  have hd := hD.sub_const (1 : Gg.Mat)
  rw [hfun]
  refine (hess_bil B (hF.sub contDiffAt_const) (hF.sub contDiffAt_const)
    (by simp [F0]) (by simp [F0]) hd hd v w).trans ?_
  rw [hB, hB]
  change κ / (Gg.repDim : ℝ) * inner ℝ (Gg.colorMat (Dc v)) (Gg.colorMat (Dc w)) +
    κ / (Gg.repDim : ℝ) * inner ℝ (Gg.colorMat (Dc w)) (Gg.colorMat (Dc v)) = _
  rw [frob_inner_colorMat, frob_inner_colorMat, real_inner_comm (Dc w) (Dc v)]
  field_simp
  ring

theorem hess_prod_zero (m : ℕ) (f : Fin (m + 3) → E → ℝ) (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0)
    (hz : ∀ i, f i 0 = 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => ∏ i, f i y) 0 ![v, w] = 0 := by
  let Q : E → ℝ := fun y => ∏ i : Fin (m + 1), f i.succ.succ y
  let P : E → ℝ := fun y => f 1 y * Q y
  have hQ : ContDiffAt ℝ 2 Q 0 := contDiffAt_prod fun i _ => hf _
  have hQ0 : Q 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) (hz _)
  have hP : ContDiffAt ℝ 2 P 0 := (hf 1).mul hQ
  have hP0 : P 0 = 0 := by simp [P, hz 1]
  have hdP : fderiv ℝ P 0 = 0 := by
    have := fderiv_mul ((hf 1).differentiableAt (by norm_num)) (hQ.differentiableAt (by norm_num))
    show fderiv ℝ (f 1 * Q) 0 = 0
    rw [this]
    simp [hz 1, hQ0]
  have hprod : (fun y => ∏ i, f i y) = fun y => (ContinuousLinearMap.mul ℝ ℝ) (f 0 y) (P y) := by
    funext y
    simp only [Fin.prod_univ_succ, P, Q, ContinuousLinearMap.mul_apply', Fin.succ_zero_eq_one]
  rw [hprod, hessian_bilinear _ (hf 0) hP (hz 0) hP0, hdP]
  simp

theorem hess_atom_high {Gg : YM.Gauge} {m : ℕ} (κ : ℝ) (a : Atom Gg (m + 3)) (S : Fin (m + 3) → E → Gg.Color)
    (hS : ∀ i, ContDiffAt ℝ 2 (S i) 0) (hz : ∀ i, S i 0 = 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => κ * a.poly fun j => S j y) 0 ![v, w] = 0 := by
  have hc : ∀ (b : Fin (m + 3) → Gg.ColorIndex) i, ContDiffAt ℝ 2 (fun y => coordL Gg (b i) (S i y)) 0 :=
    fun b i => (coordL Gg (b i)).contDiff.contDiffAt.comp 0 (hS i)
  have hfun : (fun y => κ * a.poly fun j => S j y) =
      fun y => ∑ b : Fin (m + 3) → Gg.ColorIndex, (κ * a.coeff b) • ∏ i, coordL Gg (b i) (S i y) := by
    funext y
    simp [Atom.poly, coordL_apply, Finset.mul_sum, mul_assoc]
  rw [hfun, iteratedFDeriv_fun_sum_apply (fun b _ => (contDiffAt_prod fun i _ => hc b i).const_smul _),
    sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (contDiffAt_prod fun i _ => hc b i)]
  simp [hess_prod_zero m (fun i y => coordL Gg (b i) (S i y)) (hc b) (fun i => by simp [hz i]) v w]

/-- The bilinear form of a quadratic atom. -/
def loopB (Gg : YM.Gauge) (c : (Fin 2 → Gg.ColorIndex) → ℝ) : Gg.Color →L[ℝ] Gg.Color →L[ℝ] ℝ :=
  ∑ b, c b • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordL Gg (b 0)) (coordL Gg (b 1))

theorem loopB_apply (Gg : YM.Gauge) (c : (Fin 2 → Gg.ColorIndex) → ℝ) (x y : Gg.Color) :
    loopB Gg c x y = ∑ b, c b * (x (b 0) * y (b 1)) := by
  simp [loopB, coordL_apply]

theorem poly_two {Gg : YM.Gauge} (a : Atom Gg 2) (x : Fin 2 → Gg.Color) :
    a.poly x = loopB Gg a.coeff (x 0) (x 1) := by
  simp [Atom.poly, loopB_apply, Fin.prod_univ_two]

theorem hess_loop {Gg : YM.Gauge} (κ : ℝ) (a : Atom Gg 2) {S : Fin 2 → E → Gg.Color}
    (hS : ∀ i, ContDiffAt ℝ 2 (S i) 0) (hz : ∀ i, S i 0 = 0) {D : Fin 2 → E →L[ℝ] Gg.Color}
    (hd : ∀ i, HasFDerivAt (S i) (D i) 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => κ * a.poly fun j => S j y) 0 ![v, w] =
      κ * (loopB Gg a.coeff (D 0 v) (D 1 w) + loopB Gg a.coeff (D 0 w) (D 1 v)) := by
  simp only [poly_two]
  have h := hess_bil (κ • loopB Gg a.coeff) (hS 0) (hS 1) (hz 0) (hz 1) (hd 0) (hd 1) v w
  simpa [mul_add] using h

theorem hess_inner {Gg : YM.Gauge} (κ : ℝ) {S₁ S₂ : E → Gg.Color} (h₁ : ContDiffAt ℝ 2 S₁ 0)
    (h₂ : ContDiffAt ℝ 2 S₂ 0) (z₁ : S₁ 0 = 0) (z₂ : S₂ 0 = 0) {D₁ D₂ : E →L[ℝ] Gg.Color}
    (d₁ : HasFDerivAt S₁ D₁ 0) (d₂ : HasFDerivAt S₂ D₂ 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => κ * inner ℝ (S₁ y) (S₂ y)) 0 ![v, w] =
      κ * (inner ℝ (D₁ v) (D₂ w) + inner ℝ (D₁ w) (D₂ v)) := by
  have h := hess_bil (κ • innerSL ℝ) h₁ h₂ z₁ z₂ d₁ d₂ v w
  have e : ∀ a b : Gg.Color, ((κ • innerSL ℝ) a) b = κ * inner ℝ a b := fun _ _ => rfl
  simp only [e] at h
  rw [mul_add]
  exact h

end Shapes

/-! ## The coefficients of a plaquette -/

section Coef

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The coefficient of the link `d` in the curl, at the plaquette `p`, of the pull by `σ`. -/
def Lc (σ : SignedPerm) (p : Plaq ℤ) (d : Link ℤ) : ℝ := curl (pullAdd σ (Pi.single d (1 : ℝ))) p

theorem curl_smul_const {M : Type} [AddCommGroup M] [Module ℝ M] (g : Link ℤ → ℝ) (u : M)
    (p : Plaq ℤ) : curl (fun e => g e • u) p = curl g p • u := by
  simp [curl, add_smul, sub_smul]

theorem pullAdd_smul {M : Type} [AddCommGroup M] [Module ℝ M] (σ : SignedPerm) (f : Link ℤ → ℝ)
    (u : M) (e : Link ℤ) : pullAdd σ (fun e' => f e' • u) e = pullAdd σ f e • u := by
  unfold pullAdd
  split_ifs <;> simp

theorem projL_single (X : Finset (Link ℤ)) (d : Link ℤ) (hd : d ∈ X) (X' : Lie (n + 2)) (e : Link ℤ) :
    projL n X e (Pi.single ⟨d, hd⟩ X') = (Pi.single d (1 : ℝ) : Link ℤ → ℝ) e • X' := by
  unfold projL
  by_cases hed : e = d
  · subst hed
    simp [hd]
  · by_cases he : e ∈ X
    · simp [he, hed, Subtype.ext_iff]
    · simp [he, hed]

theorem slot_D_single (σ : SignedPerm) (X : Finset (Link ℤ)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (p : Plaq ℤ) (d : Link ℤ) (hd : d ∈ X) (X' : Lie (n + 2)) :
    curl (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (pullAdd σ (projL n X) e)) p
        (Pi.single ⟨d, hd⟩ X') = Lc σ p d • ε.symm X' := by
  have h1 : ∀ e, ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (pullAdd σ (projL n X) e))
      (Pi.single ⟨d, hd⟩ X') = pullAdd σ (Pi.single d (1 : ℝ)) e • ε.symm X' := by
    intro e
    have : pullAdd σ (projL n X) e (Pi.single ⟨d, hd⟩ X') =
        pullAdd σ (fun e' => (Pi.single d (1 : ℝ) : Link ℤ → ℝ) e' • X') e := by
      unfold pullAdd
      split_ifs <;> simp [projL_single]
    rw [ContinuousLinearMap.comp_apply, this, pullAdd_smul]
    simp
  have h2 : curl (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (pullAdd σ (projL n X) e)) p
        (Pi.single ⟨d, hd⟩ X') = curl (fun e => ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp
          (pullAdd σ (projL n X) e)) (Pi.single ⟨d, hd⟩ X')) p := by
    simp [curl]
  rw [h2]
  simp only [h1]
  rw [curl_smul_const]
  rfl

end Coef

/-! ## The second derivative of a term at a pair of links -/

section TermHess

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

/-- The fields of a term: the links `exp (± y_{σ e})`. -/
abbrev UF (n : ℕ) (σ : SignedPerm) (X : Finset (Link ℤ)) : (X → Lie (n + 2)) → CoverConfig (G n) :=
  Ufield n (pullAdd σ (projL n X))

/-- The coefficient of the link `d` in the derivative of the slot. -/
def slotLc (σ : SignedPerm) (sl : Slot) (d : Link ℤ) : ℝ := Lc σ ((sl.offset, sl.plaq) : Plaq ℤ) d

theorem uF_allows (n : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (σ : SignedPerm) (X : Finset (Link ℤ)) (e : Edge Cover),
    Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C₀ := by
  obtain ⟨C₀, h0, hbase⟩ := baseField_allows n
  refine ⟨C₀, h0, fun σ X e => ?_⟩
  have := pull_allows (W := fun y => baseField n X y) (hbase X 0 (by simp)) (psi σ) e
  simpa only [pull_baseField] using this

theorem slot_cd {σw C : ℝ} (hσ : 0 < σw) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → CoverConfig (G n)) (hU : ∀ e, Allows 2 (fun y => (G n).mat (U y e)) 0 C) (sl : Slot) :
    ContDiffAt ℝ 2 (fun y => sl.eval (U y)) 0 :=
  (slot_allows hσ U 0 hU sl).analytic.of_le le_top

theorem face_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Link ℤ → E →L[ℝ] Lie (n + 2)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hε : ∀ c, (ε c).mat = (G n).colorMat c) (p : Plaq ℤ) :
    HasFDerivAt (fun y => (G n).mat (faceValue (Ufield n B y) p))
      ((G n).colorMat.toContinuousLinearMap.comp
        (curl (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e)) p)) 0 := by
  have h := square_deriv (Ufield n B) (ufield_zero B)
    (fun e => (G n).colorMat.toContinuousLinearMap.comp
      ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e)))
    (fun d x => ufield_hasFDerivAt B ε hε d x) p
  have hs : curl (fun e => (G n).colorMat.toContinuousLinearMap.comp
      ((ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e))) p =
      (G n).colorMat.toContinuousLinearMap.comp
        (curl (fun e => (ε.symm : Lie (n + 2) →L[ℝ] (G n).Color).comp (B e)) p) := by
    ext1 a
    simp [curl]
  rwa [hs] at h

theorem face_one {Gg : YM.Gauge} (q : PlaqAxes) :
    Gg.mat (faceValue (1 : CoverConfig Gg) ((0 : Cover), q)) = 1 := by
  simp [faceValue, travel_one]

end TermHess

section TermHess2

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem hess_plaq (R : PathData (G n)) (c : Clip) (α : ℝ) (σ : SignedPerm) (X : Finset (Link ℤ))
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c) {C : ℝ}
    (hU : ∀ e, Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C)
    (q : PlaqAxes) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) (X' Y' : Lie (n + 2)) :
    iteratedFDeriv ℝ 2 (fun y => wBody R c α (.plaq q) (UF n σ X y)) 0
        ![Pi.single ⟨d, hd⟩ X', Pi.single ⟨d', hd'⟩ Y'] =
      ((Fintype.card Signed : ℝ)⁻¹ * c.direct) * (Lc σ ((0 : Pt ℤ), q) d * Lc σ ((0 : Pt ℤ), q) d') *
        inner ℝ X' Y' := by
  have hF : ContDiffAt ℝ 2 (fun y => (G n).mat (faceValue (UF n σ X y) ((0 : Cover), q))) 0 :=
    (face_mat_allows (UF n σ X) hU q).analytic.of_le le_top
  have hfun : (fun y => wBody R c α (.plaq q) (UF n σ X y)) = fun y =>
      ((Fintype.card Signed : ℝ)⁻¹ * c.direct / 2) *
        (‖(G n).mat (faceValue (UF n σ X y) ((0 : Cover), q)) - 1‖ / Real.sqrt (G n).repDim) ^ 2 := by
    funext y
    simp only [wBody, Gauge.chord]
    ring
  rw [hfun, hess_chord _ _ hF (by simpa [UF, ufield_zero] using face_one q) _
    (face_fderiv (pullAdd σ (projL n X)) ε hε ((0 : Pt ℤ), q))]
  rw [show ((0 : Cover), q) = ((0 : Pt ℤ), q) from rfl]
  rw [slot_D_single σ X ε _ d hd X', slot_D_single σ X ε _ d' hd' Y']
  simp only [real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  ring

theorem slot_hess_facts {σw C : ℝ} (hσ : 0 < σw) (σ : SignedPerm) (X : Finset (Link ℤ))
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (hU : ∀ e, Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C) (sl : Slot) :
    ContDiffAt ℝ 2 (fun y => sl.eval (UF n σ X y)) 0 ∧ sl.eval (UF n σ X 0) = 0 ∧
      ∃ D : (X → Lie (n + 2)) →L[ℝ] (G n).Color, HasFDerivAt (fun y => sl.eval (UF n σ X y)) D 0 ∧
        ∀ (d : Link ℤ) (hd : d ∈ X) (X' : Lie (n + 2)),
          D (Pi.single ⟨d, hd⟩ X') = slotLc σ sl d • ε.symm X' :=
  ⟨slot_cd hσ (UF n σ X) hU sl, by rw [UF, ufield_zero]; exact slot_eval_one sl,
    _, slot_fderiv (pullAdd σ (projL n X)) ε hε sl,
    fun d hd X' => slot_D_single σ X ε _ d hd X'⟩

theorem hess_row (R : PathData (G n)) (c : Clip) (α : ℝ) {σw C : ℝ} (hσ : 0 < σw) (σ : SignedPerm)
    (X : Finset (Link ℤ)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (hU : ∀ e, Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C)
    (q : PlaqAxes) (i i' : ℕ) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) (X' Y' : Lie (n + 2)) :
    iteratedFDeriv ℝ 2 (fun y => wBody R c α (.row q i i') (UF n σ X y)) 0
        ![Pi.single ⟨d, hd⟩ X', Pi.single ⟨d', hd'⟩ Y'] =
      ((Fintype.card Signed : ℝ)⁻¹ * ((R.row q i).1 * (R.row q i').1 / 2)) *
        (slotLc σ (R.row q i).2 d * slotLc σ (R.row q i').2 d' +
          slotLc σ (R.row q i).2 d' * slotLc σ (R.row q i').2 d) * inner ℝ X' Y' := by
  obtain ⟨h1, z1, D1, d1, e1⟩ := slot_hess_facts hσ σ X ε hε hU (R.row q i).2
  obtain ⟨h2, z2, D2, d2, e2⟩ := slot_hess_facts hσ σ X ε hε hU (R.row q i').2
  have hfun : (fun y => wBody R c α (.row q i i') (UF n σ X y)) = fun y =>
      ((Fintype.card Signed : ℝ)⁻¹ * ((R.row q i).1 * (R.row q i').1 / 2)) *
        inner ℝ ((R.row q i).2.eval (UF n σ X y)) ((R.row q i').2.eval (UF n σ X y)) := by
    funext y
    simp only [wBody]
    ring
  rw [hfun, hess_inner _ h1 h2 z1 z2 d1 d2, e1 d hd X', e1 d' hd' Y', e2 d hd X', e2 d' hd' Y']
  simp only [real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
    real_inner_comm X' Y']
  ring

end TermHess2

/-! ## The curl of a pull as a finite combination -/

section CurlRep

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

def mm (σ : SignedPerm) (p : Plaq ℤ) (j : Fin 4) : Link ℤ := (σ.toSym.applyLink (p.links j)).1

def cc (σ : SignedPerm) (p : Plaq ℤ) (j : Fin 4) : ℝ :=
  (![1, 1, -1, -1] : Fin 4 → ℝ) j * (if (σ.toSym.applyLink (p.links j)).2 then 1 else -1)

theorem abs_cc (σ : SignedPerm) (p : Plaq ℤ) (j : Fin 4) : |cc σ p j| = 1 := by
  fin_cases j <;> simp [cc] <;> split_ifs <;> simp

theorem curl_pullAdd {M : Type} [AddCommGroup M] [Module ℝ M] (σ : SignedPerm) (A : Link ℤ → M)
    (p : Plaq ℤ) : curl (pullAdd σ A) p = ∑ j, cc σ p j • A (mm σ p j) := by
  simp only [curl, Fin.sum_univ_four, cc, mm, pullAdd, Plaq.links]
  simp
  split_ifs <;> simp [sub_eq_add_neg]

theorem Lc_eq (σ : SignedPerm) (p : Plaq ℤ) (d : Link ℤ) :
    Lc σ p d = ∑ j, cc σ p j * (if mm σ p j = d then 1 else 0) := by
  unfold Lc
  rw [curl_pullAdd]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.single_apply]

/-- The links which carry the derivative of a plaquette under `σ`. -/
def Fset (σ : SignedPerm) (p : Plaq ℤ) : Finset (Link ℤ) := Finset.univ.image (mm σ p)

theorem mm_mem (σ : SignedPerm) (p : Plaq ℤ) (j : Fin 4) : mm σ p j ∈ Fset σ p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem Lc_eq_zero {σ : SignedPerm} {p : Plaq ℤ} {d : Link ℤ} (h : d ∉ Fset σ p) : Lc σ p d = 0 := by
  rw [Lc_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : mm σ p j ≠ d := fun e => h (e ▸ mm_mem σ p j)
  simp [this]

theorem card_Fset (σ : SignedPerm) (p : Plaq ℤ) : (Fset σ p).card ≤ 4 :=
  Finset.card_image_le.trans (by simp)

theorem Lc_tsum (σ : SignedPerm) (p : Plaq ℤ) (f : Link ℤ → ℂ) :
    ∑' d, (Lc σ p d : ℂ) * f d = curl (pullAdd σ f) p := by
  rw [tsum_eq_sum (s := Fset σ p) (fun d hd => by simp [Lc_eq_zero hd])]
  rw [curl_pullAdd]
  simp_rw [Lc_eq]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ x, (↑(cc σ p j) * ↑(if mm σ p j = x then (1 : ℝ) else 0) * f x : ℂ) =
      if mm σ p j = x then ↑(cc σ p j) * f x else 0 := fun x => by split_ifs <;> simp
  simp only [h, Finset.sum_ite_eq, mm_mem, if_true, Complex.real_smul]

/-- The plane wave phase. -/
def ph (k : Dir → ℝ) (u : Pt ℤ) : ℂ := Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (u a : ℂ))

theorem toSym_perm (σ : SignedPerm) : σ.toSym.perm = σ.1 := rfl
theorem toSym_flip (σ : SignedPerm) : σ.toSym.flip = σ.2 := rfl

theorem apply_add_unit (σ : SignedPerm) (x : Pt ℤ) (i : Dir) :
    σ.toSym.apply (x + unit i) =
      σ.toSym.apply x + (if σ.2 (σ.1 i) then -unit (σ.1 i) else unit (σ.1 i)) := by
  funext k
  by_cases hk : k = σ.1 i
  · subst hk
    by_cases hf : σ.2 (σ.1 i)
    · simp [Sym.apply, Sym.sgn, SignedPerm.toSym, hf, unit]; ring
    · simp [Sym.apply, Sym.sgn, SignedPerm.toSym, hf, unit]
  · have : σ.1.symm k ≠ i := fun h => hk (by rw [← h]; simp)
    simp only [Sym.apply, Sym.sgn, SignedPerm.toSym, unit, Pi.add_apply]
    split_ifs <;> simp [hk, this]

theorem applyLink_mem (σ : SignedPerm) (P : Finset (Pt ℤ)) (l : Link ℤ) (h1 : l.1 ∈ P)
    (h2 : l.1 + unit l.2 ∈ P) : (σ.toSym.applyLink l).1 ∈ linksIn (P.image (psi σ).act) := by
  have e1 : σ.toSym.apply l.1 ∈ P.image (psi σ).act := Finset.mem_image.2 ⟨_, h1, act_psi σ _⟩
  have e2 : σ.toSym.apply (l.1 + unit l.2) ∈ P.image (psi σ).act :=
    Finset.mem_image.2 ⟨_, h2, act_psi σ _⟩
  rw [apply_add_unit] at e2
  unfold linksIn
  simp only [Sym.applyLink, toSym_perm, toSym_flip]
  by_cases hf : σ.2 (σ.1 l.2)
  · simp only [hf, if_true] at e2 ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using e2
    · simpa [sub_eq_add_neg, step, unit] using e1
  · simp only [hf, Bool.false_eq_true, if_false] at e2 ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨e1, by simpa [step, unit] using e2⟩

theorem corners (o : Cover) (q : PlaqAxes) (P : Finset Cover)
    (hP : (visits o (square q.1.1 q.1.2)).toFinset ⊆ P) (j : Fin 4) :
    (Plaq.links ((o, q) : Plaq ℤ) j).1 ∈ P ∧
      (Plaq.links ((o, q) : Plaq ℤ) j).1 + unit (Plaq.links ((o, q) : Plaq ℤ) j).2 ∈ P := by
  have hm : ∀ y ∈ visits o (square q.1.1 q.1.2), y ∈ P := fun y hy => hP (List.mem_toFinset.2 hy)
  have h0 : o ∈ P := hm o (by simp [visits, square])
  have h1 : o + unit q.1.1 ∈ P := hm _ (by simp [visits, square, Step.vec, posDir, step, unit])
  have h2 : o + unit q.1.1 + unit q.1.2 ∈ P :=
    hm _ (by simp [visits, square, Step.vec, posDir, step, unit])
  have h3 : o + unit q.1.2 ∈ P := by
    have := hm (o + unit q.1.1 + unit q.1.2 + -unit q.1.1)
      (by simp [visits, square, Step.vec, posDir, negDir, step, unit])
    rwa [show o + unit q.1.1 + unit q.1.2 + -unit q.1.1 = o + unit q.1.2 by abel] at this
  have h4 : o + unit q.1.2 + unit q.1.1 ∈ P := by
    rwa [show o + unit q.1.2 + unit q.1.1 = o + unit q.1.1 + unit q.1.2 by abel]
  fin_cases j <;> simp [Plaq.links, h0, h1, h2, h3, h4]

theorem Fset_sub (σ : SignedPerm) (o : Cover) (q : PlaqAxes) (P : Finset Cover)
    (hP : (visits o (square q.1.1 q.1.2)).toFinset ⊆ P) :
    Fset σ ((o, q) : Plaq ℤ) ⊆ linksIn (P.image (psi σ).act) := by
  intro d hd
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hd
  exact applyLink_mem σ P _ (corners o q P hP j).1 (corners o q P hP j).2

end CurlRep

/-! ## The colour basis -/

section Dim

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem card_color_pos (n : ℕ) : 0 < Fintype.card (G n).ColorIndex := by
  haveI := (YM.HS.SU.simple n).nontrivial_color
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  exact Module.finrank_pos

theorem finrank_lie (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) :
    Module.finrank ℝ (Lie (n + 2)) = Fintype.card (G n).ColorIndex := by
  rw [← ε.toLinearEquiv.finrank_eq, finrank_euclideanSpace]

/-- The orthonormal basis of the Lie algebra, in colour coordinates. -/
def cb (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (a : Fin (Module.finrank ℝ (Lie (n + 2)))) : (G n).Color :=
  ε.symm (stdOrthonormalBasis ℝ (Lie (n + 2)) a)

theorem sum_cb_mul (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (j j' : (G n).ColorIndex) :
    ∑ a, cb ε a j * cb ε a j' = if j = j' then 1 else 0 := by
  have := ((stdOrthonormalBasis ℝ (Lie (n + 2))).map ε.symm).sum_inner_mul_inner
    (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j' (1 : ℝ))
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, cb, Pi.single_apply,
    eq_comm] using this

theorem sum_cb_loopB (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (c : (Fin 2 → (G n).ColorIndex) → ℝ) :
    ∑ a, loopB (G n) c (cb ε a) (cb ε a) = ∑ j, c (fun _ => j) := by
  simp only [loopB_apply]
  rw [Finset.sum_comm]
  have h : ∀ b : Fin 2 → (G n).ColorIndex, ∑ a, c b * (cb ε a (b 0) * cb ε a (b 1)) =
      c b * (if b 0 = b 1 then 1 else 0) := fun b => by
    rw [← Finset.mul_sum, sum_cb_mul]
  simp only [h]
  rw [← (finTwoArrowEquiv (G n).ColorIndex).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : ∀ y : (G n).ColorIndex, c ((finTwoArrowEquiv (G n).ColorIndex).symm (x, y)) *
      (if (finTwoArrowEquiv (G n).ColorIndex).symm (x, y) 0 = (finTwoArrowEquiv (G n).ColorIndex).symm (x, y) 1
        then 1 else 0) = if x = y then c (fun _ => x) else 0 := fun y => by
    by_cases hxy : x = y
    · subst hxy
      have : (finTwoArrowEquiv (G n).ColorIndex).symm (x, x) = fun _ => x := by
        funext i; fin_cases i <;> rfl
      simp [this]
    · simp [finTwoArrowEquiv, hxy]
  simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Dim

/-! ## The scalar part of the second derivative of one term -/

section Scalar

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem hess_high {σw C : ℝ} (hσ : 0 < σw) (σ : SignedPerm) (X : Finset (Link ℤ))
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (hU : ∀ e, Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C) {m : ℕ}
    (a : Atom (G n) (m + 3)) (κ : ℝ) (v w : X → Lie (n + 2)) :
    iteratedFDeriv ℝ 2 (fun y => κ * a.poly fun j => (a.leg j).eval (UF n σ X y)) 0 ![v, w] = 0 := by
  have hf := fun j => slot_hess_facts hσ σ X ε hε hU (a.leg j)
  exact hess_atom_high κ a (fun j y => (a.leg j).eval (UF n σ X y)) (fun j => (hf j).1)
    (fun j => (hf j).2.1) v w

theorem hess_loopK (R : PathData (G n)) (α : ℝ) {σw C : ℝ} (hσ : 0 < σw) (σ : SignedPerm)
    (X : Finset (Link ℤ)) (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (hU : ∀ e, Allows 2 (fun y => (G n).mat (UF n σ X y e)) (0 : X → Lie (n + 2)) C)
    (c : Clip) (k : ℕ) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) (X' Y' : Lie (n + 2)) :
    iteratedFDeriv ℝ 2 (fun y => wBody R c α (.loop k) (UF n σ X y)) 0
        ![Pi.single ⟨d, hd⟩ X', Pi.single ⟨d', hd'⟩ Y'] =
      ((Fintype.card Signed : ℝ)⁻¹ * α⁻¹) *
        (slotLc σ ((R.loop k).leg 0) d * slotLc σ ((R.loop k).leg 1) d' *
            loopB (G n) (R.loop k).coeff (ε.symm X') (ε.symm Y') +
          slotLc σ ((R.loop k).leg 0) d' * slotLc σ ((R.loop k).leg 1) d *
            loopB (G n) (R.loop k).coeff (ε.symm Y') (ε.symm X')) := by
  have hf := fun j => slot_hess_facts hσ σ X ε hε hU ((R.loop k).leg j)
  choose h1 z1 D1 d1 e1 using hf
  have := hess_loop ((Fintype.card Signed : ℝ)⁻¹ * α⁻¹) (R.loop k)
    (S := fun j y => ((R.loop k).leg j).eval (UF n σ X y)) h1 z1 d1
    (Pi.single ⟨d, hd⟩ X') (Pi.single ⟨d', hd'⟩ Y')
  simp only [wBody]
  rw [this, e1 0 d hd X', e1 1 d' hd' Y', e1 0 d' hd' Y', e1 1 d hd X']
  simp only [map_smul, smul_apply, smul_eq_mul, slotLc]
  ring

/-- The scalar second derivative at the links `d, d'` of the term of kind `κ` after the signed permutation `σ`. -/
def Mx (R : PathData (G n)) (c : Clip) (α : ℝ) (σ : SignedPerm) : WKind → Link ℤ → Link ℤ → ℝ
  | .plaq q, d, d' => ((Fintype.card Signed : ℝ)⁻¹ * c.direct) *
      (Lc σ ((0 : Pt ℤ), q) d * Lc σ ((0 : Pt ℤ), q) d')
  | .row q i i', d, d' => ((Fintype.card Signed : ℝ)⁻¹ * ((R.row q i).1 * (R.row q i').1 / 2)) *
      (slotLc σ (R.row q i).2 d * slotLc σ (R.row q i').2 d' +
        slotLc σ (R.row q i).2 d' * slotLc σ (R.row q i').2 d)
  | .cubic _, _, _ => 0
  | .quartic _, _, _ => 0
  | .loop k, d, d' => ((Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
        ((Fintype.card (G n).ColorIndex : ℝ)⁻¹ * loopTrace R k)) *
      (slotLc σ ((R.loop k).leg 0) d * slotLc σ ((R.loop k).leg 1) d' +
        slotLc σ ((R.loop k).leg 0) d' * slotLc σ ((R.loop k).leg 1) d)

theorem finrank_ne_zero (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) :
    (Module.finrank ℝ (Lie (n + 2)) : ℝ) ≠ 0 := by
  rw [finrank_lie ε]
  exact_mod_cast (card_color_pos n).ne'

theorem sum_std_norm (n : ℕ) :
    ∑ a, inner ℝ (stdOrthonormalBasis ℝ (Lie (n + 2)) a) (stdOrthonormalBasis ℝ (Lie (n + 2)) a) =
      (Module.finrank ℝ (Lie (n + 2)) : ℝ) := by
  simp

theorem scalar_hess (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (σ : SignedPerm) (X : Finset (Link ℤ)) (κ : WKind) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) :
    (Module.finrank ℝ (Lie (n + 2)) : ℝ)⁻¹ *
      ∑ a, iteratedFDeriv ℝ 2 (fun y => wBody R c α κ (UF n σ X y)) 0
        ![Pi.single ⟨d, hd⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a),
          Pi.single ⟨d', hd'⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a)] = Mx R c α σ κ d d' := by
  obtain ⟨C, -, hC⟩ := uF_allows n
  have hU := fun e => hC σ X e
  have hσ := hB.width
  have hne := finrank_ne_zero ε
  cases κ with
  | plaq q =>
    simp only [hess_plaq R c α σ X ε hε hU q d d' hd hd', ← Finset.mul_sum, sum_std_norm, Mx]
    field_simp
  | row q i i' =>
    simp only [hess_row R c α hσ σ X ε hε hU q i i' d d' hd hd', ← Finset.mul_sum, sum_std_norm, Mx]
    field_simp
  | cubic k => simp [wBody, hess_high hσ σ X ε hε hU (R.cubic k), Mx]
  | quartic k => simp [wBody, hess_high hσ σ X ε hε hU (R.quartic k), Mx]
  | loop k =>
    simp only [hess_loopK R α hσ σ X ε hε hU c k d d' hd hd', Mx, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : ∀ x : Fin (Module.finrank ℝ (Lie (n + 2))),
        loopB (G n) (R.loop k).coeff (ε.symm (stdOrthonormalBasis ℝ (Lie (n + 2)) x))
          (ε.symm (stdOrthonormalBasis ℝ (Lie (n + 2)) x)) =
        loopB (G n) (R.loop k).coeff (cb ε x) (cb ε x) := fun x => rfl
    simp only [h1, sum_cb_loopB, loopTrace, finrank_lie ε]
    have hc : (Fintype.card (G n).ColorIndex : ℝ) ≠ 0 := by rw [← finrank_lie ε]; exact hne
    field_simp

end Scalar

/-! ## The links which carry a term -/

section Support

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

/-- The plaquette of a slot. -/
abbrev slotP (sl : Slot) : Plaq ℤ := ((sl.offset, sl.plaq) : Plaq ℤ)

theorem slotLc_eq (σ : SignedPerm) (sl : Slot) (d : Link ℤ) : slotLc σ sl d = Lc σ (slotP sl) d := rfl

/-- The links at which the scalar second derivative of a term can be nonzero. -/
def Sfin (R : PathData (G n)) (σ : SignedPerm) : WKind → Finset (Link ℤ)
  | .plaq q => Fset σ ((0 : Pt ℤ), q)
  | .row q i i' => Fset σ (slotP (R.row q i).2) ∪ Fset σ (slotP (R.row q i').2)
  | .cubic _ => ∅
  | .quartic _ => ∅
  | .loop k => Fset σ (slotP ((R.loop k).leg 0)) ∪ Fset σ (slotP ((R.loop k).leg 1))

theorem card_Sfin (R : PathData (G n)) (σ : SignedPerm) (κ : WKind) : (Sfin R σ κ).card ≤ 8 := by
  cases κ with
  | plaq q => exact (card_Fset _ _).trans (by norm_num)
  | row q i i' => exact (Finset.card_union_le _ _).trans (by have := card_Fset σ (slotP (R.row q i).2); have := card_Fset σ (slotP (R.row q i').2); omega)
  | cubic k => simp [Sfin]
  | quartic k => simp [Sfin]
  | loop k => exact (Finset.card_union_le _ _).trans (by have := card_Fset σ (slotP ((R.loop k).leg 0)); have := card_Fset σ (slotP ((R.loop k).leg 1)); omega)

theorem mem_Fset_of_ne {σ : SignedPerm} {p : Plaq ℤ} {d : Link ℤ} (h : Lc σ p d ≠ 0) : d ∈ Fset σ p :=
  by_contra fun h' => h (Lc_eq_zero h')

theorem Mx_ne_zero (R : PathData (G n)) (c : Clip) (α : ℝ) (σ : SignedPerm) (κ : WKind) (d d' : Link ℤ)
    (h : Mx R c α σ κ d d' ≠ 0) : d ∈ Sfin R σ κ ∧ d' ∈ Sfin R σ κ := by
  have key : ∀ (p q : Plaq ℤ) (S : Finset (Link ℤ)), Fset σ p ⊆ S → Fset σ q ⊆ S →
      (Lc σ p d * Lc σ q d' + Lc σ p d' * Lc σ q d ≠ 0) → d ∈ S ∧ d' ∈ S := by
    intro p q S hp hq hne
    by_cases h1 : Lc σ p d * Lc σ q d' = 0
    · have h2 : Lc σ p d' * Lc σ q d ≠ 0 := by rwa [h1, zero_add] at hne
      exact ⟨hq (mem_Fset_of_ne (right_ne_zero_of_mul h2)), hp (mem_Fset_of_ne (left_ne_zero_of_mul h2))⟩
    · exact ⟨hp (mem_Fset_of_ne (left_ne_zero_of_mul h1)), hq (mem_Fset_of_ne (right_ne_zero_of_mul h1))⟩
  cases κ with
  | plaq q =>
    simp only [Mx] at h
    have h2 := right_ne_zero_of_mul h
    exact ⟨mem_Fset_of_ne (left_ne_zero_of_mul h2), mem_Fset_of_ne (right_ne_zero_of_mul h2)⟩
  | row q i i' =>
    simp only [Mx] at h
    exact key _ _ _ Finset.subset_union_left Finset.subset_union_right (right_ne_zero_of_mul h)
  | cubic k => simp [Mx] at h
  | quartic k => simp [Mx] at h
  | loop k =>
    simp only [Mx] at h
    exact key _ _ _ Finset.subset_union_left Finset.subset_union_right (right_ne_zero_of_mul h)

theorem Sfin_sub (R : PathData (G n)) (σ : SignedPerm) (κ : WKind) :
    Sfin R σ κ ⊆ wSupport R (psi σ, κ) := by
  have hslot : ∀ (sl : Slot) (P : Finset Cover), sl.stencil ⊆ P →
      Fset σ (slotP sl) ⊆ linksIn (P.image (psi σ).act) := fun sl P hP =>
    Fset_sub σ sl.offset sl.plaq P (fun y hy => hP (Finset.mem_union_right _ hy))
  unfold wSupport
  cases κ with
  | plaq q => exact Fset_sub σ 0 q _ subset_rfl
  | row q i i' =>
    exact Finset.union_subset (hslot _ _ Finset.subset_union_left) (hslot _ _ Finset.subset_union_right)
  | cubic k => exact Finset.empty_subset _
  | quartic k => exact Finset.empty_subset _
  | loop k =>
    have hleg : ∀ j : Fin 2, ((R.loop k).leg j).stencil ⊆ (R.loop k).stencil := fun j y hy =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hy⟩)
    exact Finset.union_subset (hslot _ _ (hleg 0)) (hslot _ _ (hleg 1))

end Support

section Bound

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem abs_hess_le {X : Finset (Link ℤ)} {f : (X → Lie (n + 2)) → ℝ} {B : ℝ}
    (hB : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ B) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) (x : Lie (n + 2))
    (hx : ‖x‖ = 1) :
    |iteratedFDeriv ℝ 2 f 0 ![Pi.single ⟨d, hd⟩ x, Pi.single ⟨d', hd'⟩ x]| ≤ B := by
  have h := (iteratedFDeriv ℝ 2 f 0).le_opNorm ![Pi.single ⟨d, hd⟩ x, Pi.single ⟨d', hd'⟩ x]
  rw [Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single, hx, mul_one] at h
  exact (Real.norm_eq_abs _ ▸ h).trans hB

theorem Mx_abs_le (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ slotK (G n) σw C₀ ∧ ∀ (σ : SignedPerm) (κ : WKind) (d d' : Link ℤ),
      |Mx R c α σ κ d d'| ≤ termBound R c α σw C₀ κ := by
  obtain ⟨C₀, h0, hC⟩ := uF_allows n
  have hσ := hB.width
  have hK : 0 ≤ slotK (G n) σw C₀ := slotK_nonneg hσ (UF n (Equiv.refl Dir, fun _ => false) ∅) 0 (hC _ ∅)
  refine ⟨C₀, h0, hK, fun σ κ d d' => ?_⟩
  have hnn := termBound_nonneg R c α σw C₀ Cb Λ hB h0 hK κ
  by_cases h : Mx R c α σ κ d d' = 0
  · rw [h, abs_zero]; exact hnn
  obtain ⟨hd, hd'⟩ := Mx_ne_zero R c α σ κ d d' h
  have hd1 := Sfin_sub R σ κ hd
  have hd2 := Sfin_sub R σ κ hd'
  rw [← scalar_hess R c α hB ε hε σ _ κ d d' hd1 hd2]
  have hne := finrank_ne_zero ε
  have hpos : (0 : ℝ) < Module.finrank ℝ (Lie (n + 2)) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
  have hN : ‖iteratedFDeriv ℝ 2 (fun y => wBody R c α κ (UF n σ (wSupport R (psi σ, κ)) y)) 0‖ ≤
      termBound R c α σw C₀ κ :=
    (wBody_allows R c α hσ κ (UF n σ (wSupport R (psi σ, κ))) (fun e => hC σ _ e)).norm_le 2 (by norm_num)
  rw [abs_mul, abs_inv, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hpos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    abs_hess_le hN d d' hd1 hd2 _ ((stdOrthonormalBasis ℝ (Lie (n + 2))).norm_eq_one a)) (inv_nonneg.2 hpos.le)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end Bound

/-! ## The scalar part of the fibre sum -/

section FibreScalar

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

/-- `psi` as an equivalence of the signed permutations of the Core and of OpenAI. -/
def psiEquiv : SignedPerm ≃ Signed where
  toFun := psi
  invFun s := (s.perm, fun j => s.flip (s.perm.symm j))
  left_inv σ := Prod.ext rfl (funext fun j => by simp [psi])
  right_inv s := Signed.ext (by rfl) (funext fun i => by simp [psi])

/-- The scalar second derivative of a term of `Signed × WKind`. -/
def Mt (R : PathData (G n)) (c : Clip) (α : ℝ) (t : Signed × WKind) (d d' : Link ℤ) : ℝ :=
  Mx R c α (psiEquiv.symm t.1) t.2 d d'

theorem gT_eq (R : PathData (G n)) (c : Clip) (α : ℝ) (X : Finset (Link ℤ)) (t : Signed × WKind) :
    gT R c α X t = fun y => wBody R c α t.2 (UF n (psiEquiv.symm t.1) X y) := by
  funext y
  unfold gT
  have := pull_baseField (psiEquiv.symm t.1) X y
  rw [show psi (psiEquiv.symm t.1) = t.1 from psiEquiv.apply_symm_apply _] at this
  rw [this]

theorem exists_C0 (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ slotK (G n) σw C₀ ∧ ∀ (σ : SignedPerm) (X : Finset (Link ℤ)) (κ : WKind),
      ‖iteratedFDeriv ℝ 2 (fun y => wBody R c α κ (UF n σ X y)) 0‖ ≤ termBound R c α σw C₀ κ := by
  obtain ⟨C₀, h0, hC⟩ := uF_allows n
  exact ⟨C₀, h0, slotK_nonneg hB.width (UF n (Equiv.refl Dir, fun _ => false) ∅) 0 (hC (Equiv.refl Dir, fun _ => false) ∅), fun σ X κ =>
    (wBody_allows R c α hB.width κ (UF n σ X) (fun e => hC σ X e)).norm_le 2 (by norm_num)⟩

theorem fibre_scalar (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    (X : Finset (Link ℤ)) (d d' : Link ℤ) (hd : d ∈ X) (hd' : d' ∈ X) :
    (Module.finrank ℝ (Lie (n + 2)) : ℝ)⁻¹ *
      ∑ a, ∑' t : {t : Signed × WKind // wSupport R t = X},
        iteratedFDeriv ℝ 2 (gT R c α X t.1) 0
          ![Pi.single ⟨d, hd⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a),
            Pi.single ⟨d', hd'⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a)] =
      ∑' t : {t : Signed × WKind // wSupport R t = X}, Mt R c α t.1 d d' := by
  obtain ⟨C₀, h0, hK, hN⟩ := exists_C0 R c α hB
  have hsum := (summable_termBoundT R c α σw C₀ Cb Λ hB h0 hK).subtype
    {t : Signed × WKind | wSupport R t = X}
  have hsa : ∀ a : Fin (Module.finrank ℝ (Lie (n + 2))), Summable fun t : {t : Signed × WKind // wSupport R t = X} =>
      iteratedFDeriv ℝ 2 (gT R c α X t.1) 0
        ![Pi.single ⟨d, hd⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a),
          Pi.single ⟨d', hd'⟩ (stdOrthonormalBasis ℝ (Lie (n + 2)) a)] := fun a =>
    Summable.of_norm_bounded hsum fun t => by
      rw [Real.norm_eq_abs, gT_eq]
      exact abs_hess_le (hN _ X t.1.2) d d' hd hd' _ ((stdOrthonormalBasis ℝ (Lie (n + 2))).norm_eq_one a)
  rw [← Summable.tsum_finsetSum (fun a _ => hsa a), ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [gT_eq]
  exact scalar_hess R c α hB ε hε (psiEquiv.symm t.1.1) X t.1.2 d d' hd hd'

end FibreScalar

/-! ## The kernel as a sum over the translates and the terms -/

section Kernel

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem tsum_abs_le_card {α : Type*} (g : α → ℝ) (S : Finset α) (hS : ∀ x ∉ S, g x = 0) (B : ℝ)
    (hB : ∀ x, |g x| ≤ B) : Summable (fun x => |g x|) ∧ ∑' x, |g x| ≤ S.card * B := by
  have h0 : ∀ x ∉ S, |g x| = 0 := fun x hx => by rw [hS x hx, abs_zero]
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0]
  calc ∑ x ∈ S, |g x| ≤ S.card • B := Finset.sum_le_card_nsmul _ _ _ fun x _ => hB x
    _ = S.card * B := by simp

theorem regroup (R : PathData (G n)) (e e' : Link ℤ) (F : Pt ℤ × (Signed × WKind) → ℝ) (hF : Summable F)
    (hz : ∀ x t, F (x, t) ≠ 0 → (e.1 - x, e.2) ∈ wSupport R t ∧ (e'.1 - x, e'.2) ∈ wSupport R t) :
    ∑' p : LocalTerms.HessIdx e e', ∑' t : {t : Signed × WKind // wSupport R t = p.1.2}, F (p.1.1, t.1) =
      ∑' q, F q := by
  let f : Pt ℤ × Finset (Link ℤ) → ℝ :=
    fun q => ∑' t : {t : Signed × WKind // wSupport R t = q.2}, F (q.1, t.1)
  have h1 : ∑' p : LocalTerms.HessIdx e e', f p.1 = ∑' q, f q := by
    refine tsum_subtype_eq_of_support_subset
      (s := {q : Pt ℤ × Finset (Link ℤ) | (e.1 - q.1, e.2) ∈ q.2 ∧ (e'.1 - q.1, e'.2) ∈ q.2}) ?_
    intro q hq
    by_contra hq'
    apply hq
    have h0 : ∀ t : {t : Signed × WKind // wSupport R t = q.2}, F (q.1, t.1) = 0 := fun t => by
      by_contra h
      obtain ⟨h1, h2⟩ := hz q.1 t.1 h
      rw [t.2] at h1 h2
      exact hq' ⟨h1, h2⟩
    simp only [f, h0, tsum_zero]
  let eq : Pt ℤ × (Signed × WKind) ≃ Σ q : Pt ℤ × Finset (Link ℤ), {t : Signed × WKind // wSupport R t = q.2} :=
    { toFun := fun r => ⟨(r.1, wSupport R r.2), ⟨r.2, rfl⟩⟩
      invFun := fun s => (s.1.1, s.2.1)
      left_inv := fun r => rfl
      right_inv := by
        rintro ⟨⟨x, X⟩, ⟨t, h⟩⟩
        change wSupport R t = X at h
        subst h
        rfl }
  have hs : Summable fun s => F (eq.symm s) := (eq.symm.summable_iff).2 hF
  have h2 : ∑' q, f q = ∑' q, F q := by
    rw [← eq.symm.tsum_eq F, hs.tsum_sigma]
    rfl
  exact h1.trans h2

theorem wSupport_symm (R : PathData (G n)) (t : Signed × WKind) :
    wSupport R (psi (psiEquiv.symm t.1), t.2) = wSupport R t := by
  rw [show psi (psiEquiv.symm t.1) = t.1 from psiEquiv.apply_symm_apply _]

theorem Mt_support (R : PathData (G n)) (c : Clip) (α : ℝ) (t : Signed × WKind) (d d' : Link ℤ)
    (h : Mt R c α t d d' ≠ 0) : d ∈ wSupport R t ∧ d' ∈ wSupport R t := by
  obtain ⟨h1, h2⟩ := Mx_ne_zero R c α _ _ d d' h
  rw [← wSupport_symm]
  exact ⟨Sfin_sub R _ _ h1, Sfin_sub R _ _ h2⟩

theorem summable_Mt (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c) (e e' : Link ℤ) :
    Summable fun r : Pt ℤ × (Signed × WKind) => Mt R c α r.2 (e.1 - r.1, e.2) (e'.1 - r.1, e'.2) := by
  obtain ⟨C₀, h0, hK, hb⟩ := Mx_abs_le R c α hB ε hε
  have hsum := summable_termBoundT R c α σw C₀ Cb Λ hB h0 hK
  have hfin : ∀ t : Signed × WKind, Summable (fun x : Pt ℤ => |Mt R c α t (e.1 - x, e.2) (e'.1 - x, e'.2)|) ∧
      ∑' x : Pt ℤ, |Mt R c α t (e.1 - x, e.2) (e'.1 - x, e'.2)| ≤ 8 * termBound R c α σw C₀ t.2 := by
    intro t
    have hS := tsum_abs_le_card (fun x : Pt ℤ => Mt R c α t (e.1 - x, e.2) (e'.1 - x, e'.2))
      ((Sfin R (psiEquiv.symm t.1) t.2).image fun d => e.1 - d.1) (fun x hx => by
        by_contra h
        obtain ⟨h1, -⟩ := Mx_ne_zero R c α _ _ _ _ h
        exact hx (Finset.mem_image.2 ⟨_, h1, by simp⟩)) (termBound R c α σw C₀ t.2)
      (fun x => hb _ _ _ _)
    refine ⟨hS.1, hS.2.trans ?_⟩
    have hnn : 0 ≤ termBound R c α σw C₀ t.2 :=
      (abs_nonneg _).trans (hb (psiEquiv.symm t.1) t.2 (0, 0) (0, 0))
    have hc : ((Finset.image (fun d : Link ℤ => e.1 - d.1) (Sfin R (psiEquiv.symm t.1) t.2)).card : ℝ) ≤ 8 := by
      exact_mod_cast Finset.card_image_le.trans (card_Sfin R _ _)
    exact mul_le_mul_of_nonneg_right hc hnn
  have habs : Summable fun r : Pt ℤ × (Signed × WKind) =>
      |Mt R c α r.2 (e.1 - r.1, e.2) (e'.1 - r.1, e'.2)| := by
    refine (Equiv.prodComm (Signed × WKind) (Pt ℤ)).summable_iff.1 ?_
    refine (summable_prod_of_nonneg (f := fun r : (Signed × WKind) × Pt ℤ =>
      |Mt R c α r.1 (e.1 - r.2, e.2) (e'.1 - r.2, e'.2)|) (fun r => abs_nonneg _)).2 ⟨fun t => (hfin t).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun t => tsum_nonneg fun x => abs_nonneg _)
      (fun t => (hfin t).2) (hsum.mul_left 8)
  exact summable_abs_iff.1 habs

theorem hessTerm_eq (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    {cr : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms (n + 2) cr Cj) (hW : W.a = aCore R c α) (e e' : Link ℤ)
    (X' Y' : Lie (n + 2)) (p : LocalTerms.HessIdx e e') :
    W.hessTerm e e' X' Y' p = ∑' t : {t : Signed × WKind // wSupport R t = p.1.2},
      iteratedFDeriv ℝ 2 (gT R c α p.1.2 t.1) 0
        ![Pi.single ⟨(e.1 - p.1.1, e.2), p.2.1⟩ X', Pi.single ⟨(e'.1 - p.1.1, e'.2), p.2.2⟩ Y'] := by
  unfold LocalTerms.hessTerm derivX
  rw [hW]
  exact fibre_hess R c α σw Cb Λ hB _ _ _

theorem kernel_eq (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    {cr : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms (n + 2) cr Cj) (hW : W.a = aCore R c α) (e e' : Link ℤ) :
    W.kernel e e' = ∑' q : Pt ℤ × (Signed × WKind), Mt R c α q.2 (e.1 - q.1, e.2) (e'.1 - q.1, e'.2) := by
  have hsm : ∀ a : Fin (Module.finrank ℝ (Lie (n + 2))),
      Summable fun p : LocalTerms.HessIdx e e' => W.hessTerm e e' (stdOrthonormalBasis ℝ (Lie (n + 2)) a)
        (stdOrthonormalBasis ℝ (Lie (n + 2)) a) p := fun a => (W.summable_hessian e e' _ _).of_norm
  unfold LocalTerms.kernel scalarPart LocalTerms.hessian
  rw [← Summable.tsum_finsetSum (fun a _ => hsm a), ← tsum_mul_left]
  have h : ∀ p : LocalTerms.HessIdx e e', (Module.finrank ℝ (Lie (n + 2)) : ℝ)⁻¹ *
      ∑ a, W.hessTerm e e' (stdOrthonormalBasis ℝ (Lie (n + 2)) a) (stdOrthonormalBasis ℝ (Lie (n + 2)) a) p =
      ∑' t : {t : Signed × WKind // wSupport R t = p.1.2},
        Mt R c α t.1 (e.1 - p.1.1, e.2) (e'.1 - p.1.1, e'.2) := fun p => by
    simp only [hessTerm_eq R c α hB W hW]
    exact fibre_scalar R c α hB ε hε p.1.2 _ _ p.2.1 p.2.2
  simp only [h]
  exact regroup R e e' (fun r => Mt R c α r.2 (e.1 - r.1, e.2) (e'.1 - r.1, e'.2))
    (summable_Mt R c α hB ε hε e e') (fun x t h => Mt_support R c α t _ _ h)

end Kernel

/-! ## The symbol as a sum over the terms -/

section SymbolSum

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem norm_ph (k : Dir → ℝ) (u : Pt ℤ) : ‖ph k u‖ = 1 := by
  unfold ph
  rw [Complex.norm_exp]
  simp

/-- The terms of the symbol after the change of variables `(u, z') = (-x, z - x)`. -/
def Hh (R : PathData (G n)) (c : Clip) (α : ℝ) (k : Dir → ℝ) (i i' : Dir) :
    (Pt ℤ × Pt ℤ) × (Signed × WKind) → ℂ :=
  fun r => (Mt R c α r.2 (r.1.1, i) (r.1.2, i') : ℂ) * ph k (r.1.2 - r.1.1)

theorem norm_Hh (R : PathData (G n)) (c : Clip) (α : ℝ) (k : Dir → ℝ) (i i' : Dir) (r) :
    ‖Hh R c α k i i' r‖ = |Mt R c α r.2 (r.1.1, i) (r.1.2, i')| := by
  simp [Hh, norm_ph]

theorem summable_Hh (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c) (k : Dir → ℝ)
    (i i' : Dir) : Summable (Hh R c α k i i') := by
  obtain ⟨C₀, h0, hK, hb⟩ := Mx_abs_le R c α hB ε hε
  have hsum := summable_termBoundT R c α σw C₀ Cb Λ hB h0 hK
  have hfin : ∀ t : Signed × WKind, Summable (fun x : Pt ℤ × Pt ℤ => ‖Hh R c α k i i' (x, t)‖) ∧
      ∑' x : Pt ℤ × Pt ℤ, ‖Hh R c α k i i' (x, t)‖ ≤ 64 * termBound R c α σw C₀ t.2 := by
    intro t
    have hS := tsum_abs_le_card (fun x : Pt ℤ × Pt ℤ => Mt R c α t (x.1, i) (x.2, i'))
      (((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst) ×ˢ ((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst))
      (fun x hx => by
        by_contra h
        obtain ⟨h1, h2⟩ := Mx_ne_zero R c α _ _ _ _ h
        exact hx (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨_, h1, rfl⟩, Finset.mem_image.2 ⟨_, h2, rfl⟩⟩))
      (termBound R c α σw C₀ t.2) (fun x => hb _ _ _ _)
    simp only [norm_Hh]
    refine ⟨hS.1, hS.2.trans ?_⟩
    have hnn : 0 ≤ termBound R c α σw C₀ t.2 :=
      (abs_nonneg _).trans (hb (psiEquiv.symm t.1) t.2 (0, 0) (0, 0))
    have hc : ((((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst) ×ˢ
        ((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst)).card : ℝ) ≤ 64 := by
      rw [Finset.card_product]
      have := (Finset.card_image_le (s := Sfin R (psiEquiv.symm t.1) t.2) (f := Prod.fst)).trans
        (card_Sfin R (psiEquiv.symm t.1) t.2)
      have h2 : ((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst).card *
          ((Sfin R (psiEquiv.symm t.1) t.2).image Prod.fst).card ≤ 8 * 8 := Nat.mul_le_mul this this
      exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right hc hnn
  refine Summable.of_norm ?_
  refine (Equiv.prodComm (Signed × WKind) (Pt ℤ × Pt ℤ)).summable_iff.1 ?_
  refine (summable_prod_of_nonneg (f := fun r : (Signed × WKind) × (Pt ℤ × Pt ℤ) =>
    ‖Hh R c α k i i' (r.2, r.1)‖) (fun r => norm_nonneg _)).2 ⟨fun t => (hfin t).1, ?_⟩
  exact Summable.of_nonneg_of_le (fun t => tsum_nonneg fun x => norm_nonneg _)
    (fun t => (hfin t).2) (hsum.mul_left 64)

/-- The change of variables `(z, x) ↦ (u, z') = (-x, z - x)`. -/
def theta : Pt ℤ × (Pt ℤ × (Signed × WKind)) ≃ (Pt ℤ × Pt ℤ) × (Signed × WKind) where
  toFun r := ((-r.2.1, r.1 - r.2.1), r.2.2)
  invFun r := (r.1.2 - r.1.1, (-r.1.1, r.2))
  left_inv r := by rcases r with ⟨z, x, t⟩; simp
  right_inv r := by rcases r with ⟨⟨u, z'⟩, t⟩; simp

theorem symbol_eq (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    {cr : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms (n + 2) cr Cj) (hW : W.a = aCore R c α) (k : Dir → ℝ)
    (i i' : Dir) :
    W.symbol k i i' = ∑' t : Signed × WKind, ∑' x : Pt ℤ × Pt ℤ, Hh R c α k i i' (x, t) := by
  have hH := summable_Hh R c α hB ε hε k i i'
  have hG : ∀ z : Pt ℤ, (W.kernel (0, i) (z, i') : ℂ) *
      Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) =
      ∑' r : Pt ℤ × (Signed × WKind), Hh R c α k i i' (theta (z, r)) := by
    intro z
    rw [kernel_eq R c α hB ε hε W hW, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    simp only [Hh, theta, Equiv.coe_fn_mk, zero_sub, sub_neg_eq_add, sub_add_cancel, ph]
  unfold LocalTerms.symbol
  simp only [Matrix.of_apply, hG]
  have hs : Summable fun p : Pt ℤ × (Pt ℤ × (Signed × WKind)) => Hh R c α k i i' (theta p) :=
    theta.summable_iff.2 hH
  rw [← hs.tsum_prod' (fun z => hs.prod_factor z), theta.tsum_eq (Hh R c α k i i')]
  rw [← (Equiv.prodComm (Signed × WKind) (Pt ℤ × Pt ℤ)).tsum_eq (Hh R c α k i i')]
  have hs2 := (Equiv.prodComm (Signed × WKind) (Pt ℤ × Pt ℤ)).summable_iff.2 hH
  exact hs2.tsum_prod' (fun t => hs2.prod_factor t)

end SymbolSum

/-! ## The phases and the pairs of plaquette coefficients -/

section Phases

open scoped Matrix.Norms.Frobenius

theorem star_ph (k : Dir → ℝ) (u : Pt ℤ) : star (ph k u) = Complex.exp (-(Complex.I * ∑ a, (k a : ℂ) * (u a : ℂ))) := by
  rw [Complex.star_def, ph, ← Complex.exp_conj]
  congr 1
  simp [map_sum, Complex.conj_ofReal]

theorem ph_sub (k : Dir → ℝ) (x y : Pt ℤ) : ph k (y - x) = star (ph k x) * ph k y := by
  rw [star_ph]
  exact phase_sub k x y

/-- The curl of the pull of the plane wave in direction `i`. -/
def Lam (σ : SignedPerm) (p : Plaq ℤ) (k : Dir → ℝ) (i : Dir) : ℂ :=
  curl (pullAdd σ (planeWave k (Pi.single i 1))) p

theorem star_curl_pullAdd (σ : SignedPerm) (A : Link ℤ → ℂ) (p : Plaq ℤ) :
    star (curl (pullAdd σ A) p) = curl (pullAdd σ (fun e => star (A e))) p := by
  rw [curl_pullAdd, curl_pullAdd, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.real_smul]

theorem Lc_tsum_phi (σ : SignedPerm) (p : Plaq ℤ) (i : Dir) (φ : Pt ℤ → ℂ) :
    ∑' u : Pt ℤ, (Lc σ p (u, i) : ℂ) * φ u =
      curl (pullAdd σ (fun e => φ e.1 * (Pi.single i (1 : ℂ) : Dir → ℂ) e.2)) p := by
  rw [← Lc_tsum]
  have hg : Function.Injective (fun u : Pt ℤ => ((u, i) : Link ℤ)) := fun a b h => (Prod.mk.inj h).1
  rw [← hg.tsum_eq (f := fun d => (Lc σ p d : ℂ) * (φ d.1 * (Pi.single i (1 : ℂ) : Dir → ℂ) d.2))]
  · refine tsum_congr fun u => ?_
    simp
  · intro d hd
    have h2 : d.2 = i := by
      by_contra h
      apply hd
      simp [h]
    exact ⟨d.1, by rw [← h2]⟩

theorem Lam_eq (σ : SignedPerm) (p : Plaq ℤ) (k : Dir → ℝ) (i : Dir) :
    ∑' u : Pt ℤ, (Lc σ p (u, i) : ℂ) * ph k u = Lam σ p k i := by
  rw [Lc_tsum_phi]
  rfl

theorem star_Lam_eq (σ : SignedPerm) (p : Plaq ℤ) (k : Dir → ℝ) (i : Dir) :
    ∑' u : Pt ℤ, (Lc σ p (u, i) : ℂ) * star (ph k u) = star (Lam σ p k i) := by
  rw [Lc_tsum_phi, Lam, star_curl_pullAdd]
  congr 2
  funext e
  simp only [planeWave, star_mul', Pi.single_apply]
  split_ifs <;> simp [ph]

theorem summable_Lc_mul (σ : SignedPerm) (p : Plaq ℤ) (i : Dir) (φ : Pt ℤ → ℂ) :
    Summable fun u : Pt ℤ => ‖(Lc σ p (u, i) : ℂ) * φ u‖ := by
  refine summable_of_ne_finset_zero (s := (Fset σ p).image Prod.fst) fun u hu => ?_
  have : Lc σ p (u, i) = 0 := Lc_eq_zero fun h => hu (Finset.mem_image.2 ⟨_, h, rfl⟩)
  simp [this]

theorem PS (σ : SignedPerm) (p q : Plaq ℤ) (k : Dir → ℝ) (i i' : Dir) :
    ∑' x : Pt ℤ × Pt ℤ, ((Lc σ p (x.1, i) * Lc σ q (x.2, i') : ℝ) : ℂ) * ph k (x.2 - x.1) =
      star (Lam σ p k i) * Lam σ q k i' := by
  rw [← star_Lam_eq, ← Lam_eq, tsum_mul_tsum_of_summable_norm (summable_Lc_mul σ p i _) (summable_Lc_mul σ q i' _)]
  refine tsum_congr fun x => ?_
  rw [ph_sub]
  push_cast
  ring

theorem summable_PS (σ : SignedPerm) (p q : Plaq ℤ) (k : Dir → ℝ) (i i' : Dir) :
    Summable fun x : Pt ℤ × Pt ℤ => ((Lc σ p (x.1, i) * Lc σ q (x.2, i') : ℝ) : ℂ) * ph k (x.2 - x.1) := by
  have := (summable_mul_of_summable_norm (summable_Lc_mul σ p i (fun u => star (ph k u)))
    (summable_Lc_mul σ q i' (fun u => ph k u)))
  refine this.congr fun x => ?_
  rw [ph_sub]
  push_cast
  ring

theorem PS2 (σ : SignedPerm) (p q : Plaq ℤ) (k : Dir → ℝ) (i i' : Dir) :
    ∑' x : Pt ℤ × Pt ℤ, ((Lc σ p (x.1, i) * Lc σ q (x.2, i') + Lc σ p (x.2, i') * Lc σ q (x.1, i) : ℝ) : ℂ) *
      ph k (x.2 - x.1) = star (Lam σ p k i) * Lam σ q k i' + star (Lam σ q k i) * Lam σ p k i' := by
  have h1 := PS σ p q k i i'
  have h2 := PS σ q p k i i'
  have s1 := summable_PS σ p q k i i'
  have s2 := summable_PS σ q p k i i'
  rw [← h1, ← h2, ← s1.tsum_add s2]
  refine tsum_congr fun x => ?_
  push_cast
  ring

end Phases

/-! ## The contribution of one term to the symbol -/

section Contribution

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

/-- The contribution of the term `(σ, κ)` to the entry `(i, i')` of the symbol. -/
def Tk (R : PathData (G n)) (c : Clip) (α : ℝ) (k : Dir → ℝ) (i i' : Dir) (σ : SignedPerm) : WKind → ℂ
  | .plaq q => (((Fintype.card Signed : ℝ)⁻¹ * c.direct : ℝ) : ℂ) *
      (star (Lam σ ((0 : Pt ℤ), q) k i) * Lam σ ((0 : Pt ℤ), q) k i')
  | .row q a b => (((Fintype.card Signed : ℝ)⁻¹ * ((R.row q a).1 * (R.row q b).1 / 2) : ℝ) : ℂ) *
      (star (Lam σ (slotP (R.row q a).2) k i) * Lam σ (slotP (R.row q b).2) k i' +
        star (Lam σ (slotP (R.row q b).2) k i) * Lam σ (slotP (R.row q a).2) k i')
  | .cubic _ => 0
  | .quartic _ => 0
  | .loop l => (((Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
        ((Fintype.card (G n).ColorIndex : ℝ)⁻¹ * loopTrace R l) : ℝ) : ℂ) *
      (star (Lam σ (slotP ((R.loop l).leg 0)) k i) * Lam σ (slotP ((R.loop l).leg 1)) k i' +
        star (Lam σ (slotP ((R.loop l).leg 1)) k i) * Lam σ (slotP ((R.loop l).leg 0)) k i')

theorem tsum_Hh_kind (R : PathData (G n)) (c : Clip) (α : ℝ) (k : Dir → ℝ) (i i' : Dir) (σ : SignedPerm)
    (κ : WKind) : ∑' x : Pt ℤ × Pt ℤ, Hh R c α k i i' (x, (psiEquiv σ, κ)) = Tk R c α k i i' σ κ := by
  have hM : ∀ d d', Mt R c α (psiEquiv σ, κ) d d' = Mx R c α σ κ d d' := fun d d' => by
    simp [Mt]
  simp only [Hh, hM]
  cases κ with
  | plaq q =>
    simp only [Mx, Tk]
    have : ∀ x : Pt ℤ × Pt ℤ, ((((Fintype.card Signed : ℝ)⁻¹ * c.direct) *
        (Lc σ ((0 : Pt ℤ), q) (x.1, i) * Lc σ ((0 : Pt ℤ), q) (x.2, i')) : ℝ) : ℂ) * ph k (x.2 - x.1) =
        (((Fintype.card Signed : ℝ)⁻¹ * c.direct : ℝ) : ℂ) *
          (((Lc σ ((0 : Pt ℤ), q) (x.1, i) * Lc σ ((0 : Pt ℤ), q) (x.2, i') : ℝ) : ℂ) * ph k (x.2 - x.1)) :=
      fun x => by push_cast; ring
    simp only [this, tsum_mul_left, PS]
  | row q a b =>
    simp only [Mx, Tk, slotLc_eq]
    have : ∀ x : Pt ℤ × Pt ℤ, ((((Fintype.card Signed : ℝ)⁻¹ * ((R.row q a).1 * (R.row q b).1 / 2)) *
        (Lc σ (slotP (R.row q a).2) (x.1, i) * Lc σ (slotP (R.row q b).2) (x.2, i') +
          Lc σ (slotP (R.row q a).2) (x.2, i') * Lc σ (slotP (R.row q b).2) (x.1, i)) : ℝ) : ℂ) *
        ph k (x.2 - x.1) = (((Fintype.card Signed : ℝ)⁻¹ * ((R.row q a).1 * (R.row q b).1 / 2) : ℝ) : ℂ) *
          (((Lc σ (slotP (R.row q a).2) (x.1, i) * Lc σ (slotP (R.row q b).2) (x.2, i') +
            Lc σ (slotP (R.row q a).2) (x.2, i') * Lc σ (slotP (R.row q b).2) (x.1, i) : ℝ) : ℂ) *
            ph k (x.2 - x.1)) := fun x => by push_cast; ring
    simp only [this, tsum_mul_left, PS2]
  | cubic l => simp [Mx, Tk]
  | quartic l => simp [Mx, Tk]
  | loop l =>
    simp only [Mx, Tk, slotLc_eq]
    have : ∀ x : Pt ℤ × Pt ℤ, ((((Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
        ((Fintype.card (G n).ColorIndex : ℝ)⁻¹ * loopTrace R l)) *
        (Lc σ (slotP ((R.loop l).leg 0)) (x.1, i) * Lc σ (slotP ((R.loop l).leg 1)) (x.2, i') +
          Lc σ (slotP ((R.loop l).leg 0)) (x.2, i') * Lc σ (slotP ((R.loop l).leg 1)) (x.1, i)) : ℝ) : ℂ) *
        ph k (x.2 - x.1) = (((Fintype.card Signed : ℝ)⁻¹ * α⁻¹ *
          ((Fintype.card (G n).ColorIndex : ℝ)⁻¹ * loopTrace R l) : ℝ) : ℂ) *
          (((Lc σ (slotP ((R.loop l).leg 0)) (x.1, i) * Lc σ (slotP ((R.loop l).leg 1)) (x.2, i') +
            Lc σ (slotP ((R.loop l).leg 0)) (x.2, i') * Lc σ (slotP ((R.loop l).leg 1)) (x.1, i) : ℝ) : ℂ) *
            ph k (x.2 - x.1)) := fun x => by push_cast; ring
    simp only [this, tsum_mul_left, PS2]

end Contribution

/-! ## Summing the kinds of terms -/

section Kinds

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem norm_planeWave_le (k : Dir → ℝ) (i : Dir) (e : Link ℤ) : ‖planeWave k (Pi.single i 1) e‖ ≤ 1 := by
  have h := norm_ph k e.1
  unfold planeWave
  rw [norm_mul]
  change ‖ph k e.1‖ * _ ≤ 1
  rw [h, one_mul]
  by_cases hi : e.2 = i <;> simp [hi]

theorem norm_Lam_le (σ : SignedPerm) (p : Plaq ℤ) (k : Dir → ℝ) (i : Dir) : ‖Lam σ p k i‖ ≤ 4 := by
  unfold Lam
  rw [curl_pullAdd]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j : Fin 4, ‖cc σ p j • planeWave k (Pi.single i 1) (mm σ p j)‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_eq_abs, abs_cc, one_mul]
    exact norm_planeWave_le k i _
  calc ∑ j : Fin 4, ‖cc σ p j • planeWave k (Pi.single i 1) (mm σ p j)‖ ≤ ∑ j : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => h j
    _ = 4 := by simp

theorem summable_row_abs (R : PathData (G n)) (c : Clip) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ) (q : PlaqAxes) :
    Summable fun a : ℕ => |(R.row q a).1| := by
  refine Summable.of_nonneg_of_le (fun a => abs_nonneg _) (fun a => ?_) (hB.rows q).2.1
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hB.width.le (by positivity)))

theorem row_sum (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (σ : SignedPerm) (k : Dir → ℝ) (i i' : Dir) (q : PlaqAxes) :
    ∑' ab : ℕ × ℕ, Tk R c α k i i' σ (.row q ab.1 ab.2) =
      (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
        (star (rowCurl R q (pullLin σ (planeWave k (Pi.single i 1)))) *
          rowCurl R q (pullLin σ (planeWave k (Pi.single i' 1)))) := by
  let f : ℕ → ℂ := fun a => ((R.row q a).1 : ℂ) * Lam σ (slotP (R.row q a).2) k i
  let g : ℕ → ℂ := fun a => ((R.row q a).1 : ℂ) * Lam σ (slotP (R.row q a).2) k i'
  have hs : ∀ (j : Dir), Summable fun a : ℕ => ‖((R.row q a).1 : ℂ) * Lam σ (slotP (R.row q a).2) k j‖ :=
    fun j => Summable.of_nonneg_of_le (fun a => norm_nonneg _) (fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_Lam_le σ _ k j) (abs_nonneg _) |>.trans_eq (by ring))
      ((summable_row_abs R c hB q).mul_left 4)
  have hf : Summable fun a => ‖starRingEnd ℂ (f a)‖ := by simpa [f] using hs i
  have hg : Summable fun a => ‖g a‖ := hs i'
  have e1 : rowCurl R q (pullLin σ (planeWave k (Pi.single i 1))) = ∑' a, f a := rfl
  have e2 : rowCurl R q (pullLin σ (planeWave k (Pi.single i' 1))) = ∑' a, g a := rfl
  rw [e1, e2, Complex.star_def, Complex.conj_tsum]
  have hX := summable_mul_of_summable_norm hf hg
  have hX' : Summable fun ab : ℕ × ℕ => (starRingEnd ℂ (f ab.2)) * g ab.1 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hX
  have h1 : ∀ ab : ℕ × ℕ, Tk R c α k i i' σ (.row q ab.1 ab.2) =
      (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) / 2 *
        ((starRingEnd ℂ (f ab.1)) * g ab.2 + (starRingEnd ℂ (f ab.2)) * g ab.1) := fun ab => by
    simp only [Tk, f, g, Complex.star_def, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hsw : ∑' ab : ℕ × ℕ, (starRingEnd ℂ (f ab.2)) * g ab.1 =
      ∑' ab : ℕ × ℕ, (starRingEnd ℂ (f ab.1)) * g ab.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun ab : ℕ × ℕ => (starRingEnd ℂ (f ab.1)) * g ab.2)
  calc ∑' ab : ℕ × ℕ, Tk R c α k i i' σ (.row q ab.1 ab.2)
      = ∑' ab : ℕ × ℕ, (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) / 2 *
        ((starRingEnd ℂ (f ab.1)) * g ab.2 + (starRingEnd ℂ (f ab.2)) * g ab.1) := tsum_congr h1
    _ = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) / 2 * ∑' ab : ℕ × ℕ,
        ((starRingEnd ℂ (f ab.1)) * g ab.2 + (starRingEnd ℂ (f ab.2)) * g ab.1) := tsum_mul_left
    _ = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) / 2 * (∑' ab : ℕ × ℕ, (starRingEnd ℂ (f ab.1)) * g ab.2 +
        ∑' ab : ℕ × ℕ, (starRingEnd ℂ (f ab.2)) * g ab.1) := by rw [hX.tsum_add hX']
    _ = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
        ((∑' a, starRingEnd ℂ (f a)) * ∑' a, g a) := by
      rw [hsw, tsum_mul_tsum_of_summable_norm hf hg]
      ring

theorem Lam_eq_curl (σ : SignedPerm) (p : Plaq ℤ) (k : Dir → ℝ) (i : Dir) :
    Lam σ p k i = curl (pullLin σ (planeWave k (Pi.single i 1))) p := rfl

theorem slotCurl_eq (a : Slot) (A : Link ℤ → ℂ) : slotCurl a A = curl A (slotP a) := rfl

theorem rows_sum (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (σ : SignedPerm) (k : Dir → ℝ) (i i' : Dir)
    (h1 : Summable fun p : PlaqAxes × ℕ × ℕ => Tk R c α k i i' σ (.row p.1 p.2.1 p.2.2)) :
    ∑' p : PlaqAxes × ℕ × ℕ, Tk R c α k i i' σ (.row p.1 p.2.1 p.2.2) =
      ∑ q : PlaqAxes, (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
        (star (rowCurl R q (pullLin σ (planeWave k (Pi.single i 1)))) *
          rowCurl R q (pullLin σ (planeWave k (Pi.single i' 1)))) := by
  rw [h1.tsum_prod' (fun q => h1.prod_factor q), tsum_fintype]
  exact Finset.sum_congr rfl fun q _ => row_sum R c α hB σ k i i' q

theorem plaq_sum (R : PathData (G n)) (c : Clip) (α : ℝ) (σ : SignedPerm) (k : Dir → ℝ) (i i' : Dir) :
    ∑ q : PlaqAxes, Tk R c α k i i' σ (.plaq q) = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
      ((c.direct : ℂ) * ∑ q : PlaqAxes, star (curl (pullLin σ (planeWave k (Pi.single i 1)))
        (((0 : Pt ℤ), q) : Plaq ℤ)) * curl (pullLin σ (planeWave k (Pi.single i' 1)))
          (((0 : Pt ℤ), q) : Plaq ℤ)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Tk, Lam_eq_curl]
  push_cast
  ring

theorem loops_sum (R : PathData (G n)) (c : Clip) (α : ℝ) (σ : SignedPerm) (k : Dir → ℝ) (i i' : Dir) :
    ∑' l : ℕ, Tk R c α k i i' σ (.loop l) = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
      (((α⁻¹ * (Fintype.card (G n).ColorIndex : ℝ)⁻¹ : ℝ) : ℂ) * ∑' l : ℕ, (loopTrace R l : ℂ) *
        (star (slotCurl ((R.loop l).leg 0) (pullLin σ (planeWave k (Pi.single i 1)))) *
          slotCurl ((R.loop l).leg 1) (pullLin σ (planeWave k (Pi.single i' 1))) +
          star (slotCurl ((R.loop l).leg 1) (pullLin σ (planeWave k (Pi.single i 1)))) *
          slotCurl ((R.loop l).leg 0) (pullLin σ (planeWave k (Pi.single i' 1))))) := by
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [Tk, slotCurl_eq, Lam_eq_curl]
  push_cast
  ring

theorem tsum_Tk (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (σ : SignedPerm) (k : Dir → ℝ) (i i' : Dir) (hS : Summable fun κ => Tk R c α k i i' σ κ) :
    ∑' κ, Tk R c α k i i' σ κ = (((Fintype.card Signed : ℝ)⁻¹ : ℝ) : ℂ) *
      wSesq R c α (pullLin σ (planeWave k (Pi.single i 1))) (pullLin σ (planeWave k (Pi.single i' 1))) := by
  have inj_row : Function.Injective (fun p : PlaqAxes × ℕ × ℕ => WKind.row p.1 p.2.1 p.2.2) := by
    intro p q h
    simp only [WKind.row.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have h1 : Summable fun p : PlaqAxes × ℕ × ℕ => Tk R c α k i i' σ (.row p.1 p.2.1 p.2.2) :=
    Summable.comp_injective (f := fun κ => Tk R c α k i i' σ κ)
      (i := fun p : PlaqAxes × ℕ × ℕ => WKind.row p.1 p.2.1 p.2.2) hS inj_row
  have h2 : Summable fun l : ℕ => Tk R c α k i i' σ (.cubic l) :=
    Summable.comp_injective (f := fun κ => Tk R c α k i i' σ κ) (i := fun l : ℕ => WKind.cubic l) hS
      (fun a b h => by simpa using h)
  have h3 : Summable fun l : ℕ => Tk R c α k i i' σ (.quartic l) :=
    Summable.comp_injective (f := fun κ => Tk R c α k i i' σ κ) (i := fun l : ℕ => WKind.quartic l) hS
      (fun a b h => by simpa using h)
  have h4 : Summable fun l : ℕ => Tk R c α k i i' σ (.loop l) :=
    Summable.comp_injective (f := fun κ => Tk R c α k i i' σ κ) (i := fun l : ℕ => WKind.loop l) hS
      (fun a b h => by simpa using h)
  rw [tsum_wkind h1 h2 h3 h4, rows_sum R c α hB σ k i i' h1, plaq_sum, loops_sum]
  have hc : ∑' l : ℕ, Tk R c α k i i' σ (.cubic l) = 0 := by simp [Tk]
  have hq : ∑' l : ℕ, Tk R c α k i i' σ (.quartic l) = 0 := by simp [Tk]
  rw [hc, hq, wSesq]
  simp only [add_zero, ← Finset.mul_sum, mul_add]

end Kinds

/-! ## The multiplier identity -/

section Final

open scoped Matrix.Norms.Frobenius
open YM.Push.Uniform

variable {n : ℕ}

theorem symbol_eq_wMult (R : PathData (G n)) (c : Clip) (α : ℝ) {σw Cb Λ : ℝ} (hB : R.Bounds c σw Cb Λ)
    (ε : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (hε : ∀ c, (ε c).mat = (G n).colorMat c)
    {cr : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms (n + 2) cr Cj) (hW : W.a = aCore R c α) (k : Dir → ℝ) :
    W.symbol k = wMult R c α k := by
  ext i i'
  rw [symbol_eq R c α hB ε hε W hW k i i']
  have hH := summable_Hh R c α hB ε hε k i i'
  have hT : Summable fun t : Signed × WKind => ∑' x : Pt ℤ × Pt ℤ, Hh R c α k i i' (x, t) :=
    ((Equiv.prodComm (Signed × WKind) (Pt ℤ × Pt ℤ)).summable_iff.2 hH).prod
  let e : SignedPerm × WKind ≃ Signed × WKind := Equiv.prodCongr psiEquiv (Equiv.refl _)
  have hTk : ∀ p : SignedPerm × WKind, (∑' x : Pt ℤ × Pt ℤ, Hh R c α k i i' (x, e p)) =
      Tk R c α k i i' p.1 p.2 := fun p => tsum_Hh_kind R c α k i i' p.1 p.2
  have hSk : Summable fun p : SignedPerm × WKind => Tk R c α k i i' p.1 p.2 :=
    (e.summable_iff.2 hT).congr hTk
  rw [← e.tsum_eq (fun t => ∑' x : Pt ℤ × Pt ℤ, Hh R c α k i i' (x, t))]
  simp only [hTk]
  rw [hSk.tsum_prod' (fun σ => hSk.prod_factor σ), tsum_fintype]
  simp only [tsum_Tk R c α hB _ k i i' (hSk.prod_factor _)]
  rw [← Finset.mul_sum, wMult, Matrix.of_apply, Fintype.card_congr psiEquiv]

end Final

theorem proof : ∀ n : ℕ, T0c.Stmt → T0d.Stmt → T10_0.Stmt → T10_2b1.Stmt n :=
  fun n h0c _h0d _h10 p b c Cj F nn v i u w hu W hW k => by
    obtain ⟨ε, hε, -⟩ := h0c n
    exact symbol_eq_wMult u.path u.clip u.beta hu.lives.valid.paths ε hε W hW k

end Bridge.T10_2b1
