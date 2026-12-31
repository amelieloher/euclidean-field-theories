module

public import YMFlow.M2.Proofs.ScalingAll.P24
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Torus.XU1

/-!
# Part (i) of l.scaling: the curl of `J1_f` in Fourier space

`curl u(p) = (2π)⁻⁴ ∫ c_p(q)·û(q) dq` with `c_p(q) = e^{iq·x}(-h_b e_a + h_a e_b)` for `p = (x,(a,b))`;
`c_p·h = 0`, so `c_p·Πw = c_p·w`, and for `u = J1_f` (`Πû = L_f` a.e., `jcore`) the curl is the Fourier
coefficient of `e^{-iℓq·y} c_p(q)·Λ(q)e_d`, `f = (y,d)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow MeasureTheory Matrix

/-- The symbol of the curl at the plaquette `p = (x,(a,b))`. -/
@[expose] def cvec (p : Plaq ℤ) (q : Dir → ℝ) : Dir → ℂ :=
  ewave q p.1 • (Pi.single p.2.1.1 (-hvec q p.2.1.2) + Pi.single p.2.1.2 (hvec q p.2.1.1))

theorem dot_two {a b : Dir} (α β : ℂ) (v : Dir → ℂ) :
    (Pi.single a α + Pi.single b β : Dir → ℂ) ⬝ᵥ v = α * v a + β * v b := by
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem cvec_dot (p : Plaq ℤ) (q : Dir → ℝ) (v : Dir → ℂ) :
    cvec p q ⬝ᵥ v = ewave q p.1 * (-hvec q p.2.1.2 * v p.2.1.1 + hvec q p.2.1.1 * v p.2.1.2) := by
  unfold cvec
  rw [smul_dotProduct, dot_two, smul_eq_mul]

theorem cvec_dot_hvec (p : Plaq ℤ) (q : Dir → ℝ) : cvec p q ⬝ᵥ hvec q = 0 := by
  rw [cvec_dot]; ring

theorem cvec_dot_piK (p : Plaq ℤ) (q : Dir → ℝ) (w : Dir → ℂ) :
    cvec p q ⬝ᵥ (piK q *ᵥ w) = cvec p q ⬝ᵥ w := by
  have : piK q *ᵥ w = w - Lib.SUChart.gcoef q w • hvec q := by
    funext i; rw [Lib.SUChart.piK_apply]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, dotProduct_sub, dotProduct_smul, cvec_dot_hvec, smul_zero, sub_zero]

theorem norm_cvec_dot_le (p : Plaq ℤ) (q : Dir → ℝ) (v : Dir → ℂ) :
    ‖cvec p q ⬝ᵥ v‖ ≤ 2 * Real.sqrt (hsq q) * ‖v‖ := by
  rw [cvec_dot, norm_mul, norm_ewave, one_mul]
  have h1 : ∀ i, ‖hvec q i‖ ≤ Real.sqrt (hsq q) := fun i =>
    Real.le_sqrt_of_sq_le (Lib.Misc.norm_hvec_sq_le q i)
  have h2 : ∀ i, ‖v i‖ ≤ ‖v‖ := fun i => norm_le_pi_norm v i
  have hs := Real.sqrt_nonneg (hsq q)
  calc ‖-hvec q p.2.1.2 * v p.2.1.1 + hvec q p.2.1.1 * v p.2.1.2‖
      ≤ ‖hvec q p.2.1.2‖ * ‖v p.2.1.1‖ + ‖hvec q p.2.1.1‖ * ‖v p.2.1.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_neg]
    _ ≤ Real.sqrt (hsq q) * ‖v‖ + Real.sqrt (hsq q) * ‖v‖ := by
        gcongr
        · exact h1 _
        · exact h2 _
        · exact h1 _
        · exact h2 _
    _ = _ := by ring

/-- **Inversion for the curl** of an absolutely summable field. -/
theorem curl_inv (u : Field ℤ ℝ) (hu : Summable fun e => |u e|) (p : Plaq ℤ) :
    ∫ q in kbox, cvec p q ⬝ᵥ fourierField u q = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * ((curl u p : ℝ) : ℂ) := by
  obtain ⟨x, ⟨⟨a, b⟩, _⟩⟩ := p
  have e : ∀ q, cvec (x, ⟨(a, b), by assumption⟩) q ⬝ᵥ fourierField u q =
      ewave q x * fourierField u q a - ewave q (x + unit b) * fourierField u q a +
        ewave q (x + unit a) * fourierField u q b - ewave q x * fourierField u q b := by
    intro q
    rw [cvec_dot]
    simp only [Lib.Misc.hvec_eq, ewave_add]
    ring
  have hi : ∀ y i, IntegrableOn (fun q => ewave q y * fourierField u q i) kbox := fun y i =>
    Lib.Torus.integrable_ewave_mul (integrableOn_fourierField u hu i) y
  simp_rw [e]
  rw [integral_sub ?h1 ?h2, integral_add ?h3 ?h4, integral_sub ?h5 ?h6, l1_inv u hu, l1_inv u hu,
    l1_inv u hu, l1_inv u hu]
  · simp only [curl]
    push_cast
    ring
  case h1 => exact ((hi x a).sub (hi (x + unit b) a)).add (hi (x + unit a) b)
  case h2 => exact hi x b
  case h3 => exact (hi x a).sub (hi (x + unit b) a)
  case h4 => exact hi (x + unit a) b
  case h5 => exact hi x a
  case h6 => exact hi (x + unit b) a

theorem integrableOn_cvec (u : Field ℤ ℝ) (hu : Summable fun e => |u e|) (p : Plaq ℤ) :
    IntegrableOn (fun q => cvec p q ⬝ᵥ fourierField u q) kbox := by
  have hi : ∀ i, IntegrableOn (fun q => fourierField u q i) kbox := integrableOn_fourierField u hu
  have e : (fun q => cvec p q ⬝ᵥ fourierField u q) = fun q =>
      (-(ewave q p.1 * hvec q p.2.1.2)) * fourierField u q p.2.1.1 +
        (ewave q p.1 * hvec q p.2.1.1) * fourierField u q p.2.1.2 := by
    funext q; rw [cvec_dot]; ring
  rw [e]
  have hb : ∀ i, ∀ q, ‖ewave q p.1 * hvec q i‖ ≤ 2 := fun i q => by
    rw [norm_mul, norm_ewave, one_mul]; exact Lib.Misc.norm_hvec_le q i
  have hc : ∀ i, Continuous fun q => ewave q p.1 * hvec q i := fun i =>
    (continuous_ewave p.1).mul ((continuous_apply i).comp Lib.Misc.continuous_hvec)
  refine Integrable.add ?_ ?_
  · refine (hi _).bdd_mul (c := 2) (hc _).neg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_neg]; exact hb _ q
  · exact (hi _).bdd_mul (hc _).aestronglyMeasurable (Filter.Eventually.of_forall fun q => hb _ q)

/-- `g(q) = c_p(q)·Λ(q)e_d`. -/
@[expose] def gcurl (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (pl : Plaq ℤ) (d : Dir) (q : Dir → ℝ) : ℂ :=
  cvec pl q ⬝ᵥ (Lam p Km Kmj j q *ᵥ Pi.single d 1)

theorem cvec_lift {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern}
    {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (pl : Plaq ℤ) (f : Link ℤ) :
    ∀ᵐ q ∂μk, cvec pl q ⬝ᵥ fourierField (col J f) q =
      star (ewave (((p.b : ℝ) ^ j) • q) f.1) * gcurl p Km Kmj j pl f.2 q := by
  filter_upwards [jcore hb hc hBody hB f] with q hq
  rw [← cvec_dot_piK pl q, hq, longliftOf_unit, dotProduct_smul, smul_eq_mul]
  rfl

/-- **The curl of `J1_f` as a Fourier coefficient.** -/
theorem curl_col_eq {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern}
    {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (pl : Plaq ℤ) (f : Link ℤ) :
    (∫ q in kbox, star (ewave (((p.b : ℝ) ^ j) • q) f.1) * gcurl p Km Kmj j pl f.2 q) =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * ((curl (col J f) pl : ℝ) : ℂ) ∧
    IntegrableOn (fun q => star (ewave (((p.b : ℝ) ^ j) • q) f.1) * gcurl p Km Kmj j pl f.2 q) kbox := by
  have h := cvec_lift hb hc hBody hB pl f
  have hu := summable_col hb hc hB f
  refine ⟨?_, ?_⟩
  · rw [← curl_inv (col J f) hu pl]
    exact (integral_congr_ae h).symm
  · exact (integrableOn_cvec (col J f) hu pl).congr h

theorem integrableOn_gcurl {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c)
    {Km Kmj J : Kern} {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (pl : Plaq ℤ) (d : Dir) :
    IntegrableOn (gcurl p Km Kmj j pl d) kbox := by
  have h := (curl_col_eq hb hc hBody hB pl (0, d)).2
  simp only [Lib.OneStep.ewave_zero, star_one, one_mul] at h
  exact h

end YMFlow.M2.Proofs.ScalingAll
