module

public import YMFlow.M1.Proofs.Fe.LieB
import YMFlow.Lib.SUChart.SUChart08

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial MeasureTheory

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
  {jm : Link (Torus Lf) → Link (Torus Lc) → ℝ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {K : ℕ → ℝ} {CJ : ℝ}

theorem contDiff_atLink (n : WithTop ℕ∞) (A : Field (Torus Lf) (Lie N)) (e' : Link (Torus Lf)) :
    ContDiff ℝ n (fun X : Lie N => A + atLink e' X) := by
  classical
  refine contDiff_const.add (contDiff_pi.2 fun j => ?_)
  by_cases h : j = e'
  · subst h; simp only [atLink, Pi.single_eq_same]; exact contDiff_id
  · simpa [atLink, Pi.single_apply, h] using contDiff_const

/-- The components of the interpolated gradient are polynomials, so it is smooth in `A`. -/
theorem interp_eq_sum (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (e : Link (Torus Lf)) (he : ¬ inTreeT b e) :
    ∃ q : LieIdx N → MvPolynomial (LocalVar b Lc Lf N) ℝ, ∀ (A : Field (Torus Lf) (Lie N))
      (B : Field (Torus Lc) (Lie N)),
      interpG jm Γ f e A B = ∑ a, localEval (q a) A B • lieBasis N a := by
  choose q hq using fun a => interp_poly jm Γ hG.zok f e he a
  refine ⟨q, fun A B => ?_⟩
  conv_lhs => rw [← (lieBasis N).sum_repr' (interpG jm Γ f e A B)]
  simp_rw [hq]

theorem interp_contDiff (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (e : Link (Torus Lf)) (he : ¬ inTreeT b e)
    (n : WithTop ℕ∞) (B : Field (Torus Lc) (Lie N)) :
    ContDiff ℝ n (fun A => interpG jm Γ f e A B) := by
  obtain ⟨q, hq⟩ := interp_eq_sum hG f e he
  have : (fun A => interpG jm Γ f e A B) = fun A => ∑ a, localEval (q a) A B • lieBasis N a :=
    funext fun A => hq A B
  rw [this]
  exact ContDiff.sum fun a _ => (contDiff_localEval n (q a) B).smul contDiff_const

theorem interp_continuous (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (e : Link (Torus Lf)) (he : ¬ inTreeT b e) :
    Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      interpG jm Γ f e p.1 p.2) := by
  obtain ⟨q, hq⟩ := interp_eq_sum hG f e he
  have : (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => interpG jm Γ f e p.1 p.2) =
      fun p => ∑ a, localEval (q a) p.1 p.2 • lieBasis N a := funext fun p => hq p.1 p.2
  rw [this]
  exact continuous_finsetSum _ fun a _ => (Lib.SUChart.continuous_localEval (q a)).smul continuous_const

theorem interp_fderiv (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    (dist : LocalVar b Lc Lf N → ℕ) (hloc : LocalSum dist ν f) (e : Link (Torus Lf))
    (he : ¬ inTreeT b e) (r : ℕ) (hr : ∀ a : LieIdx N, dist (Sum.inl (⟨e, he⟩, a)) = r)
    (e' : Link (Torus Lf)) (he' : ¬ inTreeT b e') {R : ℝ} (hR : 0 ≤ R)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ R)
    (hB : ∀ f, ‖B f‖ ≤ R) :
    DifferentiableAt ℝ (fun X : Lie N => interpG jm Γ f e (A + atLink e' X) B) 0 ∧
      ‖fderiv ℝ (fun X : Lie N => interpG jm Γ f e (A + atLink e' X) B) 0‖ ≤
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
          Mb K d (R + CJ * R + 1) R := by
  have hdiff : DifferentiableAt ℝ (fun X : Lie N => interpG jm Γ f e (A + atLink e' X) B) 0 :=
    (((interp_contDiff hG f e he 1 B).comp (contDiff_atLink 1 A e')).differentiable
      one_ne_zero) 0
  refine ⟨hdiff, ?_⟩
  have hc0 : 0 ≤ R + CJ * R + 1 := by have := hG.CJ0; positivity
  have hM1 := Mb_ge_one K hG.K0 hc0 hR d
  refine hdiff.hasFDerivAt.le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Lie N) one_pos] with X hX
  have h0 : A + atLink e' (0 : Lie N) = A := by simp [atLink]
  have := interp_diff_le hG f hd hν dist hloc e he r hr e' he' hR A B hA hB X
    (by simpa using (mem_ball_zero_iff.mp hX).le)
  simp only [h0, sub_zero]
  convert this using 1
  ring

theorem zexp_le (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    (dist : LocalVar b Lc Lf N → ℕ) (hloc : LocalSum dist ν f) {r : ℝ} (hr : 0 ≤ r)
    (B : Field (Torus Lc) (Lie N)) (hB : ∀ f, ‖B f‖ ≤ r) :
    |∫ x, localEval f (JF jm B + fieldOfCoord x) B
        ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))| ≤
      Mb K d (CJ * r) r := by
  have hc : 0 ≤ CJ * r := by have := hG.CJ0; positivity
  have heq : ∀ x, localEval f (JF jm B + fieldOfCoord x) B =
      eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) 0 (aco (0 : Field (Torus Lf) (Lie N)))
        (bco B)) f := fun x => by
    rw [← path_val (b := b) jm 0 B x 0]
    unfold localEval
    rw [val_eq]
    simp
  simp_rw [heq]
  refine (abs_integral_le_integral_abs).trans ?_
  have := (bound_path (Jmat (b := b) jm) hG.zok K hG.mom hG.K0 hc hr f hd
    (θ := 0) (Set.left_mem_Icc.2 zero_le_one) (aco (0 : Field (Torus Lf) (Lie N))) (bco B)
    (fun p => ?_) (fun q => abs_bco_le B hB q)).2
  · refine this.trans ?_
    have h1 : l1 f ≤ 1 := hloc.sum_le hν
    exact mul_le_of_le_one_left (le_trans zero_le_one (Mb_ge_one K hG.K0 hc hr d)) h1
  · have := abs_jb_le (b := b) hr hG.row B hB p
    have h0 : |aco (0 : Field (Torus Lf) (Lie N)) p| = 0 := by simp [aco]
    simpa [h0] using this

end YMFlow.M1.Fe
