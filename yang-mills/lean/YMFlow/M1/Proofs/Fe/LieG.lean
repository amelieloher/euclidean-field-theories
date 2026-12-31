module

public import YMFlow.M1.Proofs.Fe.Lie
public import YMFlow.M1.Proofs.Fe.LieD
public import YMFlow.M1.Proofs.Fe.Poly
public import YMFlow.M1.Proofs.Fe.Local
public import YMFlow.M1.Proofs.Fe.Deriv
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial MeasureTheory

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The coordinates `x_{(e,a)}` of the Gaussian vector, as variables indexed by the free links. -/
@[expose] def zeta : FreeT b Lf × LieIdx N → EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) → ℝ :=
  fun p x => x (p.1.1, p.2)

/-- `J^Λ B` for a kernel `jm`. -/
@[expose] noncomputable def JF (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (B : Field (Torus Lc) (Lie N)) : Field (Torus Lf) (Lie N) :=
  fun e => ∑ f, jm e f • B f

/-- The interpolated gradient of Statement 6.11 for the kernels `jm` and `Γ`. -/
@[expose] noncomputable def interpG (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (f : MvPolynomial (LocalVar b Lc Lf N) ℝ)
    (e : Link (Torus Lf)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : Lie N :=
  ∫ θ in (0 : ℝ)..1, ∫ x, coordGrad (fun A' => localEval f A' B)
      (θ • A + (1 - θ) • JF jm B + Real.sqrt (1 - θ ^ 2) • fieldOfCoord x) e
    ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))

theorem path_val (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (θ : ℝ) :
    (Sum.elim (aco (θ • A + (1 - θ) • JF jm B + Real.sqrt (1 - θ ^ 2) • fieldOfCoord x)) (bco B) :
        LocalVar b Lc Lf N → ℝ) =
      pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B) := by
  funext i
  rcases i with p | q
  · simp only [Sum.elim_inl, pathVal]
    rw [aco_path, Jmat_sum]
    have : aco (JF jm B) p = inner ℝ (lieBasis N p.2) (∑ f, jm p.1.1 f • B f) := rfl
    have h2 : aco (fieldOfCoord x) p = zeta p x := Lib.SUChart.inner_fieldOfCoord x p.1.1 p.2
    rw [this, h2]
  · rfl

theorem lie_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (V : Ω → Lie N)
    (h : ∀ a, Integrable (fun ω => inner ℝ (lieBasis N a) (V ω)) μ) : Integrable V μ := by
  have : V = fun ω => ∑ a, inner ℝ (lieBasis N a) (V ω) • lieBasis N a := by
    funext ω; exact ((lieBasis N).sum_repr' (V ω)).symm
  rw [this]
  exact integrable_finsetSum _ fun a _ => (h a).smul_const _

theorem interp_inner (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (hZ : ZetaOK (zeta (b := b) (Lf := Lf) (N := N))
      (ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)))
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (e : Link (Torus Lf)) (he : ¬ inTreeT b e)
    (a : LieIdx N) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    inner ℝ (lieBasis N a) (interpG jm Γ f e A B) =
      ∫ θ in (0 : ℝ)..1, ∫ x, eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B))
        (pderiv (Sum.inl (⟨e, he⟩, a) : LocalVar b Lc Lf N) f)
        ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  classical
  set γ := ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ) with hγ
  let W : LieIdx N → ℝ → EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) → ℝ := fun a' θ x =>
    eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B))
      (pderiv (Sum.inl (⟨e, he⟩, a') : LocalVar b Lc Lf N) f)
  let V : ℝ → EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) → Lie N := fun θ x =>
    coordGrad (fun A' => localEval f A' B)
      (θ • A + (1 - θ) • JF jm B + Real.sqrt (1 - θ ^ 2) • fieldOfCoord x) e
  have hV : ∀ θ x a', inner ℝ (lieBasis N a') (V θ x) = W a' θ x := fun θ x a' => by
    simp only [V, W]
    rw [coordGrad_local f B _ e he a', path_val]
  have hq := fun a' => path_expect hZ (Jmat (b := b) jm)
    (pderiv (Sum.inl (⟨e, he⟩, a') : LocalVar b Lc Lf N) f)
  have hint : ∀ θ a', Integrable (W a' θ) γ := fun θ a' => (hq a').choose_spec (aco A) (bco B) |>.1 θ
  have hcont : ∀ a', Continuous fun θ => ∫ x, W a' θ x ∂γ := fun a' =>
    ((hq a').choose_spec (aco A) (bco B)).2.1
  have hVint : ∀ θ, Integrable (V θ) γ := fun θ =>
    lie_integrable _ fun a' => by simpa only [hV] using hint θ a'
  have hG : ∀ θ a', inner ℝ (lieBasis N a') (∫ x, V θ x ∂γ) = ∫ x, W a' θ x ∂γ := fun θ a' => by
    rw [← integral_inner (hVint θ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hV θ x a')
  have hGeq : (fun θ => ∫ x, V θ x ∂γ) = fun θ => ∑ a', (∫ x, W a' θ x ∂γ) • lieBasis N a' := by
    funext θ
    rw [← ((lieBasis N).sum_repr' (∫ x, V θ x ∂γ))]
    simp_rw [hG]
  have hGcont : Continuous fun θ => ∫ x, V θ x ∂γ := by
    rw [hGeq]
    exact continuous_finsetSum _ fun a' _ => (hcont a').smul continuous_const
  unfold interpG
  have := (innerSL ℝ (lieBasis N a)).intervalIntegral_comp_comm
    (f := fun θ => ∫ x, V θ x ∂γ) (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (hGcont.intervalIntegrable _ _)
  simp only [innerSL_apply_apply] at this
  rw [← this]
  exact intervalIntegral.integral_congr fun θ _ => hG θ a

theorem interp_poly (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (hZ : ZetaOK (zeta (b := b) (Lf := Lf) (N := N))
      (ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)))
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (e : Link (Torus Lf)) (he : ¬ inTreeT b e)
    (a : LieIdx N) :
    ∃ q : MvPolynomial (LocalVar b Lc Lf N) ℝ, ∀ (A : Field (Torus Lf) (Lie N))
      (B : Field (Torus Lc) (Lie N)), inner ℝ (lieBasis N a) (interpG jm Γ f e A B) =
        localEval q A B := by
  obtain ⟨q, hq⟩ := path_expect hZ (Jmat (b := b) jm)
    (pderiv (Sum.inl (⟨e, he⟩, a) : LocalVar b Lc Lf N) f)
  refine ⟨q, fun A B => ?_⟩
  rw [interp_inner jm Γ hZ f e he a A B, (hq (aco A) (bco B)).2.2]
  unfold localEval
  rw [val_eq]

theorem contDiff_val (n : WithTop ℕ∞) (B : Field (Torus Lc) (Lie N)) :
    ContDiff ℝ n (fun A : Field (Torus Lf) (Lie N) =>
      (LocalVar.val A B : LocalVar b Lc Lf N → ℝ)) := by
  refine contDiff_pi.2 fun v => ?_
  rcases v with p | q
  · exact (innerSL ℝ (lieBasis N p.2)).contDiff.comp (contDiff_apply ℝ (Lie N) p.1.1)
  · exact contDiff_const

theorem contDiff_localEval (n : WithTop ℕ∞) (q : MvPolynomial (LocalVar b Lc Lf N) ℝ)
    (B : Field (Torus Lc) (Lie N)) : ContDiff ℝ n (fun A => localEval q A B) :=
  (Lib.SUChart.contDiff_eval n q).comp (contDiff_val n B)

end YMFlow.M1.Fe
