module

public import SigmaModel.Statements.Grad.LiftParts

/-!
# Division of `GradRegularLift`
P2:L3141–3182: source, existence, norm, mean, velocity and derivative formula of the response.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

noncomputable section

/-- The source of the response, in the regular law: the derivative of the compressed quadratic
is linear in z with a kernel K of size t_x(h), and the rest (the short gauge and the extra frame
motion of the remainder) gains one more power of the local scale. P2:L3148–3167.
Input of `GradResponseNorm.Stmt` (first clause) and `GradResponseMean.Stmt` (second clause). -/
def GradSourceBound.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ τ₀ c : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r → ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
      let μ := euclidLaw D.b (D.W V E)
      let f := fun z x => euclidSite (euclidGrad (dotPotential D V E w) z) x
      let t := fun x => edgeAverage α (generator V w) (g.index x)
      (∀ x, MemLp (fun z => f z x) (r : ℝ≥0∞) μ ∧
        euclidLp μ r (fun z => f z x) ≤ Cᵣ*localScale D α V x*t x) ∧
      ∃ K : g.X → g.X → Amb d →L[ℝ] Amb d,
        (∀ x y, ‖K x y‖ ≤ Cᵣ*Real.exp (-c*siteDist (g.index x) (g.index y))*t x) ∧
        ∀ x, MemLp (fun z => f z x-∑ y, K x y (euclidSite z y)) (r : ℝ≥0∞) μ ∧
          euclidLp μ r (fun z => f z x-∑ y, K x y (euclidSite z y)) ≤
            Cᵣ*localScale D α V x^2*t x

/-- A measurable response exists. P2:L3083, with p.cpt.inverse. -/
def GradResponseExists.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
      ∃ u : EuclidCoords g.X d → EuclidCoords g.X d, Measurable u ∧ IsResponse D V E w u

/-- The norm of the response, by the weighted inverse. P2:L3095, L3167. -/
def GradResponseNorm.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ τ₀ : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r → ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      ∀ x, MemLp (fun z => euclidSite (u z) x) (r : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) r (fun z => euclidSite (u z) x) ≤
          Cᵣ*localScale D α V x*edgeAverage α (generator V w) (g.index x)

/-- The mean of the response gains one power of the local scale: test against constants.
P2:L3169–3178. -/
def GradResponseMean.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ τ₀ C : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      ∀ x, ‖∫ z, euclidSite (u z) x ∂euclidLaw D.b (D.W V E)‖ ≤
        C*localScale D α V x^2*edgeAverage α (generator V w) (g.index x)

/-- The velocity is tangent and close to the mean generator. P2:L3093, L3178–3182. -/
def GradResponseVelocity.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ τ₀ : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r → ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      let v := liftVelocity D V E w u
      ∀ x, Measurable (fun z => v z x) ∧
        MemLp (fun z => v z x) (r : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
        (∀ᵐ z ∂euclidLaw D.b (D.W V E), inner ℝ (D.q V E z x) (v z x) = 0) ∧
        euclidLp (euclidLaw D.b (D.W V E)) r
          (fun z => v z x - meanGenerator D V w x (D.q V E z x)) ≤
            Cᵣ*localScale D α V x*edgeAverage α (generator V w) (g.index x)

/-- The covariance identity for the derivative of the regular average. P2:L3141–3145. -/
def GradResponseFormula.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      let μ := euclidLaw D.b (D.W V E)
      let v := liftVelocity D V E w u
      ∀ F : Config g.X (d+1) → ℝ,
        ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart τ)) →
        let avg := fun V' => ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z)
          ∂euclidLaw D.b (D.family V E none V')
        Integrable (fun z => fderiv ℝ (normalizedExtension F) (D.q V E z) (v z)) μ ∧
        derivative avg V w =
          ∫ z, fderiv ℝ (normalizedExtension F) (D.q V E z) (v z) ∂μ

/-- Assembly of the regular lift. -/
theorem gradRegularLift_of (ex : GradResponseExists.Stmt) (norm : GradResponseNorm.Stmt)
    (mean : GradResponseMean.Stmt) (vel : GradResponseVelocity.Stmt)
    (form : GradResponseFormula.Stmt) : GradRegularLift.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ε ha hB hγ hcsp _
  obtain ⟨τ₁,hτ₁,ex⟩ := ex d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₂,τ₂,hα₂,hτ₂,norm⟩ := norm d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₃,τ₃,C,hα₃,hτ₃,hC,mean⟩ := mean d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₄,τ₄,hα₄,hτ₄,vel⟩ := vel d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨τ₅,hτ₅,form⟩ := form d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  refine ⟨min α₂ (min α₃ α₄),min τ₁ (min τ₂ (min τ₃ (min τ₄ τ₅))),C,by positivity,by positivity,hC,
    fun α hα hαα r hr => ?_⟩
  simp only [le_min_iff] at hαα
  obtain ⟨R₂,hR₂,norm⟩ := norm α hα hαα.1 r hr
  obtain ⟨R₄,hR₄,vel⟩ := vel α hα hαα.2.2 r hr
  refine ⟨max R₂ R₄,by positivity,fun τ hτ hττ => ?_⟩
  simp only [le_min_iff] at hττ
  obtain ⟨b₁,hb₁,ex⟩ := ex τ hτ hττ.1
  obtain ⟨b₂,-,norm⟩ := norm τ hτ hττ.2.1
  obtain ⟨b₃,-,mean⟩ := mean α hα hαα.2.1 τ hτ hττ.2.2.1
  obtain ⟨b₄,-,vel⟩ := vel τ hτ hττ.2.2.2.1
  obtain ⟨b₅,-,form⟩ := form τ hτ hττ.2.2.2.2
  refine ⟨max b₁ (max b₂ (max b₃ (max b₄ b₅))),le_max_of_le_left hb₁,
    fun g D hgL hDτ hDt hb V hV E hI w hw => ?_⟩
  simp only [max_le_iff] at hb
  have hbp : 0 ≤ D.b := by linarith [hb.1]
  obtain ⟨u,hum,hu⟩ := ex g D hgL hDτ hDt hb.1 V hV E hI w hw
  refine ⟨u,hum,hu,fun x => ?_,form g D hgL hDτ hDt hb.2.2.2.2 V hV E hI w hw u hum hu⟩
  obtain ⟨n1,n2⟩ := norm g D hgL hDτ hDt hb.2.1 V hV E hI w hw u hum hu x
  obtain ⟨v1,v2,v3,v4⟩ := vel g D hgL hDτ hDt hb.2.2.2.1 V hV E hI w hw u hum hu x
  have hlt : 0 ≤ localScale D α V x*edgeAverage α (generator V w) (g.index x) :=
    mul_nonneg (localScale_nonneg D hbp α V x) (edgeAverage_nonneg _ _ _)
  refine ⟨v1,v2,v3,n1,mean g D hgL hDτ hDt hb.2.2.1 V hV E hI w hw u hum hu x,n2.trans ?_,
    v4.trans ?_⟩
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlt
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlt

end

end SigmaModel
