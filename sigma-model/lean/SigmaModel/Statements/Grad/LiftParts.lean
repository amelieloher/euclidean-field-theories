module

public import SigmaModel.Statements.Grad.Lift

/-!
# Divisions of `GradLocalTaylor`, `GradCoordinateMoments` and `GradRegularLift`
P2:L3110–3182. Each part is one step of the paper; the assemblies choose common constants.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

noncomputable section

/-- The jets of orders one to four at every z, with the chart of `GradRegularInput` in place of
the lower bounds of L in `ConditionalTaylor`. P2:L2523–2536. Input of `GradTaylorMinimum.Stmt`
(order two) and of `GradTaylorJetsLaw.Stmt` (order four), which admit every L ≥ 2. -/
def GradQuarticJets.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ c C τ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < τ₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ ≤ τ₀ → D.trunc = trunc →
    ∀ (V : Config g.Y (d+1)), V ∈ chart D.tests.τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      ∀ (z : EuclidCoords g.X d) (j : ℕ), 1 ≤ j → j ≤ 4 → ∀ I : Fin j → g.X ⊕ g.Y,
        (∃ l, (I l).isLeft) →
        ∀ (v : Fin j → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        |conditionalJet (conditionalRemainder D V E) V z I v| ≤
          C*D.tests.τ^(4-j)*Real.exp (-c * diameter (Stiff.blockLabel g ∘ I))

/-- The incoming remainder on its chart is quartic in the local displacements, by folding the
configuration itself. Order one is `step_remainder_force` in Proofs/Stiff/LocalMinimum.
P2:L3115–3128. Input of `GradTaylorJetsZero.Stmt`. -/
def GradRemainderLocal.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r M M' : ℝ, 0 < r → 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b p : ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      0 < τ → Pred.StepRegular τ r b (fun _ => M) M' p U K →
      ∀ q ∈ chart τ, ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ i, ‖v i‖ ≤ 1) → ∀ i,
        |jet (remainder K U) q I v| ≤ C *
          (∑ x, Real.exp (-(r/8)*siteDist (I i) x)*‖(q x : Amb n)-q (I i)‖)^(4-m) *
            Real.exp (-(r/8)*diameter I)

/-- Jets of the remainder at z = 0: comparison with the folded field and Taylor segments from
the aligned field. P2:L3110–3128. -/
def GradTaylorJetsZero.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ c C τ₀ : ℝ, 0 < α₀ ∧ 0 < c ∧ 0 < C ∧ 0 < τ₀ ∧
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → g.X ⊕ g.Y)
        (x : g.X), (∃ l, I l = Sum.inl x) →
        ∀ (v : Fin j → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        let decay := Real.exp (-c * diameter (Stiff.blockLabel g ∘ I))
        let J := fun z => conditionalJet (conditionalRemainder D V E) V z I v
        |J 0| ≤ C*localScale D α V x^(4-j)*decay ∧
        (j = 1 → |J 0| ≤ C * edgeAverage α (Bg.ambientConfig V) (g.index x)^3)

/-- The minimum is cubic in the chords, and the coordinates concentrate about it.
P2:L3129–3136. -/
def GradTaylorMinimum.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ C τ₀ : ℝ, 0 < α₀ ∧ 0 < C ∧ 0 < τ₀ ∧
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r →
    ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      let μ := euclidLaw D.b (D.W V E)
      IsProbabilityMeasure μ ∧
      (∃ zstar : EuclidCoords g.X d, IsMinOn (D.W V E) Set.univ zstar ∧
        (∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) ∧
        ∀ x, ‖euclidSite zstar x‖ ≤ C *
          edgeAverage α (Bg.ambientConfig V) (g.index x)^3) ∧
      ∀ x, MemLp (fun z => euclidSite z x) (r : ℝ≥0∞) μ ∧
        euclidLp μ r (fun z => euclidSite z x) ≤
          C * edgeAverage α (Bg.ambientConfig V) (g.index x)^3 +
          Cᵣ * D.b ^ (-(1/2 : ℝ))

/-- e.grad.rem: the jets in the regular law, by a Taylor expansion in z. P2:L3135–3139. -/
def GradTaylorJetsLaw.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ c τ₀ : ℝ, 0 < α₀ ∧ 0 < c ∧ 0 < τ₀ ∧
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r →
    ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      let μ := euclidLaw D.b (D.W V E)
      ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → g.X ⊕ g.Y)
        (x : g.X), (∃ l, I l = Sum.inl x) →
        ∀ (v : Fin j → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        let decay := Real.exp (-c * diameter (Stiff.blockLabel g ∘ I))
        let J := fun z => conditionalJet (conditionalRemainder D V E) V z I v
        MemLp J (r : ℝ≥0∞) μ ∧ euclidLp μ r J ≤ Cᵣ*localScale D α V x^(4-j)*decay

theorem Grad.edgeAverage_nonneg {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (v : Site R R → E) (x : Site R R) : 0 ≤ edgeAverage α v x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem Grad.localScale_nonneg {g : Grid} {d : ℕ} (D : ConditionalData g d) (hb : 0 ≤ D.b)
    (α : ℝ) (V : Config g.Y (d+1)) (x : g.X) : 0 ≤ localScale D α V x :=
  add_nonneg (Real.rpow_nonneg hb _) (edgeAverage_nonneg _ _ _)

/-- Assembly of the local Taylor estimate. -/
theorem gradLocalTaylor_of (zero : GradTaylorJetsZero.Stmt) (mini : GradTaylorMinimum.Stmt)
    (law : GradTaylorJetsLaw.Stmt) : GradLocalTaylor.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₁,c₁,C₁,τ₁,hα₁,hc₁,hC₁,hτ₁,zero⟩ := zero d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₂,C₂,τ₂,hα₂,hC₂,hτ₂,mini⟩ := mini d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₃,c₃,τ₃,hα₃,hc₃,hτ₃,law⟩ := law d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  refine ⟨min α₁ (min α₂ α₃),min c₁ c₃,max C₁ C₂,min τ₁ (min τ₂ τ₃),by positivity,by positivity,
    by positivity,by positivity,fun α hα hαα r hr => ?_⟩
  simp only [le_min_iff] at hαα
  obtain ⟨R₂,hR₂,mini⟩ := mini α hα hαα.2.1 r hr
  obtain ⟨R₃,hR₃,law⟩ := law α hα hαα.2.2 r hr
  refine ⟨max R₂ R₃,by positivity,fun τ hτ hττ => ?_⟩
  simp only [le_min_iff] at hττ
  obtain ⟨b₁,hb₁,zero⟩ := zero α hα hαα.1 τ hτ hττ.1
  obtain ⟨b₂,hb₂,mini⟩ := mini τ hτ hττ.2.1
  obtain ⟨b₃,hb₃,law⟩ := law τ hτ hττ.2.2
  refine ⟨max b₁ (max b₂ b₃),le_max_of_le_left hb₁,fun g D hgL hDτ hDt hb V hV E hI => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨hp,⟨zs,m1,m2,m3⟩,m4⟩ := mini g D hgL hDτ hDt hb.2.1 V hV E hI
  have hbp : 0 ≤ D.b := by linarith [hb.1]
  have hg : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg hbp _
  refine ⟨hp,⟨zs,m1,m2,fun x => (m3 x).trans ?_⟩,fun x => ⟨(m4 x).1,(m4 x).2.trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (edgeAverage_nonneg _ _ _) _)
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (edgeAverage_nonneg _ _ _) _)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
  · intro j h1 h3 I x hx v hv
    obtain ⟨z1,z2⟩ := zero g D hgL hDτ hDt hb.1 V hV E hI j h1 h3 I x hx v hv
    obtain ⟨l1,l2⟩ := law g D hgL hDτ hDt hb.2.2 V hV E hI j h1 h3 I x hx v hv
    have hl := pow_nonneg (localScale_nonneg D hbp α V x) (4-j)
    have he : ∀ c' ≥ min c₁ c₃, Real.exp (-c' * diameter (Stiff.blockLabel g ∘ I)) ≤
        Real.exp (-min c₁ c₃ * diameter (Stiff.blockLabel g ∘ I)) := fun c' hc' =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Nat.cast_nonneg _))
    refine ⟨z1.trans ?_,fun h => (z2 h).trans ?_,l1,l2.trans ?_⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hl) (he _ (min_le_left _ _))
        (Real.exp_pos _).le (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (edgeAverage_nonneg _ _ _) _)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hl) (he _ (min_le_right _ _))
        (Real.exp_pos _).le (by positivity)

end

end SigmaModel
