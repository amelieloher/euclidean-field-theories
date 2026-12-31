module

public import SigmaModel.Proofs.Stiff.RegularSize.QuadraticLeaf
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! # Fixed-radius comparison jets for RegularSizeEstimate (P2:L2643–2650). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff SigmaModel.Pred

/-- The uniform bounds contributed by the spin quadratic and the observation
terms, both at the original radius and at an auxiliary fixed radius. -/
structure ReferenceJets {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (r η A B : ℝ) : Prop where
  smooth : ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
    (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => (withQuadratic D).family V E none V' p.2) p.1)
    (fun y => (V y : Amb (d+1)), z)
  regular : ∀ z k, 1 ≤ k → k ≤ 8 → ∀ (I : Fin k → g.X ⊕ g.Y)
      (v : Fin k → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
    |conditionalJet ((withQuadratic D).family V E none) V z I v| ≤
      A * cutLoss D.tests.τ z I * siteWeight r z (blockLabel g (I i)) *
        Real.exp (-r * diameter (blockLabel g ∘ I))
  quadratic : ∀ z k, 1 ≤ k → k ≤ 4 → ∀ (I : Fin k → g.X ⊕ g.Y)
      (v : Fin k → Amb d × Amb (d+1)), (∃ i, (I i).isLeft) →
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
    |conditionalJet (fun V' z => D.quad (D.localFrame V E V') (euclidSite z))
        V z I v| ≤
      (B * Real.exp (-η * diameter (blockLabel g ∘ I))) * siteWeight η z (blockLabel g (I i))

private theorem ref_step {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {c B r : ℝ} (hb : 0 ≤ D.b) (hK : IsQuadratic c B r D.incoming.K) :
    StepRegular (withQuadratic D).tests.τ r (withQuadratic D).b (fun _ => 1) 1 1
      (withQuadratic D).incoming.U (withQuadratic D).incoming.K :=
  quadratic_stepRegular hb (fun _ => zero_le_one) zero_le_one _ hK.1 hK.2.1

private theorem domain_to_smooth {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ)) {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1)
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hdom : ∀ V' ∈ chart (2*D.tests.τ), ∀ E', Stiff.IsFrame (D.pred V') E' →
      (∀ z x, ‖D.q V' E' z x‖ = 1) ∧
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V' E' z x) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D.φ q Y‖)) :
    ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z) := by
  have hpred (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro hzero
    have h := (hE x).1
    change ‖hat (g.predict D.φ D.incoming.K V x)‖ = 1 at h
    simp [hzero, hat] at h
  refine ambient_regular_smooth D hV hpred hE hτ hτ' hU ?_
  intro V' hV' E' hE' z
  obtain ⟨hu, hs⟩ := hdom V' hV' E' hE'
  let q : Config g.X (d+1) := fun x => ⟨D.q V' E' z x, by simpa using hu z x⟩
  obtain ⟨hq, hm⟩ := hs z q (fun _ => rfl)
  exact ⟨q, fun _ => rfl, hq, fun Y => norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans (hm Y))⟩

/-- Choose the regular comparison constants before the incoming remainder
constant array and the actual radius. -/
theorem prepare_reference_jets (d : ℕ) (hd : 2 ≤ d) {c B a : ℝ}
    (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (trunc : PassProfile (1/32) (1/16)) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
    ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
      ∃ C₁ C₂ τ₁ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < τ₁ ∧ τ₁ < 1 ∧
      ∀ (g : Grid), g.L = L → g.Legal → ∀ D : ConditionalData g d,
        IsBump D.φ → D.trunc = trunc → 0 < D.tests.τ → D.tests.τ ≤ τ₁ →
        (D.tests.τ^2)⁻¹ ≤ D.b → (τ₁^2)⁻¹ ≤ D.b →
        D.Precision c B a → IsQuadratic c B csp D.incoming.K →
        ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
          ReferenceJets D V E r η C₁ C₂ := by
  obtain ⟨r, hr, hW⟩ := RegularPotentialJets.proof d hd c B a hc hB ha trunc
  obtain ⟨s, hs, hT⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  refine ⟨r, min s r, hr, lt_min hs hr, ?_⟩
  intro csp hcsp
  obtain ⟨Lw, hLw, hW⟩ := hW csp hcsp
  obtain ⟨Lt, _, hT⟩ := hT csp hcsp
  refine ⟨max Lw Lt, hLw.trans (le_max_left _ _), ?_⟩
  intro L hL hLcsp
  obtain ⟨A, τw, hA, hτw, hτw', hW⟩ := hW L ((le_max_left _ _).trans hL) hLcsp
    (fun _ => 1) (fun _ => one_pos)
  obtain ⟨C, τt, hC, hτt, _, hT⟩ := hT L ((le_max_right _ _).trans hL) hLcsp 1 1 one_pos one_pos
  let τ₁ := min τw τt
  have hτ₁ : 0 < τ₁ := lt_min hτw hτt
  have hτ₁' : τ₁ < 1 := (min_le_left _ _).trans_lt hτw'
  refine ⟨A, A*(τ₁^8)⁻¹+C, τ₁, hA, by positivity, hτ₁, hτ₁', ?_⟩
  intro g hgL hg D hφ htr hτ hτb htau hb₁ hp hK V hV E hE
  have hb : 0 < D.b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le htau
  let D₀ := withQuadratic D
  let D₁ := quadraticAtRadius D τ₁
  have hreg₀ := ref_step hb.le hK
  have hreg₁ := quadraticAtRadius_stepRegular D τ₁ hb.le hK
  have hV₁ : V ∈ chart (2*D₁.tests.τ) := fun e => (hV e).trans_le (by
    change 2*D.tests.τ ≤ 2*τ₁
    linarith)
  have hT₀ := hT g hgL hg D₀ hφ htr hτ (hτb.trans (min_le_right _ _))
    htau hp hK 1 hreg₀
  have hT₁ := hT g hgL hg D₁ hφ htr hτ₁ (min_le_right τw τt) hb₁ hp hK 1 hreg₁
  have hD₀ : ∀ V' ∈ chart (2*D₀.tests.τ), ∀ E', Stiff.IsFrame (D₀.pred V') E' →
      (∀ z x, ‖D₀.q V' E' z x‖ = 1) ∧
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D₀.q V' E' z x) →
        q ∈ chart (D₀.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D₀.φ q Y‖) :=
    fun V' hV' E' hE' => ⟨(hT₀ V' hV' E' hE').1, (hT₀ V' hV' E' hE').2.1⟩
  have hD₁ : ∀ V' ∈ chart (2*D₁.tests.τ), ∀ E', Stiff.IsFrame (D₁.pred V') E' →
      (∀ z x, ‖D₁.q V' E' z x‖ = 1) ∧
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D₁.q V' E' z x) →
        q ∈ chart (D₁.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D₁.φ q Y‖) :=
    fun V' hV' E' hE' => ⟨(hT₁ V' hV' E' hE').1, (hT₁ V' hV' E' hE').2.1⟩
  have hτ' := hτb.trans_lt hτ₁'
  have hW₀ := hW g hgL hg D₀ hφ htr hτ (hτb.trans (min_le_left _ _)) htau hp hK 1 1
    one_pos hreg₀ V hV E hE
  have hW₁ := hW g hgL hg D₁ hφ htr hτ₁ (min_le_left τw τt) hb₁ hp hK 1 1
    one_pos hreg₁ V hV₁ E hE
  have hs₀ := domain_to_smooth (D := D₀) hV hE hτ hτ' hreg₀.1 hD₀
  have hs₁ := domain_to_smooth (D := D₁) hV₁ hE hτ₁ hτ₁' hreg₁.1 hD₁
  refine ⟨hs₀, hW₀, ?_⟩
  intro z k hk hk4 I v hi hv i
  have hpred (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro hz
    have he := (hE x).1
    change ‖hat (g.predict D.φ D.incoming.K V x)‖ = 1 at he
    simp [hz, hat] at he
  exact reference_quad_pointwise D V E I v hτ₁ hτ₁'.le hk4 hA.le hC.le (blockLabel g (I i))
    hV hpred hE (fun z => (hs₁ z).of_le (by simp))
    (fun z => hW₁ z k hk (hk4.trans (by decide)) I v hv i)
    (fun z => (hT₁ V hV₁ E hE).2.2 z k hk hk4 I v hi hv) z

end SigmaModel.RegularSizeEstimate
