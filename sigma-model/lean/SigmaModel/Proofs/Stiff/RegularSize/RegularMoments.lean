module

public import SigmaModel.Proofs.Stiff.RegularSize.ReferenceJets
public import SigmaModel.Proofs.Stiff.RegularSize.LiftByOrder
public import SigmaModel.Proofs.Stiff.RegularSize.WallSetup
import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit

/-! # Regular mixed moments at a fixed order (P2:L2643–2650) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor MeasureTheory
open scoped ENNReal NNReal

/-- At each order, the comparison potential plus the lifted remainder give
one moment envelope using only incoming jets at or below that order. -/
theorem regular_moment_order {K : Consts} (d : ℕ) (hr : 0 < K.r) (L : ℕ) :
    ∃ C > 0, ∀ (G : Geo K d), G.g.L = L →
      ∀ (k : ℕ), 1 ≤ k → k ≤ 8 →
      ∀ (I : Fin k → G.g.X ⊕ G.g.Y) (v : Fin k → Amb d × Amb (d+1)),
        (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      ∀ {r η η' ηref C₀ Q T S A : ℝ} {μ : Measure (EuclidCoords G.g.X d)},
        0 ≤ C₀ → 0 ≤ A → η ≤ r → η ≤ K.r/32 → η' ≤ r →
      ReferenceJets G.D G.V G.E r ηref C₀ Q →
      LawMoments μ G.τ η' T S →
      (∀ w, ContDiffAt ℝ (↑(⊤ : ENat))
        (fun p : (G.g.Y → Amb (d+1)) × EuclidCoords G.g.X d =>
          normalizedExtension (fun V' => G.D.family G.V G.E none V' p.2) p.1)
        (fun y => (G.V y : Amb (d+1)), w)) →
      ContDiffOn ℝ (↑(⊤ : ENat))
        (normalizedExtension (remainder G.D.incoming.K G.D.incoming.U))
        (ambientChart (chart G.τ)) →
      (∀ q ∈ chart (G.τ/2), ∀ j, 1 ≤ j → j ≤ k →
        ∀ (Z : Fin j → G.g.X) (u : Fin j → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
          |jet (remainder G.D.incoming.K G.D.incoming.U) q Z u| ≤
            A * Real.exp (-(K.r/8) * diameter (G.g.index ∘ Z))) →
      let f := fun w => conditionalJet (G.D.family G.V G.E none) G.V w I v
      MemLp f 16 μ ∧ euclidLp μ 16 f ≤
        2*(C₀+C*A)*(1+S) * Real.exp (-η * diameter (blockLabel G.g ∘ I)) := by
  obtain ⟨C, hC, hLift⟩ := incoming_lift_size d hr L
  refine ⟨C, hC, ?_⟩
  intro G hL k hk hk₈ I v hv r η η' ηref C₀ Q T S A μ hC₀ hA hηr hηK hη' href hml hw hF hJ f
  let e := Real.exp (-η * diameter (blockLabel G.g ∘ I))
  let F := remainder G.D.incoming.K G.D.incoming.U
  let i₀ : Fin k := ⟨0, by omega⟩
  let Y := blockLabel G.g (I i₀)
  have ht : 0 < G.τ := G.τ_pos
  have ht' : 0 < G.D.tests.τ := ht
  have he (s : ℝ) (hs : η ≤ s) :
      Real.exp (-s * diameter (blockLabel G.g ∘ I)) ≤ e :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Nat.cast_nonneg _))
  have hP (w : EuclidCoords G.g.X d) :
      |f w| ≤ (C₀+C*A) * cutLoss G.τ w I * siteWeight r w Y * e := by
    let P : Pt K d := ⟨G, w, k, I, v, hv⟩
    have hLift' := hLift P hL hk hk₈ F hF A hA hJ
    have hRef' := href.regular w k hk hk₈ I v hv i₀
    have hsw : 1 ≤ siteWeight r w Y :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    have hsw0 := zero_le_one.trans hsw
    have hc : 0 ≤ cutLoss G.τ w I := by
      unfold cutLoss
      split <;> positivity
    have hSmooth₀ := (href.smooth w).of_le
      (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
    have hSmooth := (hw w).of_le
      (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
    change |conditionalJet (G.D.family G.V G.E none) G.V w I v| ≤ _
    rw [regular_jet_eq_add G.D G.V G.E w I v hSmooth hSmooth₀]
    refine (abs_add_le _ _).trans ((add_le_add hRef' hLift').trans ?_)
    have h₀ := mul_le_mul_of_nonneg_left (he r hηr)
      (show 0 ≤ C₀ * cutLoss G.τ w I * siteWeight r w Y by positivity)
    have h₁ := mul_le_mul_of_nonneg_left (he (K.r/32) hηK)
      (show 0 ≤ C*A*cutLoss G.τ w I by positivity)
    have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ C*A*cutLoss G.τ w I*e) hsw
    refine (add_le_add h₀ (h₁.trans h₂)).trans_eq ?_
    ring
  have hcut := hml.cutoff k hk₈ I
  have hsite := hml.weight r hη' Y
  have h := moment_of_cutoff_envelope (p := 16) I Y
    (conditionalJet_continuous _ G.V I v hw).aestronglyMeasurable
    (show 0 ≤ C₀+C*A by positivity) (Real.exp_nonneg _)
    (by norm_num at hcut ⊢; exact hcut) (by norm_num at hsite ⊢; exact hsite) hP
  simpa only [ENNReal.coe_ofNat, e] using h

/-- Convert the fine size envelope to the block metric, including the
reserved decay of the first three incoming jets. -/
theorem incoming_order_coarse {g : Grid} {d k : ℕ} (hg : g.Legal)
    {r csp X : ℝ} (hr : 0 ≤ r) (hcsp : 0 ≤ csp) (hs : r ≤ (csp/8)*g.L) (hX : 0 ≤ X)
    {F : Config g.X d → ℝ} {q : Config g.X d}
    (Z : Fin k → g.X) (u : Fin k → Amb d)
    (h : |jet F q Z u| ≤ X * Real.exp (-(if k < 4 then csp/8 else csp) * diameter Z)) :
    |jet F q Z u| ≤ (Real.exp (2*r)*X) * Real.exp (-r * diameter (g.index ∘ Z)) := by
  have hs' : r ≤ (if k < 4 then csp/8 else csp)*g.L := by
    split
    · exact hs
    · refine hs.trans ?_
      gcongr
      linarith
  exact (h.trans (mul_le_mul_of_nonneg_left (coarse_diameter_decay hg hr hs' Z) hX)).trans_eq
    (by ring)

private theorem unique_fine_of_count {g : Grid} {k : ℕ} (I : Fin k → g.X ⊕ g.Y)
    (h : k - (Finset.univ.filter fun i => (I i).isRight).card = 1) :
    ∃ j x, I j = .inl x ∧ ∀ i ≠ j, ∃ Y, I i = .inr Y := by
  let R := (Finset.univ : Finset (Fin k)).filter fun i => (I i).isRight
  let F := (Finset.univ : Finset (Fin k)).filter fun i => ¬(I i).isRight
  have hcards : R.card + F.card = k := by
    rw [show R.card + F.card = (Finset.univ : Finset (Fin k)).card from
      Finset.card_filter_add_card_filter_not _, Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show F.card = 1 by change k - R.card = 1 at h; omega)
  have hj' : ¬(I j).isRight :=
    (Finset.mem_filter.mp (show j ∈ F by rw [hj]; simp)).2
  cases hIj : I j with
  | inr Y => simp [hIj] at hj'
  | inl x =>
    refine ⟨j, x, hIj, ?_⟩
    intro i hi
    cases hIi : I i with
    | inr Y => exact ⟨Y,rfl⟩
    | inl y =>
      have hf : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hIi]⟩
      exact (hi (by simpa only [hj, Finset.mem_singleton] using hf)).elim

/-- The all-order, lower-order and small-leaf budgets for the modified potential. -/
theorem mixed_budgets_at_field {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ) (hk : 1 ≤ k) (hk₈ : k ≤ 8)
    {γ r R η T S r₀ η₀ C₀ Q₀ A₁ A₂ C₁ : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hC₁ : 0 ≤ C₁) (hT : 0 ≤ T) (hτ : 0 < D.tests.τ)
    (hτ' : D.tests.τ ≤ 1) (hηQ : η ≤ η₀) (hrV : V ∈ chart (2*D.tests.τ))
    (hp : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    (hE : Stiff.IsFrame (D.pred V) E) (hwall : WallField D V E N γ r R η T S)
    (href : ReferenceJets D V E r₀ η₀ C₀ Q₀)
    (hW : ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
      (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' q.2) q.1)
      (fun y => (V y : Amb (d+1)), z))
    (hTay : ∀ z l, 1 ≤ l → l ≤ 3 → ∀ (I : Fin l → g.X ⊕ g.Y)
      (v : Fin l → Amb d × Amb (d+1)), (∃ i, (I i).isLeft) →
        (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (conditionalRemainder D V E) V z I v| ≤
        C₁*D.tests.τ * Real.exp (-η * diameter (blockLabel g ∘ I)))
    (hReg : ∀ l, 1 ≤ l → l ≤ k → ∀ (I : Fin l → g.X ⊕ g.Y)
      (v : Fin l → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      let μ := euclidLaw D.b (D.WM V E N)
      let f := fun z => conditionalJet (D.family V E none) V z I v
      let e := Real.exp (-η * diameter (blockLabel g ∘ I))
      MemLp f 16 μ ∧ euclidLp μ 16 f ≤ A₁*e ∧
        (4 < k → l < k → euclidLp μ 16 f ≤ A₂*e)) :
    ∀ l, 1 ≤ l → l ≤ k → ∀ (I : Fin l → g.X ⊕ g.Y)
      (v : Fin l → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      let μ := euclidLaw D.b (D.ambientFamily V E (some N) (fieldCoord V))
      let f := fun z => conditionalJet (D.family V E (some N)) V z I v
      let j := (Finset.univ.filter fun i => (I i).isRight).card
      let e := Real.exp (-η * diameter (blockLabel g ∘ I))
      MemLp f ((2*(k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*(k : ℝ≥0)) f ≤ (A₁+1)*e ∧
      (4 < k → l < k → euclidLp μ (2*(k : ℝ≥0)) f ≤ (A₂+1)*e) ∧
      (1 ≤ j → j ≤ 2 → l-j = 1 →
        euclidLp μ (2*(k : ℝ≥0)) f ≤ ((C₁+2*Q₀*T*S+1)*D.tests.τ)*e) := by
  intro l hl hlk I v hv μ f j e
  have hl₈ := hlk.trans hk₈
  let μ₀ := euclidLaw D.b (D.WM V E N)
  let _ : IsProbabilityMeasure μ₀ := hwall.probability
  have hμ : μ = μ₀ := by
    dsimp only [μ, μ₀]
    rw [RegularFreeEnergy.ambientFamily_fieldCoord D V V E (some N),
      RegularFreeEnergy.family_some_self D hE]
  rw [hμ]
  have hp₁ : 1 ≤ (2*(k : ℝ≥0)) := by
    have hk₁ : (1 : ℝ≥0) ≤ k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left (show (0 : ℝ≥0) ≤ k by positivity) (by norm_num)).trans' hk₁
  have hp₂ : (2*(k : ℝ≥0)) ≤ 16 := by
    exact_mod_cast (show 2*k ≤ 16 by omega)
  have hd₁ : ∀ z, ContDiffAt ℝ l (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.family V E none V' q.2) q.1)
      (fun y => (V y : Amb (d+1)), z) := fun z => (hW z).of_le (by simp)
  obtain ⟨U, hU, hf⟩ := hwall.family
  have hd₂ : ∀ z, ContDiffAt ℝ l (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.family V E (some N) V' q.2) q.1)
      (fun y => (V y : Amb (d+1)), z) :=
    fun z => (ambient_family_smooth D V E (some N) hU hf z).of_le (by simp)
  have hWP := hwall.penalty l hl hl₈ I v hv
  obtain ⟨hm, h₁, h₂⟩ := hReg l hl hlk I v hv
  have hUpper (C : ℝ) (hC : euclidLp μ₀ 16
      (fun z => conditionalJet (D.family V E none) V z I v) ≤ C*e) :=
    modified_jet_moment D V E N I v μ₀ hp₁ hp₂ hd₁ hd₂ (⟨hm,hC⟩) hWP
  have he : 0 ≤ e := Real.exp_nonneg _
  have hMono (C : ℝ) : (C+D.tests.τ)*e ≤ (C+1)*e :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hτ') he
  refine ⟨(hUpper A₁ h₁).1, (hUpper A₁ h₁).2.trans (hMono A₁),
    fun h₄ hlt => (hUpper A₂ (h₂ h₄ hlt)).2.trans (hMono A₂), ?_⟩
  intro hj₁ hj₂ hj
  have hl₃ : l ≤ 3 := by
    have hcard := Finset.card_le_univ (Finset.univ.filter fun i : Fin l => (I i).isRight)
    simp only [Fintype.card_fin] at hcard
    dsimp [j] at hj₂ hj
    omega
  obtain ⟨l₀, x, hx, hl₀⟩ := unique_fine_of_count I hj
  have ht' (z) : |conditionalJet (conditionalRemainder D V E) V z I v| ≤ C₁*D.tests.τ*e :=
    hTay z l hl hl₃ I v ⟨l₀, by rw [hx]; rfl⟩ hv
  have hQR (z) : |conditionalJet
      (fun V' z => D.quad (D.localFrame V E V') (euclidSite z)) V z I v| ≤
      Q₀ * e * siteWeight η₀ z (g.index x) := by
    have h := href.quadratic z l hl (hl₃.trans (by decide)) I v ⟨l₀, by rw [hx]; rfl⟩ hv l₀
    rw [hx] at h
    have hweight : 0 ≤ siteWeight η₀ z (g.index x) :=
      zero_le_one.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg hηQ) (Nat.cast_nonneg _))) hQ₀) hweight)
  obtain ⟨hmem, hB⟩ := regular_mixed_leaf_moment D hrV hp hE I v l₀ x hx hl₀
    (p := 16) (μ := μ₀) (by norm_num) hC₁ hQ₀ hT hτ.le hW ht' hQR
    hwall.moments.coordinate (hwall.moments.mass (η₀/2) (by linarith) (g.index x))
  have h := modified_jet_moment D V E N I v μ₀ hp₁ hp₂ hd₁ hd₂
    (⟨by simpa using hmem, hB⟩) hWP
  exact h.2.trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
