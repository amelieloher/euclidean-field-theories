module

public import SigmaModel.Proofs.Stiff.RegularSize.WallResponse
public import SigmaModel.Proofs.Stiff.RegularSize.OutputSize

/-! # From the conditional potential budgets to the remainder jet
(P2:L2643–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory SigmaModel.Pred
open scoped ENNReal NNReal

/-- Pass the estimates through the wall and the scalar Hessian subtraction.
The proof keeps the coefficient of the bare incoming term separate. -/
theorem size_from_field_budgets (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) (hk₈ : k ≤ 8)
    {rate : ℝ} (hr : 0 < rate) :
    ∃ C > 0, ∀ (g : Grid) (D : ConditionalData g d) (_hg : g.Legal)
      (V : Config g.Y (d+1)) (E : Frame d g.X) (_hE : Stiff.IsFrame (D.pred V) E)
      {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
      (_hD : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j),
      (∀ W ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
        (∀ x, residualChord q (D.centres W) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2)) →
      V ∈ chart (2*D.tests.τ) →
      (∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32) →
      ∀ {θ Cschur γ r R η T S r₀ η₀ C₀ Q₀ A A₀ X Y Z : ℝ} {N₀ : ℕ},
      1/2 ≤ θ → 0 < D.tests.τ → D.tests.τ < 1 → 0 ≤ Cschur →
      D.outputRegular θ → ∀ (K' : Matrix g.Y g.Y ℝ),
      (∀ x y, |(θ • K' - GridSchur g D.φ D.incoming.K) x y| ≤
        Cschur/D.b * Real.exp (-rate * siteDist x y)) →
      0 < γ → 0 < r → 0 ≤ R → 0 < η → 0 ≤ C₀ → 0 ≤ A → 0 ≤ A₀ →
      0 ≤ X → 0 ≤ Y → 0 ≤ Z →
      rate ≤ min η (min r (Real.sqrt (γ/(2*(R+1)))))/32 → rate ≤ η → η ≤ r₀ →
      ReferenceJets D V E r₀ η₀ C₀ Q₀ →
      (∀ n ≥ N₀, WallField D V E n (γ/(g.L : ℝ)^2) r R η T S) →
      (∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
        (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
          normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
        (fun y => (V y : Amb (d+1)), z)) →
      (∀ n ≥ N₀, ∀ l, 1 ≤ l → l ≤ k → ∀ (I : Fin l → g.X ⊕ g.Y)
        (v : Fin l → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        let μ := euclidLaw D.b (D.ambientFamily V E (some n) (fieldCoord V))
        let f := fun z => conditionalJet (D.family V E (some n)) V z I v
        let j := (Finset.univ.filter fun i => (I i).isRight).card
        let e := Real.exp (-η * diameter (blockLabel g ∘ I))
        MemLp f ((2*(k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) μ ∧
        euclidLp μ (2*(k : ℝ≥0)) f ≤ X*e ∧
        (4 < k → l < k → euclidLp μ (2*(k : ℝ≥0)) f ≤ Y*e) ∧
        (1 ≤ j → j ≤ 2 → l-j = 1 → euclidLp μ (2*(k : ℝ≥0)) f ≤ Z*e)) →
      (∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
        |jet (spinQuadratic (GridSchur g D.φ D.incoming.K)) V I v| ≤
          A₀ * Real.exp (-rate * diameter I)) →
      (∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) → ∀ z,
        |conditionalJet (D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1)) V z
            (Sum.inr ∘ I) (fun i => (0,v i))| ≤ A * Real.exp (-rate * diameter I)) →
      ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      let r' := min η (min r (Real.sqrt (γ/(2*(R+1)))))
      let Q := 1 + ((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (r'/32)
      let P := (d : ℝ)^2 * (2/(γ/(g.L : ℝ)^2)) * Real.exp (2*r') * Q^2
      let H := 17*(16 : ℝ)^24*(max 1 P)^15
      |jet (remainder K' (D.output θ)) V I v| ≤
        2 * (((d+1 : ℕ) : ℝ)^k *
          (2*C₀*(1+S) + A + A₀ + D.tests.τ + H*(max 1 Y)^16 + H*(max 1 X)^15*Z) +
          C*Cschur*D.tests.τ) * Real.exp (-rate * diameter I) := by
  obtain ⟨C, hC, hOut⟩ := output_size_from_wall d k hk hr
  refine ⟨C, hC, ?_⟩
  intro g D hg V E hE c B a csp M' p Cc ac Ch ch vh M Ader j hD hsupport hV hcentre
    θ Cschur γ r R η T S r₀ η₀ C₀ Q₀ A A₀ X Y Z N₀ hθ hτ hτ₁ hCschur hreg K' hKS
    hγ hrng hR hη hC₀ hA hA₀ hX hY hZ hrate hrateη hηr href hwall hW hJ hschur hin I v hv r' Q P H
  have hbτ := hD.2.2.2.2.2.2.1
  have hb : 0 < D.b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le hbτ
  have hgL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hγL : 0 < γ/(g.L : ℝ)^2 := by positivity
  have hlim := wall_output_jet_limit hd D hD hsupport hV hE hcentre hb hτ hτ₁
    (by linarith : 0 < θ) hγL hreg (fun n hn => (hwall n hn).potential)
    (fun n hn => (hwall n hn).family) (by omega : k ≠ 0) hk₈ I v
  let A' := 2*C₀*(1+S) + A + A₀ + D.tests.τ + H*(max 1 Y)^16 + H*(max 1 X)^15*Z
  have hPn : 0 ≤ P := by dsimp [P]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hS : 0 ≤ 1+S := by
    have hall := hwall N₀ le_rfl
    let i₀ : Fin k := ⟨0, by omega⟩
    exact ENNReal.toReal_nonneg.trans ((hall.moments.weight r₀ hηr (I i₀)).2)
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hA'' : 0 ≤ ((d+1 : ℕ) : ℝ)^k * A' := by positivity
  refine hOut g D K' hθ hA'' hCschur hτ hτ₁.le hbτ hV hreg hKS I v hv hlim ⟨N₀, ?_⟩
  intro n hn
  have hall := hwall n hn
  obtain ⟨U, hU, hf⟩ := hall.family
  have heq : D.ambientFamily V E (some n) (fieldCoord V) = D.WM V E n :=
    (RegularFreeEnergy.ambientFamily_fieldCoord D V V E (some n)).trans
      (RegularFreeEnergy.family_some_self D hE n)
  obtain ⟨sizes, hs, hsR, hsS, hsε, hbds⟩ := select_mixed_budgets k hX hY hZ
  have heuv := euclidJetBound_of_conditionalJet D V E (some n) (2*(k : ℝ≥0)) η sizes hs
    hall.mixed (fun l hl hlk J w hw => by
      obtain ⟨hm, hX', hY', hZ'⟩ := hJ n hn l hl hlk J w hw
      have hcard : (Finset.univ.filter fun i : Fin l => (J i).isRight).card ≤ l := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ
          (Finset.univ.filter fun i : Fin l => (J i).isRight)
      exact ⟨hm, hbds _ _ (Real.exp_nonneg _) hX'
        (fun hk' hlt => hY' hk' (Nat.add_sub_of_le hcard ▸ hlt)) hZ'⟩)
  let F := fun V' => D.logIntegral V E (some n) V' -
    spinQuadratic (GridSchur g D.φ D.incoming.K) V'
  have hsub (w : Fin k → Amb (d+1)) :
      jet F V I w = jet (D.logIntegral V E (some n)) V I w -
        jet (spinQuadratic (GridSchur g D.φ D.incoming.K)) V I w := by
    have hs := RegularFreeEnergy.contDiffAt_logIntegral D hb hU hf
    have hsq := CompactQuartic.smooth_at_config
      (CompactQuartic.quadratic_smooth (GridSchur g D.φ D.incoming.K)) hV
    change jet (remainder (GridSchur g D.φ D.incoming.K) (D.logIntegral V E (some n))) V I w = _
    unfold jet
    rw [CompactQuartic.remainder_extension]
    exact congrArg (fun T => T (fun i => Pi.single (I i) (w i)))
      (iteratedFDeriv_sub_apply (hs.of_le (by simp)) (hsq.of_le (by simp)))
  have hBasis (b : Fin k → Fin (d+1)) :
      |jet F V I (fun i => EuclideanSpace.single (b i) 1)| ≤
        A' * Real.exp (-rate * diameter I) := by
    let label (i : Fin k) := (I i, b i)
    let w (i : Fin k) : Amb (d+1) := EuclideanSpace.single (b i) 1
    let a₀ := jet (spinQuadratic (GridSchur g D.φ D.incoming.K)) V I w
    have hw (i) : ‖w i‖ ≤ 1 := by simp [w]
    have hmean := bare_mean_bound D V E n hk hk₈ hC₀ hA hA₀ hrateη (hrateη.trans hηr) hηr
      hτ.le hE hall href hW label a₀ (hschur I w hw) (hin I w hw)
    have hresp := wall_basis_bound hk hk₈ hg rfl hγ hrng hR hη hrate D V E n hU hb hf
      (heq.symm ▸ hall.range) (hall.pure k) sizes hs X Y Z hX hY hZ
      (fun j l _ _ => hsR j l) (fun j l hk' _ hj => hsS j l hk' hj) hsε heuv label a₀
      (2*C₀*(1+S)+A+A₀+D.tests.τ) hmean
    have hsum := response_coefficients_uniform hk₈ hPn hY hX hZ
    rw [hsub]
    refine hresp.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    let base := 2*C₀*(1+S) + A + A₀ + D.tests.τ
    let count (j : ℕ) : ℝ := (j : ℝ)^(j+k)*P^(j-1)
    let s₁ := ∑ j ∈ Finset.Icc 2 (2*k), count j*Y^j
    let s₂ := (∑ j ∈ Finset.Icc 2 (2*k), count j*X^(j-1))*Z
    change base + s₁ + s₂ ≤ A'
    calc
      _ = base + (s₁ + s₂) := add_assoc _ _ _
      _ ≤ base + (H*(max 1 Y)^16 + H*(max 1 X)^15*Z) := add_le_add_right hsum _
      _ = A' := (add_assoc _ _ _).symm
  have h := abs_jet_le_of_coordinate F V I hBasis v hv
  rw [hsub] at h
  simpa only [mul_assoc] using h

end SigmaModel.RegularSizeEstimate