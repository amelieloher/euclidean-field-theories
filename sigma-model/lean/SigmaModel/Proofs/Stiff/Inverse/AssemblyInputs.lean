module

public import SigmaModel.Proofs.Stiff.Inverse.CouplingFinish
public import SigmaModel.Proofs.Stiff.Inverse.AmbientFrame
public import SigmaModel.Proofs.Stiff.WallDerivatives.Profile
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final

/-!
# ConditionalInverse: adapt the supplied chart and wall estimates to the coupling rates
P2:L2500–2518 and P2:L2559–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped NNReal

noncomputable section

theorem radii_weaken {t : Tests} {τ₀ τ₁ σ₀ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀)
    (hτ : τ₀ ≤ τ₁) (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ :=
  ⟨h.1, h.2.1.trans hτ, h.2.2.1, h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hσ h.1.le),
    h.2.2.2.2⟩

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {E : Frame d g.X}

/-- The cutoff loss through order eight is absorbed in the fixed radius constant. -/
theorem regular_allJet_bound {A r s : ℝ} (hA : 0 ≤ A) (hs : s ≤ r)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ ≤ 1)
    (h : ∀ z : EuclidCoords g.X d, ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
      ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      |conditionalJet (D.family V E none) V z I v| ≤
        A * cutLoss D.tests.τ z I * siteWeight r z (blockLabel g (I i)) *
          Real.exp (-r * diameter (blockLabel g ∘ I))) :
    AllRegularJets D V E (A * max 1 (D.tests.τ^8)⁻¹) s := by
  intro z m hm hm₈ I v hv i
  have hcut : cutLoss D.tests.τ z I ≤ max 1 (D.tests.τ^8)⁻¹ := by
    unfold cutLoss
    split_ifs
    · refine le_trans ?_ (le_max_right _ _)
      exact inv_anti₀ (pow_pos hτ _) (pow_le_pow_of_le_one hτ.le hτ₁ hm₈)
    · exact le_max_left _ _
  have hweight : siteWeight r z (blockLabel g (I i)) ≤ siteWeight s z (blockLabel g (I i)) := by
    unfold siteWeight
    refine add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ?_)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Nat.cast_nonneg _))) (sq_nonneg _)
  refine (h z m hm hm₈ I v hv i).trans ?_
  have hWs : 0 ≤ siteWeight s z (blockLabel g (I i)) := by unfold siteWeight; positivity
  have hK : 0 ≤ A * max 1 (D.tests.τ^8)⁻¹ :=
    mul_nonneg hA (zero_le_one.trans (le_max_left _ _))
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcut hA) hweight ?_ hK)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Nat.cast_nonneg _)))
    (Real.exp_nonneg _) (mul_nonneg hK hWs)
  unfold siteWeight
  positivity

theorem wall_table_weaken {m : ℕ} {p : ℝ≥0} {A c r s : ℝ} (hA : 0 ≤ A) (hs : s ≤ r)
    (h : WallJetBounds D V E m p A c r) : WallJetBounds D V E m p A c s := by
  intro k hk hk₈ I v hv
  obtain ⟨hm, hle⟩ := h k hk hk₈ I v hv
  refine ⟨hm, hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) _

/-- A radius and centre bound sufficient for the affine derivatives of both potentials. -/
theorem field_gauge_expansion {j : ℕ} {CE r a B Ch ch vh : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a) (hCE : 0 ≤ CE) (hb : 0 < D.b)
    (ht : D.tests.Valid) (hE : Stiff.IsFrame (D.pred V) E)
    (hF : ConditionalInterpolation.FieldData D V E)
    (hp : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (hH : D.HistoryControl Ch ch vh) (hLoc : g.LocalCentres D.tests.τ j D.centres)
    (hV : V ∈ chart (4*D.tests.τ)) (hcentre : ∀ x, ‖D.centreCoord V E x‖ < 1)
    (v : Variation g d) (hv : v.Valid D V E CE r) :
    ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, ‖A x‖ ≤ CE * D.H r v.w x) ∧
      ∀ n z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
        gaugeVariation (framePotential D n E V) A z := by
  choose e he using fun x => (hE x).2.1
  let eL : LinearFrame g d := fun x => (e x).toContinuousLinearMap
  have hef : E = fun x u => eL x u := funext he
  subst E
  have hn (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) (hpred x))
  have hframe : FrameDomain D V eL := ⟨hF, hn⟩
  have hprof (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun s =>
      penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b) := by
    open ConditionalWallDerivatives in
    rw [← funext (siteProfile_eq ht D.penCut D.wallCut m D.b)]
    exact ConditionalConvexity.contDiff_twicePrim (site_density ht D.penCut D.wallCut m hb).smooth
  obtain ⟨A, _, hA, heq⟩ := actual_gauge_variation hframe v hv hra hp hpred
    hH hLoc hV hcentre hprof
  refine ⟨A, fun x => (hA x).trans ((hv.2.1 x).trans ?_), heq⟩
  apply mul_le_mul_of_nonneg_left _ hCE
  unfold ConditionalData.H
  apply Finset.sum_le_sum
  intro Y _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hh := mul_nonneg hr (show (0 : ℝ) ≤ siteDist (g.index x) Y from Nat.cast_nonneg _)
  nlinarith

end

end SigmaModel.ConditionalInverse
