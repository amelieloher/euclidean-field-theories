module

public import SigmaModel.Proofs.Step.Tail.SinglesAlgebra

/-! SmoothSingles (L1799–L1804). Regroup the finite integrals by the blocks
of the old support. -/

public section

namespace SigmaModel.StepTail

open Classical Bg.Polymer MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem region_eq (Y : G') (x : G) (Q : Finset G)
    (hx : X.T.blockOf X.g X.T' x = Y) :
    X.regionOf x Q =
      X.supp (.term .smooth Y (blocksOf X.g X.T X.T' Q) 0) := by
  simp [StepOn.regionOf, StepOn.placeOf, StepOn.supp, StepOn.place, StepLabel.IsMark, hx]

private theorem support_fibre (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (Y : G') (x : G) (P R : Finset G')
    (hx : X.T.blockOf X.g X.T' x = Y) (hR : R ⊆ P)
    (hS : X.supp (.term .smooth Y R 0) = P) :
    (X.sites R).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = R) =
      ((X.sites P).powerset.filter (fun Q => X.regionOf x Q = P)).filter
        (fun Q => blocksOf X.g X.T X.T' Q = R) := by
  classical
  ext Q
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hq, hr⟩
    refine ⟨⟨?_, ?_⟩, hr⟩
    · intro y hy
      exact (Tools.step_mem_sites_iff X hg hc P y).mpr
        (hR ((Tools.step_mem_sites_iff X hg hc R y).mp (hq hy)))
    · rw [region_eq X Y x Q hx, hr, hS]
  · rintro ⟨_, hr⟩
    refine ⟨?_, hr⟩
    intro y hy
    apply (Tools.step_mem_sites_iff X hg hc R y).mpr
    rw [← hr, blocksOf]
    exact Finset.mem_image_of_mem _ hy

private theorem graph_subset (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {Q : Finset G} {R : Finset G'} {E : Finset (EdgeOf G)}
    (hQ : blocksOf X.g X.T X.T' Q = R) (hE : X.T.sites E ⊆ Q) :
    E ⊆ X.edges R := by
  classical
  intro e he
  have hs (y : G) (hy : y ∈ Q) : y ∈ X.sites R := by
    apply (Tools.step_mem_sites_iff X hg hc R y).mpr
    rw [← hQ, blocksOf]
    exact Finset.mem_image_of_mem _ hy
  rw [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hs _ (hE ?_), Finset.mem_univ _⟩, hs _ (hE ?_)⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

private theorem move_fibre {r : ℕ} {δ : ℝ}
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (Y : G') (x : G) (Q : Finset G) (P R : Finset G') (V : Config G' n)
    (hx : X.T.blockOf X.g X.T' x = Y) (hR : R ⊆ P)
    (hQ : blocksOf X.g X.T X.T' Q = R)
    (hS : X.supp (.term .smooth Y R 0) = P) :
    (∑ E ∈ (X.edges R).powerset, ∫ Z,
      let q := X.sample P ∅ V (fun y => X.parent V y) Z
      let s : StepState n G G' := ⟨P, ∅, V, q⟩
      ((X.att s (insert Y R) * X.graphMask s E : ℝ) : 𝕜) * X.F x Q E q
        ∂X.noise n P ∅) =
      ∑ E ∈ (X.edges P).powerset, X.moved x Q E (X.F x Q E) Set.univ V := by
  classical
  have hreg : X.regionOf x Q = P := by rw [region_eq X Y x Q hx, hQ, hS]
  have hplace : X.placeOf x Q = insert Y R := by simp [StepOn.placeOf, hx, hQ]
  calc
    _ = ∑ E ∈ (X.edges R).powerset, X.moved x Q E (X.F x Q E) Set.univ V := by
      apply Finset.sum_congr rfl
      intro E _
      rw [StepOn.moved_eq_integral, Measure.restrict_univ]
      unfold StepOn.movedIntegrand
      rw [hplace, hreg]
    _ = _ := by
      apply Finset.sum_subset
      · apply Finset.powerset_mono.mpr
        intro e he
        simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product] at he ⊢
        have hs : X.sites R ⊆ X.sites P := by
          intro y hy
          exact (Tools.step_mem_sites_iff X hg hc P y).mpr
            (hR ((Tools.step_mem_sites_iff X hg hc R y).mp hy))
        exact ⟨⟨hs he.1.1, he.1.2⟩, hs he.2⟩
      · intro E _ he
        have hz : X.F x Q E = 0 := by
          by_contra hn
          apply he
          exact Finset.mem_powerset.mpr (graph_subset X hg hc hQ (hF.supp x Q E hn).2.1)
        simp [StepOn.moved, hz]

private theorem regroup {r : ℕ} {δ : ℝ}
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hu : 0 < X.u) (hn : 0 < n)
    (Y : G') (P : Finset G') (V : Config G' n)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :
    -(∑ R ∈ P.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = P),
      X.weightIn P {StepLabel.term .smooth Y R 0} V) =
      ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter (fun Q => X.regionOf x Q = P),
        ∑ E ∈ (X.edges P).powerset, X.moved x Q E (X.F x Q E) Set.univ V := by
  classical
  rw [← Finset.sum_neg_distrib]
  let keys := P.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = P)
  calc
    _ = ∑ R ∈ keys, ∑ x ∈ X.sites {Y},
      ∑ Q ∈ (X.sites R).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = R),
        ∑ E ∈ (X.edges R).powerset, ∫ Z,
          let q := X.sample P ∅ V (fun y => X.parent V y) Z
          let s : StepState n G G' := ⟨P, ∅, V, q⟩
          ((X.att s (insert Y R) * X.graphMask s E : ℝ) : 𝕜) * X.F x Q E q
            ∂X.noise n P ∅ := by
      apply Finset.sum_congr rfl
      intro R hR
      exact weight_expand X hF hu Y R P V hn (Finset.mem_filter.mp hR).2 hV
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : X.T.blockOf X.g X.T' x = Y :=
        Finset.mem_singleton.mp ((Tools.step_mem_sites_iff X hg hc {Y} x).mp hx)
      let S := (X.sites P).powerset.filter (fun Q => X.regionOf x Q = P)
      calc
        _ = ∑ R ∈ keys, ∑ Q ∈ S.filter (fun Q => blocksOf X.g X.T X.T' Q = R),
          ∑ E ∈ (X.edges P).powerset, X.moved x Q E (X.F x Q E) Set.univ V := by
          apply Finset.sum_congr rfl
          intro R hR
          obtain ⟨hRP, hS⟩ := Finset.mem_filter.mp hR
          have hRP' := Finset.mem_powerset.mp hRP
          refine Finset.sum_congr (support_fibre X hg hc Y x P R hx' hRP' hS) ?_
          intro Q hQ
          exact move_fibre X hg hc hF Y x Q P R V hx' hRP' (Finset.mem_filter.mp hQ).2 hS
        _ = _ := by
          apply Finset.sum_fiberwise_of_maps_to
          intro Q hQ
          obtain ⟨hq, hr⟩ := Finset.mem_filter.mp hQ
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · intro y hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            exact (Tools.step_mem_sites_iff X hg hc P z).mp ((Finset.mem_powerset.mp hq) hz)
          · rw [← region_eq X Y x Q hx', hr]

end SigmaModel.StepTail

namespace SigmaModel

theorem SmoothSingles.proof : SmoothSingles.Stmt := by
  intro n Cl hn _
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ => ?_⟩⟩⟩⟩
  refine ⟨2, fun H hH k _ X₀ hX₀ => ?_⟩
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have hsteps : 1 < stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]
  have hu : 0 < X₀.u := by
    rw [hX₀.scaleU.1, stepU, stepP]
    exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hsteps) _)
      (Real.sqrt_pos.2 (by linarith))
  intro 𝕜 _ G G' _ _ X r δ κ hX hreg Y P' E V hV
  subst X₀
  obtain ⟨ε, κ₀, C, _, hk, _⟩ := hX₀.kernels
  rw [StepTail.singles_sum X Y P' E V hV]
  split
  · rename_i he
    subst E
    exact StepTail.regroup X hk.grid.lawful hreg.coarse hreg.smooth hu (by omega) Y P' V hV
  · rfl

end SigmaModel

