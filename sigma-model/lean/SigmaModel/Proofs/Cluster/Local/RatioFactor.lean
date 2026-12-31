module

public import SigmaModel.Defs.Cluster.Grid
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cancellation of unchanged factors in ScreenBadRatio and ScreenBadLocal
The grid integral splits across a region whose crossing bonds have fixed grid spins, as
used at L6157. The product-measure split follows the SigmaModel repository's
`SigmaModel/Proofs/Cluster/Grid/Marginal.lean`.
-/

public section

open MeasureTheory

namespace SigmaModel.ScreenLocal

variable {n t w : ℕ}

private def gridIndex {t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X) :
    G ≃ {x : X // (x : Site t w) ∈ G} where
  toFun x := ⟨⟨x, hG x.property⟩, x.property⟩
  invFun x := ⟨x.1, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def offGridIndex {t w : ℕ} (X G : Finset (Site t w)) :
    (X \ G : Finset (Site t w)) ≃ {x : X // ¬ ((x : Site t w) ∈ G)} where
  toFun x := ⟨⟨x, (Finset.mem_sdiff.mp x.property).1⟩, (Finset.mem_sdiff.mp x.property).2⟩
  invFun x := ⟨x.1, Finset.mem_sdiff.mpr ⟨x.1.property, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def splitGrid {t w : ℕ} (n : ℕ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) : Config G n × Config (X \ G : Finset (Site t w)) n ≃ᵐ Config X n :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (gridIndex hG))
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (offGridIndex X G))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n)
      (fun x : X => (x : Site t w) ∈ G)).symm

private theorem splitGrid_preserving {n t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X) :
    MeasurePreserving (splitGrid n hG)
      ((productUnif G n).prod (productUnif (X \ G : Finset (Site t w)) n))
      (productUnif X n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif
  exact (MeasurePreserving.symm _
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n)
      (fun x : X => (x : Site t w) ∈ G))).comp
      ((measurePreserving_piCongrLeft (fun _ => sphUnif n) (gridIndex hG)).prod
        (measurePreserving_piCongrLeft (fun _ => sphUnif n) (offGridIndex X G)))

private theorem splitGrid_glue {n t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (p : Config G n × Config (X \ G : Finset (Site t w)) n) :
    glue X (splitGrid n hG p) η = glue (X \ G) p.2 (glue G p.1 η) := by
  funext x
  by_cases hx : x ∈ X
  · rw [glue_of_mem _ _ hx]
    change (if h : x ∈ G then
      MeasurableEquiv.piCongrLeft (fun _ => Sph n) (gridIndex hG) p.1 ⟨⟨x, hx⟩, h⟩
      else MeasurableEquiv.piCongrLeft (fun _ => Sph n) (offGridIndex X G) p.2
        ⟨⟨x, hx⟩, h⟩) = _
    by_cases hg : x ∈ G
    · rw [dite_eq_left hg, glue_of_notMem _ _ (fun h => (Finset.mem_sdiff.mp h).2 hg),
        glue_of_mem _ _ hg]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
        (gridIndex hG) p.1 ⟨x, hg⟩
    · have hB : x ∈ X \ G := Finset.mem_sdiff.mpr ⟨hx, hg⟩
      rw [dite_eq_right hg, glue_of_mem _ _ hB]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
        (offGridIndex X G) p.2 ⟨x, hB⟩
  · have hB : x ∉ X \ G := fun h => hx (Finset.mem_sdiff.mp h).1
    have hg : x ∉ G := fun h => hx (hG h)
    rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hB, glue_of_notMem _ _ hg]

private theorem bondsMeeting_iff {B : Finset (Site t w)} {i : Fin 2} {x : Site t w} :
    x ∈ bondsMeeting B i ↔ x ∈ B ∨ x + step t w i ∈ B := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hx | ⟨y, hy, he⟩)
    · exact Or.inl hx
    · exact Or.inr (by rwa [← he, sub_add_cancel])
  · rintro (hx | hy)
    · exact Or.inl hx
    · exact Or.inr ⟨_, hy, add_sub_cancel_right _ _⟩

private noncomputable def exteriorEnergy (β : ℝ) (X B : Finset (Site t w))
    (q : Config (Site t w) n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ bondsMeeting X i \ bondsMeeting B i, bondEnergy β q x i

private theorem energy_split (β : ℝ) {X B : Finset (Site t w)} (hB : B ⊆ X)
    (q : Config (Site t w) n) :
    energyOn β X q = energyOn β B q + exteriorEnergy β X B q := by
  unfold energyOn exteriorEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, Finset.sum_sdiff]
  intro x hx
  exact bondsMeeting_iff.mpr ((bondsMeeting_iff.mp hx).imp (@hB x) (@hB _))

private theorem activeEnergy_congr (β : ℝ) {B : Finset (Site t w)}
    {q r : Config (Site t w) n}
    (h : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      q x = r x ∧ q (x + step t w i) = r (x + step t w i)) :
    energyOn β B q = energyOn β B r := by
  unfold energyOn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
  rw [bondEnergy, bondEnergy, (h i x hx).1, (h i x hx).2]

private theorem exteriorEnergy_congr (β : ℝ) {X B : Finset (Site t w)}
    {q r : Config (Site t w) n} (h : ∀ x ∉ B, q x = r x) :
    exteriorEnergy β X B q = exteriorEnergy β X B r := by
  unfold exteriorEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
  have he := mt bondsMeeting_iff.mpr (Finset.mem_sdiff.mp hx).2
  rw [bondEnergy, bondEnergy, h x (fun h => he (Or.inl h)),
    h _ (fun h => he (Or.inr h))]

private theorem continuous_exteriorEnergy (β : ℝ) (X B : Finset (Site t w)) :
    Continuous (exteriorEnergy (n := n) β X B) := by
  unfold exteriorEnergy bondEnergy
  fun_prop

private theorem integral_exp_pos {D : Finset (Site t w)} (hn : 0 < n)
    {f : Config D n → ℝ} (hf : Continuous f) :
    0 < ∫ p, Real.exp (f p) ∂productUnif D n := by
  have := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif D n) := by unfold productUnif; infer_instance
  have hc := Real.continuous_exp.comp hf
  rw [integral_pos_iff_support_of_nonneg (fun p => (Real.exp_pos (f p)).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have he : Function.support (fun p => Real.exp (f p)) = Set.univ :=
    Set.eq_univ_of_forall fun p => Real.exp_ne_zero _
  simp [he]

private theorem split_grid_weight (β : ℝ) {X G B : Finset (Site t w)} (hB : B ⊆ X)
    (hcover : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      (x ∈ B ∨ x ∈ G) ∧ (x + step t w i ∈ B ∨ x + step t w i ∈ G))
    (η q : Config (Site t w) n)
    (p : Config (B \ G : Finset _) n × Config ((X \ G) \ (B \ G) : Finset _) n) :
    let K := B \ G
    let U := X \ G
    let e := glue G (G.restrict q) η
    let hK : K ⊆ U := Finset.sdiff_subset_sdiff_left G hB
    Real.exp (-energyOn β X (glue U (splitGrid n hK p) e)) =
      Real.exp (-energyOn β B (glue K p.1 q)) *
      Real.exp (-exteriorEnergy β X B (glue (U \ K) p.2 e)) := by
  dsimp only
  let K := B \ G
  let U := X \ G
  let e := glue G (G.restrict q) η
  let r := glue (U \ K) p.2 e
  have hUG : Disjoint U G := Finset.disjoint_sdiff.symm
  have hglue : glue U (splitGrid n (Finset.sdiff_subset_sdiff_left G hB) p) e =
      glue K p.1 r := by
    rw [splitGrid_glue]
    funext x
    by_cases hx : x ∈ K
    · rw [glue_of_mem _ _ hx,
        glue_of_notMem _ _ (fun h => (Finset.mem_sdiff.mp h).2 hx), glue_of_mem _ _ hx]
    · rw [glue_of_notMem _ _ hx]
      by_cases hy : x ∈ U \ K
      · exact (glue_of_mem _ _ hy).trans (glue_of_mem _ _ hy).symm
      · rw [glue_of_notMem _ _ hy, glue_of_notMem _ _ hx]
        exact (glue_of_notMem _ _ hy).symm
  rw [energy_split β hB, neg_add, Real.exp_add, hglue]
  have hactive : energyOn β B (glue K p.1 r) = energyOn β B (glue K p.1 q) := by
    apply activeEnergy_congr
    intro i x hx
    have h_at (z : Site t w) (hz : z ∈ B ∨ z ∈ G) :
        glue K p.1 r z = glue K p.1 q z := by
      by_cases hg : z ∈ G
      · have hnU : z ∉ U := fun hz => Finset.disjoint_left.mp hUG hz hg
        have hnK : z ∉ K := fun hz => (Finset.mem_sdiff.mp hz).2 hg
        rw [glue_of_notMem _ _ hnK, glue_of_notMem _ _ hnK]
        change glue (U \ K) p.2 e z = q z
        rw [glue_of_notMem _ _ (fun hz => hnU (Finset.mem_sdiff.mp hz).1)]
        exact glue_of_mem _ _ hg
      · have hk : z ∈ K := Finset.mem_sdiff.mpr ⟨hz.resolve_right hg, hg⟩
        rw [glue_of_mem _ _ hk, glue_of_mem _ _ hk]
    exact ⟨h_at _ (hcover i x hx).1, h_at _ (hcover i x hx).2⟩
  have hout : exteriorEnergy β X B (glue K p.1 r) = exteriorEnergy β X B r :=
    exteriorEnergy_congr β fun _ hx => glue_of_notMem _ _ fun h => hx (Finset.mem_sdiff.mp h).1
  rw [hactive, hout]

private theorem split_grid_integral (β : ℝ) {X G B : Finset (Site t w)} (hB : B ⊆ X)
    (hcover : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      (x ∈ B ∨ x ∈ G) ∧ (x + step t w i ∈ B ∨ x + step t w i ∈ G))
    (η q : Config (Site t w) n) :
    let K := B \ G
    let U := X \ G
    (∫ p, Real.exp (-energyOn β X (glue U p (glue G (G.restrict q) η)))
      ∂productUnif U n) =
      (∫ p, Real.exp (-energyOn β B (glue K p q)) ∂productUnif K n) *
      ∫ p, Real.exp (-exteriorEnergy β X B (glue (U \ K) p (glue G (G.restrict q) η)))
        ∂productUnif (U \ K : Finset _) n := by
  dsimp only
  let K := B \ G
  let U := X \ G
  let e := glue G (G.restrict q) η
  let hK : K ⊆ U := Finset.sdiff_subset_sdiff_left G hB
  let f (p : Config U n) := Real.exp (-energyOn β X (glue U p e))
  let g (p : Config K n) := Real.exp (-energyOn β B (glue K p q))
  let h (p : Config (U \ K : Finset _) n) :=
    Real.exp (-exteriorEnergy β X B (glue (U \ K) p e))
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif K n) := by unfold productUnif; infer_instance
  let : IsFiniteMeasure (productUnif (U \ K : Finset _) n) := by
    unfold productUnif
    infer_instance
  change (∫ p, f p ∂productUnif U n) = _
  calc
    _ = ∫ p, f (splitGrid n hK p) ∂(productUnif K n).prod (productUnif (U \ K : Finset _) n) :=
      ((splitGrid_preserving hK).integral_comp' f).symm
    _ = ∫ p, g p.1 * h p.2 ∂(productUnif K n).prod (productUnif (U \ K : Finset _) n) := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact split_grid_weight β hB hcover η q p
    _ = _ := integral_prod_mul g h

/-- The log of the integral over the off-grid spins of the region touched by the change. -/
noncomputable def activeLog (β : ℝ) (B G : Finset (Site t w))
    (q : Config (Site t w) n) : ℝ :=
  Real.log (∫ p, Real.exp (-energyOn β B (glue (B \ G) p q))
    ∂productUnif (B \ G : Finset _) n)

private noncomputable def exteriorIntegral (β : ℝ) (X G B : Finset (Site t w))
    (η q : Config (Site t w) n) : ℝ :=
  let D := (X \ G) \ (B \ G)
  ∫ p, Real.exp (-exteriorEnergy β X B (glue D p (glue G (G.restrict q) η)))
    ∂productUnif D n

private noncomputable def partitionIntegral (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) : ℝ :=
  ∫ p, Real.exp (-energyOn β X (glue X p η)) ∂productUnif X n

private theorem log_gridDensity_eq (hn : 0 < n) (β : ℝ) {X G B : Finset (Site t w)}
    (hB : B ⊆ X)
    (hcover : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      (x ∈ B ∨ x ∈ G) ∧ (x + step t w i ∈ B ∨ x + step t w i ∈ G))
    (η q : Config (Site t w) n) :
    Real.log (screenGridDensity β X G η (G.restrict q)) =
      activeLog β B G q + Real.log (exteriorIntegral β X G B η q) -
        Real.log (partitionIntegral β X η) := by
  have hp : 0 < partitionIntegral β X η :=
    integral_exp_pos hn (((continuous_energyOn β X).comp (continuous_glue X η)).neg)
  have he : 0 < exteriorIntegral β X G B η q :=
    integral_exp_pos hn (((continuous_exteriorEnergy β X B).comp (continuous_glue _ _)).neg)
  have ha : 0 < ∫ p, Real.exp (-energyOn β B (glue (B \ G) p q))
      ∂productUnif (B \ G : Finset _) n :=
    integral_exp_pos hn (((continuous_energyOn β B).comp (continuous_glue _ q)).neg)
  unfold screenGridDensity
  rw [split_grid_integral β hB hcover]
  change Real.log (_ * exteriorIntegral β X G B η q / partitionIntegral β X η) = _
  rw [Real.log_div (mul_pos ha he).ne' hp.ne', Real.log_mul ha.ne' he.ne']
  rfl

/-- A grid-density difference only uses the bonds touching the region of the change. -/
theorem log_gridDensity_sub (hn : 0 < n) (β : ℝ) {X G B : Finset (Site t w)}
    (hB : B ⊆ X)
    (hcover : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      (x ∈ B ∨ x ∈ G) ∧ (x + step t w i ∈ B ∨ x + step t w i ∈ G))
    (η q' q : Config (Site t w) n) (h : ∀ x ∈ G, x ∉ B → q' x = q x) :
    Real.log (screenGridDensity β X G η (G.restrict q')) -
        Real.log (screenGridDensity β X G η (G.restrict q)) =
      activeLog β B G q' - activeLog β B G q := by
  have he : exteriorIntegral β X G B η q' = exteriorIntegral β X G B η q := by
    unfold exteriorIntegral
    dsimp only
    apply integral_congr_ae
    filter_upwards [] with p
    apply congrArg (fun E : ℝ => Real.exp (-E))
    apply exteriorEnergy_congr
    intro x hx
    by_cases hg : x ∈ G
    · have hd : x ∉ (X \ G) \ (B \ G) :=
        fun hm => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2 hg
      simp [glue, hd, hg, Finset.restrict, h x hg hx]
    · by_cases hd : x ∈ (X \ G) \ (B \ G) <;> simp [glue, hd, hg]
  rw [log_gridDensity_eq hn β hB hcover, log_gridDensity_eq hn β hB hcover, he]
  abel

/-- The log of the active integral only uses the grid through its intersection with B. -/
theorem activeLog_eq_of_sdiff_eq (β : ℝ) {B G H : Finset (Site t w)}
    (h : B \ G = B \ H) (p : Config (Site t w) n) :
    activeLog β B G p = activeLog β B H p :=
  congrArg (fun K : Finset (Site t w) =>
    Real.log (∫ u, Real.exp (-energyOn β B (glue K u p)) ∂productUnif K n)) h

/-- The remaining log integral only reads the grid spins at endpoints of its bonds. -/
theorem activeLog_congr (β : ℝ) {B G : Finset (Site t w)} {q r : Config (Site t w) n}
    (h : ∀ (i : Fin 2) x, x ∈ bondsMeeting B i →
      (x ∉ B \ G → q x = r x) ∧
        (x + step t w i ∉ B \ G → q (x + step t w i) = r (x + step t w i))) :
    activeLog β B G q = activeLog β B G r := by
  unfold activeLog
  apply congrArg Real.log
  apply integral_congr_ae
  filter_upwards [] with p
  apply congrArg (fun E : ℝ => Real.exp (-E))
  apply activeEnergy_congr
  intro i x hx
  obtain ⟨h₁, h₂⟩ := h i x hx
  constructor
  · by_cases hm : x ∈ B \ G <;> simp [glue, hm, h₁]
  · by_cases hm : x + step t w i ∈ B \ G <;> simp [glue, hm, h₂]

end SigmaModel.ScreenLocal
