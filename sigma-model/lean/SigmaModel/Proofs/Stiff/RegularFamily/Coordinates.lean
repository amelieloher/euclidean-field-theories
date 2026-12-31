module

public import SigmaModel.Statements.Stiff.RegularParts
public import SigmaModel.Proofs.Euclid.Recursion.JetWords
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-! # Coordinate identifications in RegularFamily (P2:L2465, P2:L2610, P2:L2643). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularFamily

noncomputable section

/-- The product coordinate map is linear in the coarse field. -/
@[expose] def coarseMap (Y : Type) [Fintype Y] (n : ℕ) : (Y × Fin n → ℝ) →L[ℝ] (Y → Amb n) :=
  ContinuousLinearMap.pi fun y =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (y, k))

@[simp]
theorem coarseMap_apply {Y : Type} [Fintype Y] {n : ℕ} (θ : Y × Fin n → ℝ) :
    coarseMap Y n θ = coordField θ := rfl

@[simp]
theorem coordField_fieldCoord {Y : Type} {n : ℕ} (V : Config Y n) :
    coordField (fieldCoord V) = fun y => (V y : Amb n) := rfl

private theorem coarseMap_single {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (k : Y × Fin n) :
    coarseMap Y n (Pi.single k 1) = Pi.single k.1 (EuclideanSpace.single k.2 1) := by
  classical
  ext y i
  by_cases h : y = k.1
  · subst y
    simp [coordField, Pi.single_apply, Prod.ext_iff]
  · simp [coordField, Prod.ext_iff, h]

private theorem linear_pullback {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    {f : B → ℝ} {x : A} (h : ContDiffAt ℝ (⊤ : ℕ∞) f (L x))
    (m : ℕ) (v : Fin m → A) :
    iteratedFDeriv ℝ m (f ∘ L) x v = iteratedFDeriv ℝ m f (L x) (fun i => L (v i)) := by
  obtain ⟨s, hs, hx, hf⟩ := h.contDiffOn' (m := m) (by simp) (by simp)
  simp only [insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hf
  have ho : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ho.uniqueDiffOn hx
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m ho hx,
    iteratedFDerivWithin_of_isOpen m hs hx] at he
  exact congrArg (fun M => M v) he

variable {g : Grid} {d : ℕ}

private def toAmbient :
    ((g.Y × Fin (d+1) → ℝ) × EuclidCoords g.X d) →L[ℝ]
      ((g.Y → Amb (d+1)) × EuclidCoords g.X d) :=
  (coarseMap g.Y (d+1)).prodMap (ContinuousLinearMap.id ℝ _)

private def mixedDirection (a : (g.X ⊕ g.Y) × (Amb d × Amb (d+1))) :
    (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
  match a.1 with
  | .inl x => (0, fun c => if c.1 = x then a.2.1 c.2 else 0)
  | .inr y => (Pi.single y a.2.2, 0)

private theorem fine_direction (c : EuclidCoord g.X d) :
    (fun e : EuclidCoord g.X d =>
      if e.1 = c.1 then EuclideanSpace.single c.2 (1 : ℝ) e.2 else 0) = Pi.single c 1 := by
  ext e
  by_cases h : e.1 = c.1
  · simp [Pi.single_apply, Prod.ext_iff, h]
  · simp [Prod.ext_iff, h]

private theorem directions (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) :
    ((J.map Sum.inl ++ C.map Sum.inr).map EuclidRecursion.jetDirection).map toAmbient =
      (mixedLabels J C).map mixedDirection := by
  unfold mixedLabels
  simp only [List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    change (coarseMap g.Y (d+1) (Pi.single k 1), 0) = _
    rw [coarseMap_single]
    rfl
  · apply List.map_congr_left
    intro c _
    change (coarseMap g.Y (d+1) 0, Pi.single c 1) = _
    rw [map_zero]
    exact congrArg (Prod.mk 0) (fine_direction c).symm

private theorem word_eval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {α : Type*} (L : List α) (v : α → A) (f : A → ℝ) (x : A)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    Bg.RotationWords.directionWord (L.map v) f x =
      iteratedFDeriv ℝ L.length f x (fun i => v (L.get i)) := by
  have h := EuclidRecursion.directionWord_ofFn_at L.length (fun i => v (L.get i)) f x
    (hf.of_le (by simp))
  rwa [← Function.comp_def, ← List.map_ofFn, List.ofFn_get] at h

private theorem word_pullback {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (l : List A)
    {f : B → ℝ} {x : A} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (L x)) :
    Bg.RotationWords.directionWord l (f ∘ L) x =
      Bg.RotationWords.directionWord (l.map L) f (L x) := by
  have he := word_eval l id (f ∘ L) x (hf.comp x L.contDiff.contDiffAt)
  simp only [List.map_id_fun, id_eq] at he
  rw [he, word_eval _ _ _ _ hf]
  exact linear_pullback L hf l.length _

/-- Flatten a field back to product coordinates. -/
@[expose] def flatMap (Y : Type) [Fintype Y] (n : ℕ) :
    (Y → Amb n) →L[ℝ] (Y × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj k.2).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp
        (ContinuousLinearMap.proj k.1))

@[simp]
theorem flatMap_apply {Y : Type} [Fintype Y] {n : ℕ} (v : Y → Amb n) (k : Y × Fin n) :
    flatMap Y n v k = v k.1 k.2 := rfl

@[simp]
theorem coordField_flatMap {Y : Type} [Fintype Y] {n : ℕ} (v : Y → Amb n) :
    coordField (flatMap Y n v) = v := rfl

/-- Mixed derivatives in the two product coordinate systems agree. -/
theorem mixed_identity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) {U : Set (g.Y × Fin (d+1) → ℝ)}
    (hU : IsOpen U) (hV : fieldCoord V ∈ U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (D.ambientFamily V E N)) (U ×ˢ univ))
    (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) (z : EuclidCoords g.X d) :
    euclidJet (D.ambientFamily V E N) J C (fieldCoord V) z =
      conditionalJet (D.family V E N) V z
        (fun i : Fin (mixedLabels J C).length => ((mixedLabels J C).get i).1)
        (fun i => ((mixedLabels J C).get i).2) := by
  let f : (g.Y → Amb (d+1)) × EuclidCoords g.X d → ℝ :=
    fun p => normalizedExtension (fun V' => D.family V E N V' p.2) p.1
  let p := (fieldCoord V, z)
  have hp : p ∈ U ×ˢ (univ : Set (EuclidCoords g.X d)) := ⟨hV, trivial⟩
  have hs := hW.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
  let L := (flatMap g.Y (d+1)).prodMap (ContinuousLinearMap.id ℝ (EuclidCoords g.X d))
  have hLp : L (toAmbient p) = p := rfl
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f (toAmbient p) := by
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (D.ambientFamily V E N))
        (L (toAmbient p)) := hLp ▸ hs
    exact h.comp (toAmbient p) L.contDiff.contDiffAt
  change Function.uncurry (euclidMixed (D.ambientFamily V E N)
    (J.map Sum.inl ++ C.map Sum.inr)) p = _
  rw [EuclidRecursion.mixed_word hU hW _ hp]
  change Bg.RotationWords.directionWord _ (f ∘ toAmbient) p = _
  rw [word_pullback toAmbient _ hf, directions, word_eval _ _ _ _ hf]
  rfl

/-- The integral in real coordinates is the normalized ambient extension of the spin integral. -/
theorem free_energy_identity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) {U : Set (g.Y × Fin (d+1) → ℝ)} {γ : ℝ}
    (hb : 0 < D.b) (hV : fieldCoord V ∈ U)
    (hW : EuclidFamily U (D.ambientFamily V E N) γ)
    (m : ℕ) (label : Fin m → g.Y × Fin (d+1)) :
    euclidParamPartial (fun θ => euclidFreeEnergy D.b (D.ambientFamily V E N θ))
        (List.ofFn label) (fieldCoord V) =
      jet (D.logIntegral V E N) V (fun i => (label i).1)
        (fun i => EuclideanSpace.single (label i).2 1) := by
  let F := fun θ => euclidFreeEnergy D.b (D.ambientFamily V E N θ)
  let f := normalizedExtension (D.logIntegral V E N)
  let θ₀ := fieldCoord V
  let L := coarseMap g.Y (d+1)
  let R := flatMap g.Y (d+1)
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) F U := by
    obtain ⟨hZ, hpos⟩ := EuclidParameters.partition_derivative hb hW
    exact contDiffOn_const.mul (hZ.log fun θ hθ => (hpos θ hθ).1.ne')
  have hU := hW.1.1
  have hF := hdiff.contDiffAt (hU.mem_nhds hV)
  have heq (v : g.Y → Amb (d+1)) (hv : v ∈ ambientChart univ) : F (R v) = f v := by
    obtain ⟨hv, -⟩ := hv
    change euclidFreeEnergy D.b (fun z => normalizedExtension
      (fun V' => D.family V E N V' z) v) = f v
    simp only [f, normalizedExtension, dite_eq_left hv, ConditionalData.logIntegral]
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f (L θ₀) := by
    have hR : R (L θ₀) = θ₀ := rfl
    have h : ContDiffAt ℝ (⊤ : ℕ∞) F (R (L θ₀)) := hR ▸ hF
    refine (h.comp _ R.contDiff.contDiffAt).congr_of_eventuallyEq ?_
    have ho := CompactLocalCentres.isOpen_ambientChart
      (univ : Set (Config g.Y (d+1))) isOpen_univ
    have hv : L θ₀ ∈ ambientChart univ := CompactLocalCentres.ambientChart_coe _ V trivial
    exact Filter.mem_of_superset (ho.mem_nhds hv) fun v hv => (heq v hv).symm
  have hcomp : F =ᶠ[nhds θ₀] f ∘ L := by
    have ho := CompactLocalCentres.isOpen_ambientChart
      (univ : Set (Config g.Y (d+1))) isOpen_univ
    have hv : L θ₀ ∈ ambientChart univ := CompactLocalCentres.ambientChart_coe _ V trivial
    exact Filter.mem_of_superset ((ho.preimage L.continuous).mem_nhds hv) fun θ hθ => heq (L θ) hθ
  change euclidParamPartial F (List.ofFn label) θ₀ = _
  rw [EuclidParameters.partial_eq_iterated hU (hdiff.of_le (by simp)) m le_rfl label θ₀ hV]
  have h := hcomp.iteratedFDeriv (𝕜 := ℝ) m
  rw [h.eq_of_nhds, linear_pullback L hf]
  change iteratedFDeriv ℝ m f (L θ₀) (fun i => coarseMap _ _ (Pi.single (label i) 1)) = _
  have hv : (fun i => coarseMap g.Y (d+1) (Pi.single (label i) 1)) =
      fun i => Pi.single (label i).1 (EuclideanSpace.single (label i).2 1) :=
    funext fun i => coarseMap_single (label i)
  rw [hv]
  rfl

end
end SigmaModel.RegularFamily


