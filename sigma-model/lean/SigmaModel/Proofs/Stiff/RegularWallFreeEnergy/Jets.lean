module

public import SigmaModel.Proofs.Stiff.RegularFamily.Coordinates
public import SigmaModel.Proofs.Stiff.RegularSize.MixedEnvelope
import SigmaModel.Proofs.Stiff.Interpolation.Core
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PerData
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
public import SigmaModel.Defs.Stiff.Locality

/-! # Coordinate jets of the two potential families, P2:L2670–2673. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "K" => (g.Y × Fin (d+1))
local notation "Z" => (EuclidCoords g.X d)

abbrev conditionalAmbient (F : Config g.Y (d+1) → Z → ℝ) :
    (g.Y → Amb (d+1)) × Z → ℝ :=
  fun p => normalizedExtension (fun U => F U p.2) p.1

/-- The two smooth charts used to differentiate at the field being compared. -/
structure Families (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (N : ℕ) (γ : ℝ) where
  U : Option ℕ → Set (K → ℝ)
  base_mem : ∀ n, fieldCoord V ∈ U n
  regular : EuclidFamily (U none) (D.ambientFamily V E none) γ
  modified : EuclidFamily (U (some N)) (D.ambientFamily V E (some N)) γ

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X} {N : ℕ} {γ : ℝ}

theorem ambientFamily_base {n : Option ℕ} (hE : Stiff.IsFrame (D.pred V) E) :
    D.ambientFamily V E n (fieldCoord V) = (match n with
      | none => D.W V E
      | some m => D.WM V E m) := by
  funext z
  rw [ConditionalData.ambientFamily, RegularFamily.coordField_fieldCoord,
    CompactLocalCentres.normalizedExtension_coe]
  cases n <;> simp [ConditionalData.family, ConditionalInterpolation.localFrame_self hE]

theorem conditional_ambient_smooth {n : Option ℕ} {U : Set (K → ℝ)}
    (hf : EuclidParamTest U (D.ambientFamily V E n)) (hV : fieldCoord V ∈ U) (z : Z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (conditionalAmbient (D.family V E n))
      (fun y => (V y : Amb (d+1)), z) := by
  let L := (RegularFamily.flatMap g.Y (d+1)).prodMap (ContinuousLinearMap.id ℝ Z)
  have hp : (fieldCoord V, z) ∈ U ×ˢ (Set.univ : Set Z) := ⟨hV, trivial⟩
  have hs := hf.2.1.contDiffAt ((hf.1.prod isOpen_univ).mem_nhds hp)
  let p := (fun y => (V y : Amb (d+1)), z)
  have hs' : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (D.ambientFamily V E n)) (L p) := hs
  exact hs'.comp p L.contDiff.contDiffAt

theorem conditionalJet_modified_sub (F : Families D V E N γ) (z : Z)
    {m : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) :
    conditionalJet (D.family V E (some N)) V z I v -
      conditionalJet (D.family V E none) V z I v =
        conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v := by
  have hs₀ := conditional_ambient_smooth F.regular.1 (F.base_mem none) z
  have hs₁ := conditional_ambient_smooth F.modified.1 (F.base_mem (some N)) z
  have he : conditionalAmbient (fun V' => D.J V' (D.localFrame V E V') N) =
      fun p => conditionalAmbient (D.family V E (some N)) p -
        conditionalAmbient (D.family V E none) p := by
    funext p
    have hj : (fun V' => D.J V' (D.localFrame V E V') N p.2) =
        fun V' => D.family V E (some N) V' p.2 - D.family V E none V' p.2 := by
      funext V'
      simp [ConditionalData.family, ConditionalData.WM, Pi.add_apply]
    change normalizedExtension _ p.1 = _
    rw [hj, RegularJetEstimate.normalizedExtension_sub]
  unfold conditionalJet
  change _ - _ = iteratedFDeriv ℝ m
    (conditionalAmbient (fun V' => D.J V' (D.localFrame V E V') N)) _ _
  rw [he, fun_iteratedFDeriv_sub_apply (hs₁.of_le (by simp)) (hs₀.of_le (by simp))]
  rfl

theorem euclid_jet_smooth {n : Option ℕ} {U : Set (K → ℝ)}
    (hf : EuclidParamTest U (D.ambientFamily V E n)) (hV : fieldCoord V ∈ U)
    (J : List K) (C : List (EuclidCoord g.X d)) :
    ContDiff ℝ (⊤ : ℕ∞) (euclidJet (D.ambientFamily V E n) J C (fieldCoord V)) :=
  EuclidParameters.mixed_smooth_slice hf hV _

theorem euclid_jet_coordDeriv {n : Option ℕ} {U : Set (K → ℝ)}
    (hf : EuclidParamTest U (D.ambientFamily V E n)) (hV : fieldCoord V ∈ U)
    (J : List K) (C : List (EuclidCoord g.X d)) (z : Z) (c : EuclidCoord g.X d) :
    Bg.coordDeriv c (euclidJet (D.ambientFamily V E n) J C (fieldCoord V)) z =
      euclidJet (D.ambientFamily V E n) J (c :: C) (fieldCoord V) z := by
  change euclidMixed _ (.inr c :: (J.map Sum.inl ++ C.map Sum.inr)) (fieldCoord V) z =
    euclidMixed _ (J.map Sum.inl ++ .inr c :: C.map Sum.inr) (fieldCoord V) z
  exact EuclidRecursion.mixed_perm hf hV z List.perm_middle.symm

/-- The regular potential has a quadratic coordinate envelope for each mixed jet. -/
abbrev RegularJetBounds (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (A r : ℝ) : Prop :=
  ∀ z : Z, ∀ m : ℕ, 0 < m → m ≤ 8 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
    (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
    ∀ i₀ : Fin m, i₀.val = 0 →
    |conditionalJet (D.family V E none) V z I v| ≤
      A * siteWeight r z (blockLabel g (I i₀)) * Real.exp (-r * diameter (blockLabel g ∘ I))

/-- The penalty and history have spatially decaying moments at the modified law. -/
abbrev WallJetBounds (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : ℕ) (p : ℝ≥0) (A c r : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 8 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
    (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
    let f := fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v
    MemLp f (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) p f ≤
        A * Real.exp (-c * D.b - r * diameter (blockLabel g ∘ I))

/-- The block list of the Euclidean derivative includes every parameter and spatial label. -/
abbrev jetBlocks (J : List K) (C : List (EuclidCoord g.X d)) : List g.Y :=
  J.map Prod.fst ++ C.map (g.index ∘ Prod.fst)

/-- The first block of a nonempty mixed jet. -/
def jetAnchor (J : List K) (C : List (EuclidCoord g.X d))
    (h : 0 < J.length + C.length) : g.Y :=
  (jetBlocks J C).get ⟨0, by simpa using h⟩

theorem jetAnchor_cons (y : K) (J : List K) (C : List (EuclidCoord g.X d))
    (h : 0 < (y :: J).length + C.length) :
    jetAnchor (y :: J) C h = y.1 := by simp [jetAnchor, jetBlocks]

private theorem mixed_block_diameter (J : List K) (C : List (EuclidCoord g.X d)) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let L := mixedLabels J C
    (diameter (fun i : Fin L.length => blockLabel g (L.get i).1) : ℝ) =
      euclidDiameter (jetBlocks J C) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let L := mixedLabels J C
  change (diameter (fun i : Fin L.length => blockLabel g (L.get i).1) : ℝ) = _
  have he : L.map (fun a => blockLabel g a.1) = jetBlocks J C := by
    simpa only [jetBlocks, List.map_map] using (RegularSizeEstimate.mixed_basis_labels J C).2.2
  rw [← he, RegularSizeEstimate.diameter_of_list]
  congr 1
  apply le_antisymm
  · refine ciSup_le' fun i => ciSup_le' fun j => ?_
    let i' : Fin (L.map fun z => blockLabel g z.1).length := ⟨i, by simp⟩
    let j' : Fin (L.map fun z => blockLabel g z.1).length := ⟨j, by simp⟩
    simpa only [List.get_eq_getElem, List.getElem_map, i', j'] using
      RegularJetEstimate.siteDist_le_diameter'
        (fun i => (L.map fun z => blockLabel g z.1).get i) i' j'
  · refine ciSup_le' fun i => ciSup_le' fun j => ?_
    let i' : Fin L.length := ⟨i, by simpa using i.isLt⟩
    let j' : Fin L.length := ⟨j, by simpa using j.isLt⟩
    simpa only [List.get_eq_getElem, List.getElem_map, i', j'] using
      RegularJetEstimate.siteDist_le_diameter'
        (fun i : Fin L.length => blockLabel g (L.get i).1) i' j'

theorem regular_jet_bound {U : Set (K → ℝ)} {A r : ℝ}
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (hreg : RegularJetBounds D V E A r)
    (J : List K) (C : List (EuclidCoord g.X d)) (h : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 8) (z : Z) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    |euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z| ≤
      A * siteWeight r z (jetAnchor J C h) * Real.exp (-r * euclidDiameter (jetBlocks J C)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let L := mixedLabels J C
  have hl := (RegularSizeEstimate.mixed_basis_labels J C).1
  let i₀ : Fin L.length := ⟨0, hl ▸ h⟩
  dsimp only
  rw [RegularFamily.mixed_identity D V E none hf.1 hV hf.2.1,
    ← mixed_block_diameter J C]
  have hanchor : blockLabel g (L.get i₀).1 = jetAnchor J C h := by
    have he : L.map (fun a => blockLabel g a.1) = jetBlocks J C := by
      simpa only [jetBlocks, List.map_map] using
        (RegularSizeEstimate.mixed_basis_labels J C).2.2
    unfold jetAnchor
    simp only [← he, List.get_eq_getElem, List.getElem_map, i₀]
  rw [← hanchor]
  exact hreg z L.length (hl ▸ h) (hl ▸ hk) _ _
    (RegularSizeEstimate.mixed_basis_labels J C).2.1 i₀ rfl

theorem wall_jet_bound (F : Families D V E N γ)
    {p : ℝ≥0} {A c r : ℝ} (hw : WallJetBounds D V E N p A c r)
    (J : List K) (C : List (EuclidCoord g.X d)) (h : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 8) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let f := euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V) -
      euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
    MemLp f (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) p f ≤
        A * Real.exp (-c * D.b - r * euclidDiameter (jetBlocks J C)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  dsimp only
  let f := euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V) -
    euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
  change MemLp f _ _ ∧ euclidLp _ _ f ≤ _
  let L := mixedLabels J C
  obtain ⟨hl, hv, _⟩ := RegularSizeEstimate.mixed_basis_labels J C
  let I (i : Fin L.length) := (L.get i).1
  let v (i : Fin L.length) := (L.get i).2
  have heq : f = fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v := by
    funext z
    change euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V) z -
      euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z = _
    rw [RegularFamily.mixed_identity D V E (some N) F.modified.1.1
        (F.base_mem (some N)) F.modified.1.2.1,
      RegularFamily.mixed_identity D V E none F.regular.1.1 (F.base_mem none) F.regular.1.2.1]
    exact conditionalJet_modified_sub F z I v
  rw [heq, ← mixed_block_diameter J C]
  exact hw L.length (hl ▸ h) (hl ▸ hk) I v hv

end

end SigmaModel.RegularWallFreeEnergy


