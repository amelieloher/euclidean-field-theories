module

public import SigmaModel.Proofs.Exp.TorusWeights.Incoming
public import SigmaModel.Proofs.Exp.TorusWeights.WalkRegion
public import SigmaModel.Proofs.Exp.TorusWeights.PathLift

/-! Equality of inherited smooth exponents on the common lift (L1467, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

noncomputable local instance decEqIncomingSmooth : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image (projLabel X.T X.T'))
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

theorem RegionLift.tip_eq (e : EdgeOf Lattice) :
    X.T.tip (X.T.projEdge e) = X.T.proj (Y.T.tip e) := by
  rw [h.folded.plane.1]
  simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]

theorem RegionLift.graph_sites_image (E : Finset (EdgeOf Lattice)) :
    X.T.sites (E.image X.T.projEdge) = (Y.T.sites E).image X.T.proj := by
  ext x
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨e, he, rfl⟩, hx⟩ | ⟨_, ⟨e, he, rfl⟩, hx⟩)
    · exact ⟨e.1, Or.inl ⟨e, he, rfl⟩, hx⟩
    · exact ⟨Y.T.tip e, Or.inr ⟨e, he, rfl⟩, (h.tip_eq e).symm.trans hx⟩
  · rintro ⟨z, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩, hx⟩
    · exact Or.inl ⟨X.T.projEdge e, ⟨e, he, rfl⟩, hx⟩
    · exact Or.inr ⟨X.T.projEdge e, ⟨e, he, rfl⟩, (h.tip_eq e).trans hx⟩

omit h in
theorem graph_sites_sub {B : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    (hE : E ⊆ Y.edges B) : Y.T.sites E ⊆ Y.sites B := by
  intro x hx
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · have he' := hE he
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at he'
    exact he'.1
  · have he' := hE he
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at he'
    exact he'.2

theorem RegionLift.edges_inj :
    Set.InjOn X.T.projEdge (Y.edges P : Set (EdgeOf Lattice)) := by
  intro e he f hf heq
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, and_true] at he hf
  exact Prod.ext (h.fine_inj he.1 hf.1 (congrArg Prod.fst heq))
    (congrArg (fun b : EdgeOf G => b.2) heq)

theorem RegionLift.sub_edges_image (B : Finset Lattice) (hB : B ⊆ P) :
    (Y.edges B).image X.T.projEdge = X.edges (B.image X.T'.proj) := by
  have hp : CommonPatch X.g X.T X.T' B w :=
    ⟨h.patch.grid, h.patch.coarse, by
      obtain ⟨c, hc⟩ := h.patch.small
      exact ⟨c, fun z hz => hc z (hB hz)⟩, h.patch.long, h.patch.positive⟩
  change (Y.T.bondsIn (sitesOf Y.g Y.T Y.T' B)).image X.T.projEdge = _
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
  exact hp.edges_image

omit h in
theorem edges_mono {B D : Finset Lattice} (hB : B ⊆ D) : Y.edges B ⊆ Y.edges D := by
  intro e he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at he ⊢
  exact ⟨sites_mono Y hB he.1, sites_mono Y hB he.2⟩

variable (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    (hq : SpinAgreement (X := X) (Y := Y) (C := C) q q')

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include hq

/-- A smooth input term with a small fine key transports, including the keys on which
regularity forces both sides to be zero. -/
theorem RegionLift.smoothValue_eq {r : ℕ} {δ : ℝ}
    (hF : Y.F.IsRegular Y.T r Y.M Y.u 32 δ)
    (hF' : X.F.IsRegular X.T r X.M X.u 32 δ)
    {x : Lattice} (hx : x ∈ Y.sites P)
    {Q : Finset Lattice} (hQ : Q ⊆ Y.sites P) (hsQ : IsSmallSet (X.g.side * w₀) Q)
    {E : Finset (EdgeOf Lattice)} (hE : E ⊆ Y.edges P) :
    X.F (X.T.proj x) (Q.image X.T.proj) (E.image X.T.projEdge) q' = Y.F x Q E q := by
  by_cases hv : x ∈ Q ∧ Y.T.sites E ⊆ Q
  · have hE' := hv.2
    rw [h.folded.plane.1] at hE'
    have he := (h.folded.agrees Q E hsQ hE' q').1 x hv.1
    change X.F _ _ _ q' = Y.F x Q E (fun x => q' (X.T.proj x)) at he
    rw [he]
    apply hF.isLocal
    intro z hz
    exact hq.sites z (hQ (hv.2 hz))
  · have hzero : Y.F x Q E q = 0 := by
      by_contra hn
      have hsupp := hF.supp x Q E (fun he => hn (congrFun he q))
      exact hv ⟨hsupp.2.1 hsupp.1, hsupp.2.1⟩
    have hzero' : X.F (X.T.proj x) (Q.image X.T.proj) (E.image X.T.projEdge) q' = 0 := by
      by_contra hn
      have hsupp := hF'.supp (X.T.proj x) (Q.image X.T.proj) (E.image X.T.projEdge)
        (fun he => hn (congrFun he q'))
      have hxQ := hsupp.2.1 hsupp.1
      apply hv
      constructor
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxQ
        rwa [h.fine_inj (hQ hy) hx he] at hy
      · intro z hz
        have hproj := hsupp.2.1 (h.graph_sites_image E ▸ Finset.mem_image_of_mem _ hz :
          X.T.proj z ∈ X.T.sites (E.image X.T.projEdge))
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hproj
        rwa [h.fine_inj (hQ hy) (graph_sites_sub hE hz) he] at hy
    rw [hzero, hzero']

/-- The entire inherited smooth exponent transports by reindexing its fine keys and graphs. -/
theorem RegionLift.smoothExp_eq {r : ℕ} {δ : ℝ}
    (hF : Y.F.IsRegular Y.T r Y.M Y.u 32 δ)
    (hF' : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side)
    {o : Lattice} {B : Finset Lattice} {i : Fin 3} (hl : StepLabel.term .smooth o B i ∈ C) :
    X.smoothExp s' (X.T'.proj o) (B.image X.T'.proj) = Y.smoothExp s o B := by
  have ho : o ∈ P := place_sub hl (by simp [StepOn.place])
  have hB : B ⊆ P := fun _ hz => place_sub hl (by simp [StepOn.place, hz])
  have hos : ({o} : Finset Lattice) ⊆ P := Finset.singleton_subset_iff.mpr ho
  have hxS := h.sub_sites_image {o} hos
  rw [Finset.image_singleton] at hxS
  unfold StepOn.smoothExp
  rw [← hxS, Finset.sum_image]
  · congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hxP := sites_mono Y hos hx
    simp only [Finset.sum_filter]
    rw [← h.sub_sites_image B hB, Finset.powerset_image, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro Q hQ
      have hQS := Finset.mem_powerset.mp hQ
      have hQP := hQS.trans (sites_mono Y hB)
      have hBlock : blocksOf Y.g Y.T Y.T' Q ⊆ P := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact h.in_parent (hQP ha)
      have hKey : blocksOf X.g X.T X.T' (Q.image X.T.proj) = B.image X.T'.proj ↔
          blocksOf Y.g Y.T Y.T' Q = B := by
        rw [h.blocks_image]
        exact ⟨TorusGeometry.image_inj h.patch.coarse_inj hBlock hB,
          congrArg (Finset.image X.T'.proj)⟩
      by_cases hk : blocksOf Y.g Y.T Y.T' Q = B
      · rw [ite_eq_left (hKey.mpr hk), ite_eq_left hk]
        rw [← h.sub_edges_image B hB, Finset.powerset_image, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro E hE
          have hEP := (Finset.mem_powerset.mp hE).trans (edges_mono hB)
          have hsQ : IsSmallSet (X.g.side * w₀) Q := by
            apply h.small_fine hs hside hl Q
            intro a ha
            have hm : Y.T.blockOf Y.g Y.T' a ∈ B := by
              rw [← hk]
              exact Finset.mem_image_of_mem _ ha
            rw [h.folded.plane.1, h.folded.plane.2, h.geometry.grid_eq] at hm
            exact Finset.mem_insert_of_mem hm
          rw [h.graphMask_eq V q q' hq E hEP,
            h.smoothValue_eq q q' hq hF hF' hxP hQP hsQ hEP]
        · intro E hE D hD he
          exact TorusGeometry.image_inj h.edges_inj
            ((Finset.mem_powerset.mp hE).trans (edges_mono hB))
            ((Finset.mem_powerset.mp hD).trans (edges_mono hB)) he
      · rw [ite_eq_right (mt hKey.mp hk), ite_eq_right hk]
    · intro Q hQ R hR he
      exact TorusGeometry.image_inj h.fine_inj
        ((Finset.mem_powerset.mp hQ).trans (sites_mono Y hB))
        ((Finset.mem_powerset.mp hR).trans (sites_mono Y hB)) he
  · intro a ha b hb he
    exact h.fine_inj (sites_mono Y hos ha) (sites_mono Y hos hb) he

end SigmaModel.TorusWeightsProof
