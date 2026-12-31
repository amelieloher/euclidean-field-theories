module

public import SigmaModel.Proofs.Step.InitialHalf.Transport
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# InitialDensityHalf: agreement of small supports

L1048–L1055 and L1093. On a small support all relevant lifts of the
neighbourhood and mask witnesses are unique.
-/

public section

namespace SigmaModel.InitialHalf

open ObsLoads Bg.Polymer
open scoped Classical

noncomputable local instance agreementDecEq : DecidableEq Lattice := Classical.decEq _

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem small_diam {w : ℝ} {P : Finset Lattice} (hP : IsSmallSet w P)
    {a b : Lattice} (ha : a ∈ P) (hb : b ∈ P) : euclNorm (a - b) ≤ w / 2 := by
  obtain ⟨c, hc⟩ := hP
  have h := euclNorm_add_le (a - c) (c - b)
  rw [show a - c + (c - b) = a - b by abel,
    show c - b = -(b - c) by abel, euclNorm_neg] at h
  linarith [hc a ha, hc b hb]

private theorem near_unique {w : ℝ} {M : ℕ} {P : Finset Lattice}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P)
    {x y z : Lattice} (hx : x ∈ P) (hy : y ∈ P)
    (hp : T.proj z = T.proj y) (hd : stepNorm (z - x) ≤ M) : z = y := by
  by_contra hn
  have hh := hT (z - y) (sub_ne_zero.mpr hn) (by rw [map_sub, hp, sub_self])
  have h := euclNorm_add_le (z - x) (x - y)
  rw [show z - x + (x - y) = z - y by abel] at h
  have hd' : euclNorm (z - x) ≤ M :=
    (euclNorm_le_stepNorm _).trans (by exact_mod_cast hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith [small_diam hP hx hy]

private theorem small_inj {w : ℝ} {M : ℕ} {P : Finset Lattice}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P) :
    Set.InjOn T.proj (P : Set Lattice) := by
  intro x hx y hy h
  exact near_unique T hw hM hT hP hx hy h (by simp [stepNorm_zero])

private theorem plane_graphDist (x y : Lattice) :
    Periods.plane.graphDist x y = stepNorm (y - x) := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness Periods.plane x y
  change z = y - x at hz
  rw [← hn, hz]

private theorem tip_proj (e : EdgeOf Lattice) :
    T.proj (Periods.plane.tip e) = T.tip (T.projEdge e) := by
  simp [Periods.tip, Periods.step, Periods.projEdge, Periods.plane]

private theorem diff_proj {n : ℕ} (q : Config G n) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun x => q (T.proj x)) e = T.diff q (T.projEdge e) := by
  simp only [Periods.diff, tip_proj]
  rfl

private theorem ball_proj (r : ℕ) (x : Lattice) :
    (ball Periods.plane r x).image T.proj = ball T r (T.proj x) := by
  unfold ball
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z _
  change T.proj (x + z) = T.proj x + T.proj z
  rw [map_add]

private theorem neighbourhood_proj (r : ℕ) (e : EdgeOf Lattice) :
    (neighbourhood Periods.plane r e).image T.proj = neighbourhood T r (T.projEdge e) := by
  simp only [neighbourhood, Finset.image_union, ball_proj, tip_proj, Periods.projEdge]

private theorem support_proj (M : ℕ) (J : Finset (EdgeOf Lattice)) :
    (support Periods.plane M J).image T.proj = support T M (J.image T.projEdge) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨T.projEdge e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [← neighbourhood_proj]
    exact Finset.mem_image.mpr ⟨x, hxe, rfl⟩
  · intro hy
    obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rw [← neighbourhood_proj] at hye
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hye
    exact Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨e', he', hx⟩, rfl⟩

private theorem projEdge_inj {P : Finset Lattice} {J : Finset (EdgeOf Lattice)}
    (hP : Set.InjOn T.proj (P : Set Lattice)) (hJ : J ⊆ insideEdges Periods.plane P) :
    Set.InjOn T.projEdge (J : Set (EdgeOf Lattice)) := by
  intro e he f hf h
  exact Prod.ext (hP ((mem_insideEdges _).mp (hJ he)).1
    ((mem_insideEdges _).mp (hJ hf)).1 (congrArg Prod.fst h)) (congrArg (fun e : EdgeOf G => e.2) h)

private theorem inside_proj {M : ℕ} {w : ℝ} {P : Finset Lattice}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P) :
    insideEdges T (P.image T.proj) = (insideEdges Periods.plane P).image T.projEdge := by
  ext e
  constructor
  · intro he
    obtain ⟨hb, ht⟩ := (mem_insideEdges T).mp he
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp ht
    let f : EdgeOf Lattice := (x, e.2)
    have hf : T.projEdge f = e := Prod.ext hx' rfl
    have htip : Periods.plane.tip f = y := by
      apply near_unique T hw hM hT hP hx hy
      · rw [tip_proj, hf, hy']
      · have h : Periods.plane.tip f - x = unitStep e.2 := by
          simp [f, Periods.tip, Periods.step, Periods.plane]
        rw [h, stepNorm_unit]
        exact hM
    exact Finset.mem_image.mpr ⟨f, (mem_insideEdges _).mpr ⟨hx, htip.symm ▸ hy⟩, hf⟩
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hb, ht⟩ := (mem_insideEdges _).mp hf
    exact (mem_insideEdges T).mpr ⟨Finset.mem_image.mpr ⟨f.1, hb, rfl⟩,
      Finset.mem_image.mpr ⟨Periods.plane.tip f, ht, tip_proj T f⟩⟩

private theorem support_eq {M : ℕ} {w : ℝ} {P : Finset Lattice}
    {J : Finset (EdgeOf Lattice)}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P)
    (hJ : J ⊆ insideEdges Periods.plane P)
    (he : P.image T.proj = support T M (J.image T.projEdge)) :
    P = support Periods.plane M J := by
  rw [← support_proj] at he
  have hsub : support Periods.plane M J ⊆ P := by
    intro z hz
    have hproj : T.proj z ∈ P.image T.proj := he ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp hproj
    obtain ⟨e, he', hze⟩ := Finset.mem_biUnion.mp hz
    have hx := (mem_insideEdges _).mp (hJ he')
    have hd := neighbourhood_dist Periods.plane hze
    rw [plane_graphDist] at hd
    have hzy := near_unique T hw hM hT hP hx.1 hy hy'.symm (by omega : stepNorm (z - e.1) ≤ M)
    exact hzy.symm ▸ hy
  refine Finset.Subset.antisymm ?_ hsub
  intro x hx
  have hx' : T.proj x ∈ (support Periods.plane M J).image T.proj :=
    he ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp hx'
  have hyx := small_inj T hw hM hT hP (hsub hy) hx hy'
  exact hyx ▸ hy

private theorem label_proj {M : ℕ} {w : ℝ} {P : Finset Lattice}
    {J : Finset (EdgeOf Lattice)}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P)
    (hJ : J ⊆ insideEdges Periods.plane P) :
    label Periods.plane M P J ↔ label T M (P.image T.proj) (J.image T.projEdge) := by
  have hEq : P = support Periods.plane M J ↔
      P.image T.proj = support T M (J.image T.projEdge) := by
    constructor
    · intro h
      rw [h, support_proj]
    · exact support_eq T hw hM hT hP hJ
  by_cases h : P = support Periods.plane M J
  · have himage := hEq.mp h
    have hi := small_inj T hw hM hT hP
    have he := projEdge_inj T hi hJ
    have hc : connected (neighbourhood Periods.plane (M - 1)) J ↔
        connected (neighbourhood T (M - 1)) (J.image T.projEdge) := by
      apply connected_transport T.projEdge J _ _ he
      intro a ha b hb
      rw [← neighbourhood_proj, ← neighbourhood_proj]
      exact disjoint_image_iff T.proj hi
        (h ▸ Finset.subset_biUnion_of_mem (neighbourhood Periods.plane (M - 1)) ha)
        (h ▸ Finset.subset_biUnion_of_mem (neighbourhood Periods.plane (M - 1)) hb)
    exact ⟨fun hl => ⟨himage, hc.mp hl.2⟩, fun hl => ⟨h, hc.mpr hl.2⟩⟩
  · have nh : ¬ P.image T.proj = support T M (J.image T.projEdge) := fun hp => h (hEq.mpr hp)
    simp only [label, h, nh, false_and]

private theorem hit_proj {M : ℕ} {w : ℝ} {P : Finset Lattice} {n : ℕ}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w) (hP : IsSmallSet w P)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (hm : R * Real.log (2/u) + 3 ≤ (M : ℝ))
    (q : Config G n) {e f : EdgeOf Lattice} (he : e.1 ∈ P) (hf : f.1 ∈ P) :
    hit Periods.plane R u (fun x => q (T.proj x)) e f ↔
      hit T R u q (T.projEdge e) (T.projEdge f) := by
  unfold hit
  constructor
  · rintro ⟨z, hz, hh⟩
    change z = f.1 - e.1 at hz
    refine ⟨z, ?_, ?_⟩
    · rw [hz, map_sub]
      rfl
    · change u * Real.exp (midDist e.2 f.2 z / R) < ‖T.diff q (T.projEdge f)‖
      rw [diff_proj T] at hh
      exact hh
  · rintro ⟨z, hz, hh⟩
    have hd := hit_dist T hR hu hh
    have hz' : e.1 + z = f.1 := by
      apply near_unique T hw hM hT hP he hf
      · change T.proj z = T.proj f.1 - T.proj e.1 at hz
        rw [map_add, hz]
        abel
      · rw [show e.1 + z - e.1 = z by abel]
        exact_mod_cast (show (stepNorm z : ℝ) ≤ M by linarith)
    refine ⟨z, ?_, ?_⟩
    · change z = f.1 - e.1
      rw [← hz']
      abel
    · rw [diff_proj T]
      exact hh

theorem weight_agrees {M : ℕ} {w : ℝ} {n : ℕ}
    (hw : 20 * (M : ℝ) ≤ w) (hM : 1 ≤ M) (hT : T.Long w)
    (S : StepGeometry) (u β : ℝ) (hR : 0 < S.rStar) (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ))
    (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) (hP : IsSmallSet w P)
    (hJ : Periods.plane.sites J ⊆ P) (q : Config G n) :
    weight T S M u β (P.image T.proj) (J.image T.projEdge) q =
      weight Periods.plane S M u β P J (fun x => q (T.proj x)) := by
  have hj : J ⊆ insideEdges Periods.plane P := by
    intro e he
    exact (mem_insideEdges _).mpr ⟨hJ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)), hJ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨e, he, rfl⟩))⟩
  refine transport_weight Periods.plane T S M u β T.proj T.projEdge P J _ q
    (label_proj T hw hM hT hP hj)
    (projEdge_inj T (small_inj T hw hM hT hP) (fun _ h => h))
    (inside_proj T hw hM hT hP) (fun e _ => congrArg norm (diff_proj T q e)) ?_
  intro e he f hf
  exact hit_proj T hw hM hT hP hR hu hm q ((mem_insideEdges _).mp he).1
    ((mem_insideEdges _).mp (hj hf)).1

end SigmaModel.InitialHalf

