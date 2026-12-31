module

public import SigmaModel.Proofs.Hist.JetLocalisation.ShortGeometry
public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionSplit

/-! Separation of the two short history domains in `HistoryJetLocalisation`, P2:L2278–2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem shortSites_disjoint {M : ℝ} {s : ℕ} (hs : 1 ≤ s) {A D : Finset (Site R R)}
    (hsep : 10 * s ≤ setDistance A D) (hM : SizeBound d M)
    {g h : d.Word} (hg : g.IsHistory d.cap) (hh : h.IsHistory d.cap)
    (hgs : g ∈ shortHistory d M s) (hhs : h ∈ shortHistory d M s)
    (hgA : (g.sites ∩ Compact.neighbourhood A s).Nonempty)
    (hhD : (h.sites ∩ Compact.neighbourhood D s).Nonempty) :
    Disjoint g.sites h.sites := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, hd₁⟩ := (Finset.mem_filter.mp (sites_near hM hg hgs hgA hx)).2
  obtain ⟨b, hb, hd₂⟩ := (Finset.mem_filter.mp (sites_near hM hh hhs hhD hy)).2
  have hab := hsep.trans (HistLog.setDistance_le ha hb)
  have hdist := CompactLocalCentres.siteDist_triangle a x b
  rw [SquareTorus.siteDist_comm a x] at hdist
  omega

omit [DecidableEq X] [DecidableEq Y] in
theorem compatible_of_sites_disjoint {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) {g h : d.Word} (hs : Disjoint g.sites h.sites) :
    g.compatible h := by
  rw [Word.compatible, Finset.disjoint_left]
  intro j hg hh
  obtain ⟨x, hx⟩ := (hp.moving j).1
  have hx' := (hp.locality j).1 hx
  exact Finset.disjoint_left.mp hs (Finset.mem_biUnion.mpr ⟨j, hg, hx'⟩)
    (Finset.mem_biUnion.mpr ⟨j, hh, hx'⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem shortHistory_cannot_meet_both {M : ℝ} {s : ℕ} (hs : 1 ≤ s)
    {A D : Finset (Site R R)} (hsep : 10 * s ≤ setDistance A D) (hM : SizeBound d M)
    {g : d.Word} (hg : g.IsHistory d.cap) (hgs : g ∈ shortHistory d M s)
    (hgA : (g.sites ∩ Compact.neighbourhood A s).Nonempty) :
    ¬ (g.sites ∩ Compact.neighbourhood D s).Nonempty := by
  intro hgD
  have hd := shortSites_disjoint hs hsep hM hg hg hgs hgs hgA hgD
  obtain ⟨x, hx⟩ := hgA
  exact Finset.disjoint_left.mp hd
    (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem separation_crossing_diameter {m : ℕ} {I : Fin m → X ⊕ Y}
    {A D K : Finset (Fin m)} {s : ℕ} (hsep : 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D))
    (hA : (K ∩ A).Nonempty) (hD : (K ∩ D).Nonempty) :
    10 * s ≤ diameter (d.blockOf ∘ I ∘ K.orderEmbOfFin rfl) := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hD
  obtain ⟨a, ha⟩ := Finset.mem_inter.mp hi
  obtain ⟨b, hb⟩ := Finset.mem_inter.mp hj
  have hia : i ∈ Set.range (K.orderEmbOfFin rfl) := by simpa only [Finset.range_orderEmbOfFin]
  have hjb : j ∈ Set.range (K.orderEmbOfFin rfl) := by simpa only [Finset.range_orderEmbOfFin]
  obtain ⟨i', rfl⟩ := hia
  obtain ⟨j', rfl⟩ := hjb
  exact (hsep.trans (HistLog.setDistance_le (Finset.mem_image_of_mem _ ha)
    (Finset.mem_image_of_mem _ hb))).trans
      (CompactLocalCentres.siteDist_le_diameter (d.blockOf ∘ I ∘ K.orderEmbOfFin rfl) i' j')

end SigmaModel.HistoryJetLocalisation

