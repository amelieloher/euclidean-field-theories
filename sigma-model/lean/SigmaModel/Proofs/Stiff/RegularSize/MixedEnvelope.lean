module

public import SigmaModel.Proofs.Stiff.RegularSize.GraphResponse
public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Statements.Stiff.Taylor
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
import SigmaModel.Proofs.Euclid.TreeSums.Geometry

/-! # Scalar component envelopes for RegularSizeEstimate (P2:L2641–2652) -/

public section

namespace SigmaModel.RegularSizeEstimate

open MeasureTheory Compact Stiff RegularJetEstimate
open scoped ENNReal NNReal

/-- The labelled diameter is independent of which list enumerates the labels. -/
theorem diameter_of_list {R : ℕ} (S : List (Site R R)) :
    let _ := CompactMinimumTools.siteMetric R
    euclidDiameter S = (diameter (fun i : Fin S.length => S.get i) : ℝ) := by
  let _ := CompactMinimumTools.siteMetric R
  apply le_antisymm
  · refine EuclidTreeSums.diameter_le _ _ (Nat.cast_nonneg _) fun x hx y hy => ?_
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    obtain ⟨j, rfl⟩ := List.get_of_mem hy
    change (siteDist (S.get i) (S.get j) : ℝ) ≤ _
    exact_mod_cast siteDist_le_diameter' (fun i : Fin S.length => S.get i) i j
  · rw [← Nat.le_floor_iff (EuclidTreeSums.diameter_nonneg _)]
    refine ciSup_le' fun i => ciSup_le' fun j => (Nat.le_floor_iff
      (EuclidTreeSums.diameter_nonneg _)).mpr ?_
    exact EuclidTreeSums.dist_le_diameter (S.get_mem i) (S.get_mem j)

/-- Equality of the diameter for lists with the same elements. -/
theorem euclidDiameter_eq_of_mem {S : Type} [PseudoMetricSpace S] (A B : List S)
    (h : ∀ x, x ∈ A ↔ x ∈ B) : euclidDiameter A = euclidDiameter B := by
  have hle (A B : List S) (hs : ∀ x ∈ A, x ∈ B) : euclidDiameter A ≤ euclidDiameter B :=
    EuclidTreeSums.diameter_le _ _ (EuclidTreeSums.diameter_nonneg _)
      fun x hx y hy => EuclidTreeSums.dist_le_diameter (hs x hx) (hs y hy)
  exact le_antisymm (hle A B fun x => (h x).1) (hle B A fun x => (h x).2)

/-- Coarse labels and basis vectors for the mixed derivatives in the response. -/
theorem mixed_basis_labels {g : Grid} {d : ℕ} (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) :
    let B := mixedLabels J C
    (B.length = J.length + C.length) ∧
    (∀ i : Fin B.length, ‖(B.get i).2.1‖ ≤ 1 ∧ ‖(B.get i).2.2‖ ≤ 1) ∧
    ((B.map fun z => blockLabel g z.1) = J.map Prod.fst ++ (C.map Prod.fst).map g.index) := by
  dsimp only
  refine ⟨by simp [mixedLabels], ?_, by simp [mixedLabels, List.map_map, Function.comp_def,
    blockLabel]⟩
  intro i
  have hi := List.get_mem (mixedLabels J C) i
  change _ ∈ J.map _ ++ C.map _ at hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hi
    rw [← h]
    simp
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hi
    rw [← h]
    simp

/-- Form the response-tree envelope from bounds on the labelled mixed jets of a family. -/
theorem euclidJetBound_of_conditionalJet {g : Grid} {d m : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (N : Option ℕ)
    (p : ℝ≥0) (η : ℝ) (sizes : ℕ → ℕ → ℝ) (hs : ∀ j k, 0 ≤ sizes j k)
    (hjet : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) z,
      euclidJet (D.ambientFamily V E N) J C (fieldCoord V) z =
        conditionalJet (D.family V E N) V z
          (fun i : Fin (mixedLabels J C).length => ((mixedLabels J C).get i).1)
          (fun i => ((mixedLabels J C).get i).2))
    (hconditional : ∀ k, 1 ≤ k → k ≤ m → ∀ (I : Fin k → g.X ⊕ g.Y)
      (v : Fin k → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      let μ := euclidLaw D.b (D.ambientFamily V E N (fieldCoord V))
      let f := fun z => conditionalJet (D.family V E N) V z I v
      let j := (Finset.univ.filter fun i => (I i).isRight).card
      MemLp f (p : ℝ≥0∞) μ ∧
        euclidLp μ p f ≤ sizes j (k-j) * Real.exp (-η * diameter (blockLabel g ∘ I))) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let F := fun (J : List (g.Y × Fin (d+1))) (C : List g.X) =>
      sizes J.length C.length * Real.exp (-η * euclidDiameter (J.map Prod.fst ++ C.map g.index))
    EuclidJetBound D.b (D.ambientFamily V E N) (fieldCoord V) m p F := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  intro _ F
  refine ⟨fun J C => mul_nonneg (hs _ _) (Real.exp_nonneg _), ?_, ?_⟩
  · intro J J' C C' hJ hC
    dsimp only [F]
    rw [hJ.length_eq, hC.length_eq]
    congr 3
    apply euclidDiameter_eq_of_mem
    exact fun x => ((hJ.map Prod.fst).append (hC.map g.index)).mem_iff
  intro J C h1 h2
  let B := mixedLabels J C
  let I (i : Fin B.length) := (B.get i).1
  let v (i : Fin B.length) := (B.get i).2
  obtain ⟨hlen, hu, hlab⟩ := mixed_basis_labels J C
  have hbnd := hconditional B.length (hlen ▸ h1) (hlen ▸ h2) I v hu
  have hcount : (Finset.univ.filter fun i : Fin B.length => (I i).isRight).card =
      J.length := by
    classical
    have he : (List.ofFn (id : Fin B.length → Fin B.length)).toFinset = Finset.univ := by
      ext i
      simp
    have hn := List.nodup_ofFn.mpr (Function.injective_id : Function.Injective
      (fun i : Fin B.length => i))
    calc
      _ = (List.ofFn (id : Fin B.length → Fin B.length)).countP (fun i => (I i).isRight) := by
        have h := List.Nodup.card_eq_countP (P := fun i => (I i).isRight = true) hn
        simpa only [he, Bool.decide_coe] using h
      _ = B.countP (fun a => a.1.isRight) := by
        have h := @List.countP_map (p := fun a => a.1.isRight) (f := B.get)
          (l := List.ofFn (id : Fin B.length → Fin B.length))
        simpa [I, List.map_ofFn, List.ofFn_get, Function.comp_def] using h.symm
      _ = _ := by
        simp [B, mixedLabels, List.countP_append, List.countP_map, Function.comp_def]
  have hdiam :
      (diameter (blockLabel g ∘ I) : ℝ) =
        euclidDiameter (J.map Prod.fst ++ (C.map Prod.fst).map g.index) := by
    rw [← hlab, diameter_of_list]
    congr 1
    apply le_antisymm
    · refine ciSup_le' fun i => ciSup_le' fun j => ?_
      let i' : Fin (B.map fun z => blockLabel g z.1).length := ⟨i, by simp⟩
      let j' : Fin (B.map fun z => blockLabel g z.1).length := ⟨j, by simp⟩
      simpa only [List.get_eq_getElem, List.getElem_map, Function.comp_apply, I, i', j'] using
        siteDist_le_diameter' (fun i => (B.map fun z => blockLabel g z.1).get i) i' j'
    · refine ciSup_le' fun i => ciSup_le' fun j => ?_
      let i' : Fin B.length := ⟨i, by simpa using i.isLt⟩
      let j' : Fin B.length := ⟨j, by simpa using j.isLt⟩
      simpa only [List.get_eq_getElem, List.getElem_map, Function.comp_apply, I, i', j'] using
        siteDist_le_diameter' (blockLabel g ∘ I) i' j'
  have hlen' : B.length = J.length + C.length := hlen
  simp only [hcount, hlen', Nat.add_sub_cancel_left, hdiam] at hbnd
  rw [show euclidJet (D.ambientFamily V E N) J C (fieldCoord V) =
      (fun z => conditionalJet (D.family V E N) V z I v) from funext (hjet J C)]
  simpa only [F, List.length_map] using hbnd

end SigmaModel.RegularSizeEstimate
