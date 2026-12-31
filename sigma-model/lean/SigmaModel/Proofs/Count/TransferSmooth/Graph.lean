module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Loc.Score.PolySites
public import SigmaModel.Defs.Step.Restore

/-! # Geometry of restored polynomial and energy keys (L7005–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

open LocSiteSums

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {e v : Amb n}

/-- Read all sites of a polynomial term inside its restored graph. -/
theorem restoration_graph_reads (R : Restoration 𝕜 n) (Y : Lattice)
    {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    let E := R.graph Y r
    Y ∈ Periods.plane.sites E ∧
    (∀ i : Fin 2, Y + unitStep i ∈ Periods.plane.sites E ∧
      Y - unitStep i ∈ Periods.plane.sites E) ∧
    ∀ g ∈ R.sym, ∀ i : Fin k,
      Y + toLattice (sqMap g (r i).1) ∈ Periods.plane.sites E ∧
      Y + toLattice (sqMap g (r i).2) ∈ Periods.plane.sites E := by
  intro E
  let o := toPlane Y
  let P := polyGraphOn R.sym r o
  have hmap {a : Site 0 0} (ha : a ∈ bondSites P) :
      toLattice a ∈ Periods.plane.sites E := LocScore.polyGraphSites_map a P ha
  refine ⟨?_, ?_, ?_⟩
  · simpa [o, toLattice_toPlane] using hmap (LocScore.polyAnchor_mem R.sym r o)
  · intro i
    obtain ⟨hp, hm⟩ := LocScore.polyUnit_mem R.sym r o i
    exact ⟨by simpa [o, toLattice_add, toLattice_step, toLattice_toPlane] using hmap hp,
      by
        have he : toLattice (-step 0 0 i) = -unitStep i := by
          fin_cases i <;> ext j <;> fin_cases j <;> decide
        simpa [o, sub_eq_add_neg, toLattice_add, toLattice_toPlane, he] using hmap hm⟩
  · intro g hg i
    obtain ⟨hp, hm⟩ := LocScore.polyOffsets_mem R.sym r o hg i
    exact ⟨by simpa [o, toLattice_add, toLattice_toPlane] using hmap hp,
      by simpa [o, toLattice_add, toLattice_toPlane] using hmap hm⟩

/-- The fibre of a restored polynomial graph is finite, with a bound depending on its size.
The endpoint argument follows Step/RestoreBounds/Polynomial.lean in this repository. -/
theorem finite_graph_displacements (R : Restoration 𝕜 n)
    (hs : (false, false, false) ∈ R.sym) (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (k : ℕ) :
    ∃ S : Finset (Fin k → Site 0 0 × Site 0 0),
      (∀ d, R.graph Y d = E → d ∈ S) ∧
      S.card ≤ ((Periods.plane.sites E).card ^ 2) ^ k := by
  classical
  let U := (Periods.plane.sites E).image (fun x => toPlane (x - Y))
  let S : Finset (Fin k → Site 0 0 × Site 0 0) :=
    Finset.univ.image (fun f : Fin k → U × U => fun i => ((f i).1.val, (f i).2.val))
  refine ⟨S, ?_, ?_⟩
  · intro d hd
    have hm (i : Fin k) : (d i).1 ∈ U ∧ (d i).2 ∈ U := by
      have h := (restoration_graph_reads R Y d).2.2 _ hs i
      rw [hd] at h
      refine ⟨Finset.mem_image.mpr ⟨_, h.1, ?_⟩, Finset.mem_image.mpr ⟨_, h.2, ?_⟩⟩ <;>
        simp only [sqMap, Bool.false_eq_true, ite_false, add_sub_cancel_left] <;>
        cases d i <;> rfl
    refine Finset.mem_image.mpr ⟨fun i => (⟨(d i).1, (hm i).1⟩, ⟨(d i).2, (hm i).2⟩),
      Finset.mem_univ _, by funext i; exact Prod.ext rfl rfl⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin]
    have hU : U.card ≤ (Periods.plane.sites E).card := Finset.card_image_le
    rw [pow_two]
    gcongr

end SigmaModel.CountTransfer

