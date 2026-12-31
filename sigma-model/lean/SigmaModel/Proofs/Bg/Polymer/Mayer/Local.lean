module

public import SigmaModel.Statements.Bg.Polymer.MayerUrsell
public import SigmaModel.Statements.Bg.Polymer.TreeJoining

/-!
# MayerLocal

The absolute site bound in Paper 1, L1703–L1710 and L1721–L1738.

-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg

open Polymer

namespace Mayer

theorem ursell_disconnected {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h : ¬ G.Connected) :
    ursell G = 0 := by
  unfold ursell
  rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro E hE hc
  refine h ⟨fun x y => ?_⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hc x y)
  have := Finset.mem_powerset.mp hE hab
  simpa [SimpleGraph.mem_edgeFinset] using this

end Mayer

/-- A connected Ursell coefficient is bounded in norm by its tree count. -/
theorem Mayer.norm_ursell_le.{u} (tree : UrsellTree.Stmt.{u}) {V : Type u} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    ‖(ursell G : ℂ)‖ ≤ (spanningTreeCount G : ℝ) := by
  have h : (ursell G).natAbs ≤ spanningTreeCount G := tree G
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr h

/-- The local absolute Mayer bound from the pointwise and summed tree bounds. -/
theorem MayerLocal.proof_of.{u, v} (tree : UrsellTree.Stmt.{0}) (joining : TreeJoining.Stmt.{u}) :
    MayerLocal.Stmt.{u, v} := by
  intro P B supp κ a m g A _ hKP hm _ hA b input output hs
  have h := (joining (fun p q => Disjoint (supp p) (supp q)) κ a
    (fun p q => disjoint_comm) hKP (fun p => b ∈ supp p) (by
      simp only [input] at hs
      unfold siteWeight at hs
      convert hs)).1
  have hm' : ∀ c : Tuple P, 0 ≤ tupleProduct m c := fun c =>
    Finset.prod_nonneg fun i _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (hm _)
  have hk' : ∀ c : Tuple P, 0 ≤ tupleProduct κ c := fun c =>
    Finset.prod_nonneg fun i _ => hKP.nonneg _
  have hf : ∀ c : Tuple P, 0 ≤ factorialWeight c := fun c => by unfold factorialWeight; positivity
  have h0 : ∀ c, 0 ≤ output c := fun c => by
    simp only [output, siteWeight]
    split_ifs
    · exact mul_nonneg (by positivity) (hm' c)
    · exact le_rfl
  have hle : ∀ c : Tuple P, output c ≤ if ∃ i, b ∈ supp (c.2 i) then
      factorialWeight c * spanningTreeCount (SimpleGraph.fromRel fun i j =>
        ¬ Disjoint (supp (c.2 i)) (supp (c.2 j))) * tupleProduct κ c else 0 := by
    intro c
    simp only [output, siteWeight]
    have hiff : b ∈ tupleSupport supp c ↔ ∃ i, b ∈ supp (c.2 i) := by simp [tupleSupport]
    by_cases hb : ∃ i, b ∈ supp (c.2 i)
    · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb]
      by_cases hc : (tupleGraph supp c).Connected
      · have hU := Mayer.norm_ursell_le tree (tupleGraph supp c)
        have hn : ‖clusterWeight supp A c‖ =
            factorialWeight c * ‖(ursell (tupleGraph supp c) : ℂ)‖ * ‖A c‖ := by
          rw [clusterWeight, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hf c)]
        rw [hn]
        calc _ = (factorialWeight c * ‖(ursell (tupleGraph supp c) : ℂ)‖) *
              (‖A c‖ * Real.exp (g (tupleSupport supp c)) * tupleProduct m c) := by ring
          _ ≤ factorialWeight c * (spanningTreeCount (tupleGraph supp c) : ℝ) *
              tupleProduct κ c := by
              have := hf c
              gcongr
              · exact mul_nonneg (by positivity) (hm' c)
              · exact hA c hc
      · have hz : clusterWeight supp A c = 0 := by
          simp [clusterWeight, Mayer.ursell_disconnected _ hc]
        rw [hz, norm_zero, zero_mul, zero_mul]
        have := hf c
        have := hk' c
        positivity
    · rw [ite_eq_right (fun h => hb (hiff.mp h)), ite_eq_right hb]
  have h' : Summable (fun c : Tuple P => if ∃ i, b ∈ supp (c.2 i) then
      factorialWeight c * spanningTreeCount (SimpleGraph.fromRel fun i j =>
        ¬ Disjoint (supp (c.2 i)) (supp (c.2 j))) * tupleProduct κ c else 0) := by convert h.1
  have hsum := Summable.of_nonneg_of_le h0 hle h'
  refine ⟨hsum, (hsum.tsum_le_tsum hle h').trans ?_⟩
  simp only [input, siteWeight]
  convert h.2

end SigmaModel.Bg

