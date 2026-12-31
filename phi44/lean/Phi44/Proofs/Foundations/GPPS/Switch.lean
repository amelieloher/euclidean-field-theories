module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Switch.BlockLimit
import Phi44.Proofs.Foundations.GPPS.Switch.BlockMass
import Phi44.Proofs.Foundations.GPPS.Switch.FixedPairLimit
import Phi44.Proofs.Foundations.GPPS.Switch.MicroscopicSwitch
import Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # The GPPS tangled switching identity

GPPS Theorem 3.12 is obtained by switching at each fixed microscopic projected
total, passing to the common block subsequence in its finitely many
decompositions, and summing the nonnegative identities over those totals.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open Phi44.GPPS Phi44.Proofs.GPPS.Switch

private noncomputable def slice (g lam : ℝ) (ρ : TanglingFamily)
    {V : Type} [Encodable V] (U : Finset V) (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0)
    (q : Current (Option V)) (A B : Moment V) (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q},
    currentWeight g lam U ghost K A p.val.1 * currentWeight g lam U ghost K' B p.val.2 *
      limitTestMean ρ U ghost p.val.1 p.val.2 A B F

private theorem slice_tendsto {g lam : ℝ} (hg : 0 < g) (hl : GPPSLiftWeights.Stmt)
    (he : GPPSCurrentExpansion.Stmt)
    (ρ : TanglingFamily) (seq : ℕ → ℕ) (hseq : StrictMono seq)
    (hρ : ∀ s t : ℕ, Even s → Even t →
      (∑ p : LocalTangling s t, ρ s t p) = 1 ∧
      (∀ p : LocalTangling s t, ρ s t p ≠ 0 → IsAdmissible p) ∧
      (∀ᶠ k in atTop, s + t ≤ seq k ∧ 0 < blockExchange g lam (seq k) ∧
        0 < blockMass g lam (seq k) (blockMarks (seq k) 0 s) ∧
        blockMass g lam (seq k) (blockMarks (seq k) 0 s) < ⊤ ∧
        0 < blockMass g lam (seq k) (blockMarks (seq k) s t) ∧
        blockMass g lam (seq k) (blockMarks (seq k) s t) < ⊤) ∧
      ∀ p : LocalTangling s t,
        Tendsto (fun k => blockTanglingMass g lam (seq k) s t p) atTop (𝓝 (ρ s t p)))
    {V : Type} [Encodable V] (U : Finset V) (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0)
    (q : Current (Option V)) (A B : Moment V) (F : TangledGraph V (Port V) → ℝ≥0∞)
    (hF : IsGraphTest F) {C : ℝ≥0} (hC : ∀ G, F G ≤ C) :
    Tendsto (fun k => microscopicSlice g lam (seq k) U ghost K K' q A A B F) atTop
      (𝓝 (slice g lam ρ U ghost K K' q A B F)) := by
  classical
  let : Finite {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q} :=
    finite_current_splits q
  let : Fintype {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q} :=
    Fintype.ofFinite _
  simp only [microscopicSlice, slice, tsum_fintype]
  apply tendsto_finsetSum
  intro p _
  exact testedPairSum_tendsto hg hl he ρ seq hseq hρ K K' F hF hC

private theorem tsum_slice_eq {g lam : ℝ} (hprob : IsProbabilityMeasure (singleLaw g lam))
    {ρ : TanglingFamily} {V : Type} [Encodable V] {U U' : Finset V} (hU : U' ⊆ U)
    {ghost ghost' : Bool} (hg : ghost' = true → ghost = true) (K : Edge (Option V) → ℝ≥0)
    (A B : Moment V) (hB : ∀ x ∉ U', B x = 0) (F : TangledGraph V (Port V) → ℝ≥0∞) :
    (∑' q, slice g lam ρ U ghost K (cutCoupling K U' ghost') q A B F) =
      tangledSum g lam ρ U U' ghost ghost' K A B (fun q => F (uncolouredGraph U ghost q A B)) := by
  classical
  unfold slice
  simp only [padded_currentWeight g lam hprob hU hg K B hB]
  rw [← tsum_by_total (fun n m : Current (Option V) =>
    currentWeight g lam U ghost K A n * currentWeight g lam U' ghost' K B m *
      limitTestMean ρ U ghost n m A B F)]
  unfold tangledSum
  simp only [limitTestMean, tsum_fintype]

private theorem microscopicSlice_zero_offset (g lam : ℝ) (N : ℕ) {V : Type}
    (U : Finset V) (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0)
    (q : Current (Option V)) (A O : Moment V) (F : TangledGraph V (Port V) → ℝ≥0∞) :
    microscopicSlice g lam N U ghost K K' q A O 0 F =
      microscopicSlice g lam N U ghost K K' q A 0 0 F := by
  classical
  have hh (a : Current (Option (V × Fin N))) :
      HasOffsetSources U O 0 a ↔ HasOffsetSources U 0 0 a := by
    unfold HasOffsetSources
    refine forall_congr' fun _ => forall_congr' fun _ => iff_congr Iff.rfl ?_
    simp only [Pi.zero_apply, add_zero, zero_le, Nat.not_lt_zero, and_false, iff_false]
    omega
  simp only [microscopicSlice, scaledLiftWeight, hh]

/-- GPPS Theorem 3.12, pp. 23–24 and §3.5. The limits of the individual
complete-block atom masses can be taken along a common subsequence. -/
public theorem gppsTangledSwitching_of (h1 : Phi44.GPPSCurrentExpansion.Stmt)
    (h2 : Phi44.GPPSIsingSwitching.Stmt) (h3 : Phi44.GPPSBlockMoments.Stmt)
    (h4 : Phi44.GPPSLiftWeights.Stmt) : Phi44.GPPSTangledSwitching.Stmt := by
  classical
  intro g hg lam
  have hprob := (h1 g hg lam).1
  refine ⟨hprob, (h1 g hg lam).2.1, exists_tangling_limit_of h2 g lam
    (block_marginals_eventually h3 hg), ?_⟩
  intro ρ hρ V _ U U' hU ghost ghost' K A B hghost _ hB hBpar F hF hbound
  obtain ⟨C, hC⟩ := hbound
  let H (G : TangledGraph V (Port V)) := if TangledPairing U' ghost' A B G.adj then F G else 0
  have hH : IsGraphTest H := graphTest_pairing U' ghost' A B F hF
  have hHC (G : TangledGraph V (Port V)) : H G ≤ C := by
    unfold H
    split
    · exact hC _
    · exact bot_le
  refine ⟨tangledSum_lt_top h1 hg hU hB hρ _ (fun _ => hC _),
    tangledSum_lt_top h1 hg hU (fun _ _ => rfl) hρ _ (fun _ => hHC _), ?_⟩
  change tangledSum g lam ρ U U' ghost ghost' K A B (fun q => F (uncolouredGraph U ghost q A B)) =
    tangledSum g lam ρ U U' ghost ghost' K (A + B) 0 (fun q => H (uncolouredGraph U ghost q (A + B) 0))
  rw [← tsum_slice_eq hprob hU hghost K A B hB F,
    ← tsum_slice_eq hprob hU hghost K (A + B) 0 (fun _ _ => rfl) H]
  obtain ⟨seq, hseq, hρ⟩ := hρ
  apply tsum_congr
  intro q
  have hl := slice_tendsto hg h4 h1 ρ seq hseq hρ U ghost K (cutCoupling K U' ghost') q A B F hF hC
  have hr := slice_tendsto hg h4 h1 ρ seq hseq hρ U ghost K (cutCoupling K U' ghost') q (A + B) 0 H hH hHC
  have hn := hseq.tendsto_atTop.eventually (eventually_ge_atTop (∑ x ∈ U, (A x + B x)))
  apply tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [hn] with k hk
  have hk' (x : V) (hx : x ∈ U) : A x + B x ≤ seq k :=
    (Finset.single_le_sum (f := fun x => A x + B x) (fun _ _ => Nat.zero_le _) hx).trans hk
  rw [microscopicSlice_zero_offset]
  simpa only [H] using
    (microscopicSlice_switch h2 g lam U U' hU ghost ghost' hghost A B hB hBpar hk' K q F hC).symm

end Phi44.Proofs
