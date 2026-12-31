module

public import Phi44Eps.Defs.Core.Cumulant
public import Phi44Eps.Proofs.S6.Upper.ClusterMass
import Phi44Eps.Proofs.S6.Removal.FreePairs
import Phi44Eps.Proofs.S6.TwoCurrents.Outside
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Sums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The two averages over the cluster of a site (paper, Step 3 of the proof of Lemma 6.3, lines 1432–1446)

For a function `F` of a set, `𝒵⁻¹ ∑_U clusterMass J u {u,v} U · F(U)` is `[F(𝒯)]_{uv}`, where `𝒯` is the cluster of `u` in the first current alone.

* `cumulant_le`: the lower bound for the four-point function (line 1434), subtracted from the products of two-point functions.
* `sum_mass_hit`: `[ρ'(w,𝒯)]_{uv} = G(u,w)G(w,v)` (line 1444).
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.SignsUpper

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- `𝒵 [G^𝒯(w,w')]_{uv}` is the weight of the currents with four sources for which the cluster of `u` contains `v`, but not the other two sources. -/
private theorem sum_mass_off (hJ : J.IsSymm) (u v w w' : V) {D : Finset V} (hD : oddSites ![u, v] ∆ oddSites ![w, w'] = D) :
    ∑ U, clusterMass J u (oddSites ![u, v]) U * signTwoPointOff J U w w' =
      ∑' k : Current V, if k.sources = D ∧ v ∈ k.cluster u ∧ w ∉ k.cluster u ∧ w' ∉ k.cluster u then k.weight J else 0 := by
  rw [tsum_eq_sum_cluster hJ u fun k => k.sources = D ∧ v ∈ k.cluster u ∧ w ∉ k.cluster u ∧ w' ∉ k.cluster u]
  refine sum_congr rfl fun U _ => ?_
  by_cases huv : u ∈ U ∧ v ∈ U
  · by_cases hw : w ∈ U ∨ w' ∈ U
    · rw [signTwoPointOff_of_mem hw, mul_zero, tsum_congr fun k => ite_eq_right ?_, tsum_zero]
      rintro ⟨⟨_, _, h, h'⟩, rfl⟩
      exact hw.elim h h'
    · obtain ⟨h, h'⟩ := not_or.1 hw
      have hs : oddSites ![u, v] ⊆ U := fun x hx => by
        by_contra hxU
        exact mem_oddSites_pair.1 hx (iff_of_false (fun e => hxU (e ▸ huv.1)) fun e => hxU (e ▸ huv.2))
      rw [← clusterMass_outside hJ u hs h h', hD]
      refine tsum_congr fun k => if_congr ⟨?_, fun hk => ⟨hk.1.1, hk.2⟩⟩ rfl rfl
      rintro ⟨hk, rfl⟩
      exact ⟨⟨hk, huv.2, h, h'⟩, rfl⟩
  · rw [clusterMass_eq_zero huv, zero_mul, tsum_congr fun k => ite_eq_right ?_, tsum_zero]
    rintro ⟨⟨_, h, _, _⟩, rfl⟩
    exact huv ⟨k.self_mem_cluster u, h⟩

/-- Line 1434: the three sets of currents are disjoint. -/
private theorem four_ge (hJ : IsFerromagnetic J) (u v w w' : V) :
    ∑ U, clusterMass J u (oddSites ![u, v]) U * signTwoPointOff J U w w' + ∑ U, clusterMass J u (oddSites ![u, w]) U * signTwoPointOff J U v w' +
      ∑ U, clusterMass J u (oddSites ![u, w']) U * signTwoPointOff J U v w ≤ currentSum J (oddSites ![u, v, w, w']) := by
  rw [sum_mass_off hJ.1 u v w w' oddSites_symmDiff, sum_mass_off hJ.1 u w v w' (symmDiff_pairs₂ u v w w'),
    sum_mass_off hJ.1 u w' v w (symmDiff_pairs₃ u v w w')]
  refine hasSum_le (fun k => ?_) (((summable_restricted hJ.1 _).hasSum.add (summable_restricted hJ.1 _).hasSum).add
    (summable_restricted hJ.1 _).hasSum) (summable_restricted hJ.1 _).hasSum
  have h0 := weight_nonneg hJ k
  by_cases hk : k.sources = oddSites ![u, v, w, w'] <;> by_cases h₁ : v ∈ k.cluster u <;> by_cases h₂ : w ∈ k.cluster u <;>
    by_cases h₃ : w' ∈ k.cluster u <;> simp [hk, h₁, h₂, h₃, h0]

private theorem loss_eq (hJ : J.IsSymm) (u a b c : V) :
    (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, a]) U * (signTwoPoint J b c - signTwoPointOff J U b c) =
      signTwoPoint J u a * signTwoPoint J b c - (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, a]) U * signTwoPointOff J U b c := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_clusterMass hJ]
  rw [signTwoPoint_eq hJ u a, div_eq_inv_mul, mul_assoc]

/-- `V₂(u,v,w,w')` is at most the sum of the three brackets of `G - G^𝒯` (line 1438). -/
theorem cumulant_le (hJ : IsFerromagnetic J) (u v w w' : V) :
    signedCumulant (signLaw J) ![u, v, w, w'] ≤
      (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, v]) U * (signTwoPoint J w w' - signTwoPointOff J U w w') +
      (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, w]) U * (signTwoPoint J v w' - signTwoPointOff J U v w') +
      (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, w']) U * (signTwoPoint J v w - signTwoPointOff J U v w) := by
  rw [cumulant_signs hJ.1, loss_eq hJ.1, loss_eq hJ.1, loss_eq hJ.1, div_eq_inv_mul]
  have h := mul_le_mul_of_nonneg_left (four_ge hJ u v w w') (inv_nonneg.2 (currentPartition_pos hJ.1).le)
  rw [mul_add, mul_add] at h
  linarith only [h]

/-- `𝒵 [ρ'(w,𝒯)]_{uv} = 𝒵 G(u,w)G(w,v)` (line 1444). -/
theorem sum_mass_hit (hJ : IsFerromagnetic J) (u v w : V) :
    ∑ U, clusterMass J u (oddSites ![u, v]) U * hitProbability J U w = currentPartition J * (signTwoPoint J u w * signTwoPoint J w v) := by
  classical
  have hZ := (currentPartition_pos hJ.1).ne'
  have hc (U : Finset V) := (currentPartition_pos (SetRemoval.cutMatrix_isFerromagnetic hJ U).1).ne'
  let R (l : Current V) (U : Finset V) : ℝ :=
    ∑' k : Current V, if k.sources = ∅ ∧ ¬ Disjoint ((l + k).cluster w) U then k.weight (cutMatrix J U) else 0
  have hrow (U : Finset V) (l : Current V) : ∑' k, hitTerm J U w (l, k) = (if l.sources = ∅ then l.weight J else 0) * R l U := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold hitTerm
    by_cases h₁ : l.sources = ∅ <;> by_cases h₂ : k.sources = ∅ <;> by_cases h₃ : Disjoint ((l + k).cluster w) U <;> simp [h₁, h₂, h₃]
  have hsum (U : Finset V) : Summable fun l : Current V => (if l.sources = ∅ then l.weight J else 0) * R l U :=
    (SetRemoval.summable_hitTerm hJ U w).prod.congr fun l => hrow U l
  have hhit (U : Finset V) : clusterMass J u (oddSites ![u, v]) U * hitProbability J U w =
      (currentPartition J)⁻¹ * ∑' l : Current V, (if l.sources = ∅ then l.weight J else 0) *
        ((currentPartition (cutMatrix J U))⁻¹ * (clusterMass J u (oddSites ![u, v]) U * R l U)) := by
    rw [hitProbability, (SetRemoval.summable_hitTerm hJ U w).tsum_prod, tsum_congr (hrow U), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [mul_inv]
    ring
  have hfix (l : Current V) (U : Finset V) : (currentPartition (cutMatrix J U))⁻¹ * (clusterMass J u (oddSites ![u, v]) U * R l U) =
      ∑' k : Current V, if (k.sources = oddSites ![u, v] ∧ w ∈ (k + l).cluster u) ∧ k.cluster u = U then k.weight J else 0 := by
    by_cases huv : u ∈ U ∧ v ∈ U
    · have hs : oddSites ![u, v] ⊆ U := fun x hx => by
        by_contra hxU
        exact mem_oddSites_pair.1 hx (iff_of_false (fun e => hxU (e ▸ huv.1)) fun e => hxU (e ▸ huv.2))
      rw [inv_mul_eq_iff_eq_mul₀ (hc U), ← clusterMass_mul_cut hJ.1 l u w hs]
    · rw [clusterMass_eq_zero huv, zero_mul, mul_zero, tsum_congr fun k => ite_eq_right ?_, tsum_zero]
      rintro ⟨⟨hk, _⟩, rfl⟩
      exact huv ⟨k.self_mem_cluster u, mem_cluster_of_sources hk⟩
  have hmem := sum_mem hJ.1 u v w
  rw [pairSum_swap, pairSum_eq_tsum_tsum hJ.1 _ _ ⟨1, fun k k' => by split_ifs <;> simp⟩] at hmem
  have hS (U : Finset V) : Summable fun l : Current V => (if l.sources = ∅ then l.weight J else 0) *
      ((currentPartition (cutMatrix J U))⁻¹ * (clusterMass J u (oddSites ![u, v]) U * R l U)) :=
    ((hsum U).mul_left ((currentPartition (cutMatrix J U))⁻¹ * clusterMass J u (oddSites ![u, v]) U)).congr fun l => by ring
  rw [sum_congr rfl fun U _ => hhit U, ← mul_sum, ← Summable.tsum_finsetSum fun U _ => hS U]
  have hfin (l : Current V) : ∑ U, (if l.sources = ∅ then l.weight J else 0) *
      ((currentPartition (cutMatrix J U))⁻¹ * (clusterMass J u (oddSites ![u, v]) U * R l U)) =
      (if l.sources = ∅ then l.weight J else 0) *
        ∑' k : Current V, if k.sources = oddSites ![u, v] then k.weight J * (if w ∈ (k + l).cluster u then 1 else 0) else 0 := by
    rw [← mul_sum, sum_congr rfl fun U _ => hfix l U, ← tsum_eq_sum_cluster hJ.1 u fun k => k.sources = oddSites ![u, v] ∧ w ∈ (k + l).cluster u]
    refine congrArg _ (tsum_congr fun k => ?_)
    by_cases h₁ : k.sources = oddSites ![u, v] <;> by_cases h₂ : w ∈ (k + l).cluster u <;> simp [h₁, h₂]
  rw [tsum_congr hfin, hmem, signTwoPoint_eq hJ.1, signTwoPoint_eq hJ.1]
  field_simp

end Phi44Eps.Proofs.SignsUpper
