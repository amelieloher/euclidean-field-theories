module

public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Outside
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Split
import Phi44Eps.Proofs.S6.TwoCurrents.SplitSum

/-!
# One current, sorted by the cluster of a site (paper, Step 3 of the proof of Lemma 6.3, lines 1432–1446)

`clusterMass J u A U` is the sum of `J^k/k!` over the currents `k` with the sources `A` for which the cluster of `u` in `k` alone is `U`. Such a current consists of its part
at `U` and of a current on `𝒱 ∖ U` (`exists_mass_split`). This gives

* `clusterMass_outside`: two more sources outside `U` give the factor `G^U(w,w')`;
* `clusterMass_mul_cut`: given `U`, the part of `k` outside `U` is a current without sources on `𝒱 ∖ U`, and `w` is in the cluster of `u` in `k + l` if and only if its
  cluster in the sum of `l` and this part meets `U`.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.SignsUpper

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- The sum of `J^k/k!` over the currents with the sources `A` for which the cluster of `u` is `U`. -/
@[expose] noncomputable def clusterMass (J : Matrix V V ℝ) (u : V) (A U : Finset V) : ℝ :=
  ∑' k : Current V, if k.sources = A ∧ k.cluster u = U then k.weight J else 0

theorem summable_restricted (hJ : J.IsSymm) (P : Current V → Prop) [DecidablePred P] : Summable fun k : Current V => if P k then k.weight J else 0 := by
  refine Summable.of_norm_bounded (summable_abs_weight hJ) fun k => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact abs_nonneg _

theorem clusterMass_nonneg (hJ : IsFerromagnetic J) (u : V) (A U : Finset V) : 0 ≤ clusterMass J u A U := by
  refine tsum_nonneg fun k => ?_
  split_ifs
  · exact weight_nonneg hJ k
  · exact le_rfl

theorem clusterMass_eq_zero {u v : V} {U : Finset V} (h : ¬ (u ∈ U ∧ v ∈ U)) : clusterMass J u (oddSites ![u, v]) U = 0 := by
  rw [clusterMass, tsum_congr fun k => ite_eq_right ?_, tsum_zero]
  rintro ⟨hk, rfl⟩
  exact h ⟨k.self_mem_cluster u, mem_cluster_of_sources hk⟩

/-- A sum over currents, sorted by the cluster of `u`. -/
theorem tsum_eq_sum_cluster (hJ : J.IsSymm) (u : V) (P : Current V → Prop) [DecidablePred P] :
    (∑' k : Current V, if P k then k.weight J else 0) = ∑ U : Finset V, ∑' k : Current V, if P k ∧ k.cluster u = U then k.weight J else 0 := by
  rw [← Summable.tsum_finsetSum fun U _ => summable_restricted hJ _]
  refine tsum_congr fun k => ?_
  rw [sum_eq_single (k.cluster u) (fun U _ hU => ite_eq_right fun h => hU h.2.symm) fun h => absurd (mem_univ _) h]
  simp only [and_true]

theorem sum_clusterMass (hJ : J.IsSymm) (u : V) (A : Finset V) : ∑ U, clusterMass J u A U = currentSum J A :=
  (tsum_eq_sum_cluster hJ u fun k => k.sources = A).symm

/-- A current for which the cluster of `u` is `U` is a current at `U` and a current on `𝒱 ∖ U`. The factor `c` does not depend on the part outside. -/
private theorem exists_mass_split (hJ : J.IsSymm) (u : V) {A U : Finset V} (hA : A ⊆ U) : ∃ c : ℝ, ∀ (B : Finset V) (T : Finset ↥Uᶜ),
    (∀ x ∈ U, x ∈ B ↔ x ∈ A) → (∀ x : ↥Uᶜ, x.1 ∈ B ↔ x ∈ T) → ∀ P : Current ↥Uᶜ → Prop, open Classical in
      (∑' k : Current V, if k.sources = B ∧ k.cluster u = U ∧ P (outer U k) then k.weight J else 0) =
        c * ∑' b : Current ↥Uᶜ, if b.sources = T ∧ P b then b.weight (fun a b : ↥Uᶜ => J a b) else 0 := by
  classical
  let g (k : Current V) : ℝ := if k.sources = A ∧ k.cluster u = U then k.weight J else 0
  obtain ⟨c, hc⟩ := exists_tsum_split U g
  refine ⟨c, fun B T hAB hTB P => ?_⟩
  let h (b : Current ↥Uᶜ) : ℝ := if b.sources = T ∧ P b then b.weight (fun a b : ↥Uᶜ => J a b) else 0
  have key (k : Current V) : (if k.sources = B ∧ k.cluster u = U ∧ P (outer U k) then k.weight J else 0) = g (inner U k) * h (outer U k) := by
    have hi := cluster_inner_iff (U := U) k 0 u
    rw [add_zero, add_zero] at hi
    by_cases hcl : k.cluster u = U
    · have hs := sources_eq_iff (closed_of_cluster (l := 0) (by rwa [add_zero])) hA hAB hTB
      simp only [g, h, hi, hcl, and_true, true_and, hs]
      by_cases h₁ : (inner U k).sources = A <;> by_cases h₂ : (outer U k).sources = T <;> by_cases h₃ : P (outer U k) <;>
        simp [h₁, h₂, h₃, weight_eq J U k]
    · simp [g, hi, hcl]
  have hs := summable_restricted hJ fun k : Current V => k.sources = B ∧ k.cluster u = U ∧ P (outer U k)
  simp only [key] at hs ⊢
  exact hc h hs

/-- **Two sources outside `U`** give the factor `G^U(w,w')` (line 1433). -/
theorem clusterMass_outside (hJ : J.IsSymm) (u : V) {A U : Finset V} (hA : A ⊆ U) {w w' : V} (hw : w ∉ U) (hw' : w' ∉ U) :
    clusterMass J u (A ∆ oddSites ![w, w']) U = clusterMass J u A U * signTwoPointOff J U w w' := by
  obtain ⟨c, hc⟩ := exists_mass_split hJ u hA
  have hJ' : Matrix.IsSymm fun a b : ↥Uᶜ => J a b := Matrix.IsSymm.ext fun a b => hJ.apply a.1 b.1
  have hoff : signTwoPointOff J U w w' = signTwoPoint (fun a b : ↥Uᶜ => J a b) ⟨w, mem_compl.2 hw⟩ ⟨w', mem_compl.2 hw'⟩ :=
    dite_eq_left ⟨mem_compl.2 hw, mem_compl.2 hw'⟩
  have hS (x : V) (hx : x ∈ U) : x ∉ oddSites ![w, w'] := by
    rw [mem_oddSites_pair, not_not]
    exact iff_of_false (fun h => hw (h ▸ hx)) fun h => hw' (h ▸ hx)
  have h₁ := hc (A ∆ oddSites ![w, w']) (oddSites ![⟨w, mem_compl.2 hw⟩, ⟨w', mem_compl.2 hw'⟩]) (fun x hx => by
    rw [mem_symmDiff]
    have := hS x hx
    tauto) (fun x => by
    have hx : x.1 ∉ A := fun h => mem_compl.1 x.2 (hA h)
    rw [mem_symmDiff, mem_oddSites_pair, mem_oddSites_pair]
    simp only [hx, false_and, not_false_eq_true, and_true, false_or, Subtype.ext_iff]) fun _ => True
  have h₂ := hc A ∅ (fun _ _ => Iff.rfl) (fun x => iff_of_false (fun h => mem_compl.1 x.2 (hA h)) (notMem_empty _)) fun _ => True
  simp only [and_true] at h₁ h₂
  have hZ : currentSum (fun a b : ↥Uᶜ => J a b) ∅ ≠ 0 := (currentPartition_pos hJ').ne'
  rw [hoff, signTwoPoint_eq hJ']
  have h₁' : clusterMass J u (A ∆ oddSites ![w, w']) U = c * currentSum (fun a b : ↥Uᶜ => J a b) _ :=
    (tsum_congr fun k => if_congr Iff.rfl rfl rfl).trans (h₁.trans (congrArg _ (tsum_congr fun k => if_congr Iff.rfl rfl rfl)))
  have h₂' : clusterMass J u A U = c * currentSum (fun a b : ↥Uᶜ => J a b) ∅ :=
    (tsum_congr fun k => if_congr Iff.rfl rfl rfl).trans (h₂.trans (congrArg _ (tsum_congr fun k => if_congr Iff.rfl rfl rfl)))
  rw [h₁', h₂', mul_assoc]
  exact congrArg _ (mul_div_cancel₀ _ hZ).symm

/-- The current on `𝒱` that is `b` on `𝒱 ∖ U` and zero at the pairs that meet `U`. -/
private noncomputable def extend (U : Finset V) (b : Current ↥Uᶜ) : Current V := Function.extend (liftBond U) b 0

private theorem extend_outer_of_not_meets (k : Current V) {U : Finset V} {e : Bond V} (he : ¬ Meets U e) : extend U (outer U k) e = k e := by
  obtain ⟨e', rfl⟩ := (not_meets_iff e).1 he
  exact (liftBond_injective U).extend_apply _ _ _

private theorem extend_of_meets {U : Finset V} (b : Current ↥Uᶜ) {e : Bond V} (he : Meets U e) : extend U b e = 0 :=
  Function.extend_apply' _ _ _ fun h => (not_meets_iff e).2 h he

/-- "The site `w` is in the cluster of `u` in `k + l` if and only if its cluster in the sum of these two currents meets `U`" (line 1443). -/
private theorem mem_cluster_iff {k l : Current V} {u w : V} {U : Finset V} (hU : k.cluster u = U) :
    w ∈ (k + l).cluster u ↔ ¬ Disjoint ((l + extend U (outer U k)).cluster w) U := by
  have hle (e : Bond V) : extend U (outer U k) e ≤ k e := by
    by_cases he : Meets U e
    · rw [extend_of_meets _ he]; exact Nat.zero_le _
    · rw [extend_outer_of_not_meets k he]
  constructor
  · intro hw hd
    have hreach (y : V) (hy : (k + l).graph.Reachable w y) : y ∈ (l + extend U (outer U k)).cluster w := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact Current.self_mem_cluster _ w
      | @tail a b _ hab ih =>
        obtain ⟨hne, hpos⟩ := hab
        have haU : a ∉ U := disjoint_left.1 hd ih
        refine mem_cluster.2 ((mem_cluster.1 ih).trans (SimpleGraph.Adj.reachable ⟨hne, ?_⟩))
        rw [Pi.add_apply] at hpos ⊢
        by_cases hm : Meets U ⟨s(a, b), hne⟩
        · by_cases hk : k ⟨s(a, b), hne⟩ = 0
          · omega
          · exact absurd (closed_of_cluster (l := 0) (by rwa [add_zero]) _ hk hm a (Sym2.mem_mk_left a b)) haU
        · rw [extend_outer_of_not_meets k hm]
          omega
    exact disjoint_left.1 hd (hreach u (mem_cluster.1 (mem_cluster_comm.1 hw))) (hU ▸ k.self_mem_cluster u)
  · intro h
    obtain ⟨x, hx, hxU⟩ := not_disjoint_iff.1 h
    have h₁ : x ∈ (k + l).cluster w := by
      refine mem_cluster.2 ((mem_cluster.1 hx).mono ?_)
      rintro a b ⟨hd, hpos⟩
      refine ⟨hd, ?_⟩
      have := hle ⟨s(a, b), hd⟩
      rw [Pi.add_apply] at hpos ⊢
      omega
    rw [← hU] at hxU
    exact mem_cluster_trans (mem_cluster_add_left hxU) (mem_cluster_comm.1 h₁)

omit [Fintype V] in
private theorem cutMatrix_isSymm (hJ : J.IsSymm) (U : Finset V) : (cutMatrix J U).IsSymm :=
  Matrix.IsSymm.ext fun a b => by simp only [cutMatrix, or_comm, hJ.apply a b]

/-- The weight for the cut couplings is the weight of the part on `𝒱 ∖ U`, and zero if the current has an edge at `U`. -/
private theorem weight_cut (hJ : J.IsSymm) (U : Finset V) (k : Current V) :
    k.weight (cutMatrix J U) = (if TwoCurrents.inner U k = 0 then 1 else 0) * (outer U k).weight fun a b : ↥Uᶜ => J a b := by
  have hr : (fun a b : ↥Uᶜ => cutMatrix J U a b) = fun a b : ↥Uᶜ => J a b := by
    funext a b
    exact ite_eq_right (not_or.2 ⟨mem_compl.1 a.2, mem_compl.1 b.2⟩)
  rw [weight_eq _ U k, hr]
  congr 1
  split_ifs with h
  · rw [h]
    exact prod_eq_one fun e _ => by simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ e) ?_
    have hm : Meets U e := by
      by_contra hm
      exact he (ite_eq_right hm)
    have h0 : bondCoupling (cutMatrix J U) e = 0 := by
      obtain ⟨e, hd⟩ := e
      obtain ⟨x, hx, hxU⟩ := hm
      induction e using Sym2.ind with
      | _ a b =>
        rw [bondCoupling_mk (cutMatrix_isSymm hJ U)]
        refine ite_eq_left ?_
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact .inl hxU
        · exact .inr hxU
    rw [h0, zero_pow he, zero_div]

/-- The currents with the cut couplings are the currents on `𝒱 ∖ U`. -/
private theorem exists_cut_split (hJ : J.IsSymm) (U : Finset V) : ∃ c : ℝ, ∀ P : Current V → Prop, open Classical in
    (∑' k : Current V, if k.sources = ∅ ∧ P k then k.weight (cutMatrix J U) else 0) =
      c * ∑' b : Current ↥Uᶜ, if b.sources = ∅ ∧ P (extend U b) then b.weight (fun a b : ↥Uᶜ => J a b) else 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_tsum_split U fun k : Current V => if k = 0 then 1 else 0
  refine ⟨c, fun P => ?_⟩
  let h (b : Current ↥Uᶜ) : ℝ := if b.sources = ∅ ∧ P (extend U b) then b.weight (fun a b : ↥Uᶜ => J a b) else 0
  have key (k : Current V) : (if k.sources = ∅ ∧ P k then k.weight (cutMatrix J U) else 0) = (if TwoCurrents.inner U k = 0 then 1 else 0) * h (outer U k) := by
    rw [weight_cut hJ]
    by_cases hi : TwoCurrents.inner U k = 0
    · have h0 (e : Bond V) (he : Meets U e) : k e = 0 := by
        have := congrFun hi e
        rwa [TwoCurrents.inner, ite_eq_left he] at this
      have hk : extend U (outer U k) = k := funext fun e => by
        by_cases he : Meets U e
        · rw [extend_of_meets _ he, h0 e he]
        · exact extend_outer_of_not_meets k he
      have hs := sources_eq_iff (k := k) (B := ∅) (T := ∅) (fun e he hm => absurd (h0 e hm) he) (empty_subset U) (fun _ _ => Iff.rfl)
        fun x => iff_of_false (notMem_empty _) (notMem_empty _)
      have hz : (0 : Current V).sources = ∅ := by
        ext x
        simp [Current.sources, Current.degree]
      rw [hi] at hs
      simp only [hz, true_and] at hs
      simp only [h, hk, hi, hs, ite_true, one_mul]
    · simp [hi]
  have hs := summable_restricted (cutMatrix_isSymm hJ U) fun k : Current V => k.sources = ∅ ∧ P k
  simp only [key] at hs ⊢
  exact hc h hs

open Classical in
/-- Lines 1443–1446 for a fixed second current `l`. -/
theorem clusterMass_mul_cut (hJ : J.IsSymm) (l : Current V) (u w : V) {A U : Finset V} (hA : A ⊆ U) :
    clusterMass J u A U * (∑' k : Current V, if k.sources = ∅ ∧ ¬ Disjoint ((l + k).cluster w) U then k.weight (cutMatrix J U) else 0) =
      currentPartition (cutMatrix J U) * ∑' k : Current V, if (k.sources = A ∧ w ∈ (k + l).cluster u) ∧ k.cluster u = U then k.weight J else 0 := by
  obtain ⟨c, hc⟩ := exists_mass_split hJ u hA
  obtain ⟨c', hc'⟩ := exists_cut_split hJ U
  have hT (x : ↥Uᶜ) : x.1 ∈ A ↔ x ∈ (∅ : Finset ↥Uᶜ) := iff_of_false (fun h => mem_compl.1 x.2 (hA h)) (notMem_empty _)
  have h₁ := hc A ∅ (fun _ _ => Iff.rfl) hT fun _ => True
  have h₂ := hc A ∅ (fun _ _ => Iff.rfl) hT fun b => ¬ Disjoint ((l + extend U b).cluster w) U
  have h₃ := hc' fun _ => True
  have h₄ := hc' fun k => ¬ Disjoint ((l + k).cluster w) U
  simp only [and_true] at h₁ h₃
  have hiff (k : Current V) : (k.sources = A ∧ w ∈ (k + l).cluster u) ∧ k.cluster u = U ↔
      k.sources = A ∧ k.cluster u = U ∧ ¬ Disjoint ((l + extend U (outer U k)).cluster w) U := by
    rw [and_assoc, and_comm (a := w ∈ _)]
    exact and_congr_right fun _ => and_congr_right fun h => mem_cluster_iff h
  refine (congrArg₂ (· * ·) (Eq.trans ?_ h₁) (Eq.trans ?_ h₄)).trans (Eq.trans ?_ (congrArg₂ (· * ·) (Eq.trans ?_ h₃) (Eq.trans ?_ h₂)).symm)
  · exact tsum_congr fun k => if_congr Iff.rfl rfl rfl
  · exact tsum_congr fun k => by congr!
  · ring
  · exact tsum_congr fun k => if_congr Iff.rfl rfl rfl
  · refine tsum_congr fun k => ?_
    congr! 1
    exact hiff k

end Phi44Eps.Proofs.SignsUpper
