module

public import SigmaModel.Proofs.Count.RawKept.Smooth
public import SigmaModel.Proofs.Count.RawKept.UniformBounds

/-! Finite smooth coefficient comparison on one retained output support (L7073–L7078). -/

public section

namespace SigmaModel.CountRawKept

open Bg.Polymer
open scoped Classical

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]

/-- Transport the two base weights and their difference to the common tuple anchor.
The support cardinal and radius bound the transport cost. -/
theorem base_selection_transport (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ)
    (w : Finset Λ → Config G n → ℂ) (hX : SelectionSmoothBounds T u S)
    (hY : SelectionSmoothBounds T u {S with weight := w})
    (C : Finset Λ) (hC : S.IsBase C) (o : G) (E : Finset (EdgeOf G))
    (hE : S.graph T C ⊆ E)
    (R Q : ℕ) (hR : ∀ x ∈ S.support C, T.graphDist x o ≤ R)
    (hQ : (S.support C).card ≤ Q) (τ : ℝ) (hτ : 0 ≤ τ)
    (hd : ∀ o' ∈ S.support C,
      T.JetLe 7 u o' (S.graph T C) (fun q => S.weight C q - w C q) τ) :
    let J : ℝ := (1 + (R : ℝ)) ^ (56 : ℕ)
    T.JetLe 7 u o E (S.weight C) (J * Q) ∧
      T.JetLe 7 u o E (w C) (J * Q) ∧
      T.JetLe 7 u o E (fun q => S.weight C q - w C q) (J * τ) := by
  intro J
  obtain ⟨a, ha, hja⟩ := singleton_weight_jet hX hC
  obtain ⟨a', ha', hja'⟩ := singleton_weight_jet hY hC
  have hs := hX.2.2.1 C hC
  have hs' := hY.2.2.1 C hC
  have cost (x : G) (hx : x ∈ S.support C) :
      (1 + (T.graphDist x o : ℝ)) ^ (8 * 7 : ℕ) ≤ J := by
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_right (show (T.graphDist x o : ℝ) ≤ R by
      exact_mod_cast hR x hx) 1
  have hQ' : ((S.support C).card : ℝ) ≤ Q := by exact_mod_cast hQ
  refine ⟨?_, ?_, ?_⟩
  · apply Tools.jetLe_mono (Tools.jetLe_mono_set
      (Tools.jetLe_change_anchor hX.1.le hja o hs) hE)
    exact mul_le_mul (cost a ha) hQ' (Nat.cast_nonneg _) (by positivity)
  · apply Tools.jetLe_mono (Tools.jetLe_mono_set
      (Tools.jetLe_change_anchor hX.1.le hja' o hs') hE)
    exact mul_le_mul (cost a' ha') hQ' (Nat.cast_nonneg _) (by positivity)
  · apply Tools.jetLe_mono (Tools.jetLe_mono_set
      (Tools.jetLe_change_anchor hX.1.le (hd a ha) o
        (fun q hq m A => (hs q hq m A).sub (hs' q hq m A))) hE)
    exact mul_le_mul_of_nonneg_right (cost a ha) hτ

/-- Uniform finite comparison of the kept smooth tuples at a key. The number of labels and
the output load bound the products, the jet transport cost and the grouping. -/
theorem smooth_key_near (M A N : ℕ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ)
      (w : Finset Λ → Config G n → ℂ) (_hX : SelectionSmoothBounds T u S)
      (_hY : SelectionSmoothBounds T u {S with weight := w})
      (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (ls : Finset Λ)
      (_hP : o ∈ P ∧ T.load M P ≤ A) (_hcard : ls.card ≤ N)
      (_hlabels : ∀ C, S.IsBase C → S.support C ⊆ P → C ⊆ ls)
      (τ : ℝ), 0 ≤ τ →
      (∀ C, S.IsBase C → S.support C ⊆ P →
        ∀ o' ∈ S.support C,
          T.JetLe 7 u o' (S.graph T C) (fun q => S.weight C q - w C q) τ) →
      T.JetLe 7 u o E
        (fun q => S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q -
          ({S with weight := w}).smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q) (K * τ) := by
  classical
  obtain ⟨D, hD, hcoeff⟩ := tuple_coeff_bound A
  let R := 3 * (M * A)
  let B : ℝ := (1 + (R : ℝ)) ^ (56 : ℕ) * ((2 * R + 1 : ℕ) : ℝ) ^ 2
  let J : ℝ := (1 + (R : ℝ)) ^ (56 : ℕ)
  let C : ℝ := ((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial * (1 + B)
  let K₀ := D * C ^ A * J
  let Q := ∑ k : Fin A, (2 ^ N) ^ (k.val + 1)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * R + 1 by omega)))
  have hJ : 1 ≤ J := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hC : 1 ≤ C := by
    dsimp [C]
    refine one_le_mul_of_one_le_of_one_le ?_ (by linarith)
    norm_num
  have hK₀ : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hC)) hJ
  refine ⟨max 1 ((Q : ℝ) * K₀), le_max_left _ _, ?_⟩
  intro T u S w hX hY o P E ls hP hcard hlabels τ hτ hdiff
  let S' := {S with weight := w}
  have hdiam (x : G) (hx : x ∈ P) : T.graphDist x o ≤ R := by
    exact (LocSiteSums.graphDist_le_of_load T (ObsLoads.load_eligible
      (T := T) hM P).1 rfl hx hP.1).trans
        (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left M hP.2))
  have hpc : P.card ≤ (2 * R + 1) ^ 2 := by
    have hfin := finite_graphBall T o R
    let ball := hfin.toFinset
    have hsub : P ⊆ ball := by
      intro x hx
      simp only [ball, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [LocSiteSums.graphDist_comm]
      exact hdiam x hx
    exact (Finset.card_le_card hsub).trans (finite_graphBall_card T o R)
  have hjet (c : Tuple (Finset (Λ))) (hc : c.1 + 1 ≤ A) :
      T.JetLe 7 u o E
        (fun q => S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q -
          S'.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q) (K₀ * τ) := by
    have h := (smoothSummand_near (T := T) S w c (fun c => c.1 + 1 ≤ A)
      o P E hX.1 B hB).2 (J * τ) (mul_nonneg (zero_le_one.trans hJ) hτ)
    have hj (hbase : ∀ i, S.IsBase (c.2 i)) (_ : c.1 + 1 ≤ A)
        (hSupp : S.tupleSupp c = P) (hE : S.tupleGraphOf T c = E) :
        ∀ i, T.JetLe 7 u o E (S.weight (c.2 i)) B ∧
          T.JetLe 7 u o E (S'.weight (c.2 i)) B ∧
          T.JetLe 7 u o E (fun q => S.weight (c.2 i) q - S'.weight (c.2 i) q)
            (J * τ) := by
      intro i
      have hsub : S.support (c.2 i) ⊆ P :=
        hSupp ▸ ExpLogTuples.support_subset_tuple c i
      have hEsub : S.graph T (c.2 i) ⊆ E :=
        hE ▸ ExpLogTuples.graph_subset_tuple c i
      have hQ : (S.support (c.2 i)).card ≤ (2 * R + 1) ^ 2 :=
        (Finset.card_le_card hsub).trans hpc
      have hh := base_selection_transport T u S w hX hY (c.2 i) (hbase i)
        o E hEsub R ((2 * R + 1) ^ 2) (fun x hx => hdiam x (hsub hx)) hQ τ hτ
        (hdiff (c.2 i) (hbase i) hsub)
      simpa only [B, J, Nat.cast_pow] using hh
    have hs (hbase : ∀ i, S.IsBase (c.2 i)) (_ : c.1 + 1 ≤ A)
        (_ : S.tupleSupp c = P) (hE : S.tupleGraphOf T c = E)
        (i : Fin (c.1 + 1)) (q : Config G n)
        (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) (m : ℕ)
        (A' : Fin m → G → Skew n) :
        ContDiffAt ℝ 7 (fun z => S.weight (c.2 i) (rotateSpins A' z q)) 0 ∧
        ContDiffAt ℝ 7 (fun z => S'.weight (c.2 i) (rotateSpins A' z q)) 0 := by
      have hq' e he := hq e (hE ▸ ExpLogTuples.graph_subset_tuple c i he)
      exact ⟨hX.2.2.1 _ (hbase i) q hq' m A', hY.2.2.1 _ (hbase i) q hq' m A'⟩
    apply Tools.jetLe_mono (h hj hs)
    have hcoeff' := hcoeff S T u hX.2.1 c o hc
    have hCpow : C ^ (c.1 + 1) ≤ C ^ A := pow_le_pow_right₀ hC hc
    have hbnd : max 1 (‖(S.tupleAnchor c o : ℂ) *
        ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : ℂ)‖ *
        C ^ (c.1 + 1)) ≤ D * C ^ A := by
      exact max_le (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hC))
        (mul_le_mul hcoeff' hCpow (by positivity) (by positivity))
    calc
      _ ≤ (D * C ^ A) * (J * τ) :=
        mul_le_mul_of_nonneg_right hbnd (mul_nonneg (zero_le_one.trans hJ) hτ)
      _ = K₀ * τ := by dsimp [K₀]; ring
  have hsmooth (c : Tuple (Finset (Λ))) (q : Config G n)
      (hc : c.1 + 1 ≤ A) (_ : ∀ i, c.2 i ⊆ ls)
      (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) (m : ℕ) (A' : Fin m → G → Skew n) : 
      ContDiffAt ℝ 7 (fun z =>
        S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c (rotateSpins A' z q) -
          S'.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c (rotateSpins A' z q)) 0 := by
    exact (smoothSummand_smooth_of_weights S hX.2.2.1 _ o P E c q hq m A').sub
      (smoothSummand_smooth_of_weights S' hY.2.2.1 _ o P E c q hq m A')
  have h := smoothPart_near_finite S w o P E ls A hX.1
    (K₀ * τ) hlabels (fun c hc _ => hjet c hc) hsmooth
  apply Tools.jetLe_mono h
  have hcard' : (finite_tuples ls.powerset A).toFinset.card ≤ Q := by
    refine (finite_tuples_card ls.powerset A).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hcard) _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard') (by positivity)).trans (le_max_right _ _)) hτ

end SigmaModel.CountRawKept
