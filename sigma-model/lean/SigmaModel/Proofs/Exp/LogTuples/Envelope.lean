module

public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Local

/-!
# Uniform envelopes for background tuple jets (LogTupleBounds, L1729–L1739)
-/

public section

open scoped Classical

namespace SigmaModel.ExpLogTuples

open Finset Bg Bg.Polymer ObsJets

variable {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}
variable {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

theorem base_support_nonempty (hS : S.IsLocal T u) {C : Finset Λ} (hC : S.IsBase C) :
    (S.support C).Nonempty := by
  obtain ⟨⟨l, hl⟩⟩ := hC.1.nonempty
  obtain ⟨y, hy⟩ := hS.supp_nonempty l
  exact ⟨y, mem_biUnion.mpr ⟨l, hl, hy⟩⟩

omit [AddCommGroup G] in
theorem support_subset_tuple (c : Tuple (Finset Λ)) (i : Fin (c.1 + 1)) :
    S.support (c.2 i) ⊆ S.tupleSupp c :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem graph_subset_tuple (c : Tuple (Finset Λ)) (i : Fin (c.1 + 1)) :
    S.graph T (c.2 i) ⊆ S.tupleGraphOf T c :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem anchor_le_one (hS : S.IsLocal T u) (l : Λ) (o : G) :
    S.anchor l o ≤ 1 := by
  by_cases ho : o ∈ S.supp l
  · rw [← hS.anchor_sum l]
    exact single_le_sum (fun x _ => hS.anchor_nonneg l x) ho
  · have h := not_ne_iff.mp (mt (hS.anchor_mem l o) ho)
    simp [h]

theorem tupleAnchor_bounds (hS : S.IsLocal T u) (c : Tuple (Finset Λ)) (o : G) :
    0 ≤ S.tupleAnchor c o ∧ S.tupleAnchor c o ≤ 1 := by
  unfold Selections.tupleAnchor
  have hden : 0 ≤ ∑ i, ((c.2 i).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun l _ => hS.anchor_nonneg l o) hden,
    ?_⟩
  by_cases h : ∑ i, ((c.2 i).card : ℝ) = 0
  · simp [h]
  · apply (div_le_iff₀ (lt_of_le_of_ne hden (Ne.symm h))).mpr
    rw [one_mul]
    apply sum_le_sum
    intro i _
    simpa using (sum_le_sum (s := c.2 i) (fun l _ => anchor_le_one hS l o))

theorem tupleAnchor_zero (hS : S.IsLocal T u) (c : Tuple (Finset Λ)) (o : G)
    (ho : o ∉ S.tupleSupp c) : S.tupleAnchor c o = 0 := by
  unfold Selections.tupleAnchor
  have h (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) : S.anchor l o = 0 := by
    apply not_ne_iff.mp
    intro hne
    exact ho (support_subset_tuple c i (mem_biUnion.mpr ⟨l, hl, hS.anchor_mem l o hne⟩))
  rw [show (∑ i, ∑ l ∈ c.2 i, S.anchor l o) = 0 from
    sum_eq_zero fun i _ => sum_eq_zero (h i), zero_div]

/-- The conditions for a tuple to contribute at its anchor. -/
@[expose] def TupleGood (S : Selections 𝕜 n G Λ) (o : G) (c : Tuple (Finset Λ)) : Prop :=
  (∀ i, S.IsBase (c.2 i)) ∧ (tupleGraph S.support c).Connected ∧ o ∈ S.tupleSupp c

/-- The bound on a base selection, including the cost of the finite jet sum. -/
@[expose] noncomputable def baseBound (S : Selections 𝕜 n G Λ) (T : Periods G) (r M : ℕ)
    (Q X : ℝ) (m : ℕ) (a : Λ → ℝ) (C : Finset Λ) : ℝ :=
  ((r + 1 : ℕ) : ℝ) * (Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m *
    ∏ l ∈ C, a l)

/-- The common scaling of rotation directions, using the diameter of the tuple support. -/
@[expose] noncomputable def scale (T : Periods G) (r M : ℕ) (D : ℝ) (P : Finset G) : ℝ :=
  (r + 1 : ℝ) * (1 + D * M * T.load M P) ^ 8

theorem scale_ge_one (T : Periods G) (r M : ℕ) {D : ℝ} (hD : 0 ≤ D) (P : Finset G) :
    1 ≤ scale T r M D P := by
  unfold scale
  have h : 1 ≤ (1 + D * M * T.load M P) ^ 8 := one_le_pow₀ (by
    have hn : 0 ≤ D * (M : ℝ) * T.load M P := by positivity
    linarith)
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) h

theorem baseBound_nonneg (r M : ℕ) {Q X : ℝ} (m : ℕ) (a : Λ → ℝ)
    (hQ : 0 ≤ Q) (hX : 0 ≤ X) (ha : ∀ l, 0 ≤ a l) (C : Finset Λ) :
    0 ≤ baseBound S T r M Q X m a C := by
  unfold baseBound
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hQ
    (pow_nonneg (add_nonneg hX (sum_nonneg fun _ _ => Nat.cast_nonneg _)) _))
    (prod_nonneg fun l _ => ha l))

theorem jetNorm_const {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (r : ℕ) (x : D) (a : 𝕜) : jetNorm r (fun _ : D => a) x = ‖a‖ := by
  unfold jetNorm jetNormOver
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [iteratedFDeriv_const_of_ne hj]
    simp
  · simp

/-- A coefficient majorant before anchoring. -/
@[expose] noncomputable def coeff (S : Selections 𝕜 n G Λ) (c : Tuple (Finset Λ)) : ℝ :=
  factorialWeight c * |(ursell (tupleGraph S.support c) : ℝ)|

omit [AddCommGroup G] in
theorem coeff_nonneg (c : Tuple (Finset Λ)) : 0 ≤ coeff S c := by
  unfold coeff factorialWeight
  positivity

private theorem coeff_bound (hS : S.IsLocal T u) (c : Tuple (Finset Λ)) (o : G) :
    ‖(S.tupleAnchor c o : 𝕜) * ((factorialWeight c *
      ursell (tupleGraph S.support c) : ℝ) : 𝕜)‖ ≤ coeff S c := by
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_mul,
    abs_of_nonneg (tupleAnchor_bounds hS c o).1, abs_of_nonneg (by
      unfold factorialWeight
      positivity : 0 ≤ factorialWeight c)]
  exact mul_le_of_le_one_left (coeff_nonneg c) (tupleAnchor_bounds hS c o).2

/-- The envelope counts rotation orders and uses one common scaling for the tuple. -/
@[expose] noncomputable def envelope (S : Selections 𝕜 n G Λ) (T : Periods G)
    (r M m : ℕ) (D Q X : ℝ) (a : Λ → ℝ) (o : G) (c : Tuple (Finset Λ)) : ℝ :=
  if TupleGood S o c then
    (r + 1 : ℝ) * (scale T r M D (S.tupleSupp c) ^ r * r.factorial) *
      (coeff S c * ∏ i, baseBound S T r M Q X m a (c.2 i))
  else 0

theorem envelope_nonneg {r M m : ℕ} {D Q X : ℝ} {a : Λ → ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hX : 0 ≤ X) (ha : ∀ l, 0 ≤ a l)
    (o : G) (c : Tuple (Finset Λ)) :
    0 ≤ envelope S T r M m D Q X a o c := by
  unfold envelope
  split
  · exact mul_nonneg (by
      have hs := scale_ge_one T r M hD (S.tupleSupp c)
      positivity) (mul_nonneg (coeff_nonneg c)
        (prod_nonneg fun i _ => baseBound_nonneg r M m a hQ hX ha (c.2 i)))
  · exact le_rfl

private theorem normalized_bound {r M d : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hu : 0 < u) (hd : d ≤ r)
    (c : Tuple (Finset Λ)) (o : G) (ho : o ∈ S.tupleSupp c)
    (p : G) (i : Fin (c.1 + 1))
    (hdiam : ∀ x ∈ S.tupleSupp c, ∀ y ∈ S.tupleSupp c,
      (T.graphDist x y : ℝ) ≤ D * M * T.load M (S.tupleSupp c))
    (A : Fin d → G → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :
    ∀ j x v, ‖Matrix.toEuclideanLin
      (↑(if x ∈ S.support (c.2 i) then (scale T r M D (S.tupleSupp c))⁻¹ • A j x
        else 0) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x p : ℝ)) ^ 8 / (d + 1) * ‖v‖ := by
  intro j x v
  have hK := scale_ge_one T r M hD (S.tupleSupp c)
  by_cases hx : x ∈ S.support (c.2 i)
  · rw [ite_eq_left hx, Submodule.coe_smul, map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
        (scale T r M D (S.tupleSupp c))⁻¹)]
    have hdist := hdiam x (support_subset_tuple c i hx) o ho
    have hpow : (1 + (T.graphDist x o : ℝ)) ^ 8 ≤
        (1 + D * M * T.load M (S.tupleSupp c)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hp : 1 ≤ (1 + (T.graphDist x p : ℝ)) ^ 8 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x p)])
    have hdr : (d : ℝ) ≤ r := by exact_mod_cast hd
    have hratio : (1 + D * M * T.load M (S.tupleSupp c)) ^ 8 /
        scale T r M D (S.tupleSupp c) ≤ 1 / (d + 1) := by
      apply (div_le_div_iff₀ (by linarith : 0 < scale T r M D (S.tupleSupp c))
        (by positivity : 0 < (d : ℝ) + 1)).mpr
      unfold scale
      nlinarith [mul_nonneg (sub_nonneg.mpr hdr)
        (show 0 ≤ (1 + D * (M : ℝ) * T.load M (S.tupleSupp c)) ^ 8 by positivity)]
    calc
      _ ≤ (scale T r M D (S.tupleSupp c))⁻¹ *
          (u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hA j x v) (by positivity)
      _ ≤ (scale T r M D (S.tupleSupp c))⁻¹ *
          (u * (1 + D * M * T.load M (S.tupleSupp c)) ^ 8 * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hu.le)
            (norm_nonneg _)) (by positivity)
      _ = u * ((1 + D * M * T.load M (S.tupleSupp c)) ^ 8 /
          scale T r M D (S.tupleSupp c)) * ‖v‖ := by ring
      _ ≤ u * (1 / (d + 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hu.le) (norm_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by positivity)) hu.le
  · simp only [ite_eq_right hx, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity

private theorem normalized_base_jet {r M m d : ℕ} {D Q X : ℝ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hD : 0 ≤ D) (hu : 0 < u) (hd : d ≤ r)
    (c : Tuple (Finset Λ)) (o : G) (hc : TupleGood S o c)
    (hdiam : ∀ x ∈ S.tupleSupp c, ∀ y ∈ S.tupleSupp c,
      (T.graphDist x y : ℝ) ≤ D * M * T.load M (S.tupleSupp c))
    (V : Config G n) (hV : ∀ e ∈ S.tupleGraphOf T c, ‖T.diff V e‖ < 4 * u)
    (A : Fin d → G → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) (i : Fin (c.1 + 1)) :
    jetNorm r (fun z => S.weight (c.2 i) (rotateSpins
      (fun j x => (scale T r M D (S.tupleSupp c))⁻¹ • A j x) z V)) 0 ≤
      baseBound S T r M Q X m a (c.2 i) := by
  obtain ⟨p, hp⟩ := base_support_nonempty hS (hc.1 i)
  let B : Fin d → G → Skew n := fun j x => (scale T r M D (S.tupleSupp c))⁻¹ • A j x
  let B' : Fin d → G → Skew n := fun j x => if x ∈ S.support (c.2 i) then B j x else 0
  have he := chart_restrict B V (S.support (c.2 i)) (S.weight (c.2 i))
    (hS.isLocal _ (hc.1 i).2.1)
  change (fun z => S.weight (c.2 i) (rotateSpins B' z V)) =
    (fun z => S.weight (c.2 i) (rotateSpins B z V)) at he
  change jetNorm r (fun z => S.weight (c.2 i) (rotateSpins B z V)) 0 ≤ _
  rw [← he]
  have hVi e (he : e ∈ S.graph T (c.2 i)) := hV e (graph_subset_tuple c i he)
  exact chart_jet_le (hB.jet _ (hc.1 i) p hp) hu V hVi B'
    (hB.smooth _ (hc.1 i) V hVi d B')
    (normalized_bound hD hu hd c o hc.2.2 p i hdiam A hA)

private theorem tuple_mixed_le {r M m d : ℕ} {D Q X : ℝ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hD : 0 ≤ D) (_hQ : 0 ≤ Q) (_hX : 0 ≤ X) (hu : 0 < u) (hd : d ≤ r)
    (c : Tuple (Finset Λ)) (o : G) (hc : TupleGood S o c)
    (hdiam : ∀ x ∈ S.tupleSupp c, ∀ y ∈ S.tupleSupp c,
      (T.graphDist x y : ℝ) ≤ D * M * T.load M (S.tupleSupp c))
    (V : Config G n) (hV : ∀ e ∈ S.tupleGraphOf T c, ‖T.diff V e‖ < 4 * u)
    (A : Fin d → G → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :
    ‖iteratedFDeriv ℝ d (fun z => (S.tupleAnchor c o : 𝕜) *
      S.tupleWeight c (rotateSpins A z V)) 0 (fun i => Pi.single i 1)‖ ≤
      (scale T r M D (S.tupleSupp c) ^ r * r.factorial) *
        (coeff S c * ∏ i, baseBound S T r M Q X m a (c.2 i)) := by
  let K := scale T r M D (S.tupleSupp c)
  have hK : 1 ≤ K := scale_ge_one T r M hD _
  have hK0 : K ≠ 0 := by linarith
  let B : Fin d → G → Skew n := fun j x => K⁻¹ • A j x
  let F := fun z => (S.tupleAnchor c o : 𝕜) * S.tupleWeight c (rotateSpins B z V)
  let g := fun i z => S.weight (c.2 i) (rotateSpins B z V)
  let a₀ : 𝕜 := (S.tupleAnchor c o : 𝕜) *
    ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : 𝕜)
  have hF : F = fun z => a₀ * ∏ i, g i z := by
    funext z
    simp only [F, a₀, g, Selections.tupleWeight, mul_assoc]
  have hg i : ContDiffAt ℝ r (g i) 0 :=
    hB.smooth _ (hc.1 i) V (fun e he => hV e (graph_subset_tuple c i he)) d B
  have hprod : ContDiffAt ℝ r (fun z => ∏ i, g i z) 0 :=
    contDiffAt_prod fun i _ => hg i
  have hsm : ContDiffAt ℝ r F 0 := by
    rw [hF]
    exact contDiffAt_const.mul hprod
  have hsum : jetNorm r F 0 ≤ coeff S c * ∏ i, baseBound S T r M Q X m a (c.2 i) := by
    rw [hF]
    refine (JetNormMul.proof r (fun _ => a₀) _ 0 contDiffAt_const hprod).trans ?_
    rw [jetNorm_const]
    refine mul_le_mul (coeff_bound hS c o) ?_ (JetNormNonneg.proof _ _ _) (coeff_nonneg c)
    exact (jetNorm_prod_le r 0 univ g (fun i _ => hg i)).trans
      (prod_le_prod₀ (fun _ _ => JetNormNonneg.proof _ _ _) (fun i _ =>
        normalized_base_jet hS hB hD hu hd c o hc hdiam V hV A hA i))
  have he : (fun z => F (K • z)) =
      fun z => (S.tupleAnchor c o : 𝕜) * S.tupleWeight c (rotateSpins A z V) := by
    funext z
    have hrot := rotate_scale B K z V
    have hB' : (fun j x => K • B j x) = A := by
      funext j x
      simp [B, smul_smul, hK0]
    rw [hB'] at hrot
    simp only [F, ← hrot]
  rw [← he]
  exact (mixed_le_scaled F K hK hd hsm).trans (by
    have hnon : 0 ≤ K ^ r * r.factorial := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum hnon)

private theorem summand_zero_of_not_good (hS : S.IsLocal T u)
    {o : G} {c : Tuple (Finset Λ)} (hc : ¬ TupleGood S o c)
    (sel : Tuple (Finset Λ) → Prop) (P : Finset G) (E : Finset (EdgeOf G)) :
    S.smoothSummand T sel o P E c = 0 := by
  funext V
  by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
  · have h' : ¬ (tupleGraph S.support c).Connected ∨ o ∉ S.tupleSupp c := by
      by_contra hn
      push Not at hn
      exact hc ⟨h.1, hn.1, hn.2⟩
    rcases h' with hd | ho
    · simp [Selections.smoothSummand, h, Selections.tupleWeight,
        Bg.Mayer.ursell_disconnected _ hd]
    · simp [Selections.smoothSummand, h, tupleAnchor_zero hS c o ho]
  · simp [Selections.smoothSummand, h]

theorem envelope_jet {r M m : ℕ} {D Q X : ℝ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hX : 0 ≤ X) (hu : 0 < u)
    (hdiam : ∀ P : Finset G, ∀ x ∈ P, ∀ y ∈ P,
      (T.graphDist x y : ℝ) ≤ D * M * T.load M P)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) :
    T.JetLe r u o E (S.smoothSummand T sel o P E c) (envelope S T r M m D Q X a o c) := by
  by_cases hc : TupleGood S o c
  · let W := (scale T r M D (S.tupleSupp c) ^ r * r.factorial) *
        (coeff S c * ∏ i, baseBound S T r M Q X m a (c.2 i))
    have hW : 0 ≤ W := by
      have hK := scale_ge_one T r M hD (S.tupleSupp c)
      exact mul_nonneg (by positivity) (mul_nonneg (coeff_nonneg c)
        (prod_nonneg fun i _ => baseBound_nonneg r M m a hQ hX hB.nonneg (c.2 i)))
    refine ⟨fun _ => W, ?_, ?_⟩
    · simp [envelope, hc, W, Nat.cast_add, mul_assoc]
    · intro d hd V hV A hA
      by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
      · simp only [Selections.smoothSummand, ite_eq_left h]
        exact tuple_mixed_le hS hB hD hQ hX hu hd c o hc (hdiam _) V
          (fun e he => hV e (h.2.2.2 ▸ he)) A hA
      · simp [Selections.smoothSummand, h, hW]
  · refine ⟨fun _ => 0, by simp [envelope, hc], ?_⟩
    intro d _ V _ A _
    rw [summand_zero_of_not_good hS hc]
    simp

theorem summand_local (hS : S.IsLocal T u)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) : DependsOn (S.smoothSummand T sel o P E c) (P : Set G) := by
  intro V W hVW
  unfold Selections.smoothSummand
  split
  · rename_i h
    congr 1
    unfold Selections.tupleWeight
    congr 1
    apply prod_congr rfl
    intro i _
    apply hS.isLocal _ (h.1 i).2.1
    intro x hx
    exact hVW x (h.2.2.1 ▸ support_subset_tuple c i hx)
  · rfl

theorem summand_smooth {r M m : ℕ} {Q X : ℝ} {a : Λ → ℝ}
    (hB : S.HasBounds T u r M Q X m a)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
    (d : ℕ) (A : Fin d → G → Skew n) :
    ContDiffAt ℝ r (fun z => S.smoothSummand T sel o P E c (rotateSpins A z V)) 0 := by
  by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
  · simp only [Selections.smoothSummand, ite_eq_left h, Selections.tupleWeight]
    apply contDiffAt_const.mul
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i _
    exact hB.smooth _ (h.1 i) V (fun e he => hV e (h.2.2.2 ▸ graph_subset_tuple c i he)) d A
  · simp [Selections.smoothSummand, h, contDiffAt_const]

end SigmaModel.ExpLogTuples



