module

public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor03

/-!
# l.fixedfield, helper: generic facts about slices and multilinear maps on the links of a finite set

* `dirDeriv_smul_dirs`: `dirDeriv` is multiplicative in the lengths of the directions;
* `killS`: the projection of `S → 𝔰𝔲(N)` which kills the links of `U`;
* `norm_le_of_basis`: a multilinear map on `S → 𝔰𝔲(N)` is bounded by its values at the basis vectors;
* `ptDiam_append_mono`: the diameter of anchors and positions depends only on the set of positions;
* `sum_powerset_disjoint`: the inclusion–exclusion sign sum.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.Series (ptDiam_mono)
open YMFlow.Lib.Taylor (iteratedFDeriv_comp_affine)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ}

/-- `dirDeriv` scales with the lengths of the directions. -/
theorem dirDeriv_smul_dirs (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {n : ℕ} (fs : Fin n → Link ℤ)
    (Ys : Fin n → Lie N) (a : Fin n → ℝ)
    (hF : ContDiffAt ℝ n (fun t : Fin n → ℝ => F (B + ∑ i, t i • atLink (fs i) (Ys i))) 0) :
    dirDeriv F B fs (fun i => a i • Ys i) = (∏ i, a i) * dirDeriv F B fs Ys := by
  set φ := fun t : Fin n → ℝ => F (B + ∑ i, t i • atLink (fs i) (Ys i)) with hφ
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i with hLd
  have hL : ∀ t i, L t i = a i * t i := fun t i => by simp [L]
  have e : (fun t : Fin n → ℝ => F (B + ∑ i, t i • atLink (fs i) (a i • Ys i))) =
      fun t => φ (0 + L t) := by
    funext t
    simp only [φ, zero_add, hL]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [atLink, Pi.single_smul', smul_smul, mul_comm]
  unfold dirDeriv
  rw [e, iteratedFDeriv_comp_affine L (by simpa using hF)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, zero_add, map_zero]
  have hLs : ∀ i, L (Pi.single i 1) = a i • (Pi.single i 1 : Fin n → ℝ) := fun i => by
    funext j
    rw [hL]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [hLs, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

/-- The projection of `S → 𝔰𝔲(N)` which kills the links of `U`. -/
def killS (S U : Finset (Link ℤ)) : (S → Lie N) →L[ℝ] (S → Lie N) :=
  ContinuousLinearMap.pi fun l => if l.1 ∈ U then 0 else ContinuousLinearMap.proj l

theorem killS_apply (S U : Finset (Link ℤ)) (w : S → Lie N) (l : S) :
    killS S U w l = if l.1 ∈ U then 0 else w l := by
  by_cases h : l.1 ∈ U <;> simp [killS, h]

theorem killS_single (S U : Finset (Link ℤ)) (l : S) (v : Lie N) :
    killS S U (Pi.single l v) = if l.1 ∈ U then 0 else Pi.single l v := by
  funext l'
  rw [killS_apply]
  by_cases h : l' = l
  · subst h; by_cases hU : l'.1 ∈ U <;> simp [hU]
  · by_cases hU : l.1 ∈ U <;> by_cases hU' : l'.1 ∈ U <;> simp [h, hU, hU']

theorem killS_empty (S : Finset (Link ℤ)) (w : S → Lie N) : killS S ∅ w = w := by
  funext l; simp [killS_apply]

/-- A field on the links of `S` is the sum of its coordinates times the basis vectors. -/
theorem eq_sum_basis {S : Finset (Link ℤ)} (w : S → Lie N) :
    w = ∑ p : S × LieIdx N, inner ℝ (lieBasis N p.2) (w p.1) • (Pi.single p.1 (lieBasis N p.2) : S → Lie N) := by
  funext l
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [Pi.smul_apply, Pi.single_eq_same]
    exact ((lieBasis N).sum_repr' (w l)).symm
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun α _ => ?_
    simp [Ne.symm hl']
  · simp

/-- **A multilinear map on `S → 𝔰𝔲(N)` is bounded by its values at the basis vectors.** -/
theorem norm_le_of_basis {S : Finset (Link ℤ)} {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => S → Lie N) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (l : Fin j → S) (α : Fin j → LieIdx N), |M (fun i => Pi.single (l i) (lieBasis N (α i)))| ≤ K) :
    ‖M‖ ≤ K * ((Fintype.card S * Fintype.card (LieIdx N) : ℕ) : ℝ) ^ j := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  set g : Fin j → S × LieIdx N → (S → Lie N) := fun i p =>
    inner ℝ (lieBasis N p.2) (v i p.1) • (Pi.single p.1 (lieBasis N p.2) : S → Lie N)
  have hv : v = fun i => ∑ p, g i p := funext fun i => eq_sum_basis (v i)
  have hc : ∀ i (p : S × LieIdx N), |inner ℝ (lieBasis N p.2) (v i p.1)| ≤ ‖v i‖ := by
    intro i p
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 p.2, one_mul]
    exact norm_le_pi_norm (v i) p.1
  have hterm : ∀ r : Fin j → S × LieIdx N, ‖M fun i => g i (r i)‖ ≤ K * ∏ i, ‖v i‖ := by
    intro r
    simp only [g, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      Finset.abs_prod]
    rw [mul_comm]
    exact mul_le_mul (h (fun i => (r i).1) (fun i => (r i).2))
      (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hc i (r i))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) hK
  calc ‖M v‖ = ‖∑ r : Fin j → S × LieIdx N, M fun i => g i (r i)‖ := by
        rw [hv, ContinuousMultilinearMap.map_sum]
    _ ≤ ∑ _r : Fin j → S × LieIdx N, K * ∏ i, ‖v i‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun r _ => hterm r)
    _ = K * ((Fintype.card S * Fintype.card (LieIdx N) : ℕ) : ℝ) ^ j * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, nsmul_eq_mul]
        simp only [Fintype.card_fin]
        push_cast
        ring

/-- The diameter of anchors and positions grows with the set of positions. -/
theorem ptDiam_append_mono {m k k' : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin k → Pt ℤ) (ys' : Fin k' → Pt ℤ)
    (h : ∀ i, ∃ j, ys i = ys' j) : ptDiam (Fin.append xs ys) ≤ ptDiam (Fin.append xs ys') := by
  refine ptDiam_mono _ _ fun i => ?_
  refine Fin.addCases (fun a => ⟨Fin.castAdd k' a, by simp⟩) (fun b => ?_) i
  obtain ⟨j, hj⟩ := h b
  exact ⟨Fin.natAdd m j, by simp [hj]⟩

/-- The inclusion–exclusion sign sum. -/
theorem sum_powerset_disjoint {α : Type} [DecidableEq α] (S L : Finset α) :
    ∑ U ∈ S.powerset, (if Disjoint U L then (-1 : ℝ) ^ U.card else 0) = if S ⊆ L then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hf : S.powerset.filter (fun U => Disjoint U L) = (S \ L).powerset := by
    ext U
    simp [Finset.subset_sdiff]
  rw [hf]
  have h := Finset.sum_powerset_neg_one_pow_card (x := S \ L)
  have h' : ∑ m ∈ (S \ L).powerset, (-1 : ℝ) ^ m.card = ((if S \ L = ∅ then 1 else 0 : ℤ) : ℝ) := by
    rw [← h]; push_cast; rfl
  rw [h']
  by_cases hs : S ⊆ L
  · simp [Finset.sdiff_eq_empty_iff_subset.2 hs, hs]
  · rw [if_neg (fun h => hs (Finset.sdiff_eq_empty_iff_subset.1 h)), if_neg hs]; simp

end YMFlow.M2.Proofs.FixedField.S2
