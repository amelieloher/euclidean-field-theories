module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
public import SigmaModel.Proofs.Stiff.RegularFamily.Coordinates
public import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# `PoleCoreJets`: composition with the pole chart of the coarse field
P2:L2708–2714. The map which puts the pole chart at each coarse site and keeps the fine
coordinates has derivatives which act at one site. So by the formula of Faà di Bruno every mixed
derivative of a composition is a sum of products in which each factor is a derivative of the outer
function in directions whose labels are exactly the labels of the given directions.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularJetEstimate
open SigmaModel.RegularFamily (coarseMap)
open SigmaModel.EuclidRecursion (jetDirection)

namespace SigmaModel.PoleCoreJets

variable {X Y : Type} {d : ℕ}

/-- The direction which `conditionalJet` inserts at a label. -/
@[expose] noncomputable def fieldDir [DecidableEq X] [DecidableEq Y] (I : X ⊕ Y)
    (v : Amb d × Amb (d+1)) : (Y → Amb (d+1)) × EuclidCoords X d :=
  match I with
  | .inl x => (0, fun c => if c.1 = x then v.1 c.2 else 0)
  | .inr y => (Pi.single y v.2, 0)

/-- The label of a real coordinate. -/
@[expose] def coordLabel : (Y × Fin d) ⊕ EuclidCoord X d → X ⊕ Y :=
  Sum.elim (fun k => .inr k.1) (fun c => .inl c.1)

/-- The pole chart at each coarse site, with the fine coordinates unchanged. -/
@[expose] noncomputable def poleMap [Fintype Y]
    (p : (Y × Fin d → ℝ) × EuclidCoords X d) : (Y → Amb (d+1)) × EuclidCoords X d :=
  (chartField (coarseMap Y d p.1), p.2)

theorem fieldDir_smul [DecidableEq X] [DecidableEq Y] (I : X ⊕ Y) (a : ℝ)
    (v : Amb d × Amb (d+1)) : fieldDir I (a • v) = a • fieldDir I v := by
  cases I with
  | inl x =>
    refine Prod.ext (smul_zero a).symm (funext fun c => ?_)
    change (if c.1 = x then (a • v.1) c.2 else 0) = a • (if c.1 = x then v.1 c.2 else 0)
    split_ifs <;> simp
  | inr y => exact Prod.ext (Pi.single_smul' y a v.2) (smul_zero a).symm

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem poleMap_zero (z : EuclidCoords X d) :
    poleMap (Y := Y) (0, z) = (fun _ => (poleSpin d : Amb (d+1)), z) := by
  refine Prod.ext ?_ rfl
  change chartField (coarseMap Y d 0) = _
  rw [map_zero, chartField_zero]

private theorem contDiffAt_chart (z : EuclidCoords X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (Y × Fin d → ℝ) × EuclidCoords X d =>
      chartField (coarseMap Y d p.1)) (0, z) := by
  set M : (Y × Fin d → ℝ) × EuclidCoords X d →L[ℝ] (Y → Amb d) :=
    (coarseMap Y d).comp (ContinuousLinearMap.fst ℝ (Y × Fin d → ℝ) (EuclidCoords X d))
  have hM : M (0, z) = 0 := map_zero (coarseMap Y d)
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (chartField (Y := Y) (d := d)) (M (0, z)) := by
    rw [hM]
    exact contDiffAt_chartField
  exact h.comp (0, z) M.contDiff.contDiffAt

theorem contDiffAt_poleMap (z : EuclidCoords X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (poleMap (Y := Y)) ((0 : Y × Fin d → ℝ), z) :=
  (contDiffAt_chart z).prodMk contDiffAt_snd

private theorem poleMap_iterated_fst (z : EuclidCoords X d) (k : ℕ)
    (v : Fin k → (Y × Fin d → ℝ) × EuclidCoords X d) :
    (iteratedFDeriv ℝ k (poleMap (Y := Y)) (0, z) v).1 =
      iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0 (fun i => coarseMap Y d (v i).1) := by
  set M : (Y × Fin d → ℝ) × EuclidCoords X d →L[ℝ] (Y → Amb d) :=
    (coarseMap Y d).comp (ContinuousLinearMap.fst ℝ (Y × Fin d → ℝ) (EuclidCoords X d))
  have hM : M (0, z) = 0 := map_zero (coarseMap Y d)
  have hL := (ContinuousLinearMap.fst ℝ (Y → Amb (d+1))
    (EuclidCoords X d)).iteratedFDeriv_comp_left (contDiffAt_poleMap (Y := Y) z) (i := k)
    (by exact_mod_cast le_top)
  have hR := DriftWard.iterated_linear_precomp M (f := chartField (Y := Y) (d := d))
    (x := (0, z)) (j := k)
    (by rw [hM]; exact contDiffAt_chartField.of_le (by exact_mod_cast le_top))
  have h := congrArg (fun T => T v) (hL.symm.trans hR)
  rw [hM] at h
  exact h

private theorem poleMap_iterated_snd (z : EuclidCoords X d) (k : ℕ)
    (v : Fin k → (Y × Fin d → ℝ) × EuclidCoords X d) :
    (iteratedFDeriv ℝ k (poleMap (Y := Y)) (0, z) v).2 =
      iteratedFDeriv ℝ k (ContinuousLinearMap.snd ℝ (Y × Fin d → ℝ) (EuclidCoords X d))
        (0, z) v := by
  have hL := (ContinuousLinearMap.snd ℝ (Y → Amb (d+1))
    (EuclidCoords X d)).iteratedFDeriv_comp_left (contDiffAt_poleMap (Y := Y) z) (i := k)
    (by exact_mod_cast le_top)
  exact (congrArg (fun T => T v) hL).symm

/-- Higher derivatives of a linear map vanish. -/
private theorem iteratedFDeriv_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) (k : ℕ)
    (v : Fin (k+2) → E) : iteratedFDeriv ℝ (k+2) L x v = 0 := by
  have h : (fun y => fderiv ℝ L y) = fun _ => L := funext fun _ => L.fderiv
  rw [iteratedFDeriv_succ_apply_right, h, iteratedFDeriv_const_of_ne (by omega)]
  rfl

variable [DecidableEq Y]

omit [Fintype X] in
private theorem coarseMap_single (k : Y × Fin d) :
    coarseMap Y d (Pi.single k 1) = Pi.single k.1 (EuclideanSpace.single k.2 1) := by
  ext y i
  by_cases h : y = k.1
  · subst y
    simp [coarseMap, Pi.single_apply, Prod.ext_iff]
  · simp [coarseMap, Prod.ext_iff, h]

variable [DecidableEq X]

/-- A derivative of the chart at the pole in coordinate directions is zero, or is a direction at
the common label of the directions. -/
private theorem poleMap_iterated_block (z : EuclidCoords X d) {k : ℕ} (hk : 0 < k)
    (w : Fin k → (Y × Fin d) ⊕ EuclidCoord X d) {N : ℝ}
    (hN : 1 ≤ N) (hNk : ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖ ≤ N) :
    iteratedFDeriv ℝ k (poleMap (Y := Y)) (0, z) (fun i => jetDirection (w i)) = 0 ∨
      ∃ I : X ⊕ Y, (∀ i, coordLabel (w i) = I) ∧ ∃ v : Amb d × Amb (d+1), ‖v‖ ≤ N ∧
        iteratedFDeriv ℝ k (poleMap (Y := Y)) (0, z) (fun i => jetDirection (w i)) =
          fieldDir I v := by
  set D := iteratedFDeriv ℝ k (poleMap (Y := Y)) (0, z) (fun i => jetDirection (w i)) with hD
  have h1 : D.1 = iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0
      (fun i => coarseMap Y d (jetDirection (w i)).1) := poleMap_iterated_fst z k _
  have h2 : D.2 = iteratedFDeriv ℝ k
      (ContinuousLinearMap.snd ℝ (Y × Fin d → ℝ) (EuclidCoords X d)) (0, z)
      (fun i => jetDirection (w i)) := poleMap_iterated_snd z k _
  by_cases hfine : ∃ i c, w i = .inr c
  · obtain ⟨i, c, hi⟩ := hfine
    have h10 : D.1 = 0 := by
      rw [h1]
      exact ContinuousMultilinearMap.map_coord_zero _ i (by rw [hi]; exact map_zero _)
    match k, hk with
    | 1, _ =>
      have hi0 : i = 0 := Subsingleton.elim _ _
      have h21 : D.2 = Pi.single c 1 := by
        rw [h2, iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv, ← hi0, hi]
        rfl
      refine Or.inr ⟨.inl c.1, fun j => ?_, (EuclideanSpace.single c.2 1, 0), ?_, ?_⟩
      · rw [show j = i from Subsingleton.elim _ _, hi]
        rfl
      · simpa [Prod.norm_def] using hN
      · refine Prod.ext h10 (h21.trans (funext fun e => ?_))
        change (Pi.single c (1 : ℝ) : EuclidCoords X d) e =
          if e.1 = c.1 then EuclideanSpace.single c.2 (1 : ℝ) e.2 else 0
        by_cases he : e.1 = c.1
        · simp [Pi.single_apply, Prod.ext_iff, he]
        · simp [Prod.ext_iff, he]
    | m+2, _ =>
      refine Or.inl (Prod.ext h10 ?_)
      rw [h2]
      exact iteratedFDeriv_linear _ _ _ _
  · have hco : ∀ i, ∃ a, w i = .inl a := fun i => by
      cases h : w i with
      | inl a => exact ⟨a, rfl⟩
      | inr c => exact (hfine ⟨i, c, h⟩).elim
    choose a ha using hco
    have h20 : D.2 = 0 := by
      rw [h2]
      match k, hk with
      | 1, _ =>
        rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv, ha]
        rfl
      | m+2, _ => exact iteratedFDeriv_linear _ _ _ _
    have h1a : D.1 = iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0
        (fun i => Pi.single (a i).1 (EuclideanSpace.single (a i).2 1)) := by
      rw [h1]
      congr 1
      funext i
      rw [ha i]
      exact coarseMap_single (a i)
    by_cases hmono : ∀ i, (a i).1 = (a ⟨0, hk⟩).1
    · set y := (a ⟨0, hk⟩).1 with hy
      set u : Amb (d+1) := iteratedFDeriv ℝ k (driftChart (d := d)) 0
        (fun i => EuclideanSpace.single (a i).2 (1 : ℝ)) with hu
      refine Or.inr ⟨.inr y, fun i => ?_, (0, u), ?_, ?_⟩
      · rw [ha i]
        exact congrArg Sum.inr (hmono i)
      · have h : ‖u‖ ≤ N := by
          refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
          refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
            (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans hNk
          simp
        rw [Prod.norm_def]
        exact max_le (norm_zero.trans_le (zero_le_one.trans hN)) h
      · refine Prod.ext (h1a.trans ?_) h20
        exact iteratedFDeriv_chartField_single k y _ _ hmono hk
    · push Not at hmono
      obtain ⟨i, hi⟩ := hmono
      refine Or.inl (Prod.ext (h1a.trans ?_) h20)
      exact iteratedFDeriv_chartField_mixed k _ _ i ⟨0, hk⟩ hi

/-- A derivative of a composition with the pole chart is bounded by a constant times a common
bound of the derivatives of the outer function in unit directions whose labels are the labels of
the given coordinates. The constant depends on the dimension only. -/
theorem abs_iteratedFDeriv_comp_poleMap_le (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (H : (Y → Amb (d+1)) × EuclidCoords X d → ℝ) (z : EuclidCoords X d) (n : ℕ),
      1 ≤ n → n ≤ 8 → ∀ w : Fin n → (Y × Fin d) ⊕ EuclidCoord X d,
      ContDiffAt ℝ (⊤ : ℕ∞) H (poleMap (0, z)) → ∀ B : ℝ, 0 ≤ B →
      (∀ m, 1 ≤ m → m ≤ n → ∀ I : Fin m → X ⊕ Y, (∀ j, ∃ i, I j = coordLabel (w i)) →
        (∀ i, ∃ j, coordLabel (w i) = I j) → ∀ v : Fin m → Amb d × Amb (d+1),
        (∀ j, ‖v j‖ ≤ 1) →
        |iteratedFDeriv ℝ m H (poleMap (0, z)) (fun j => fieldDir (I j) (v j))| ≤ B) →
      |iteratedFDeriv ℝ n (H ∘ poleMap) (0, z) (fun i => jetDirection (w i))| ≤ K * B := by
  set N : ℝ := 1 + ∑ k ∈ Finset.range 9, ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖ with hN
  set M : ℝ := ∑ n ∈ Finset.range 9, (Fintype.card (OrderedFinpartition n) : ℝ) with hM
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range 9, ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN1 : 1 ≤ N := by linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨M * N^8 + 1, by positivity, ?_⟩
  intro X Y _ _ _ _ H z n hn hn8 w hH B hB h
  have hfdb := iteratedFDeriv_comp (i := n) hH (contDiffAt_poleMap (Y := Y) z)
    (by exact_mod_cast le_top)
  rw [hfdb, FormalMultilinearSeries.taylorComp, _root_.sum_apply, ← Real.norm_eq_abs]
  have hterm : ∀ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition
        (ftaylorSeries ℝ H (poleMap (0, z)) c.length)
        (fun j => ftaylorSeries ℝ (poleMap (Y := Y) (X := X) (d := d)) (0, z) (c.partSize j))
        (fun i => jetDirection (w i))‖ ≤ N^8 * B := by
    intro c
    change ‖iteratedFDeriv ℝ c.length H (poleMap (0, z))
      (fun j => iteratedFDeriv ℝ (c.partSize j) (poleMap (Y := Y)) (0, z)
        (fun i => jetDirection (w (c.emb j i))))‖ ≤ _
    by_cases h0 : ∃ j, iteratedFDeriv ℝ (c.partSize j) (poleMap (Y := Y)) (0, z)
        (fun i => jetDirection (w (c.emb j i))) = 0
    · obtain ⟨j, hj⟩ := h0
      rw [ContinuousMultilinearMap.map_coord_zero _ j hj, norm_zero]
      positivity
    have hblock (j : Fin c.length) : ∃ I : X ⊕ Y, (∀ i, coordLabel (w (c.emb j i)) = I) ∧
        ∃ v : Amb d × Amb (d+1), ‖v‖ ≤ N ∧
          iteratedFDeriv ℝ (c.partSize j) (poleMap (Y := Y)) (0, z)
            (fun i => jetDirection (w (c.emb j i))) = fieldDir I v := by
      have hk : c.partSize j ≤ 8 := (c.partSize_le j).trans hn8
      have hNk : ‖iteratedFDeriv ℝ (c.partSize j) (driftChart (d := d)) 0‖ ≤ N := by
        have := Finset.single_le_sum
          (f := fun k => ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (show c.partSize j < 9 by omega))
        linarith
      exact (poleMap_iterated_block z (c.partSize_pos j) (fun i => w (c.emb j i)) hN1
        hNk).resolve_left fun hz => h0 ⟨j, hz⟩
    choose I hI v hv hD using hblock
    have hN0 : 0 < N := zero_lt_one.trans_le hN1
    have hlen : 1 ≤ c.length := c.length_pos (by omega)
    have hb := h c.length hlen c.length_le I
      (fun j => ⟨c.emb j ⟨0, c.partSize_pos j⟩, (hI j _).symm⟩)
      (fun i => ⟨c.index i, by
        have := hI (c.index i) (c.invEmbedding i)
        rwa [c.emb_invEmbedding] at this⟩)
      (fun j => N⁻¹ • v j) (fun j => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_le_iff₀ hN0, mul_one]
        exact hv j)
    have he : (fun j => iteratedFDeriv ℝ (c.partSize j) (poleMap (Y := Y)) (0, z)
          (fun i => jetDirection (w (c.emb j i)))) =
        fun j => N • fieldDir (I j) (N⁻¹ • v j) := by
      funext j
      rw [hD j, fieldDir_smul, smul_inv_smul₀ hN0.ne']
    rw [he, ContinuousMultilinearMap.map_smul_univ, norm_smul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, norm_pow, Real.norm_of_nonneg hN0.le, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_right₀ hN1 (c.length_le.trans hn8)) hb (abs_nonneg _)
      (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ M :=
    Finset.single_le_sum (f := fun n => (Fintype.card (OrderedFinpartition n) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (show n < 9 by omega))
  have hNB : 0 ≤ N^8 * B := by positivity
  calc (Fintype.card (OrderedFinpartition n) : ℝ) * (N^8 * B)
      ≤ M * (N^8 * B) := mul_le_mul_of_nonneg_right hcard hNB
    _ ≤ (M * N^8 + 1) * B := by rw [add_mul, one_mul, mul_assoc]; linarith

end SigmaModel.PoleCoreJets
