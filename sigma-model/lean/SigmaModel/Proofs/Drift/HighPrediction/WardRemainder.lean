module

public import SigmaModel.Proofs.Drift.Ward.Chart
public import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Ward remainder for `DriftHighPrediction`

L2352–L2356 and L2373. A lower-order entry uses only its own labels and the
common site. Every other label must occur at that site.
-/

public section

namespace SigmaModel.DriftHighPrediction

noncomputable section

private def chartMonomial {d l : ℕ} (q : Amb d × (Fin l → ℝ)) : ℝ :=
  (DriftWard.chartHeight q.1 - 1) * ∏ j, q.2 j

private theorem chartMonomial_smooth (d k l : ℕ) :
    ContDiffAt ℝ k (chartMonomial (d := d) (l := l)) 0 := by
  let E := Amb d × (Fin l → ℝ)
  have h : ContDiffAt ℝ k DriftWard.chartHeight (0 : Amb d) :=
    DriftWard.chartHeight_smooth (by simp)
  have hp : ContDiffAt ℝ k (fun q : E => q.1) 0 :=
    (ContinuousLinearMap.fst ℝ (Amb d) (Fin l → ℝ)).contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ k (fun q : E => DriftWard.chartHeight q.1 - 1) 0 :=
    (h.comp (0 : E) hp).sub contDiffAt_const
  have h₂ : ContDiff ℝ k (fun q : E => ∏ j : Fin l, q.2 j) :=
    contDiff_prod fun j _ =>
      ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ (Amb d) (Fin l → ℝ))).contDiff
  exact h₁.mul h₂.contDiffAt

private def labelMap {d k l : ℕ} {X : Type} [DecidableEq X] (I : Fin k → X)
    (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k) :
    (Fin k → ℝ) →L[ℝ] Amb d × (Fin l → ℝ) :=
  (∑ i, (ContinuousLinearMap.proj i).smulRight (if I i = x then u i else 0)).prod
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (J j))

private theorem labelMap_apply {d k l : ℕ} {X : Type} [DecidableEq X] (I : Fin k → X)
    (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k) (z : Fin k → ℝ) :
    labelMap I u x J z = (∑ i, if I i = x then z i • u i else 0, z ∘ J) := by
  simp only [labelMap, ContinuousLinearMap.prod_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_ite, smul_zero]
  rfl

private theorem labelMap_basis {d k l : ℕ} {X : Type} [DecidableEq X] (I : Fin k → X)
    (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k) (i : Fin k) :
    labelMap I u x J (Pi.single i 1) =
      (if I i = x then u i else 0, fun j => if J j = i then 1 else 0) := by
  classical
  rw [labelMap_apply]
  congr 1
  · refine (Finset.sum_eq_single i ?_ (by simp)).trans ?_
    · intro j _ hj
      simp [hj]
    · simp
  · ext j
    simp [Pi.single_apply]

private def monomialCoeff {d k l : ℕ} {X : Type} [DecidableEq X] (I : Fin k → X)
    (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k) : ℝ :=
  iteratedFDeriv ℝ k (chartMonomial (d := d) (l := l)) 0
    (fun i => labelMap I u x J (Pi.single i 1))

private theorem monomialCoeff_zero {d k l : ℕ} {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k)
    (i : Fin k) (hi : I i ≠ x) (hJ : ∀ j, J j ≠ i) : monomialCoeff I u x J = 0 := by
  unfold monomialCoeff
  apply ContinuousMultilinearMap.map_coord_zero _ i
  simp [labelMap_basis, hi, hJ, Pi.zero_def]

private theorem monomialCoeff_bound {d k l : ℕ} {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    |monomialCoeff I u x J| ≤ ‖iteratedFDeriv ℝ k (chartMonomial (d := d) (l := l)) 0‖ := by
  unfold monomialCoeff
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  have h (i : Fin k) : ‖labelMap I u x J (Pi.single i 1)‖ ≤ 1 := by
    rw [labelMap_basis, Prod.norm_def]
    apply max_le
    · split <;> simp [hu]
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      intro j
      by_cases hj : J j = i <;> simp [hj]
  calc
    _ ≤ ∏ _ : Fin k, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => h i)
    _ = 1 := Finset.prod_const_one

private theorem chartMonomial_labels_smooth {d k l : ℕ} {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (J : Fin l → Fin k) :
    ContDiffAt ℝ k (chartMonomial ∘ labelMap I u x J) 0 := by
  let L := labelMap I u x J
  have hs : ContDiffAt ℝ k chartMonomial (L 0) := by
    rw [map_zero]
    exact chartMonomial_smooth d k l
  exact hs.comp 0 L.contDiff.contDiffAt

/-- In a coefficient of the Ward remainder, each label occurs at the common site or
is used by the lower-arity tensor. -/
theorem wardRemainder_expansion (d k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X : Type} [DecidableEq X] (T : DriftTensors d X)
      (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d),
      (∀ i, ‖u i‖ ≤ 1) →
      ∃ b : X → (l : ℕ) → (Fin l → Fin k) → ℝ,
        (∀ x l J, l = 1 ∨ l = 3 → |b x l J| ≤ M) ∧
        (∀ x l J i, I i ≠ x → (∀ j, J j ≠ i) → b x l J = 0) ∧
        driftWardRemainder T I u w =
          ∑ x ∈ Finset.univ.image I,
            ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
              ∑ J : Fin l → Fin k,
                b x l J * T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J)) := by
  let M := max ‖iteratedFDeriv ℝ k (chartMonomial (d := d) (l := 1)) 0‖
    ‖iteratedFDeriv ℝ k (chartMonomial (d := d) (l := 3)) 0‖
  refine ⟨M, (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro X _ T I u w hu
  let b (x : X) (l : ℕ) (J : Fin l → Fin k) := monomialCoeff I u x J / (l.factorial : ℝ)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x l J hl
    have hfac : (1 : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos l
    have hp : (0 : ℝ) < l.factorial := zero_lt_one.trans_le hfac
    rw [show b x l J = _ from rfl, abs_div, abs_of_pos hp]
    refine (div_le_self (abs_nonneg _) hfac).trans ((monomialCoeff_bound I u x J hu).trans ?_)
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro x l J i hi hJ
    simp [b, monomialCoeff_zero I u x J i hi hJ]
  · let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
    let a (x : X) (l : ℕ) (J : Fin l → Fin k) :=
      T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J))
    let f (x : X) (l : ℕ) (J : Fin l → Fin k) :=
      chartMonomial ∘ labelMap I u x J
    have hf (x : X) (l : ℕ) (J : Fin l → Fin k) : ContDiffAt ℝ k (f x l J) 0 :=
      chartMonomial_labels_smooth I u x J
    have hfun : (fun z : Fin k → ℝ =>
        ∑ x ∈ Finset.univ.image I,
          (Real.sqrt (1 - ‖∑ i, if I i = x then z i • u i else 0‖ ^ 2) - 1) *
            ∑ l ∈ S, (∑ J : Fin l → Fin k, (∏ i, z (J i)) * a x l J) / l.factorial) =
        fun z => ∑ x ∈ Finset.univ.image I, ∑ l ∈ S,
          ∑ J : Fin l → Fin k, (a x l J / l.factorial) • f x l J z := by
      funext z
      simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun J _ => ?_
      rw [show f x l J z = chartMonomial (labelMap I u x J z) from rfl, labelMap_apply]
      unfold chartMonomial DriftWard.chartHeight
      simp only [Function.comp_apply, smul_eq_mul]
      ring
    unfold driftWardRemainder
    change iteratedFDeriv ℝ k (fun z : Fin k → ℝ =>
        ∑ x ∈ Finset.univ.image I,
          (Real.sqrt (1 - ‖∑ i, if I i = x then z i • u i else 0‖ ^ 2) - 1) *
            ∑ l ∈ S, (∑ J : Fin l → Fin k, (∏ i, z (J i)) * a x l J) / l.factorial)
      0 (fun i => Pi.single i 1) = _
    rw [hfun]
    have hs (x : X) (l : ℕ) (J : Fin l → Fin k) :
        ContDiffAt ℝ k (fun z => (a x l J / l.factorial) • f x l J z) 0 :=
      (hf x l J).const_smul _
    rw [iteratedFDeriv_fun_sum_apply (fun x _ =>
      ContDiffAt.sum (fun l _ => ContDiffAt.sum (fun J _ => hs x l J)))]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [iteratedFDeriv_fun_sum_apply (fun l _ => ContDiffAt.sum (fun J _ => hs x l J))]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [iteratedFDeriv_fun_sum_apply (fun J _ => hs x l J)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [iteratedFDeriv_const_smul_apply' (hf x l J), smul_apply]
    have hcomp := DriftWard.iterated_linear_precomp (labelMap I u x J) (x := 0)
      (by rw [map_zero]; exact chartMonomial_smooth d k l)
    change (_ / _ : ℝ) • iteratedFDeriv ℝ k (chartMonomial ∘ labelMap I u x J) 0 _ = _
    rw [hcomp, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change (a x l J / l.factorial) * monomialCoeff I u x J =
      (monomialCoeff I u x J / l.factorial) * a x l J
    ring

end

end SigmaModel.DriftHighPrediction
