module

public import SigmaModel.Proofs.Drift.Ward.Chart
public import SigmaModel.Proofs.Drift.Ward.Jets
public import SigmaModel.Proofs.Stiff.JetStep.Symmetric
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The finite Ward identity for a smooth chart energy

For `ReferenceJetStep` (P2:L3017). The common rotation of L2351–2356 of the first paper,
for an energy with finitely many derivatives. The argument is that of
`SigmaModel/Proofs/Drift/Ward/Finite.lean`, which assumes an analytic energy.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open Filter SigmaModel.DriftWard
open scoped Topology

variable {d k : ℕ} {X : Type} [Fintype X] [DecidableEq X]

private def labelField (I : Fin k → X) (u : Fin k → Amb d) :
    (Fin k → ℝ) →L[ℝ] (X → Amb d) :=
  ∑ i, ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)).smulRight
    (Pi.single (I i) (u i))

omit [Fintype X] in
private theorem labelField_apply (I : Fin k → X) (u : Fin k → Amb d) (z : Fin k → ℝ)
    (x : X) : labelField I u z x = ∑ i, if I i = x then z i • u i else 0 := by
  simp only [labelField, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

omit [Fintype X] in
private theorem labelField_basis (I : Fin k → X) (u : Fin k → Amb d) (i : Fin k) :
    labelField I u (Pi.single i 1) = Pi.single (I i) (u i) := by
  simp [labelField, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]

private theorem iterated_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {l : ℕ} (hf : ContDiffAt ℝ (l + 1 : ℕ) f 0) (b : E) (v : Fin l → E) :
    iteratedFDeriv ℝ l (fun q => fderiv ℝ f q b) 0 v =
      iteratedFDeriv ℝ (l + 1) f 0 (Fin.cons b v) := by
  let A := ContinuousLinearMap.apply ℝ ℝ b
  have h := A.iteratedFDeriv_comp_left
    (hf.fderiv_right (m := (l : WithTop ℕ∞)) (by exact_mod_cast le_rfl)) (i := l) le_rfl
  have he := DFunLike.congr_fun h v
  change iteratedFDeriv ℝ l (fun q => fderiv ℝ f q b) 0 v =
    iteratedFDeriv ℝ l (fderiv ℝ f) 0 v b at he
  rw [he]
  have hs := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := 0) (Fin.snoc v b)
  rw [Fin.init_snoc, Fin.snoc_last] at hs
  rw [← hs, Fin.snoc_eq_cons_rotate]
  exact iteratedFDeriv_perm hf _ (finRotate (l + 1))

private theorem iterated_label_direction {f : (X → Amb d) → ℝ} {l : ℕ}
    (hf : ContDiffAt ℝ (l + 1 : ℕ) f 0) (I : Fin k → X) (u : Fin k → Amb d) (b : X → Amb d)
    (v : Fin l → Fin k → ℝ) :
    iteratedFDeriv ℝ l (fun z => fderiv ℝ f (labelField I u z) b) 0 v =
      iteratedFDeriv ℝ (l + 1) f 0 (Fin.cons b (fun i => labelField I u (v i))) := by
  let A := ContinuousLinearMap.apply ℝ ℝ b
  have hA : ContDiffAt ℝ (l : ℕ) (fun q => fderiv ℝ f q b) 0 :=
    A.contDiff.contDiffAt.comp 0 (hf.fderiv_right (by exact_mod_cast le_rfl))
  have h := iterated_linear_precomp (labelField I u) (x := 0) (j := l)
    (f := fun q => fderiv ℝ f q b) (by simpa only [map_zero] using hA)
  have he := DFunLike.congr_fun h v
  change iteratedFDeriv ℝ l (fun z => fderiv ℝ f (labelField I u z) b) 0 v = _ at he
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero, iterated_direction hf] using he

private theorem diagonal_label_direction {T : DriftTensors d X} {f : (X → Amb d) → ℝ} {l : ℕ}
    (hf : ContDiffAt ℝ (l + 1 : ℕ) f 0) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d)
    (x : X) (hm : T.entry (l + 1) = driftDerivative f) (z : Fin k → ℝ) :
    diagonalTerm (iteratedFDeriv ℝ l
      (fun z => fderiv ℝ f (labelField I u z) (Pi.single x w)) 0) z =
      (∑ J : Fin l → Fin k, (∏ i, z (J i)) *
        T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J))) / l.factorial := by
  let A := iteratedFDeriv ℝ l (fun z => fderiv ℝ f (labelField I u z) (Pi.single x w)) 0
  have hz : (∑ i, z i • (Pi.single i 1 : Fin k → ℝ)) = z := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  unfold diagonalTerm
  change A (fun _ => z) / _ = _
  congr 1
  have hd : A (fun _ => z) =
      ∑ J : Fin l → Fin k, A (fun i => z (J i) • (Pi.single (J i) 1 : Fin k → ℝ)) := by
    calc
      _ = A (fun _ => ∑ i, z i • (Pi.single i 1 : Fin k → ℝ)) :=
        congrArg A (funext fun _ => hz.symm)
      _ = _ := A.map_sum (fun _ i => z i • (Pi.single i 1 : Fin k → ℝ))
  rw [hd]
  apply Finset.sum_congr rfl
  intro J _
  rw [A.map_smul_univ, smul_eq_mul]
  congr 1
  rw [show A (fun i => Pi.single (J i) 1) =
      driftDerivative f (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J)) by
    dsimp only [A]
    rw [iterated_label_direction hf]
    unfold driftDerivative
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [labelField_basis]]
  rw [hm]

/-- The Taylor term of order `l` has the same derivative of order `l` as the function. -/
theorem iterated_taylor_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {l : ℕ} (hf : ContDiffAt ℝ l f 0) :
    iteratedFDeriv ℝ l (diagonalTerm (iteratedFDeriv ℝ l f 0)) 0 = iteratedFDeriv ℝ l f 0 := by
  ext v
  let A := iteratedFDeriv ℝ l f 0
  change iteratedFDeriv ℝ l (fun z => A (fun _ => z) / l.factorial) 0 v = _
  simp_rw [div_eq_inv_mul]
  have hs : ContDiffAt ℝ l (fun z => A (fun _ => z)) 0 :=
    (A.contDiff.comp
      (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)).contDiff).contDiffAt
  change iteratedFDeriv ℝ l (fun z => (l.factorial : ℝ)⁻¹ • A (fun _ => z)) 0 v = _
  rw [iteratedFDeriv_const_smul_apply' hs, smul_apply, A.iteratedFDeriv_comp_diagonal]
  have hp (σ : Equiv.Perm (Fin l)) : A (fun i => v (σ i)) = A v :=
    iteratedFDeriv_perm hf v σ
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  change (l.factorial : ℝ)⁻¹ * ((l.factorial : ℝ) * A v) = A v
  field_simp

private theorem ward_product_jet {k : ℕ} {g a : (Fin k → ℝ) → ℝ}
    (hg : ContDiffAt ℝ k g 0) (ha : ContDiffAt ℝ k a 0) (ha₀ : a 0 = 0)
    (hk : k = 3 ∨ k = 5)
    (he : ∀ l < k, Even l → iteratedFDeriv ℝ l g 0 = 0) :
    iteratedFDeriv ℝ k (fun z => a z * g z) 0 =
      iteratedFDeriv ℝ k (fun z => a z *
        ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
          diagonalTerm (iteratedFDeriv ℝ l g 0) z) 0 := by
  let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
  let P (z : Fin k → ℝ) := ∑ l ∈ S, diagonalTerm (iteratedFDeriv ℝ l g 0) z
  have hP : ContDiff ℝ (k : WithTop ℕ∞) P :=
    ContDiff.sum fun _ _ => diagonalTerm_smooth _
  have hdiff : ∀ j < k, iteratedFDeriv ℝ j (fun z => g z - P z) 0 = 0 := by
    intro j hj
    have hgj : ContDiffAt ℝ j g 0 := hg.of_le (by exact_mod_cast hj.le)
    rw [fun_iteratedFDeriv_sub_apply hgj
      (hP.contDiffAt.of_le (by exact_mod_cast hj.le))]
    unfold P
    rw [iteratedFDeriv_fun_sum_apply (fun _ _ => (diagonalTerm_smooth _).contDiffAt)]
    by_cases hmem : j ∈ S
    · rw [Finset.sum_eq_single j, iterated_taylor_term hgj, sub_self]
      · intro l _ hlj
        exact iterated_diagonalTerm_other _ hlj.symm
      · exact fun h => (h hmem).elim
    · rw [Finset.sum_eq_zero, sub_zero]
      · apply he j hj
        have hnot : j ≠ 1 ∧ j ≠ 3 := by
          simpa [S, hj] using hmem
        apply Nat.even_iff.mpr
        omega
      · intro l hl
        exact iterated_diagonalTerm_other _ (fun h => hmem (h ▸ hl))
  have hzero := iterated_mul_eq_zero ha (hg.sub hP.contDiffAt) ha₀ hdiff
  simp_rw [mul_sub] at hzero
  rw [fun_iteratedFDeriv_sub_apply (ha.mul hg) (ha.mul hP.contDiffAt)] at hzero
  exact sub_eq_zero.mp hzero

/-- The finite Ward identity at order `k = 3, 5` for an energy of class `C^(k+1)` which is even
and invariant under the infinitesimal common rotation in the direction `w`. -/
theorem finite_ward_of_smooth {T : DriftTensors d X} {f : (X → Amb d) → ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f 0) (he : (fun q => f (-q)) =ᶠ[𝓝 0] f) {w : Amb d}
    (hr : (fun q => fderiv ℝ f q (rotationVelocity q w)) =ᶠ[𝓝 0] 0)
    (hk : k = 3 ∨ k = 5) (hm : ∀ l, l = k ∨ (l < k ∧ (l = 1 ∨ l = 3)) →
      T.entry (l + 1) = driftDerivative f) :
    ∀ (I : Fin k → X) (u : Fin k → Amb d), HasSum
      (fun x => T.entry (k + 1) (Fin.cons x I) (Fin.cons w u))
      (-driftWardRemainder T I u w) := by
  classical
  intro I u
  let L := labelField I u
  let v (i : Fin k) := (Pi.single i 1 : Fin k → ℝ)
  let g (x : X) (z : Fin k → ℝ) := fderiv ℝ f (L z) (Pi.single x w)
  let a (x : X) (z : Fin k → ℝ) := chartHeight (L z x) - 1
  have hfl (l : ℕ) (hl : l ≤ k) : ContDiffAt ℝ (l + 1 : ℕ) f 0 :=
    hf.of_le (by exact_mod_cast Nat.succ_le_succ hl)
  have hg (x : X) : ContDiffAt ℝ k (g x) 0 := by
    let A := ContinuousLinearMap.apply ℝ ℝ (Pi.single x w : X → Amb d)
    have hA : ContDiffAt ℝ k (fun q : X → Amb d => fderiv ℝ f q (Pi.single x w)) 0 :=
      A.contDiff.contDiffAt.comp 0 (hf.fderiv_right (by exact_mod_cast le_rfl))
    have hAL : ContDiffAt ℝ k (fun q : X → Amb d => fderiv ℝ f q (Pi.single x w))
        (L (0 : Fin k → ℝ)) := by simpa only [map_zero] using hA
    exact hAL.comp (0 : Fin k → ℝ) L.contDiff.contDiffAt
  have ha₀ (x : X) : a x 0 = 0 := by simp [a, chartHeight]
  have ha (x : X) : ContDiffAt ℝ (k : WithTop ℕ∞) (a x) 0 := by
    let B := (ContinuousLinearMap.proj x : (X → Amb d) →L[ℝ] Amb d).comp L
    have hb : ContDiffAt ℝ (k : WithTop ℕ∞) chartHeight (B 0) := by
      apply chartHeight_smooth
      simp
    exact (hb.comp 0 B.contDiff.contDiffAt).sub contDiffAt_const
  have hor (x : X) (l : ℕ) (hlk : l < k) (hl : Even l) : iteratedFDeriv ℝ l (g x) 0 = 0 := by
    ext b
    change iteratedFDeriv ℝ l (g x) 0 b = 0
    have ho : Odd (l + 1) := by obtain ⟨j, hj⟩ := hl; exact ⟨j, by omega⟩
    rw [iterated_label_direction (hfl l hlk.le),
      iterated_even_eq_zero (hfl l hlk.le) he ho, zero_apply]
  have hrot : (fun z => (∑ x, g x z) + ∑ x, a x z * g x z) =ᶠ[𝓝 0] 0 := by
    have hL : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (L.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [hL.eventually hr] with z hz
    have hv : (∑ x, chartHeight (L z x) • (Pi.single x w : X → Amb d)) =
        rotationVelocity (L z) w := by
      funext x
      simp [rotationVelocity, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hsum := congrArg (fderiv ℝ f (L z)) hv
    rw [map_sum] at hsum
    simp only [map_smul, smul_eq_mul] at hsum
    calc
      _ = ∑ x, chartHeight (L z x) * g x z := by
        simp only [a, sub_mul, one_mul, Finset.sum_sub_distrib]
        ring
      _ = 0 := hsum.trans hz
  have h := DFunLike.congr_fun ((hrot.iteratedFDeriv ℝ k).eq_of_nhds) v
  have hs : ContDiffAt ℝ (k : WithTop ℕ∞) (fun z => ∑ x, g x z) 0 :=
    ContDiffAt.sum fun x _ => hg x
  have ht : ContDiffAt ℝ (k : WithTop ℕ∞) (fun z => ∑ x, a x z * g x z) 0 :=
    ContDiffAt.sum fun x _ => (ha x).mul (hg x)
  rw [fun_iteratedFDeriv_add_apply hs ht, iteratedFDeriv_fun_sum_apply
    (fun x _ => hg x), iteratedFDeriv_fun_sum_apply
    (fun x _ => (ha x).mul (hg x))] at h
  have hscalar : (∑ x, iteratedFDeriv ℝ k (g x) 0 v) +
      (∑ x, iteratedFDeriv ℝ k (fun z => a x z * g x z) 0 v) = 0 := by
    simpa [sum_apply] using h
  clear h
  have htop (x : X) : iteratedFDeriv ℝ k (g x) 0 v =
      T.entry (k + 1) (Fin.cons x I) (Fin.cons w u) := by
    rw [show g x = fun z => fderiv ℝ f (labelField I u z) (Pi.single x w) from rfl,
      iterated_label_direction hf, hm k (Or.inl rfl)]
    unfold driftDerivative
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [v, labelField_basis]
  simp only [htop] at hscalar
  let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
  let P (x : X) (z : Fin k → ℝ) :=
    a x z * ∑ l ∈ S, diagonalTerm (iteratedFDeriv ℝ l (g x) 0) z
  let R (x : X) (z : Fin k → ℝ) :=
    let v := ∑ i, if I i = x then z i • u i else 0
    (Real.sqrt (1 - ‖v‖ ^ 2) - 1) * ∑ l ∈ S,
      (∑ J : Fin l → Fin k, (∏ i, z (J i)) *
        T.entry (l + 1) (Fin.cons x (fun i => I (J i))) (Fin.cons w (fun i => u (J i)))) /
        (l.factorial : ℝ)
  have hPR (x : X) : P x = R x := by
    funext z
    simp only [P, R, a, chartHeight, L, labelField_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_filter.mp hl
    exact diagonal_label_direction (hfl l hl'.2.le) I u w x
      (hm l (Or.inr ⟨hl'.2, by simpa using hl'.1⟩)) z
  have hPC (x : X) : ContDiffAt ℝ (k : WithTop ℕ∞) (P x) 0 :=
    (ha x).mul (ContDiffAt.sum fun _ _ => (diagonalTerm_smooth _).contDiffAt)
  have hrem : (∑ x, iteratedFDeriv ℝ k (fun z => a x z * g x z) 0 v) =
      driftWardRemainder T I u w := by
    simp_rw [ward_product_jet (hg _) (ha _) (ha₀ _) hk (hor _)]
    change (∑ x, iteratedFDeriv ℝ k (P x) 0 v) =
      iteratedFDeriv ℝ k (fun z => ∑ x ∈ Finset.univ.image I, R x z) 0 v
    rw [iteratedFDeriv_fun_sum_apply (fun x _ => hPR x ▸ hPC x), sum_apply]
    have hsub : (∑ x ∈ Finset.univ.image I, iteratedFDeriv ℝ k (P x) 0 v) =
        ∑ x, iteratedFDeriv ℝ k (P x) 0 v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hz : P x = 0 := by
        funext z
        have hne (i : Fin k) : I i ≠ x := fun hi => hx
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp [P, a, L, chartHeight, labelField_apply, hne]
      simp [hz]
    rw [← hsub]
    exact Finset.sum_congr rfl fun x _ => congrArg (fun q => iteratedFDeriv ℝ k q 0 v) (hPR x)
  rw [hrem] at hscalar
  rw [← eq_neg_of_add_eq_zero_left hscalar]
  exact hasSum_fintype _

end

end SigmaModel.ReferenceJetStep
