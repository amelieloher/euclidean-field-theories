module

public import SigmaModel.Proofs.Euclid.Recursion.JetWords

/-!
# Scalar components of the Faà di Bruno chain rule
P2:L2625–2633. A derivative through the parameter projection contributes
only in a singleton block. The other components are derivatives of the path.
-/

public section

open Finset
open scoped Topology

namespace SigmaModel.EuclidRecursion

noncomputable section

open Bg.RotationWords

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {d : ℕ}

theorem partial_ofFn {F : (κ → ℝ) → ℝ} {θ : κ → ℝ} {n : ℕ}
    (v : Fin n → κ) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F θ) :
    euclidParamPartial F (List.ofFn v) θ =
      iteratedFDeriv ℝ n F θ (fun i => Pi.single (v i) 1) := by
  rw [partial_word, List.map_ofFn]
  exact directionWord_ofFn_at _ _ _ _ (hF.of_le (by simp))

private theorem word_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (l : List V) :
    directionWord (v :: l) (id : V → V) =
      if l = [] then (fun _ => v) else (fun _ => 0) := by
  induction l generalizing v with
  | nil => simp [directionWord, fderiv_id]
  | cons u l ih =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    change (fun q => fderiv ℝ (directionWord (u :: l) id) q v) = _
    rw [ih]
    split_ifs <;> simp

private theorem derivative_id {n : ℕ} (hn : 0 < n) (v : Fin n → κ)
    (θ : κ → ℝ) :
    iteratedFDeriv ℝ n (id : (κ → ℝ) → (κ → ℝ)) θ (fun i => Pi.single (v i) 1) =
      if n = 1 then Pi.single (v ⟨0,hn⟩) 1 else 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← directionWord_ofFn_at _ _ _ _ (by fun_prop), List.ofFn_succ, word_id]
  cases n <;> simp

theorem path_derivative_coordinates {P : (κ → ℝ) → EuclidCoords ι d}
    {θ : κ → ℝ} (hP : ContDiffAt ℝ (⊤ : ℕ∞) P θ)
    {n : ℕ} (hn : 0 < n) (v : Fin n → κ) :
    iteratedFDeriv ℝ n (fun u => (u,P u)) θ (fun i => Pi.single (v i) 1) =
      ∑ o : Option (EuclidCoord ι d),
        match o with
        | none => (if n = 1 then (1 : ℝ) else 0) •
            jetDirection (Sum.inl (v ⟨0,hn⟩))
        | some c => euclidParamPartial (fun u => P u c) (List.ofFn v) θ •
            jetDirection (Sum.inr c) := by
  change iteratedFDeriv ℝ n (fun u => (id u,P u)) θ (fun i => Pi.single (v i) 1) = _
  rw [iteratedFDeriv_prodMk (show ContDiffAt ℝ (⊤ : ℕ∞) id θ by fun_prop) hP (by simp)]
  simp only [ContinuousMultilinearMap.prod_apply, Fintype.sum_option, jetDirection,
    Prod.smul_mk, smul_zero]
  congr 1
  · simp only [Prod.fst_sum, sum_const_zero, add_zero]
    rw [derivative_id hn v θ]
    split_ifs <;> simp
  · ext c
    simp only [Prod.snd_sum, zero_add, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
    have hP' := (contDiffAt_pi.mp hP) c
    rw [partial_ofFn v hP']
    have h := (ContinuousLinearMap.proj (R := ℝ) c).iteratedFDeriv_comp_left hP
      (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have he := congrArg (fun L : ContinuousMultilinearMap ℝ
      (fun _ : Fin n => κ → ℝ) ℝ => L (fun i => Pi.single (v i) 1)) h
    simpa [Pi.single_apply, Finset.sum_ite_eq', Function.comp_def] using he.symm

theorem mixed_append (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (J J' : List (κ ⊕ EuclidCoord ι d)) :
    euclidMixed W (J ++ J') = euclidMixed (euclidMixed W J') J := by
  induction J with
  | nil => rfl
  | cons j J ih => cases j <;> simp only [List.cons_append, euclidMixed, ih]

/-- The outer multilinear derivative, evaluated at coordinate directions,
is the corresponding mixed jet. -/
theorem outer_jet {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hW : EuclidParamTest U W) {θ : κ → ℝ} (hθ : θ ∈ U) (z : EuclidCoords ι d)
    (k : κ) {n : ℕ} (v : Fin n → κ ⊕ EuclidCoord ι d) :
    iteratedFDeriv ℝ n (Function.uncurry (euclidJet W [k] [])) (θ,z)
      (jetDirection ∘ v) = euclidMixed W (List.ofFn v ++ [Sum.inl k]) θ z := by
  have hs := mixed_smooth hW.1 hW.2.1 [Sum.inl k]
  have hpt : (θ,z) ∈ U ×ˢ (Set.univ : Set (EuclidCoords ι d)) := ⟨hθ, Set.mem_univ z⟩
  have hsa := hs.contDiffAt ((hW.1.prod isOpen_univ).mem_nhds hpt)
  have h := mixed_word hW.1 hs (List.ofFn v) hpt
  rw [List.map_ofFn, directionWord_ofFn_at _ _ _ _ (hsa.of_le (by simp))] at h
  rw [mixed_append]
  exact h.symm

end

end SigmaModel.EuclidRecursion
