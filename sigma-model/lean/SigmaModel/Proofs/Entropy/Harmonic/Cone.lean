module

public import SigmaModel.Proofs.Entropy.Harmonic.Sign
public import SigmaModel.Proofs.Entropy.Harmonic.CompactTests
public import SigmaModel.Proofs.Entropy.Harmonic.Coefficients
public import SigmaModel.Proofs.Stable.Comparison.CoefficientNorm

/-! # Finite profile evaluations control the coefficient norm (P2:L5381–5397). -/

public section

open MvPolynomial Finset Set

namespace SigmaModel.EntropyHarmonic

noncomputable section

private def lapLinear {A : Type*} {n : ℕ} (a : A) :
    MvPolynomial (A × Fin n) ℝ →ₗ[ℝ] MvPolynomial (A × Fin n) ℝ :=
  ∑ i : Fin n, (pderiv (a, i)).toLinearMap.comp (pderiv (a, i)).toLinearMap

private theorem lapLinear_apply {A : Type*} {n : ℕ} (a : A)
    (P : MvPolynomial (A × Fin n) ℝ) :
    lapLinear a P = profileLaplacian a P := by
  simp [lapLinear, profileLaplacian, LinearMap.sum_apply]

private theorem lap_smul {A : Type*} {n : ℕ} (a : A)
    (t : ℝ) (P : MvPolynomial (A × Fin n) ℝ) :
    profileLaplacian a (t • P) = t • profileLaplacian a P := by
  simp only [← lapLinear_apply, map_smul]

private theorem compact_coeff_unit {I : Type*} [Fintype I] :
    IsCompact {c : I → ℝ | (∑ i, ‖c i‖) = 1} := by
  classical
  have hc : Continuous (fun c : I → ℝ => ∑ i, ‖c i‖) := by fun_prop
  refine (isCompact_Icc (a := fun _ : I => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro c hc'
  have hle (i : I) : ‖c i‖ ≤ 1 := by
    rw [← show (∑ j, ‖c j‖) = 1 from hc']
    exact single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  exact ⟨fun i => (abs_le.mp (by simpa [Real.norm_eq_abs] using hle i)).1,
    fun i => (abs_le.mp (by simpa [Real.norm_eq_abs] using hle i)).2⟩

private theorem continuous_eval_fromCoeffs {σ : Type*} [Finite σ] {m : ℕ}
    (u : σ → ℝ) :
    Continuous (fun c : DegreeIndices σ m → ℝ => eval u (fromCoeffs c)) := by
  simp only [fromCoeffs, map_sum, eval_monomial]
  fun_prop

private theorem continuous_lap_fromCoeffs {A : Type*} [Fintype A] {n m : ℕ} (a : A) :
    Continuous (fun c : DegreeIndices (A × Fin n) m → ℝ =>
      rotorCoeffNorm (profileLaplacian a (fromCoeffs c))) := by
  have h (c : DegreeIndices (A × Fin n) m → ℝ) :
      profileLaplacian a (fromCoeffs c) =
        ∑ s, c s • profileLaplacian a (monomial s.1 1) := by
    simp only [← lapLinear_apply, fromCoeffs, map_sum, ← map_smul]
    congr 1
    funext s
    congr 1
    simp
  simp_rw [h]
  exact continuous_coeffNorm_sum _

private theorem trace_sum_nonneg {A : Type*} [Fintype A] {n : ℕ}
    (P : MvPolynomial (A × Fin n) ℝ) :
    0 ≤ ∑ a, rotorCoeffNorm (profileLaplacian a P) :=
  sum_nonneg fun _ _ => coeffNorm_nonneg _

private theorem trace_sum_zero {A : Type*} [Fintype A] {n : ℕ}
    (P : MvPolynomial (A × Fin n) ℝ)
    (h : (∑ a, rotorCoeffNorm (profileLaplacian a P)) = 0) :
    ∀ a, profileLaplacian a P = 0 := by
  intro a
  apply (coeffNorm_eq_zero _).mp
  exact (sum_eq_zero_iff_of_nonneg (fun a _ => coeffNorm_nonneg (profileLaplacian a P))).mp
    h a (mem_univ a)

private theorem admissible_nonempty (A : Type*) {n : ℕ} (hn : 0 < n) :
    Nonempty {u : A × Fin n → ℝ // AdmissibleProfile u} := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨fun _ => 1, ⟨⟨EuclideanSpace.single i 1, by simp⟩, fun a => ?_⟩⟩⟩
  simp [PiLp.single_apply]

private theorem unit_sign {A : Type*} [Fintype A] {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (c : DegreeIndices (A × Fin n) m → ℝ) (hc : (∑ s, ‖c s‖) = 1) :
    0 < ∑ a, rotorCoeffNorm (profileLaplacian a (fromCoeffs c)) ∨
      ∃ u : {u : A × Fin n → ℝ // AdmissibleProfile u}, 0 < eval u.1 (fromCoeffs c) := by
  by_cases ht : 0 < ∑ a, rotorCoeffNorm (profileLaplacian a (fromCoeffs c))
  · exact Or.inl ht
  · right
    by_contra he
    push Not at he
    have hz := EntropyHarmonicSign.proof n m hn hm A (fromCoeffs c)
      (fromCoeffs_homogeneous c)
      (trace_sum_zero _ (le_antisymm (le_of_not_gt ht) (trace_sum_nonneg _)))
      (fun u hu => he ⟨u, hu⟩)
    have hh := coeffNorm_fromCoeffs c
    rw [hz, hc] at hh
    simp [rotorCoeffNorm] at hh

private theorem fixed_labels {A : Type*} [Fintype A] {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) :
    ∃ (C : ℝ), 0 < C ∧ ∃ U : Finset (A × Fin n → ℝ),
      (∀ u ∈ U, AdmissibleProfile u) ∧
      ∀ P : MvPolynomial (A × Fin n) ℝ, P.IsHomogeneous m →
        rotorCoeffNorm P ≤ C * ((∑ u ∈ U, max (eval u P) 0) +
          ∑ a, rotorCoeffNorm (profileLaplacian a P)) := by
  classical
  let I := {u : A × Fin n → ℝ // AdmissibleProfile u}
  let K : Set (DegreeIndices (A × Fin n) m → ℝ) := {c | (∑ s, ‖c s‖) = 1}
  let B (c : DegreeIndices (A × Fin n) m → ℝ) :=
    ∑ a, rotorCoeffNorm (profileLaplacian a (fromCoeffs c))
  let T (u : I) (c : DegreeIndices (A × Fin n) m → ℝ) := eval u.1 (fromCoeffs c)
  let : Nonempty I := admissible_nonempty A (by omega)
  obtain ⟨V, δ, hδ, hV⟩ := finite_positive_tests (K := K) compact_coeff_unit B T
    (continuous_finsetSum _ fun a _ => continuous_lap_fromCoeffs a)
    (fun c _ => trace_sum_nonneg _) (fun u => continuous_eval_fromCoeffs u.1)
    (fun c hc => unit_sign hn hm c hc)
  let U := V.map (⟨Subtype.val, Subtype.val_injective⟩ : I ↪ (A × Fin n → ℝ))
  refine ⟨δ⁻¹, inv_pos.mpr hδ, U, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, _, rfl⟩ := mem_map.mp hu
    exact v.2
  · intro P hP
    by_cases hp : P = 0
    · simp [hp, rotorCoeffNorm, profileLaplacian]
    let r := rotorCoeffNorm P
    have hr : 0 < r := lt_of_le_of_ne (coeffNorm_nonneg P)
      (Ne.symm (fun h => hp ((coeffNorm_eq_zero P).mp h)))
    let c : DegreeIndices (A × Fin n) m → ℝ := fun s => r⁻¹ * P.coeff s.1
    have hc : fromCoeffs c = r⁻¹ • P := by
      rw [fromCoeffs_smul, fromCoeffs_reconstruct hP]
    have hKc : c ∈ K := by
      change (∑ s, ‖c s‖) = 1
      rw [← coeffNorm_fromCoeffs, hc, coeffNorm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have hh := hV c hKc
    change δ ≤ (∑ u ∈ V, max (eval u.1 (fromCoeffs c)) 0) + B c at hh
    rw [show B c = ∑ a, rotorCoeffNorm (profileLaplacian a (fromCoeffs c)) from rfl] at hh
    have heval (u : I) : max (eval u.1 (r⁻¹ • P)) 0 = r⁻¹ * max (eval u.1 P) 0 := by
      rw [smul_eval, mul_max_of_nonneg _ _ (inv_pos.mpr hr).le, mul_zero]
    simp_rw [hc, lap_smul, coeffNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      heval, ← mul_sum] at hh
    rw [← mul_add] at hh
    have hh' := (le_inv_mul_iff₀ hr).mp hh
    rw [mul_comm r δ] at hh'
    apply (le_inv_mul_iff₀ hδ).mpr
    simpa [U, sum_map] using hh'

private theorem lap_rename {A B : Type*} {n : ℕ}
    (e : A ≃ B) (a : A) (P : MvPolynomial (A × Fin n) ℝ) :
    profileLaplacian (e a) (rename (e.prodCongr (Equiv.refl (Fin n))) P) =
      rename (e.prodCongr (Equiv.refl (Fin n))) (profileLaplacian a P) := by
  let E := e.prodCongr (Equiv.refl (Fin n))
  unfold profileLaplacian
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change pderiv (E (a, i)) (pderiv (E (a, i)) (rename E P)) = _
  rw [pderiv_rename E.injective, pderiv_rename E.injective]

private theorem pull_admissible {A B : Type*} {n : ℕ}
    (e : A ≃ B) {u : B × Fin n → ℝ} (hu : AdmissibleProfile u) :
    AdmissibleProfile (u ∘ e.prodCongr (Equiv.refl (Fin n))) := by
  obtain ⟨q, hq⟩ := hu
  exact ⟨q, fun a => hq (e a)⟩

private theorem transport_labels {A B : Type*} [Fintype A] [Fintype B] {n m : ℕ}
    (e : A ≃ B) (C : ℝ) (U : Finset (B × Fin n → ℝ))
    (hU : ∀ u ∈ U, AdmissibleProfile u)
    (h : ∀ P : MvPolynomial (B × Fin n) ℝ, P.IsHomogeneous m →
      rotorCoeffNorm P ≤ C * ((∑ u ∈ U, max (eval u P) 0) +
        ∑ b, rotorCoeffNorm (profileLaplacian b P))) :
    ∃ V : Finset (A × Fin n → ℝ), (∀ u ∈ V, AdmissibleProfile u) ∧
      ∀ P : MvPolynomial (A × Fin n) ℝ, P.IsHomogeneous m →
        rotorCoeffNorm P ≤ C * ((∑ u ∈ V, max (eval u P) 0) +
          ∑ a, rotorCoeffNorm (profileLaplacian a P)) := by
  classical
  let E := e.prodCongr (Equiv.refl (Fin n))
  let f : (B × Fin n → ℝ) ↪ (A × Fin n → ℝ) :=
    ⟨fun u => u ∘ E, fun u v he => funext fun x => by
      obtain ⟨y, rfl⟩ := E.surjective x
      exact congrFun he y⟩
  refine ⟨U.map f, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    exact pull_admissible e (hU v hv)
  · intro P hP
    have hh := h (rename E P) hP.rename_isHomogeneous
    rw [StableComparison.rotorCoeffNorm_rename _ E.injective] at hh
    have htrace : (∑ b, rotorCoeffNorm (profileLaplacian b (rename E P))) =
        ∑ a, rotorCoeffNorm (profileLaplacian a P) := by
      rw [← e.sum_comp (fun b => rotorCoeffNorm (profileLaplacian b (rename E P)))]
      apply sum_congr rfl
      intro a _
      rw [show profileLaplacian (e a) (rename E P) = rename E (profileLaplacian a P)
        from lap_rename e a P, StableComparison.rotorCoeffNorm_rename _ E.injective]
    rw [htrace] at hh
    rw [sum_map]
    change rotorCoeffNorm P ≤ C * ((∑ u ∈ U, max (eval (u ∘ E) P) 0) +
      ∑ a, rotorCoeffNorm (profileLaplacian a P))
    simpa only [eval_rename] using hh

end

end SigmaModel.EntropyHarmonic

namespace SigmaModel

theorem EntropyHarmonicCone.proof : EntropyHarmonicCone.Stmt := by
  intro n m k hn hm
  obtain ⟨C, hC, U, hU, h⟩ := EntropyHarmonic.fixed_labels (A := Fin k) hn hm
  refine ⟨C, hC, ?_⟩
  intro A _ hcard
  let e : A ≃ Fin k := Fintype.equivFinOfCardEq hcard
  exact EntropyHarmonic.transport_labels e C U hU h

end SigmaModel
