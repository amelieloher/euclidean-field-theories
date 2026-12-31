module

public import SigmaModel.Proofs.Moves.Bridge
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jet lemmas for x.hist.stepdata/smooth (P2:L1510–1512, L1714–1724, L1760)

General facts on iterated derivatives used for `HistoryRuleSmooth`: a norm bound on a family
of vectors read componentwise, bounds for functions of one site which do not depend on the
number of sites, bounds for determinants of bounded size, and bounds at fixed volume from the
compactness of the unit configurations.
-/

public section

open scoped Matrix
open SigmaModel.Compact

namespace SigmaModel.HistoryRuleSmooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_proj_le {Z : Type*} [Fintype Z] (z : Z) :
    ‖(ContinuousLinearMap.proj z : (Z → F) →L[ℝ] F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using norm_le_pi_norm v z

/-- The jet of a finite family is bounded by a common bound of the jets of its members. -/
theorem norm_iteratedFDeriv_pi_le {Z : Type*} [Fintype Z] {f : V → Z → F} {x : V} {i : ℕ}
    {K : ℝ} (hK : 0 ≤ K) (hf : ContDiffAt ℝ i f x)
    (h : ∀ z, ‖iteratedFDeriv ℝ i (fun v => f v z) x‖ ≤ K) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ K := by
  refine ContinuousMultilinearMap.opNorm_le_bound hK fun w => ?_
  have hP : 0 ≤ ∏ j, ‖w j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK hP)).2 fun z => ?_
  have e : iteratedFDeriv ℝ i (fun v => f v z) x =
      (ContinuousLinearMap.proj z : (Z → F) →L[ℝ] F).compContinuousMultilinearMap
        (iteratedFDeriv ℝ i f x) :=
    (ContinuousLinearMap.proj z : (Z → F) →L[ℝ] F).iteratedFDeriv_comp_left hf le_rfl
  calc ‖iteratedFDeriv ℝ i f x w z‖ = ‖iteratedFDeriv ℝ i (fun v => f v z) x w‖ := by
        rw [e]
        rfl
    _ ≤ ‖iteratedFDeriv ℝ i (fun v => f v z) x‖ * ∏ j, ‖w j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ K * ∏ j, ‖w j‖ := mul_le_mul_of_nonneg_right (h z) hP

/-- A smooth function of one spin has jets on the unit configurations which are bounded
independently of the set of sites. -/
theorem exists_sitewise_jet_bound {n : ℕ} (f0 : Amb n → F)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f0 {0}ᶜ) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Z : Type) [Fintype Z] (x : Z → Amb n), (∀ z, ‖x z‖ = 1) →
      ∀ (z : Z) (i : ℕ), i ≤ m →
        ‖iteratedFDeriv ℝ i (fun v : Z → Amb n => f0 (v z)) x‖ ≤ K := by
  have ho : IsOpen ({0}ᶜ : Set (Amb n)) := isOpen_compl_singleton
  have hsub : Metric.sphere (0 : Amb n) 1 ⊆ {0}ᶜ := fun y hy h => by
    simp [Set.mem_singleton_iff.1 h] at hy
  have hc : ∀ i : ℕ, ∃ c : ℝ, ∀ y ∈ Metric.sphere (0 : Amb n) 1,
      ‖iteratedFDeriv ℝ i f0 y‖ ≤ c := by
    intro i
    have h1 : ContinuousOn (iteratedFDeriv ℝ i f0) {0}ᶜ :=
      (hf.continuousOn_iteratedFDerivWithin (m := i) (WithTop.coe_le_coe.2 le_top)
        ho.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen i ho).symm
    exact (isCompact_sphere (0 : Amb n) 1).exists_bound_of_continuousOn (h1.mono hsub)
  choose c hc using hc
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |c i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro Z _ x hx z i hi
  set P : (Z → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj z with hP
  have hxs : P x ∈ Metric.sphere (0 : Amb n) 1 := by
    simpa [hP] using hx z
  have hop : IsOpen (P ⁻¹' {0}ᶜ) := ho.preimage P.continuous
  have hmem : x ∈ P ⁻¹' {0}ᶜ := hsub hxs
  have e : iteratedFDeriv ℝ i (f0 ∘ P) x =
      (iteratedFDeriv ℝ i f0 (P x)).compContinuousLinearMap fun _ => P := by
    rw [← iteratedFDerivWithin_of_isOpen i hop hmem,
      ← iteratedFDerivWithin_of_isOpen i ho (hsub hxs)]
    exact P.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn hop.uniqueDiffOn (hsub hxs)
      (WithTop.coe_le_coe.2 le_top)
  change ‖iteratedFDeriv ℝ i (f0 ∘ P) x‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : (∏ _j : Fin i, ‖P‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_proj_le z
  refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_
  refine (hc i _ hxs).trans ((le_abs_self _).trans ?_)
  have h2 : |c i| ≤ ∑ i ∈ Finset.range (m + 1), |c i| :=
    Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  linarith

theorem contDiffOn_det {s : Set V} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ι → V → ℝ} {k : WithTop ℕ∞} (ha : ∀ i j, ContDiffOn ℝ k (a i j) s) :
    ContDiffOn ℝ k (fun w => (Matrix.of fun i j => a i j w).det) s := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ha _ _)

/-- A determinant of bounded size with bounded jets of its entries has bounded jets. -/
theorem norm_iteratedFDerivWithin_det_le {s : Set V} (hs : UniqueDiffOn ℝ s) {x : V}
    (hx : x ∈ s) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ι → V → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (a i j) s) {m N : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hN : Fintype.card ι ≤ N)
    (hb : ∀ i j, ∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (a i j) s x‖ ≤ K)
    {k : ℕ} (hk : k ≤ m) :
    ‖iteratedFDerivWithin ℝ k (fun w => (Matrix.of fun i j => a i j w).det) s x‖ ≤
      (N.factorial : ℝ) * ((N : ℝ) + 1) ^ m * K ^ N := by
  have hkt : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hprod : ∀ σ : Equiv.Perm ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∏ i, a (σ i) i w) s :=
    fun σ => contDiffOn_prod fun i _ => ha _ _
  have hterm : ∀ σ : Equiv.Perm ι,
      ‖iteratedFDerivWithin ℝ k (fun w => ∏ i, a (σ i) i w) s x‖ ≤
        ((N : ℝ) + 1) ^ m * K ^ N := by
    intro σ
    refine (norm_iteratedFDerivWithin_prod_le (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (fun i _ => ha (σ i) i) hs hx hkt).trans ?_
    have h1 : ∀ p ∈ (Finset.univ : Finset ι).sym k,
        (((p : Multiset ι).countPerms : ℕ) : ℝ) *
          ∏ i, ‖iteratedFDerivWithin ℝ ((p : Multiset ι).count i) (a (σ i) i) s x‖ ≤
        (((p : Multiset ι).countPerms : ℕ) : ℝ) * K ^ Fintype.card ι := by
      intro p _
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hb _ _ _ ?_
      refine le_trans ?_ hk
      exact (Multiset.count_le_card _ _).trans_eq p.2
    refine (Finset.sum_le_sum h1).trans ?_
    have h2 := Finset.sum_pow (s := (Finset.univ : Finset ι)) (fun _ => (1 : ℝ)) k
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Multiset.map_const',
      Multiset.prod_replicate, one_pow] at h2
    rw [← Finset.sum_mul]
    have h3 : (Fintype.card ι : ℝ) ^ k ≤ ((N : ℝ) + 1) ^ m := by
      have h4 : (Fintype.card ι : ℝ) ≤ (N : ℝ) + 1 := by
        have : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 k).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) hk)
    refine mul_le_mul ((le_of_eq ?_).trans h3) (pow_le_pow_right₀ hK hN)
      (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _)
    convert h2.symm
    congr!
  have e : (fun w => (Matrix.of fun i j => a i j w).det) =
      fun w => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, a (σ i) i w := by
    funext w
    simp [Matrix.det_apply']
  rw [e, iteratedFDerivWithin_fun_sum_apply hs hx (fun σ _ =>
    (((hprod σ).const_smul _).of_le hkt).contDiffWithinAt hx)]
  refine (norm_sum_le _ _).trans ?_
  have h5 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      ‖iteratedFDerivWithin ℝ k (fun w => ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, a (σ i) i w)
        s x‖ ≤ ((N : ℝ) + 1) ^ m * K ^ N := by
    intro σ _
    rw [show (fun w => ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, a (σ i) i w) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • fun w => ∏ i, a (σ i) i w from rfl,
      iteratedFDerivWithin_const_smul_apply (((hprod σ).of_le hkt).contDiffWithinAt hx) hs hx,
      norm_smul]
    have h6 : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h6, one_mul]
    exact hterm σ
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (by positivity) _)
    (pow_nonneg (by linarith) _))
  exact_mod_cast Nat.factorial_le hN

/-- At fixed volume a smooth function of the spins has bounded jets. -/
theorem exists_config_jet_bound {X : Type*} [Fintype X] {n : ℕ} {U : Config X n → F}
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U)
      (ambientChart (Set.univ : Set (Config X n)))) (m : ℕ) :
    ∃ D : ℝ, ∀ q : Config X n,
      ‖iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))‖ ≤ D := by
  have ho : IsOpen (ambientChart (Set.univ : Set (Config X n))) := isOpen_chart
  have h1 : ContinuousOn (iteratedFDeriv ℝ m (normalizedExtension U))
      (ambientChart (Set.univ : Set (Config X n))) :=
    (h.continuousOn_iteratedFDerivWithin (m := m) (WithTop.coe_le_coe.2 le_top)
      ho.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen m ho).symm
  have h2 : Continuous fun q : Config X n => fun x => (q x : Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h3 := h1.comp_continuous h2 fun q => ambient_mem_chart q
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn h3.continuousOn
  exact ⟨D, fun q => hD q (Set.mem_univ q)⟩

/-- A jet in unit directions is bounded by the norm of the derivative. -/
theorem norm_jet_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Config X n → F) (q : Config X n) {m : ℕ} (I : Fin m → X) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {D : ℝ}
    (h : ‖iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))‖ ≤ D) :
    ‖jet U q I v‖ ≤ D := by
  have h1 : (∏ i, ‖(Pi.single (I i) (v i) : X → Amb n)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
      (Pi.norm_single (G := fun _ : X => Amb n) (v i)).trans_le (hv i)
  unfold jet
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans h

end SigmaModel.HistoryRuleSmooth
