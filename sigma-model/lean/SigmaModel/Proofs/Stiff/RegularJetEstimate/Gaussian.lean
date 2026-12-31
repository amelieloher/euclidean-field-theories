module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# `RegularJetEstimate`: the Gaussian terms and the finite map

P2:L2591, L2731–2736. The Gaussian expressions of the scaled potential are polynomials in the
coarse coordinates. With `t = 1/b`, the derivative of order `m` of the finite map is
`b^(m/2-1)` times the derivative of the second order expansion of the free energy: the sixth
derivative of the first Gaussian term vanishes, as that of the quadratic does at orders four
and six.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff
open scoped Matrix ENNReal

namespace SigmaModel.RegularJetEstimate

/-- A homogeneous smooth function has no derivative at zero of any other order. -/
theorem iteratedFDeriv_eq_zero_of_homogeneous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {k n : ℕ} (hkn : k ≠ n)
    (hhom : ∀ x, f ((2 : ℝ) • x) = (2 : ℝ)^k • f x) : iteratedFDeriv ℝ n f 0 = 0 := by
  have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set g : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E with hg
  have h1 := g.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞)) hf 0 hn
  have h2 : f ∘ g = fun x => (2 : ℝ)^k • f x := funext fun x => hhom x
  rw [h2, map_zero] at h1
  ext v
  have h3 := congrArg (fun M => M v) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
  have h4 : iteratedFDeriv ℝ n (fun x => (2 : ℝ)^k • f x) 0 =
      (2 : ℝ)^k • iteratedFDeriv ℝ n f 0 :=
    iteratedFDeriv_const_smul_apply' (hf.of_le hn).contDiffAt
  have h5 : (iteratedFDeriv ℝ n f 0) (fun i => g (v i)) =
      (2 : ℝ)^n • iteratedFDeriv ℝ n f 0 v := by
    have h := (iteratedFDeriv ℝ n f 0).map_smul_univ (fun _ => (2 : ℝ)) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  rw [h4, h5] at h3
  change (2 : ℝ)^k • iteratedFDeriv ℝ n f 0 v = (2 : ℝ)^n • iteratedFDeriv ℝ n f 0 v at h3
  have h6 : ((2 : ℝ)^k - (2 : ℝ)^n) • iteratedFDeriv ℝ n f 0 v = 0 := by
    rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.mp h6 with h7 | h7
  · exact absurd (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (sub_eq_zero.mp h7)) hkn
  · exact h7

/-- The coarse field as a linear function of its coordinates. -/
@[expose] noncomputable def fieldEquiv (Y : Type) [Fintype Y] (d : ℕ) :
    (Y × Fin d → ℝ) ≃L[ℝ] (Y → Amb d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := coordField
      invFun := fun v c => v c.1 c.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {Y X κ ι : Type}

theorem fieldEquiv_apply [Fintype Y] {d : ℕ} (θ : Y × Fin d → ℝ) :
    fieldEquiv Y d θ = coordField θ := rfl

theorem fieldEquiv_symm_apply [Fintype Y] {d : ℕ} (v : Y → Amb d) (c : Y × Fin d) :
    (fieldEquiv Y d).symm v c = v c.1 c.2 := rfl

/-! ### Gaussian averages of polynomials -/

/-- The average of a polynomial over the second block of variables. -/
@[expose] noncomputable def polyMean [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (P : MvPolynomial (κ ⊕ ι) ℝ) (θ : κ → ℝ) : ℝ :=
  ∫ z, MvPolynomial.eval (Sum.elim θ z) P ∂Bg.gaussianCoords 0 C

theorem integrable_monomial_gaussian [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (e : ι → ℕ) : Integrable (fun z => ∏ i, z i ^ e i) (Bg.gaussianCoords 0 C) := by
  have : IsGaussian (Bg.gaussianCoords (0 : ι → ℝ) C) := by
    unfold Bg.gaussianCoords
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).continuous.measurable
  have hn : Integrable (fun z : ι → ℝ => ‖z‖ ^ (∑ i, e i)) (Bg.gaussianCoords 0 C) := by
    rcases Nat.eq_zero_or_pos (∑ i, e i) with h | h
    · simp [h]
    · exact (IsGaussian.memLp_id (Bg.gaussianCoords (0 : ι → ℝ) C) (∑ i, e i : ℕ)
        (ENNReal.natCast_ne_top _)).integrable_norm_pow h.ne'
  refine hn.mono' (continuous_finsetProd _ fun i _ =>
    (continuous_apply i).pow _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem eval_split [Fintype κ] [Fintype ι] (P : MvPolynomial (κ ⊕ ι) ℝ) (θ : κ → ℝ)
    (z : ι → ℝ) :
    MvPolynomial.eval (Sum.elim θ z) P = ∑ s ∈ P.support,
      (P.coeff s * ∏ a, θ a ^ s (.inl a)) * ∏ i, z i ^ s (.inr i) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_sum_type, mul_assoc]
  rfl

theorem integrable_eval [Fintype κ] [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (P : MvPolynomial (κ ⊕ ι) ℝ) (θ : κ → ℝ) :
    Integrable (fun z => MvPolynomial.eval (Sum.elim θ z) P) (Bg.gaussianCoords 0 C) := by
  simp only [eval_split]
  exact integrable_finsetSum _ fun s _ => (integrable_monomial_gaussian C _).const_mul _

theorem polyMean_eq [Fintype κ] [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (P : MvPolynomial (κ ⊕ ι) ℝ) :
    polyMean C P = fun θ => ∑ s ∈ P.support,
      (P.coeff s * ∫ z, ∏ i, z i ^ s (.inr i) ∂Bg.gaussianCoords 0 C) *
        ∏ a, θ a ^ s (.inl a) := by
  funext θ
  unfold polyMean
  simp only [eval_split]
  rw [integral_finsetSum _ fun s _ => (integrable_monomial_gaussian C _).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul]
  ring

theorem contDiff_polyMean [Fintype κ] [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (P : MvPolynomial (κ ⊕ ι) ℝ) : ContDiff ℝ (⊤ : ℕ∞) (polyMean C P) := by
  rw [polyMean_eq]
  exact ContDiff.sum fun s _ => contDiff_const.mul
    (contDiff_prod fun a _ => (contDiff_apply ℝ ℝ a).pow _)

/-- The average of a polynomial of degree less than `n` has no derivative of order `n`. -/
theorem iteratedFDeriv_polyMean_eq_zero [Fintype κ] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (P : MvPolynomial (κ ⊕ ι) ℝ) {n : ℕ} (hP : P.totalDegree < n) :
    iteratedFDeriv ℝ n (polyMean C P) 0 = 0 := by
  have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hs : ∀ s ∈ P.support, ContDiff ℝ (⊤ : ℕ∞) fun θ : κ → ℝ =>
      (P.coeff s * ∫ z, ∏ i, z i ^ s (.inr i) ∂Bg.gaussianCoords 0 C) *
        ∏ a, θ a ^ s (.inl a) := fun s _ =>
    contDiff_const.mul (contDiff_prod fun a _ => (contDiff_apply ℝ ℝ a).pow _)
  rw [polyMean_eq, iteratedFDeriv_fun_sum_apply
    (fun s hs' => ((hs s hs').of_le hn).contDiffAt)]
  refine Finset.sum_eq_zero fun s hs' => ?_
  refine iteratedFDeriv_eq_zero_of_homogeneous (hs s hs') (k := ∑ a, s (.inl a)) ?_ fun θ => ?_
  · have h1 : ∑ a, s (.inl a) ≤ s.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    have h2 := MvPolynomial.le_totalDegree hs'
    omega
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring

/-- The second Gaussian term is a combination of averages of polynomials. -/
theorem gaussianTerms_eq [Fintype κ] [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (P₂ P₄ : MvPolynomial (κ ⊕ ι) ℝ) (θ : κ → ℝ) :
    gaussianTerms C (fun y => (MvPolynomial.eval (Sum.elim θ y) P₂,
        MvPolynomial.eval (Sum.elim θ y) P₄)) =
      (polyMean C P₂ θ, polyMean C P₄ θ -
        (polyMean C (P₂^2) θ - (polyMean C P₂ θ)^2) / 2) := by
  have : IsGaussian (Bg.gaussianCoords (0 : ι → ℝ) C) := by
    unfold Bg.gaussianCoords
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).continuous.measurable
  have h1 := integrable_eval C P₂ θ
  have h2 : Integrable (fun z => MvPolynomial.eval (Sum.elim θ z) P₂ ^ 2)
      (Bg.gaussianCoords 0 C) :=
    (integrable_eval C (P₂^2) θ).congr (ae_of_all _ fun z => map_pow _ _ _)
  have h3 : polyMean C (P₂^2) θ =
      ∫ z, MvPolynomial.eval (Sum.elim θ z) P₂ ^ 2 ∂Bg.gaussianCoords 0 C := by
    unfold polyMean
    simp only [map_pow]
  have h4 : ∫ z, (MvPolynomial.eval (Sum.elim θ z) P₂ - polyMean C P₂ θ)^2
        ∂Bg.gaussianCoords 0 C =
      polyMean C (P₂^2) θ - (polyMean C P₂ θ)^2 := by
    set a := polyMean C P₂ θ with ha
    have he : (fun z => (MvPolynomial.eval (Sum.elim θ z) P₂ - a)^2) = fun z =>
        (MvPolynomial.eval (Sum.elim θ z) P₂ ^ 2 -
          (2 * a) * MvPolynomial.eval (Sum.elim θ z) P₂) + a^2 := by
      funext z
      ring
    have h5 : ∫ z, MvPolynomial.eval (Sum.elim θ z) P₂ ∂Bg.gaussianCoords 0 C = a := rfl
    have h6 : Integrable (fun z => MvPolynomial.eval (Sum.elim θ z) P₂ ^ 2 -
        (2 * a) * MvPolynomial.eval (Sum.elim θ z) P₂) (Bg.gaussianCoords 0 C) :=
      h2.sub (h1.const_mul _)
    rw [he, integral_add h6 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const, h3, h5]
    simp only [probReal_univ, one_smul]
    ring
  unfold gaussianTerms
  change (polyMean C P₂ θ, polyMean C P₄ θ -
    (∫ z, (MvPolynomial.eval (Sum.elim θ z) P₂ - polyMean C P₂ θ)^2
      ∂Bg.gaussianCoords 0 C) / 2) = _
  rw [h4]

/-! ### The finite map -/

variable [Fintype Y]

/-- The bilinear form of a matrix on fields. -/
noncomputable def fieldForm (d : ℕ) (S : Matrix Y Y ℝ) :
    (Y → Amb d) →L[ℝ] (Y → Amb d) →L[ℝ] ℝ :=
  ∑ x, ∑ y, S x y • (innerSL ℝ (E := Amb d)).bilinearComp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) x)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) y)

theorem fieldForm_apply {d : ℕ} (S : Matrix Y Y ℝ) (u v : Y → Amb d) :
    fieldForm d S u v = ∑ x, ∑ y, S x y * inner ℝ (u x) (v y) := by
  simp [fieldForm, sum_apply]

/-- The quadratic of a matrix. -/
@[expose] noncomputable def fieldQuad (d : ℕ) (S : Matrix Y Y ℝ) (v : Y → Amb d) : ℝ :=
  (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2

theorem contDiff_fieldQuad (d : ℕ) (S : Matrix Y Y ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fieldQuad d S) := by
  unfold fieldQuad
  refine (ContDiff.sum fun x _ => ContDiff.sum fun y _ => contDiff_const.mul ?_).div_const _
  exact (contDiff_apply ℝ (Amb d) x).inner ℝ (contDiff_apply ℝ (Amb d) y)

theorem iteratedFDeriv_fieldQuad_eq_zero (d : ℕ) (S : Matrix Y Y ℝ) {n : ℕ} (hn : n ≠ 2) :
    iteratedFDeriv ℝ n (fieldQuad d S) 0 = 0 := by
  refine iteratedFDeriv_eq_zero_of_homogeneous (contDiff_fieldQuad d S) (k := 2)
    (Ne.symm hn) fun v => ?_
  simp only [fieldQuad, Pi.smul_apply, inner_smul_left, inner_smul_right, smul_eq_mul]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [conj_trivial]
  ring

theorem iteratedFDeriv_two_fieldQuad [DecidableEq Y] (d : ℕ) (S : Matrix Y Y ℝ)
    (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    iteratedFDeriv ℝ 2 (fieldQuad d S) 0 (fun i => Pi.single (I i) (w i)) =
      (S (I 0) (I 1) + S (I 1) (I 0)) / 2 * inner ℝ (w 0) (w 1) := by
  set B := fieldForm d S with hB
  have hq : fieldQuad d S = fun v => (1/2 : ℝ) * B v v := by
    funext v
    rw [hB, fieldForm_apply, fieldQuad]
    ring
  have h1 : fderiv ℝ (fieldQuad d S) = fun v => (1/2 : ℝ) • (B v + B.flip v) := by
    funext v
    have h : HasFDerivAt (fun v => (1/2 : ℝ) * B v v) ((1/2 : ℝ) • (B v + B.flip v)) v := by
      have h := (B.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
      refine (h.const_mul (1/2 : ℝ)).congr_fderiv ?_
      ext1 u
      simp
    rw [hq]
    exact h.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fieldQuad d S)) 0 = (1/2 : ℝ) • (B + B.flip) := by
    rw [h1]
    exact ((B + B.flip).hasFDerivAt.const_smul (1/2 : ℝ)).fderiv
  rw [iteratedFDeriv_two_apply, h2]
  have h3 : ∀ (a b : Y) (u v : Amb d),
      B (Pi.single a u) (Pi.single b v) = S a b * inner ℝ u v := by
    intro a b u v
    rw [hB, fieldForm_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · simp
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, h3, smul_eq_mul]
  rw [real_inner_comm (w 0) (w 1)]
  ring

variable {d : ℕ} [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- The coefficient of the first Gaussian term in the map of order `m`. -/
@[expose] def mapWeight (t : ℝ) (m : ℕ) : ℝ := if m = 2 then t else if m = 4 then 1 else 0

/-- The finite map is the quadratic together with the two derivative corrections. -/
theorem driftFiniteMap_decomp (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ)
    (G1 G2 : (Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms Q T (Matrix.of T.K + Qᵀ * Q)⁻¹ v =
      (G1 ((fieldEquiv Y d).symm v), G2 ((fieldEquiv Y d).symm v)))
    (m : ℕ) (I : Fin m → Y) (w : Fin m → Amb d) :
    driftFiniteMap Q T t m I w =
      iteratedFDeriv ℝ m
          (fun v => if m = 2 then fieldQuad d (1 - Q * (Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ) v
            else 0) 0 (fun i => Pi.single (I i) (w i)) +
        mapWeight t m * (driftFiniteCorrections Q T m).1 I w +
        t ^ (3 - m / 2) * (driftFiniteCorrections Q T m).2 I w := by
  set C := (Matrix.of T.K + Qᵀ * Q)⁻¹ with hC
  set q : (Y → Amb d) → ℝ := fun v => if m = 2 then fieldQuad d (1 - Q * C * Qᵀ) v else 0 with hq
  set R1 : (Y → Amb d) → ℝ := fun v => (driftGaussianTerms Q T C v).1 with hR1
  set R2 : (Y → Amb d) → ℝ := fun v => (driftGaussianTerms Q T C v).2 with hR2
  have hm : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [hq]
    split_ifs
    · exact contDiff_fieldQuad d _
    · exact contDiff_const
  have hR1s : ContDiff ℝ (⊤ : ℕ∞) R1 := by
    have : R1 = G1 ∘ (fieldEquiv Y d).symm := funext fun v => congrArg Prod.fst (hG v)
    rw [this]
    exact h1.comp (fieldEquiv Y d).symm.contDiff
  have hR2s : ContDiff ℝ (⊤ : ℕ∞) R2 := by
    have : R2 = G2 ∘ (fieldEquiv Y d).symm := funext fun v => congrArg Prod.snd (hG v)
    rw [this]
    exact h2.comp (fieldEquiv Y d).symm.contDiff
  have hmap : driftFiniteMap Q T t m =
      driftDerivative (fun v => q v + mapWeight t m • R1 v + t ^ (3 - m / 2) • R2 v) := by
    unfold driftFiniteMap
    refine congrArg driftDerivative (funext fun v => ?_)
    simp only [← hC, hq, hR1, hR2, mapWeight, fieldQuad, smul_eq_mul]
    split_ifs <;> simp
  have hc1 : (driftFiniteCorrections Q T m).1 = driftDerivative R1 := rfl
  have hc2 : (driftFiniteCorrections Q T m).2 = driftDerivative R2 := rfl
  rw [hmap, hc1, hc2]
  unfold driftDerivative
  have a1 : ContDiffAt ℝ m q 0 := (hqs.of_le hm).contDiffAt
  have a2 : ContDiffAt ℝ m (fun v => mapWeight t m • R1 v) 0 :=
    ((hR1s.of_le hm).const_smul _).contDiffAt
  have a3 : ContDiffAt ℝ m (fun v => t ^ (3 - m / 2) • R2 v) 0 :=
    ((hR2s.of_le hm).const_smul _).contDiffAt
  have a12 : ContDiffAt ℝ m (fun v => q v + mapWeight t m • R1 v) 0 := a1.add a2
  rw [fun_iteratedFDeriv_add_apply a12 a3, fun_iteratedFDeriv_add_apply a1 a2,
    iteratedFDeriv_const_smul_apply' (hR1s.of_le hm).contDiffAt,
    iteratedFDeriv_const_smul_apply' (hR2s.of_le hm).contDiffAt]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The finite map of order two, four or six is `b^(m/2-1)` times the derivative of the
second order expansion, where `t = 1/b`. -/
theorem driftFiniteMap_eq (Q : Matrix Y X ℝ) (T : DriftTensors d X) {t : ℝ} (ht : 0 < t)
    (G1 G2 : (Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms Q T (Matrix.of T.K + Qᵀ * Q)⁻¹ v =
      (G1 ((fieldEquiv Y d).symm v), G2 ((fieldEquiv Y d).symm v)))
    (h6 : iteratedFDeriv ℝ 6 G1 0 = 0)
    (S' : Matrix (Y × Fin d) (Y × Fin d) ℝ)
    (hS' : ∀ x y, S' x y = if x.2 = y.2 then
      (1 - Q * (Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) x.1 y.1 else 0)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Y) (w : Fin m → Amb d) :
    driftFiniteMap Q T t m I w = (t⁻¹)^(m/2 - 1) *
      iteratedFDeriv ℝ m (fun θ => (∑ k, ∑ l, θ k * S' k l * θ l) / 2 + t * G1 θ +
          t^2 * G2 θ) 0 (fun i => (fieldEquiv Y d).symm (Pi.single (I i) (w i))) := by
  set S : Matrix Y Y ℝ := 1 - Q * (Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ with hS
  set E := fieldEquiv Y d with hE
  set δ : Fin m → (Y × Fin d → ℝ) := fun i => E.symm (Pi.single (I i) (w i)) with hδ
  set Qc : (Y × Fin d → ℝ) → ℝ := fun θ => fieldQuad d S (E θ) with hQc
  have hm' : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hQs : ContDiff ℝ (⊤ : ℕ∞) Qc := (contDiff_fieldQuad d S).comp E.contDiff
  have hquad : (fun θ : Y × Fin d → ℝ => (∑ k, ∑ l, θ k * S' k l * θ l) / 2) = Qc := by
    funext θ
    simp only [hQc, fieldQuad, hE, fieldEquiv_apply]
    congr 1
    have hin : ∀ x y : Y, inner ℝ (coordField θ x) (coordField θ y) =
        ∑ k, θ (x, k) * θ (y, k) := fun x y => by
      simp [coordField, PiLp.inner_apply, mul_comm]
    simp only [hin, hS', Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hsplit : ∀ (F0 F1 F2 : (Y × Fin d → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) F0 →
      ContDiff ℝ (⊤ : ℕ∞) F1 → ContDiff ℝ (⊤ : ℕ∞) F2 → ∀ a c : ℝ,
      iteratedFDeriv ℝ m (fun θ => F0 θ + a * F1 θ + c * F2 θ) 0 δ =
        iteratedFDeriv ℝ m F0 0 δ + a * iteratedFDeriv ℝ m F1 0 δ +
          c * iteratedFDeriv ℝ m F2 0 δ := by
    intro F0 F1 F2 s0 s1 s2 a c
    have a0 : ContDiffAt ℝ m F0 0 := (s0.of_le hm').contDiffAt
    have a1 : ContDiffAt ℝ m (fun θ => a • F1 θ) 0 := ((s1.of_le hm').const_smul _).contDiffAt
    have a2 : ContDiffAt ℝ m (fun θ => c • F2 θ) 0 := ((s2.of_le hm').const_smul _).contDiffAt
    have a01 : ContDiffAt ℝ m (fun θ => F0 θ + a • F1 θ) 0 := a0.add a1
    simp only [← smul_eq_mul (a := a), ← smul_eq_mul (a := c)]
    rw [fun_iteratedFDeriv_add_apply a01 a2, fun_iteratedFDeriv_add_apply a0 a1,
      iteratedFDeriv_const_smul_apply' (s1.of_le hm').contDiffAt,
      iteratedFDeriv_const_smul_apply' (s2.of_le hm').contDiffAt]
    simp only [add_apply, smul_apply]
  set q : (Y → Amb d) → ℝ := fun v => if m = 2 then fieldQuad d S v else 0 with hq
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [hq]
    split_ifs
    · exact contDiff_fieldQuad d _
    · exact contDiff_const
  have hqE : iteratedFDeriv ℝ m q 0 (fun i => Pi.single (I i) (w i)) =
      iteratedFDeriv ℝ m (q ∘ E) 0 δ := by
    have h := E.toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞)) hqs
      (0 : Y × Fin d → ℝ) hm'
    have h' := congrArg (fun M => M δ) h
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at h'
    have hEδ : (fun i => E.toContinuousLinearMap (δ i)) = fun i => Pi.single (I i) (w i) :=
      funext fun i => E.apply_symm_apply _
    rw [hEδ] at h'
    exact h'.symm
  have hR : ∀ (G : (Y × Fin d → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) G →
      (R : (Y → Amb d) → ℝ) → (∀ v, R v = G (E.symm v)) →
      iteratedFDeriv ℝ m R 0 (fun i => Pi.single (I i) (w i)) = iteratedFDeriv ℝ m G 0 δ := by
    intro G hG' R hR
    have h := E.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞)) hG'
      (0 : Y → Amb d) hm'
    have h' := congrArg (fun M => M (fun i => (Pi.single (I i) (w i) : Y → Amb d))) h
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at h'
    rw [show R = G ∘ E.symm.toContinuousLinearMap from funext hR]
    exact h'
  have hc1 : (driftFiniteCorrections Q T m).1 I w = iteratedFDeriv ℝ m G1 0 δ :=
    hR G1 h1 _ fun v => congrArg Prod.fst (hG v)
  have hc2 : (driftFiniteCorrections Q T m).2 I w = iteratedFDeriv ℝ m G2 0 δ :=
    hR G2 h2 _ fun v => congrArg Prod.snd (hG v)
  rw [driftFiniteMap_decomp Q T t G1 G2 h1 h2 hG, ← hS, hc1, hc2, ← hq, hqE]
  have hh : (fun θ => (∑ k, ∑ l, θ k * S' k l * θ l) / 2 + t * G1 θ + t^2 * G2 θ) =
      fun θ => Qc θ + t * G1 θ + t^2 * G2 θ := by
    rw [← hquad]
  rw [hh, hsplit Qc G1 G2 hQs h1 h2]
  have h0 : m ≠ 2 → iteratedFDeriv ℝ m Qc 0 δ = 0 ∧ iteratedFDeriv ℝ m (q ∘ E) 0 δ = 0 := by
    intro hm2
    have hz : q ∘ E = fun _ => (0 : ℝ) := funext fun θ => by simp [hq, hm2]
    have hm0 : m ≠ 0 := by omega
    refine ⟨?_, by rw [hz, iteratedFDeriv_const_of_ne hm0]; rfl⟩
    have h := E.toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞))
      (contDiff_fieldQuad d S) (0 : Y × Fin d → ℝ) hm'
    change iteratedFDeriv ℝ m (fieldQuad d S ∘ E.toContinuousLinearMap) 0 δ = 0
    rw [h, map_zero, iteratedFDeriv_fieldQuad_eq_zero d S hm2]
    rfl
  rcases hm with rfl | rfl | rfl
  · have he : q ∘ E = Qc := rfl
    rw [he]
    simp [mapWeight]
  · obtain ⟨z1, z2⟩ := h0 (by norm_num)
    rw [z1, z2]
    norm_num [mapWeight]
    field_simp
  · obtain ⟨z1, z2⟩ := h0 (by norm_num)
    have z3 : iteratedFDeriv ℝ 6 G1 0 δ = 0 := by
      rw [h6]
      rfl
    rw [z1, z2, z3]
    norm_num [mapWeight]
    field_simp

end SigmaModel.RegularJetEstimate
