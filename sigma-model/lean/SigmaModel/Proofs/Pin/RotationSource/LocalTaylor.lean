module

public import SigmaModel.Proofs.Lift.Velocity.Taylor
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm

/-! Local scalar multipliers in the common chart for `PinRotationSourceAffine`,
L4413–L4428. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftFlat ContinuousLinearMap

noncomputable section

variable {I K : Type*} [Fintype K]

/-- Linear Taylor coefficient of a function of finitely many selected coordinates. -/
def localLinear (f : (K → ℝ) → ℝ) (select : K → I) : MvPolynomial I ℝ :=
  open Classical in
  ∑ k, C (fderiv ℝ f 0 (Pi.single k 1)) * X (select k)

theorem localLinear_degree (f : (K → ℝ) → ℝ) (select : K → I) :
    (localLinear f select).totalDegree ≤ 1 := by
  classical
  exact degree_sum_le _ _ _ fun _ _ => (degree_C_mul_le _ _).trans (by simp)

theorem localLinear_eval (f : (K → ℝ) → ℝ) (select : K → I) (z : I → ℝ) :
    (localLinear f select).eval z = fderiv ℝ f 0 (z ∘ select) := by
  classical
  have he : z ∘ select = ∑ k, z (select k) • (Pi.single k (1 : ℝ)) := by
    ext k
    simp [Pi.single_apply]
  rw [he, map_sum]
  simp only [localLinear, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Each linear Taylor coefficient carries precisely the weight of its selected argument. -/
theorem localLinear_norm (f : (K → ℝ) → ℝ) (select : K → I)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (M : ℝ) (hM : ‖fderiv ℝ f 0‖ ≤ M) :
    liftPolyNorm w (localLinear f select) ≤ M * ∑ k, w (select k) := by
  classical
  have hi (k : K) : |fderiv ℝ f 0 (Pi.single k 1)| ≤ M := by
    have hn : ‖(Pi.single k (1 : ℝ) : K → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases h : j = k <;> simp [h]
    exact ((fderiv ℝ f 0).le_opNorm (Pi.single k 1)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hM)
  refine (polyNorm_sum w hw _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    (polyNorm_C_mul_le w hw _ _).trans (by
      rw [polyNorm_X]
      exact mul_le_mul_of_nonneg_right (hi k) (hw _))

/-- The value remainder for a local multiplier, uniform in the coordinate count.
Only its finite-dimensional restriction needs a second derivative bound. -/
theorem local_taylor {f : (K → ℝ) → ℝ} {M g R δ : ℝ}
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hsmall : g * R ≤ δ)
    (h : ∀ u : K → ℝ, ‖u‖ ≤ δ → ContDiffAt ℝ 2 f u ∧
      ‖iteratedFDeriv ℝ 2 f u‖ ≤ M)
    (select : K → I) (z : I → ℝ) (hz : ∀ k, |z (select k)| ≤ R) :
    |f (g • (z ∘ select)) - f 0 - g * (localLinear f select).eval z| ≤
      M * g ^ 2 * R ^ 2 := by
  let F := fun u : K → ℝ => f (g • u)
  let T := g • ContinuousLinearMap.id ℝ (K → ℝ)
  have hT : ‖T‖ ≤ g := by
    apply opNorm_le_bound _ hg
    intro u
    simp [T, norm_smul, Real.norm_of_nonneg hg]
  have hF (u : K → ℝ) (hu : u ∈ Metric.closedBall (0 : K → ℝ) R) :
      ContDiffAt ℝ 2 F u ∧ ‖iteratedFDeriv ℝ 2 F u‖ ≤ M * g ^ 2 := by
    have hun : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hgu : ‖g • u‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hg]
      exact (mul_le_mul_of_nonneg_left hun hg).trans hsmall
    obtain ⟨hcd, hd⟩ := h _ hgu
    refine ⟨hcd.comp u T.contDiff.contDiffAt, ?_⟩
    have hh := LiftFlatProof.norm_jet_affine T (0 : K → ℝ) u 2 (by simpa [T] using hcd)
    simp only [zero_add, T, smul_apply, id_apply] at hh
    exact hh.trans (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hT 2)
      (by positivity) hM)
  have hz' : ‖z ∘ select‖ ≤ R := (pi_norm_le_iff_of_nonneg (by linarith)).mpr hz
  have hh := LiftVelocity.affine_remainder_jet hR (by positivity : 0 ≤ M * g ^ 2)
    hF hz'
  have hf0 : fderiv ℝ F 0 = (fderiv ℝ f 0).comp T := by
    have hf := ((h 0 (by simpa using hδ)).1.differentiableAt (by norm_num)).hasFDerivAt
    have ht : T (0 : K → ℝ) = 0 := map_zero T
    have he := ((ht ▸ hf).comp 0 T.hasFDerivAt).fderiv
    rw [ht] at he
    exact he
  have hv := hh.norm_le 0 (by omega)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hf0, comp_apply,
    show T (z ∘ select) = g • (z ∘ select) by rfl, map_smul, smul_eq_mul,
    ← localLinear_eval] at hv
  simpa [F] using hv

/-- Embed two arrays of spin coordinates into the two ambient vector arguments. -/
def localPairMap (n : ℕ) :
    (Fin n ⊕ Fin n → ℝ) →L[ℝ] Amb n × (Amb n × Amb n) :=
  (0 : (Fin n ⊕ Fin n → ℝ) →L[ℝ] Amb n).prod
    (({ toFun := fun z => WithLp.toLp 2 (fun j => z (Sum.inl j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] Amb n).toContinuousLinearMap.prod
     ({ toFun := fun z => WithLp.toLp 2 (fun j => z (Sum.inr j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] Amb n).toContinuousLinearMap)

theorem localPairMap_norm (n : ℕ) : ‖localPairMap n‖ ≤ n + 1 := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  change max ‖(0 : Amb n)‖ (max
    ‖(WithLp.toLp 2 (fun j : Fin n => z (Sum.inl j)) : Amb n)‖
    ‖(WithLp.toLp 2 (fun j : Fin n => z (Sum.inr j)) : Amb n)‖) ≤ _
  have hcoord (i : Fin n → Fin n ⊕ Fin n) :
      ‖(WithLp.toLp 2 (fun j : Fin n => z (i j)) : Amb n)‖ ≤ (n + 1 : ℝ) * ‖z‖ := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt
      (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm z (i j)) 2))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg z)]
    exact mul_le_mul_of_nonneg_right (by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩) (norm_nonneg _)
  exact max_le (by simp; positivity) (max_le (hcoord Sum.inl) (hcoord Sum.inr))

/-- Restrict a local multiplier to two arrays of scalar coordinates. -/
def localScalar {n : ℕ} (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  F (((e : Amb n),0,0) + localPairMap n z)

theorem localScalar_eq {n : ℕ} (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (z : Fin n ⊕ Fin n → ℝ) :
    localScalar F e z =
      F (e, WithLp.toLp 2 (fun j => z (Sum.inl j)), WithLp.toLp 2 (fun j => z (Sum.inr j))) := by
  simp [localScalar, localPairMap]
  rfl

/-- Restriction to the scalar-coordinate cube has a uniform two-jet. -/
theorem localScalar_jet {n : ℕ} (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (M : ℝ) (hM : 1 ≤ M)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 →
      LiftFlatScore.JetAt 2 F (e,u,v) M)
    (z : Fin n ⊕ Fin n → ℝ) (hz : ‖z‖ ≤ (2 * (n + 1 : ℝ))⁻¹) :
    LiftFlatScore.JetAt 2 (localScalar F e) z (M * (n + 1 : ℝ)^2) := by
  let T := localPairMap n
  have hn : ‖T z‖ ≤ 1/2 := by
    refine ((T.le_opNorm z).trans
      (mul_le_mul (localPairMap_norm n) hz (norm_nonneg _) (by positivity))).trans ?_
    field_simp
    exact le_rfl
  have hu : ‖(T z).2.1‖ ≤ 1/2 :=
    (norm_fst_le _).trans ((norm_snd_le _).trans hn)
  have hv : ‖(T z).2.2‖ ≤ 1/2 :=
    (norm_snd_le _).trans ((norm_snd_le _).trans hn)
  have hh : LiftFlatScore.JetAt 2 F (((e : Amb n),0,0) + T z) M := by
    change LiftFlatScore.JetAt 2 F ((e : Amb n) + 0, 0 + (T z).2.1, 0 + (T z).2.2) M
    simpa using hf _ _ hu hv
  have h := LiftFlatScore.JetAt.affine T ((e : Amb n),0,0) hh
  refine h.mono ?_
  have hN : max 1 ‖T‖ ≤ (n + 1 : ℝ) :=
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (localPairMap_norm n)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 2) (by linarith)

end

end SigmaModel.PinRotationSource
