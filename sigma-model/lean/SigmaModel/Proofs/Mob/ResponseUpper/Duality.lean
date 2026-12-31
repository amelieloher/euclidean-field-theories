module

public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.FormCalc.Cutoffs.HodgeNormDual
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar

/-! Hilbert projection and partition of unity duality, L5676–L5679. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobResponseUpperTools

open FormCalc

private theorem sum_square_bound {I : Type*} [Fintype I] {x c k : ℝ}
    (v w : I → ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (h : x ≤ |c| * ∑ i, v i * w i)
    (hw : ∑ i, w i ^ 2 ≤ k * x) :
    x ≤ c ^ 2 * k * ∑ i, v i ^ 2 := by
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow, sq_abs] at hs
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hs' : x * x ≤ (c ^ 2 * k * ∑ i, v i ^ 2) * x := by
    calc
      _ = x ^ 2 := by ring
      _ ≤ _ := hs
      _ ≤ c ^ 2 * ((∑ i, v i ^ 2) * ∑ i, w i ^ 2) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ ≤ c ^ 2 * ((∑ i, v i ^ 2) * (k * x)) := by
        gcongr
      _ = _ := by ring
  by_cases he : x = 0
  · rw [he]
    positivity
  · exact le_of_mul_le_mul_right hs' (lt_of_le_of_ne hx (Ne.symm he))

private theorem projection_pair {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (U : E) (Z : WithLp 2 (E × F)) (hZ : Z ∈ G) :
    ⟪U, Z.fst⟫_ℂ = ⟪minPair G U, Z⟫_ℂ := by
  have h := Submodule.starProjection_inner_eq_zero (K := G)
    (WithLp.toLp 2 (U, (0 : F))) Z hZ
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply] at h
  change ⟪U, Z.fst⟫_ℂ + ⟪(0 : F), Z.snd⟫_ℂ = _ at h
  rw [inner_zero_left, add_zero] at h
  exact h

/-- A finite family of tests, with a controlled sum of graph energies, bounds the
squared norm of the global graph projection. -/
theorem projection_sum_bound {E F I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype I]
    (G : Submodule ℂ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (U : E) (T : I → E) (Z : I → WithLp 2 (E × F))
    (c K : ℝ) (hK : 0 ≤ K) (hZ : ∀ i, Z i ∈ G)
    (hpair : ⟪U, (minPair G U).fst⟫_ℂ = (c : ℂ) * ∑ i, ⟪T i, (Z i).fst⟫_ℂ)
    (henergy : ∑ i, ‖Z i‖ ^ 2 ≤ K * ‖minPair G U‖ ^ 2) :
    ‖minPair G U‖ ^ 2 ≤ c ^ 2 * K * ∑ i, ‖minPair G (T i)‖ ^ 2 := by
  have hp := FormCalc.Response.minPair_norm G U
  rw [hpair] at hp
  simp_rw [fun i => projection_pair G (T i) (Z i) (hZ i)] at hp
  apply sum_square_bound (fun i => ‖minPair G (T i)‖) (fun i => ‖Z i‖)
    (sq_nonneg _) hK ?_ henergy
  have h := congrArg norm hp
  change ‖((‖minPair G U‖ ^ 2 : ℝ) : ℂ)‖ = _ at h
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _)) (norm_nonneg _)

private theorem partition_inner {J I : Type*} [Fintype J] [Fintype I]
    (U V : EuclideanSpace ℂ J) (T Z : I → EuclideanSpace ℂ J)
    (c : ℝ) (φ : I → J → ℝ) (hφ : ∀ j, ∑ i, φ i j ^ 2 = 1)
    (hT : ∀ i j, (c : ℂ) * T i j = (φ i j : ℂ) * U j)
    (hZ : ∀ i j, Z i j = (φ i j : ℂ) * V j) :
    ⟪U, V⟫_ℂ = (c : ℂ) * ∑ i, ⟪T i, Z i⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  change (∑ j, V j * star (U j)) =
    (c : ℂ) * ∑ i, ∑ j, Z i j * star (T i j)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he (i : I) : (c : ℂ) * (Z i j * star (T i j)) =
      ((φ i j ^ 2 : ℝ) : ℂ) * (V j * star (U j)) := by
    have h := congrArg star (hT i j)
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal] at h
    rw [hZ, Complex.ofReal_pow]
    rw [show (c : ℂ) * ((φ i j : ℂ) * V j * star (T i j)) =
      (φ i j : ℂ) * V j * ((c : ℂ) * star (T i j)) by ring]
    rw [mul_comm (c : ℂ) (star (T i j))]
    change (φ i j : ℂ) * V j * ((starRingEnd ℂ) (T i j) * (c : ℂ)) = _
    rw [h, Complex.star_def]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Complex.ofReal_sum, hφ, Complex.ofReal_one, one_mul]

/-- The normalized squares of label cutoffs give an exact pairing identity on L². -/
theorem partition_pairing {ι I : Type} [Fintype ι] [Fintype I] {n : ℕ}
    {ν : Measure (Config ι n)} (U V : FormSp ℂ ν 1) (T Z : I → FormSp ℂ ν 1)
    (c : ℝ) (φ : I → ι → ℝ) (hφ : ∀ x, ∑ i, φ i x ^ 2 = 1)
    (hT : ∀ᵐ q ∂ν, ∀ i (j : Idx ι n 1),
      (c : ℂ) * (T i).val q j = (φ i (j 0).1 : ℂ) * U.val q j)
    (hZ : ∀ i, IsLabelMul (fun l => φ i (l 0)) V (Z i)) :
    ⟪U, V⟫_ℂ = (c : ℂ) * ∑ i, ⟪T i, Z i⟫_ℂ := by
  change ⟪U.val, V.val⟫_ℂ = (c : ℂ) * ∑ i, ⟪(T i).val, (Z i).val⟫_ℂ
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum (f := fun i q => ⟪(T i).val q, (Z i).val q⟫_ℂ) _
    (fun i _ => L2.integrable_inner (T i).val (Z i).val), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hT, ae_all_iff.mpr hZ] with q ht hz
  exact partition_inner (U.val q) (V.val q) (fun i => (T i).val q)
    (fun i => (Z i).val q) c (fun i j => φ i (j 0).1) (fun j => hφ (j 0).1) ht hz

end SigmaModel.MobResponseUpperTools


