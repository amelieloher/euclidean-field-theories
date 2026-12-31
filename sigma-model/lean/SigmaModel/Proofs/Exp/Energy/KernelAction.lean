module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-!
# Bounded fields acted on by summable kernels (EnergyLowerAt, L1262–L1266)

The vector identity remains valid on the plane, where only the regional cut sums are finite.
-/

public section

namespace SigmaModel.EnergyLowerAt

variable {I J H : Type} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

/-- Absolute row bound, with the precise constant retained. -/
@[expose] def RowAbs (K : I → J → ℝ) (r : ℝ) : Prop :=
  ∀ i, Summable (fun j => ‖K i j‖) ∧ (∑' j, ‖K i j‖) ≤ r

/-- Action of a summable scalar row on a bounded ambient field. -/
@[expose] noncomputable def act (K : I → J → ℝ) (v : J → V) (i : I) : V :=
  ∑' j, K i j • v j

theorem rowAbs_of_weighted {K : I → J → ℝ} {d : I → J → ℝ} {a r c : ℝ}
    (h : KernelLe d a K r c) (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) :
    RowAbs K r := by
  intro i
  have hp (j : J) : ‖K i j‖ ≤ Real.exp (a * d i j) * ‖K i j‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  have hs := (h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) hp
  exact ⟨hs, (hs.tsum_le_tsum hp (h.1 i).1).trans (h.1 i).2⟩

omit [CompleteSpace V] in
theorem act_summable {K : I → J → ℝ} {v : J → V} {r b : ℝ}
    (hK : RowAbs K r) (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    Summable (fun j => ‖K i j • v j‖) := by
  refine ((hK i).1.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)

omit [CompleteSpace V] in
theorem act_bound {K : I → J → ℝ} {v : J → V} {r b : ℝ}
    (hK : RowAbs K r) (hb : 0 ≤ b) (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    ‖act K v i‖ ≤ r * b := by
  have hs := act_summable hK hv i
  calc
    _ ≤ ∑' j, ‖K i j • v j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j, ‖K i j‖ * b := hs.tsum_le_tsum
      (fun j => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
      ((hK i).1.mul_right b)
    _ = _ := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right (hK i).2 hb

theorem act_kernel_sub {K K' : I → J → ℝ} {v : J → V} {r r' b : ℝ}
    (hK : RowAbs K r) (hK' : RowAbs K' r') (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    act (fun i j => K i j - K' i j) v i = act K v i - act K' v i := by
  unfold act
  simp only [sub_smul]
  exact (act_summable hK hv i).of_norm.tsum_sub (act_summable hK' hv i).of_norm

theorem act_field_sub {K : I → J → ℝ} {v w : J → V} {r b b' : ℝ}
    (hK : RowAbs K r) (hv : ∀ j, ‖v j‖ ≤ b) (hw : ∀ j, ‖w j‖ ≤ b') (i : I) :
    act K (fun j => v j - w j) i = act K v i - act K w i := by
  unfold act
  simp only [smul_sub]
  exact (act_summable hK hv i).of_norm.tsum_sub (act_summable hK hw i).of_norm

theorem act_field_add {K : I → J → ℝ} {v w : J → V} {r b b' : ℝ}
    (hK : RowAbs K r) (hv : ∀ j, ‖v j‖ ≤ b) (hw : ∀ j, ‖w j‖ ≤ b') (i : I) :
    act K (fun j => v j + w j) i = act K v i + act K w i := by
  unfold act
  simp only [smul_add]
  exact (act_summable hK hv i).of_norm.tsum_add (act_summable hK hw i).of_norm

theorem act_kernel_add {K K' : I → J → ℝ} {v : J → V} {r r' b : ℝ}
    (hK : RowAbs K r) (hK' : RowAbs K' r') (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    act (fun i j => K i j + K' i j) v i = act K v i + act K' v i := by
  unfold act
  simp only [add_smul]
  exact (act_summable hK hv i).of_norm.tsum_add (act_summable hK' hv i).of_norm

omit [CompleteSpace V] in
private theorem pair_summable {K : I → J → ℝ} {L : J → H → ℝ}
    {v : H → V} {r r' b : ℝ} (hK : RowAbs K r) (hL : RowAbs L r')
    (hv : ∀ i, ‖v i‖ ≤ b) (hb : 0 ≤ b) (i : I) :
    Summable (fun p : J × H => ‖(K i p.1 * L p.1 p.2) • v p.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro j
    simp only [mul_smul, norm_smul]
    simpa only [norm_smul] using (act_summable hL hv j).mul_left ‖K i j‖
  · have hle (j : J) : (∑' k, ‖(K i j * L j k) • v k‖) ≤ ‖K i j‖ * (r' * b) := by
      simp only [mul_smul, norm_smul, tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hs := act_summable hL hv j
      simp only [norm_smul] at hs
      calc
        _ ≤ ∑' k, ‖L j k‖ * b := hs.tsum_le_tsum (fun k =>
          mul_le_mul_of_nonneg_left (hv k) (norm_nonneg _)) ((hL j).1.mul_right b)
        _ = _ := tsum_mul_right
        _ ≤ _ := mul_le_mul_of_nonneg_right (hL j).2 hb
    exact ((hK i).1.mul_right (r' * b)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) hle

private theorem scalar_product_summable {K : I → J → ℝ} {L : J → H → ℝ} {r r' : ℝ}
    (hK : RowAbs K r) (hL : RowAbs L r') (i : I) (k : H) :
    Summable (fun j => K i j * L j k) := by
  apply Summable.of_norm
  refine ((hK i).1.mul_right r').of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (((hL j).1.le_tsum k (fun _ _ => norm_nonneg _)).trans (hL j).2) (norm_nonneg _)

theorem act_comp {K : I → J → ℝ} {L : J → H → ℝ} {v : H → V} {r r' b : ℝ}
    (hK : RowAbs K r) (hL : RowAbs L r') (hv : ∀ i, ‖v i‖ ≤ b)
    (hb : 0 ≤ b) (i : I) :
    act (kerMul K L) v i = act K (act L v) i := by
  let f : J × H → V := fun p => (K i p.1 * L p.1 p.2) • v p.2
  have hs : Summable f := (pair_summable hK hL hv hb i).of_norm
  have h₀ (k : H) : kerMul K L i k • v k = ∑' j, f (j, k) := by
    exact ((scalar_product_summable hK hL i k).tsum_smul_const (v k)).symm
  have h₁ (j : J) : K i j • act L v j = ∑' k, f (j, k) := by
    have hsum : Summable (fun k => L j k • v k) := (act_summable hL hv j).of_norm
    have hp := hsum.tsum_const_smul (K i j)
    simpa only [act, f, mul_smul] using hp.symm
  change (∑' k, kerMul K L i k • v k) = ∑' j, K i j • act L v j
  simp only [h₀, h₁]
  exact Summable.tsum_comm (f := fun j k => f (j, k)) hs

omit [CompleteSpace V] in
theorem act_one (v : I → V) (i : I) : act kerOne v i = v i := by
  classical
  rw [act, tsum_eq_single i]
  · simp [kerOne]
  · intro j hj
    simp [kerOne, Ne.symm hj]

end SigmaModel.EnergyLowerAt
