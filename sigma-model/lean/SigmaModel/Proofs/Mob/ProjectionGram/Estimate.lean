module

public import SigmaModel.Proofs.Mob.ProjectionGram.Root

/-! Operator-norm estimates for the products and their averaged Gram, L5324–L5333. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {t w n L : ℕ} [NeZero L]
variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
variable {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {J p : ℕ} {E C : ℝ}
variable (h : PathBounds (L := L) (μ := μ) ρ c B J p E C)

private theorem measurable_cellProduct (hρ : IsMobMollifier ρ) (k : ℕ) (a : Site t w)
    (i : MobOffset (L ^ k)) :
    Measurable (fun q : Config (Site t w) n => cellProduct ρ c B k a q i) :=
  (measurable_product hρ c B k i).comp (measurable_cellRead k a)

private theorem measurable_gram (hρ : IsMobMollifier ρ) (k : ℕ) (a : Site t w) :
    Measurable (cellGramError (L := L) (ρ := ρ) (c := c) (B := B) (n := n) k a) := by
  have htr : Measurable (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → _) := by
    apply Continuous.measurable
    fun_prop
  unfold cellGramError
  have hs : Measurable (fun q : Config (Site t w) n => ∑ i : MobOffset (L ^ k),
      (cellProduct (L := L) ρ c B k a q i).transpose * cellProduct (L := L) ρ c B k a q i) :=
    Finset.measurable_sum _ fun i _ => (htr.comp (measurable_cellProduct hρ k a i)).mul
      (measurable_cellProduct hρ k a i)
  exact ((measurable_const (a := (Fintype.card (MobOffset (L ^ k)) : ℝ)⁻¹)).smul hs).sub
    (measurable_projection.comp (measurable_cellDir k a))

include h in
theorem matrix_power {k : ℕ} (hk : k ≤ J) (a : Site t w) :
    meanPower μ (4*p) (fun i q => ‖cellProduct (L := L) ρ c B k a q i‖) ≤
      (n : ℝ) ^ (4*(p:ℝ)-1) * n * (Real.exp (relativeSum B k) * (1 + C ^ (3*(2*E*(4*p))+3))) := by
  let P := fun i (q : Config (Site t w) n) => cellProduct (L := L) ρ c B k a q i
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  let f := fun (j : Fin n) i q => ‖toEuclideanLin (P i q) (v j)‖
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast h.p_pos
  have hp : 1 ≤ (4*p : ℝ) := by linarith
  have hP (i : MobOffset (L ^ k)) := measurable_cellProduct (L := L) (n := n) (c := c) (B := B)
    h.mollifier k a i
  have hf (j : Fin n) (i : MobOffset (L ^ k)) : Measurable (f j i) := by
    have hm : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => toEuclideanLin A (v j)) := by
      have H := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      have H' := H.comp (continuous_id.prodMk (continuous_const :
        Continuous (fun _ : Matrix (Fin n) (Fin n) ℝ => v j)))
      convert H' using 1
      funext A
      exact (congrArg (fun F : Amb n →ₗ[ℝ] Amb n => F (v j))
        (coe_toEuclideanCLM_eq_toEuclideanLin A)).symm
    exact (hm.measurable.comp (hP i)).norm
  have hb (i) (q : Config (Site t w) n) : ‖P i q‖ ≤ (2:ℝ)^k :=
    cellProduct_norm_bound h.scale k hk a q i
  have hfi (j) (i) : Integrable (fun q => f j i q ^ (4*p:ℝ)) μ :=
    integrable_rpow (hf j i) (fun _ => norm_nonneg _) (fun q =>
      (Matrix.l2_opNorm_mulVec (P i q) (v j)).trans (by rw [v.norm_eq_one, mul_one]; exact hb i q))
        (by positivity)
  have hpi i : Integrable (fun q => ‖P i q‖ ^ (4*p:ℝ)) μ :=
    integrable_rpow (hP i).norm (fun _ => norm_nonneg _) (hb i) (by positivity)
  have hpoint (i) : (∫ q, ‖P i q‖ ^ (4*p:ℝ) ∂μ) ≤
      (n : ℝ) ^ (4*(p:ℝ)-1) * ∑ j, ∫ q, f j i q ^ (4*p:ℝ) ∂μ := by
    rw [← integral_finsetSum _ (fun j _ => hfi j i), ← integral_const_mul]
    exact integral_mono (hpi i) ((integrable_finsetSum _ fun j _ => hfi j i).const_mul _)
      (fun q => norm_power_le_columns (P i q) hp)
  have hsum : (∑ j, meanPower μ (4*p) (f j)) ≤
      n * (Real.exp (relativeSum B k) * (1 + C ^ (3*(2*E*(4*p))+3))) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (g := fun _ => Real.exp (relativeSum B k) * (1 + C ^ (3*(2*E*(4*p))+3)))
      fun j _ => root_power h hk a (v j) (v.norm_eq_one j).le
  calc
    _ ≤ avg (fun i => (n : ℝ) ^ (4*(p:ℝ)-1) * ∑ j, ∫ q, f j i q ^ (4*p:ℝ) ∂μ) :=
      avg_mono hpoint
    _ = (n : ℝ) ^ (4*(p:ℝ)-1) * ∑ j, meanPower μ (4*p) (f j) := by
      rw [avg_mul]
      congr 1
      unfold meanPower avg
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

include h in
theorem matrix_gram {k : ℕ} (hk : k ≤ J) (a : Site t w) :
    eLpNorm (cellGramError (L := L) (ρ := ρ) (c := c) (B := B) (n := n) k a)
      (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * (n : ℝ)^2 * (C * Real.exp (relativeSum B k) *
        (2 + C ^ (3*(2*E*(4*p))+3)) * gramSum B k)) := by
  let G := cellGramError (L := L) (ρ := ρ) (c := c) (B := B) (n := n) k a
  let K := C * Real.exp (relativeSum B k) * (2 + C ^ (3*(2*E*(4*p))+3)) * gramSum B k
  have hK : 0 ≤ K := by
    have hs : 0 ≤ gramSum B k := selected_sum_nonneg B k _ fun l hl =>
      zero_le_one.trans (h.B_large l (hl.trans hk))
    dsimp [K]
    positivity [h.C_nonneg]
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast h.p_pos
  have hentry (i j : Fin n) :
      eLpNorm (fun q => G q i j) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2*K) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let u := (1/2:ℝ) • (b i + b j)
    let v := (1/2:ℝ) • (b i - b j)
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      have hh := norm_add_le (b i) (b j)
      rw [b.norm_eq_one,b.norm_eq_one] at hh
      linarith
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      have hh := norm_sub_le (b i) (b j)
      rw [b.norm_eq_one,b.norm_eq_one] at hh
      linarith
    have he : (fun q => G q i j) =
      (fun q => inner ℝ u (toEuclideanLin (G q) u)) -
      (fun q => inner ℝ v (toEuclideanLin (G q) v)) := by
      funext q
      exact entry_from_quads (G q) (cellGramError_symm k a q) i j
    rw [he]
    refine (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    rw [show (2:ℝ)*K = K+K by ring, ENNReal.ofReal_add hK hK]
    exact add_le_add (root_gram h hk a u hu) (root_gram h hk a v hv)
  have hG := measurable_gram (L := L) (n := n) (c := c) (B := B) h.mollifier k a
  have hle : eLpNorm G (ENNReal.ofReal p) μ ≤
      eLpNorm (fun q => ∑ i : Fin n, ∑ j : Fin n, |G q i j|) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_ae hG.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_le_entries (G q))
  refine hle.trans ?_
  have he : (fun q => ∑ i : Fin n, ∑ j : Fin n, |G q i j|) =
      ∑ i : Fin n, ∑ j : Fin n, fun q => |G q i j| := by
    funext q
    simp [Finset.sum_apply]
  rw [he]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  have hrow (i : Fin n) : eLpNorm (∑ j : Fin n, fun q => |G q i j|)
      (ENNReal.ofReal p) μ ≤ ∑ j : Fin n, ENNReal.ofReal (2*K) := by
    refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    apply Finset.sum_le_sum
    intro j _
    have hm : Measurable (fun q => G q i j) := by
      exact (by fun_prop : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A i j).measurable.comp hG
    have hh := hentry i j
    rw [← eLpNorm_norm _ hm.aestronglyMeasurable] at hh
    simpa only [Real.norm_eq_abs] using hh
  refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  dsimp [K]
  ring

include h in
theorem matrix_spatial {k : ℕ} (hk : k ≤ J) (a : Site t w) {q : ℝ} (hq : 1 ≤ q)
    (hqp : q ≤ 4*p) (R : ℝ) (hR : relativeSum B k ≤ R) :
    (((Fintype.card (MobOffset (L^k)) : ℝ≥0∞)⁻¹ *
      ∑ i : MobOffset (L^k), (eLpNorm (fun Q => cellProduct (L := L) ρ c B k a Q i)
        (ENNReal.ofReal q) μ) ^ q) ^ q⁻¹) ≤
      ENNReal.ofReal (2 + (n : ℝ)^(4*(p:ℝ)-1)*n *
        (Real.exp R * (1 + C ^ (3*(2*E*(4*p))+3)))) := by
  let f := fun i (Q : Config (Site t w) n) => ‖cellProduct (L := L) ρ c B k a Q i‖
  have hf i : Measurable (f i) := (measurable_cellProduct (L := L) (n := n)
    (c := c) (B := B) h.mollifier k a i).norm
  have hbound i Q : f i Q ≤ (2:ℝ)^k := cellProduct_norm_bound h.scale k hk a Q i
  have hp' : 0 < q := by linarith
  have hfi r (hr : 0 ≤ r) i := integrable_rpow (μ := μ) (hf i) (fun _ => norm_nonneg _)
    (hbound i) hr
  have hM : meanPower μ q f ≤ 1 + meanPower μ (4*p) f := by
    have hh (i : MobOffset (L^k)) : (∫ Q, f i Q ^ q ∂μ) ≤ 1 + ∫ Q, f i Q ^ (4*p:ℝ) ∂μ := by
      have he (Q : Config (Site t w) n) : f i Q ^ q ≤ 1 + f i Q ^ (4*p:ℝ) := by
        by_cases hle : f i Q ≤ 1
        · exact (Real.rpow_le_one (norm_nonneg _) hle hp'.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
        · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hle) hqp).trans
            (le_add_of_nonneg_left zero_le_one)
      have hm := integral_mono (hfi q hp'.le i)
        ((integrable_const (1:ℝ)).add (hfi _ (by positivity) i)) he
      change _ ≤ ∫ Q, (1:ℝ) + f i Q ^ (4*p:ℝ) ∂μ at hm
      rw [integral_add (integrable_const (1:ℝ)) (hfi _ (by positivity) i), integral_const] at hm
      simpa using hm
    exact (avg_mono hh).trans_eq (by rw [avg_add, avg_const]; rfl)
  have hM' := matrix_power h hk a
  let K := (n : ℝ)^(4*(p:ℝ)-1)*n * (Real.exp R * (1 + C ^ (3*(2*E*(4*p))+3)))
  have hK : 0 ≤ K := by dsimp [K]; positivity [h.C_nonneg]
  have hM2 : meanPower μ q f ≤ 1+K := by
    refine hM.trans (add_le_add le_rfl (hM'.trans ?_))
    dsimp [K]
    gcongr
    positivity [h.C_nonneg]
  have he (i : MobOffset (L^k)) : eLpNorm
      (fun Q => cellProduct (L := L) ρ c B k a Q i) (ENNReal.ofReal q) μ =
        eLpNorm (f i) (ENNReal.ofReal q) μ :=
    (eLpNorm_norm _ (measurable_cellProduct (L := L) (n := n) (c := c) (B := B)
      h.mollifier k a i).aestronglyMeasurable).symm
  simp_rw [he]
  have hcost := CostPathLength.costSpatialMoment_eq (μ := μ) hp'
    (Finset.univ : Finset (MobOffset (L^k)))
    f (fun i _ => (hf i).aestronglyMeasurable)
  rw [Finset.card_univ] at hcost
  rw [← hcost, meanPower_eq_moment f (fun _ _ => norm_nonneg _) (hfi q hp'.le)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hM2) (inv_nonneg.mpr hp'.le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ 1+K) (inv_nonneg.mpr hp'.le)]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+K)
    ((inv_le_one₀ hp').mpr hq)).trans_eq (Real.rpow_one _) |>.trans (by linarith))

end

end SigmaModel.MobProjectionGramAux


