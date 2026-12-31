module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.Interpolation.Factor
import KPZ.Proofs.Foundations.Flow.Interpolation.Holder
import KPZ.Proofs.Foundations.Profile.Moments
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Averaging the new slab under a path law

The fixed-path moment formula extends to tests under any finite law on path
tuples. A uniform second moment allows Fubini against a square-integrable
past variable.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.InterpolationProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem finset_prod_measurable (hl : 0 < l) (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : Measurable (Function.uncurry ξ)) (u : ℝ) (n : ℕ) :
    Measurable (fun p : (Fin n → Path) × Ω =>
      ∏ i, weight η d v ξ (Set.Icc 0 u) (p.1 i) p.2) := by
  let W : Path × Ω → ℝ := fun p => weight η d v ξ (Set.Icc 0 u) p.1 p.2
  have hw : Measurable W :=
    Measurability.measurable_weight (ξ := ξ) η hd hv hl hξ
      measurableSet_Icc isCompact_Icc.isBounded
  let f (i : Fin n) : (Fin n → Path) × Ω → Path × Ω := fun p => (p.1 i, p.2)
  have hf (i : Fin n) : Measurable (f i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  change Measurable (fun p => ∏ i, (W ∘ f i) p)
  exact Finset.measurable_prod (f := fun i => W ∘ f i) Finset.univ fun i _ => hw.comp (hf i)

private theorem second_moment_weights (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l))
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, torusPotential η d v l x ≤ K)
    {u T : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) {n : ℕ} (X : Fin n → Path) :
    eLpNorm (fun ω => ∏ i, weight η d v ξ (Set.Icc 0 u) (X i) ω) 2 P ≤
      ENNReal.ofReal (Real.sqrt (Real.exp ((2 * n : ℝ) ^ 2 * K * T))) := by
  let I := Set.Icc (0 : ℝ) u
  let Y : Fin (n + n) → Path := Fin.append X X
  let W (ω : Ω) := ∏ i, weight η d v ξ I (X i) ω
  let S := ∑ i, ∑ j ∈ Finset.Ioi i, ∫ r in I,
      torusPotential η d v l (Y i r - Y j r)
  have he (ω : Ω) : (∏ i, weight η d v ξ I (Y i) ω) = W ω ^ 2 := by
    rw [Fin.prod_univ_add]
    simp only [Y, Fin.append_left, Fin.append_right, pow_two, W]
  obtain ⟨hi, hh⟩ := moments η d v l hd hv hdl Ω P ξ hξ (n + n) (fun _ => I)
    (fun _ => measurableSet_Icc) (fun _ => measure_Icc_lt_top) Y
  rw [funext he] at hi hh
  simp only [Set.inter_self] at hh
  have hh' : (∫ ω, W ω ^ 2 ∂P) = Real.exp S := hh
  have hW (ω : Ω) : 0 ≤ W ω := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  let U (p : (Fin n → Path) × Ω) := ∏ i, weight η d v ξ I (p.1 i) p.2
  have hU : Measurable U := finset_prod_measurable (η := η) (ξ := ξ)
    ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hd hv hξ.measurable_uncurry u n
  have hmeas : Measurable W := by
    change Measurable (U ∘ (Prod.mk X : Ω → (Fin n → Path) × Ω))
    exact hU.comp measurable_prodMk_left
  have hp (ω : Ω) : ‖W ω‖ ^ (2 : ℝ) = W ω ^ 2 := by
    rw [Real.norm_of_nonneg (hW ω), Real.rpow_two]
  have hMem : MemLp W 2 P := (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hi
  have hS : S ≤ (2 * n : ℝ) ^ 2 * K * T := by
    have hu' : 0 ≤ T := hu.trans huT
    have hi' (i j : Fin (n + n)) :
        ∫ r in I, torusPotential η d v l (Y i r - Y j r) ≤ K * T := by
      have hcont : Continuous fun r => torusPotential η d v l (Y i r - Y j r) :=
        hc.comp ((Y i).continuous.sub (Y j).continuous)
      calc
        _ ≤ ∫ _ in I, K := integral_mono (hcont.integrableOn_Icc)
          (integrableOn_const measure_Icc_lt_top.ne) fun r => hw _
        _ = u * K := by simp [I, max_eq_left hu]
        _ ≤ K * T := by rw [mul_comm u K]; exact mul_le_mul_of_nonneg_left huT hK
    calc
      _ ≤ ∑ _i : Fin (n + n), ∑ _j : Fin (n + n), K * T := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum fun j _ => hi' i j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg hK hu')
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add]; ring
  change eLpNorm W 2 P ≤ _
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hMem]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [hp, hh', ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hS))

private theorem weighted_test_integrable (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l))
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, torusPotential η d v l x ≤ K)
    {u T : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) {n : ℕ}
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {G : (Fin n → Path) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B)
    {Z : Ω → ℝ} (hZ : Measurable Z) {D : ℝ} (hD : 0 ≤ D)
    (hZn : eLpNorm Z 2 P ≤ ENNReal.ofReal D) :
    Integrable (fun p : (Fin n → Path) × Ω => Z p.2 *
      (G p.1 * ∏ i, weight η d v ξ (Set.Icc 0 u) (p.1 i) p.2)) (Λ.prod P) := by
  let W (p : (Fin n → Path) × Ω) := ∏ i, weight η d v ξ (Set.Icc 0 u) (p.1 i) p.2
  have hmW : Measurable W := finset_prod_measurable (η := η) (ξ := ξ)
    ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hd hv hξ.measurable_uncurry u n
  let Y (p : (Fin n → Path) × Ω) := G p.1 * W p
  let f (p : (Fin n → Path) × Ω) := Z p.2 * Y p
  have hY : Measurable Y := (hG.comp measurable_fst).mul hmW
  have hf : Measurable f := (hZ.comp measurable_snd).mul hY
  let C := Real.sqrt (Real.exp ((2 * n : ℝ) ^ 2 * K * T))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  change Integrable f (Λ.prod P)
  refine integrable_family hf (C := D * (B * C)) (by positivity) fun X => ?_
  have hWX : Measurable (W ∘ Prod.mk X) := hmW.comp measurable_prodMk_left
  have hWb : eLpNorm (W ∘ Prod.mk X) 2 P ≤ ENNReal.ofReal C :=
    second_moment_weights hξ hd hv hdl hc hK hw hu huT X
  have hYX : Measurable (Y ∘ Prod.mk X) := hY.comp measurable_prodMk_left
  have hYb : eLpNorm (Y ∘ Prod.mk X) 2 P ≤ ENNReal.ofReal (B * C) := by
    rw [ENNReal.ofReal_mul hB]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hYX.aestronglyMeasurable
      (g := W ∘ Prod.mk X) (ae_of_all _ fun ω => ?_) 2).trans (mul_le_mul' le_rfl hWb)
    change ‖G X * W (X, ω)‖ ≤ B * ‖W (X, ω)‖
    rw [_root_.norm_mul]
    exact mul_le_mul_of_nonneg_right (hGb X) (norm_nonneg _)
  let : ENNReal.HolderConjugate 2 2 := by
    exact NNReal.HolderConjugate.two_two.coe_ennreal
  change eLpNorm (fun ω => Z ω * (Y ∘ Prod.mk X) ω) 1 P ≤ _
  rw [ENNReal.ofReal_mul hD]
  exact (InterpolationProof.norm_mul hZ hYX).trans (mul_le_mul' hZn hYb)

/-- The weighted expectation of a test after one step equals its old
weighted expectation with the exponential of the fresh pair interactions
inserted into the test. -/
public theorem weighted_test_step (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l))
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {n : ℕ}
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {G H : (Fin n → Path) → ℝ} (hG : Measurable G) (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B) (hHb : ∀ X, ‖H X‖ ≤ B)
    (hGH : ∀ X, H X = G X * Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ r in Set.Ioc s t, torusPotential η d v l (X i r - X j r)))
    {Z : Ω → ℝ} (hmZ : Measurable[noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)] Z)
    {D : ℝ} (hD : 0 ≤ D) (hZn : eLpNorm Z 2 P ≤ ENNReal.ofReal D) :
    (∫ ω, Z ω * testAt η d v ξ t Λ G ω ∂P) =
      ∫ ω, Z ω * testAt η d v ξ s Λ H ω ∂P := by
  have hle : noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ) ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun _ _ => hξ.measurable_uncurry.of_uncurry_left.comap_le
  have hZ : Measurable Z := hmZ.mono hle le_rfl
  let U (p : (Fin n → Path) × Ω) :=
    Z p.2 * (G p.1 * ∏ i, weight η d v ξ (Set.Icc 0 t) (p.1 i) p.2)
  let V (p : (Fin n → Path) × Ω) :=
    Z p.2 * (H p.1 * ∏ i, weight η d v ξ (Set.Icc 0 s) (p.1 i) p.2)
  have hu : Integrable U (Λ.prod P) := weighted_test_integrable hξ hd hv hdl hc hK hw
    (hs.trans hst) le_rfl Λ hG hB hGb hZ hD hZn
  have hv' : Integrable V (Λ.prod P) := weighted_test_integrable hξ hd hv hdl hc hK hw
    hs hst Λ hH hB hHb hZ hD hZn
  have hU : (∫ ω, Z ω * testAt η d v ξ t Λ G ω ∂P) = ∫ X, ∫ ω, U (X, ω) ∂P ∂Λ := by
    rw [← integral_prod U hu, integral_prod_symm U hu]
    simp only [U, testAt, integral_const_mul]
  have hV : (∫ ω, Z ω * testAt η d v ξ s Λ H ω ∂P) = ∫ X, ∫ ω, V (X, ω) ∂P ∂Λ := by
    rw [← integral_prod V hv', integral_prod_symm V hv']
    simp only [V, testAt, integral_const_mul]
  rw [hU, hV]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  let L (ω : Ω) := Z ω * (G X * ∏ i, weight η d v ξ (Set.Icc 0 s) (X i) ω)
  have hmL : Measurable[noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)] L := by
    let : MeasurableSpace Ω := noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)
    exact hmZ.mul (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
      measurable_weight_slab hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
        measurableSet_Icc measure_Icc_lt_top (X i)))
  have hiL : Integrable L P := by
    let W (ω : Ω) := ∏ i, weight η d v ξ (Set.Icc 0 s) (X i) ω
    have hW : MemLp W 2 P := (second_moment_weights hξ hd hv hdl hc hK hw hs hst X).trans_lt
      ENNReal.ofReal_lt_top
    have hZ₂ : MemLp Z 2 P := hZn.trans_lt ENNReal.ofReal_lt_top
    let : ENNReal.HolderConjugate 2 2 := NNReal.HolderConjugate.two_two.coe_ennreal
    exact hZ₂.integrable_mul (hW.const_mul (G X))
  have hsplit : ∀ᵐ ω ∂P, ∀ i, weight η d v ξ (Set.Icc 0 t) (X i) ω =
      weight η d v ξ (Set.Icc 0 s) (X i) ω * weight η d v ξ (Set.Ioc s t) (X i) ω :=
    ae_all_iff.2 fun i => weight_split hξ hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
      hs hst (X i)
  let S := ∑ i, ∑ j ∈ Finset.Ioi i,
    ∫ r in Set.Ioc s t, torusPotential η d v l (X i r - X j r)
  calc
    _ = ∫ ω, L ω * ∏ i, weight η d v ξ (Set.Ioc s t) (X i) ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hsplit] with ω hω
      simp only [U, L, hω, Finset.prod_mul_distrib, mul_assoc]
    _ = (∫ ω, L ω ∂P) * Real.exp S := (fresh_product hξ hd hv hdl s t X hiL hmL).2
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        dsimp only [V, L]
        rw [hGH]
        change _ = Z ω * ((G X * Real.exp S) * _)
        ring

end KPZ.Foundations.InterpolationProof
