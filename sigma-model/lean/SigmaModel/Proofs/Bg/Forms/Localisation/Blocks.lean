module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Holder

/-!
# Mixed blocks for localisation

The conjugate-first mixed Hessian and the squared cutoff difference (L4827–L4834,
L5456–L5469, L5785–L5791). The scalar identity is the polarization of the finite-sum
algebra.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.Localisation

open FormCalc

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

local notation "E" => (ι → Amb n)
local notation "F" => FormSp 𝕜 ν (p + 1)

private noncomputable def hessEntry (U : E → ℝ) (q : Config ι n)
    (x y : ι) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j))

private theorem continuous_hessEntry {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (x y : ι) (i j : Fin n) : Continuous (fun q => hessEntry U q x y i j) := by
  have h := (hU.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).fderiv_right
    (m := ↑(⊤ : ℕ∞)) (by simp)
  exact ((h.continuous.clm_apply (Codifferential.smooth_ambFrame _).continuous).clm_apply
    (Codifferential.smooth_ambFrame _).continuous).comp Codifferential.continuous_ambient

private noncomputable def blockDensity (U : E → ℝ) (V : F) (x y : ι)
    (q : Config ι n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, hessEntry U q x y i j *
    RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, j) I))

private theorem memLp_coord (V : F) (I : Idx ι n (p + 1)) :
    MemLp (fun q => V.val q I) 2 ν :=
  (Lp.memLp V.val).continuousLinearMap_comp (PiLp.proj (𝕜 := 𝕜) 2 _ I)

private theorem integrable_blockTerm [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (V : F)
    (x y : ι) (i j : Fin n) (I : Idx ι n p) :
    Integrable (fun q => starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
      (hessEntry U q x y i j : 𝕜) * V.val q (Fin.cons (y, j) I)) ν := by
  let b (q : Config ι n) : 𝕜 := hessEntry U q x y i j
  have hb : Continuous b := RCLike.continuous_ofReal.comp (continuous_hessEntry hU x y i j)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  have hm : MemLp b ⊤ ν :=
    MemLp.of_bound hb.aestronglyMeasurable C (.of_forall fun q => hC q (Set.mem_univ q))
  have h₁ : MemLp (fun q => starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I))) 2 ν :=
    (memLp_coord V (Fin.cons (x, i) I)).mono
      ((memLp_coord V (Fin.cons (x, i) I)).aestronglyMeasurable.star)
      (.of_forall fun q => by simp)
  have h₂ := memLp_coord V (Fin.cons (y, j) I)
  exact (h₁.fun_mul (r := 2) hm).integrable_mul h₂

private theorem blockIntegral [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (V : F) (x y : ι) :
    Integrable (blockDensity U V x y) ν ∧
    RCLike.re (hessBlock U V x y) = (p + 1 : ℕ) * ∫ q, blockDensity U V x y q ∂ν := by
  let z (q : Config ι n) := ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
    starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) * (hessEntry U q x y i j : 𝕜) *
      V.val q (Fin.cons (y, j) I)
  have hz : Integrable z ν := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun I _ =>
      integrable_blockTerm hU V x y i j I
  have he (q) : RCLike.re (z q) = blockDensity U V x y q := by
    simp only [z, blockDensity, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun I _ => ?_
    rw [mul_comm (starRingEnd 𝕜 _), mul_assoc, RCLike.re_ofReal_mul]
  refine ⟨(RCLike.reCLM.integrable_comp hz).congr (.of_forall he), ?_⟩
  change RCLike.re (((p + 1 : ℕ) : 𝕜) * ∫ q, z q ∂ν) = _
  rw [← RCLike.ofReal_natCast, RCLike.re_ofReal_mul]
  congr 1
  change RCLike.reCLM (∫ q, z q ∂ν) = _
  rw [← RCLike.reCLM.integral_comp_comm hz]
  exact integral_congr_ae (.of_forall he)


/-- The error in the mixed part of the energy, after real polarization. -/
@[expose] noncomputable def mixedCutoffError (U : E → ℝ) (w : ι → ℝ)
    (Φ : (Fin (p + 1) → ι) → ℝ) (V : F) : ℝ := by
  classical
  exact (p + 1 : ℕ) / 2 * ∑ x, ∑ y, (if x = y then 0 else w x * w y) *
    ∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
      cutoffDiff Φ x y (labels I) ^ 2 *
        fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j)) *
        RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, j) I)) ∂ν

omit [Fintype ι] in
private theorem label_cons (x : ι) (i : Fin n) (I : Idx ι n p) :
    labels (Fin.cons (x, i) I) = Fin.cons x (labels I) := by
  funext k
  cases k using Fin.cases <;> simp [labels]

private theorem scalar_cutoff (a b c : ℝ) (u v : 𝕜) :
    c * RCLike.re (starRingEnd 𝕜 (((a ^ 2 : ℝ) : 𝕜) * u + u) * (((b ^ 2 : ℝ) : 𝕜) * v + v)) -
      c * RCLike.re (starRingEnd 𝕜 (((a ^ 2 : ℝ) : 𝕜) * u) * (((b ^ 2 : ℝ) : 𝕜) * v)) -
      c * RCLike.re (starRingEnd 𝕜 u * v) -
      2 * (c * RCLike.re (starRingEnd 𝕜 ((a : 𝕜) * u) * ((b : 𝕜) * v))) =
      (a - b) ^ 2 * c * RCLike.re (starRingEnd 𝕜 u * v) := by
  have h (r s : ℝ) :
      RCLike.re (starRingEnd 𝕜 ((r : 𝕜) * u) * ((s : 𝕜) * v)) =
        r * s * RCLike.re (starRingEnd 𝕜 u * v) := by
    rw [map_mul (starRingEnd 𝕜), RCLike.conj_ofReal,
      show (r : 𝕜) * starRingEnd 𝕜 u * ((s : 𝕜) * v) =
        ((r : 𝕜) * (s : 𝕜)) * (starRingEnd 𝕜 u * v) by ring,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  rw [show (((a ^ 2 : ℝ) : 𝕜) * u + u : 𝕜) = (((a ^ 2 + 1 : ℝ) : 𝕜) * u) by push_cast; ring,
    show (((b ^ 2 : ℝ) : 𝕜) * v + v : 𝕜) = (((b ^ 2 + 1 : ℝ) : 𝕜) * v) by push_cast; ring]
  rw [h, h, h]
  ring

private theorem block_cutoff [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {Φ : (Fin (p + 1) → ι) → ℝ} {V V₁ V₂ : F}
    (h₁ : IsLabelMul Φ V V₁) (h₂ : IsLabelMul (fun l => Φ l ^ 2) V V₂) (x y : ι) :
    RCLike.re (hessBlock U (V₂ + V) x y) - RCLike.re (hessBlock U V₂ x y) -
      RCLike.re (hessBlock U V x y) - 2 * RCLike.re (hessBlock U V₁ x y) =
      (p + 1 : ℕ) * ∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
        cutoffDiff Φ x y (labels I) ^ 2 * hessEntry U q x y i j *
          RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
            V.val q (Fin.cons (y, j) I)) ∂ν := by
  let d (W : F) := blockDensity U W x y
  have h (W : F) := blockIntegral hU W x y
  let err (q : Config ι n) := ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
    cutoffDiff Φ x y (labels I) ^ 2 * hessEntry U q x y i j *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, j) I))
  have hq : (fun q => d (V₂ + V) q - d V₂ q - d V q - 2 * d V₁ q) =ᵐ[ν] err := by
    filter_upwards [h₁, h₂, Lp.coeFn_add V₂.val V.val] with q hq₁ hq₂ hadd
    change (V₂ + V).val q = V₂.val q + V.val q at hadd
    simp only [d, err, blockDensity, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun I _ => ?_
    simp only [hadd, PiLp.add_apply, hq₁, hq₂, label_cons, cutoffDiff]
    exact scalar_cutoff _ _ _ _ _
  change _ = _ * ∫ q, err q ∂ν
  rw [(h (V₂ + V)).2, (h V₂).2, (h V).2, (h V₁).2, ← integral_congr_ae hq]
  have hI (W) : Integrable (d W) ν := (h W).1
  have ha : (∫ q, d (V₂ + V) q - d V₂ q ∂ν) =
      (∫ q, d (V₂ + V) q ∂ν) - ∫ q, d V₂ q ∂ν :=
    integral_sub (hI (V₂ + V)) (hI V₂)
  have hb : (∫ q, d (V₂ + V) q - d V₂ q - d V q ∂ν) =
      (∫ q, d (V₂ + V) q - d V₂ q ∂ν) - ∫ q, d V q ∂ν :=
    integral_sub ((hI (V₂ + V)).sub (hI V₂)) (hI V)
  have hc : (∫ q, d (V₂ + V) q - d V₂ q - d V q - 2 * d V₁ q ∂ν) =
      (∫ q, d (V₂ + V) q - d V₂ q - d V q ∂ν) - ∫ q, 2 * d V₁ q ∂ν :=
    integral_sub (((hI (V₂ + V)).sub (hI V₂)).sub (hI V)) ((hI V₁).const_mul 2)
  rw [hc, hb, ha, integral_const_mul]
  dsimp only [d]
  ring

/-- The mixed Hessian block sum in the closed graph energy. -/
@[expose] noncomputable def mixedEnergy (U : E → ℝ) (w : ι → ℝ) (V : F) : ℝ := by
  classical
  exact ∑ x, ∑ y, (if x = y then 0 else w x * w y) * RCLike.re (hessBlock U V x y)

/-- The polarized mixed energy leaves precisely the squared cutoff-difference error. -/
theorem mixed_cutoff_identity [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    {Φ : (Fin (p + 1) → ι) → ℝ} {V V₁ V₂ : F}
    (h₁ : IsLabelMul Φ V V₁) (h₂ : IsLabelMul (fun l => Φ l ^ 2) V V₂) :
    mixedEnergy U w (V₂ + V) - mixedEnergy U w V₂ - mixedEnergy U w V -
      2 * mixedEnergy U w V₁ = 2 * mixedCutoffError U w Φ V := by
  classical
  unfold mixedEnergy mixedCutoffError
  rw [← mul_assoc, show (2 : ℝ) * ((p + 1 : ℕ) / 2 : ℝ) = (p + 1 : ℕ) by ring]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm (2 : ℝ), ← mul_sub, ← mul_sub, ← mul_sub, block_cutoff hU h₁ h₂]
  simp only [hessEntry]
  ring

end SigmaModel.Bg.Localisation
