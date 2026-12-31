module

public import SigmaModel.Proofs.Mob.WeakPeriod.Integrated
public import SigmaModel.Proofs.Mob.WeakPeriod.Moments
public import SigmaModel.Proofs.Mob.WeakPeriod.Bounds
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero

/-!
# The lower torus bound in MobCostWeakPeriod
L5390–L5405. Apply the integrated test with the adjacent directions and the
uniform Gram moments.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobWeakPeriod

open FormCalc

/-- Smooth direction maps with their two moment estimates on a square torus. -/
structure CellEstimates {n R s : ℕ} [NeZero R] (β t p δ : ℝ)
    (y : (MobOffset s → Amb n) → Amb n) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) y
  bounded : ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1
  equivariant : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
    y (ambient (rotConfig g q)) = g (y (ambient q))
  direction : ∀ a : Site R R,
    eLpNorm (fun q => y (ambient (mobCellSpins a q)) - mobRightDir a s q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal δ
  gram : ∀ a : Site R R,
    eLpNorm (fun q => mobGram t y (mobCellSpins a q) - mobProjection (mobRightDir a s q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal δ

theorem measurableMeanDir {ι : Type} {n : ℕ} (Q : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q Q) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ Q, (q x : Amb n)) :=
    Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  unfold meanDir
  exact hm.norm.inv.smul hm

theorem continuousGram {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (t : ℝ) :
    Continuous (fun q : Config ι n => mobGram t y q) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold mobGram mobDirectionAdjoint mobJacobian
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply]
  apply continuous_finsetSum
  intro a _
  have ha : Continuous (ambient : Config ι n → ι → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hh : Continuous (fun q : Config ι n => fderiv ℝ y (ambient q) (frame q a)) :=
    ((hy.continuous_fderiv (by simp)).comp ha).clm_apply
      ((Bg.Codifferential.smooth_ambFrame a).continuous.comp ha)
  exact (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hh)).mul
    (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp hh))

private theorem measurableCellSpins {R n s : ℕ} (a : Site R R) :
    Measurable (mobCellSpins (n := n) (s := s) a) :=
  Measurable.of_eval fun x => measurable_pi_apply (mobSite a x)

private theorem measurableProjection {n : ℕ} :
    Measurable (mobProjection (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold mobProjection
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  exact measurable_const.sub ((EuclideanSpace.proj i).continuous.measurable.mul
    (EuclideanSpace.proj j).continuous.measurable)

theorem directionError_measurable {n R s : ℕ} [NeZero R]
    (y : (MobOffset s → Amb n) → Amb n) (hy : Continuous y) (a : Site R R) :
    Measurable (fun q => y (ambient (mobCellSpins a q)) - mobRightDir a s q) := by
  have ha : Continuous (ambient : Config (MobOffset s) n → MobOffset s → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  exact ((hy.comp ha).measurable.comp (measurableCellSpins a)).sub (measurableMeanDir _)

theorem gramError_measurable {n R s : ℕ} [NeZero R]
    (y : (MobOffset s → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (t : ℝ) (a : Site R R) :
    Measurable (fun q => mobGram t y (mobCellSpins a q) -
      mobProjection (mobRightDir a s q)) :=
  ((continuousGram y hy t).measurable.comp (measurableCellSpins a)).sub
    (measurableProjection.comp (measurableMeanDir _))

/-- The torus lower bound before the scale comparison (r < Ls). -/
theorem lowerRaw {n R s m : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    (hm : s * m = R) {β t r p δ : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (ht : 0 ≤ t) (hp : 2 ≤ p) (hδ : 0 ≤ δ)
    (y : (MobOffset s → Amb n) → Amb n) (hy : CellEstimates (R := R) β t p δ y) :
    t * (R : ℝ) ^ 2 * ((n : ℝ) - 1 - (planes n).card * (12 * δ)) -
      16 * (r ^ 2 / β) * (n : ℝ) ^ 2 * (planes n).card * (m : ℝ) ^ 2 * (1 + δ ^ 2) ≤
      ∑ p ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
        (rotField (planeGen p.1 p.2)) := by
  let e := tileEquiv hs hm
  let a : MobOffset m → Site R R := CostTuples.childSquareCorner 0 s
  let v (i : MobOffset m) (q : Config (Site R R) n) := mobRightDir (a i) s q
  have he (i : MobOffset m) (q : Config (Site R R) n) :
      cellConfig e i q = mobCellSpins (a i) q := by
    funext x
    simp [cellConfig, e, a, tileEquiv_apply, mobCellSpins]
  have hS (i : MobOffset m) :
      (square (a i + ((s : ZMod R), 0)) s).Nonempty := by
    exact ⟨a i + ((s : ZMod R), 0), CostTuples.mem_square_coords.mpr
      ⟨0, hs, 0, hs, by simp [CostTuples.squareCorner]⟩⟩
  have hunit : ∀ᵐ q ∂torusLaw β R R n, ∀ i, ‖v i q‖ = 1 := by
    rw [ae_all_iff]
    intro i
    exact (MeanSpinNonzero.proof n (by omega) β R _ (hS i)).mono fun q h => h.2
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  have hd (i : MobOffset m) :=
    integral_norm_le _ (by linarith : 1 ≤ p) hδ
      (directionError_measurable y hy.smooth.continuous (a i)).aestronglyMeasurable
      (hy.direction (a i))
  have hg (i : MobOffset m) :=
    integral_norm_le _ (by linarith : 1 ≤ p) hδ
      (gramError_measurable y hy.smooth t (a i)).aestronglyMeasurable (hy.gram (a i))
  have hT (i : MobOffset m) :=
    integral_one_add_norm_sq_le _ hp hδ
      (gramError_measurable y hy.smooth t (a i)).aestronglyMeasurable (hy.gram (a i))
  have h := integratedLower hn hβ hr ht e y hy.smooth hy.equivariant hy.bounded v hunit
    δ δ (2 * (1 + δ ^ 2))
    (fun i => by simpa only [cellY, he, v] using hd i)
    (fun i => by simpa only [he, v] using hg i)
    (fun i => by simpa only [he, v] using hT i)
  dsimp only at h
  have hR : (R : ℝ) = (s : ℝ) * (m : ℝ) := by exact_mod_cast hm.symm
  have hw : (r / √β) ^ 2 = r ^ 2 / β := by
    rw [div_pow, Real.sq_sqrt hβ.le]
  rw [hw] at h
  rw [hR]
  convert h using 1
  ·
    simp only [MobOffset, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring

theorem epsilon_le_one {B : ℝ} (hB : 1 ≤ B) : mobEpsilon B ≤ 1 := by
  unfold mobEpsilon
  exact (Real.rpow_le_rpow_of_exponent_le hB (by norm_num : -(1 / 3 : ℝ) ≤ 0)).trans_eq
    (Real.rpow_zero B)

theorem inv_le_epsilon {B : ℝ} (hB : 1 ≤ B) : B⁻¹ ≤ mobEpsilon B := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)

def torusConstant (n L : ℕ) (C : ℝ) : ℝ :=
  C + (planes n).card * (12 * C + 16 * (L : ℝ) ^ 2 * (n : ℝ) ^ 2 * (1 + C ^ 2))

theorem torusConstant_nonneg (n L : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ torusConstant n L C := by
  unfold torusConstant
  positivity

theorem torusBounds {n L R s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    (hdvd : s ∣ R) {β B r p p₀ C : ℝ} (hβ : 0 < β) (hB : 1 ≤ B)
    (hr : (s : ℝ) ≤ r) (hr' : r < L * (s : ℝ)) (hp : 2 ≤ p)
    (hp₀ : 1 ≤ p₀) (hC : 0 ≤ C)
    (y : (MobOffset s → Amb n) → Amb n)
    (hy : CellEstimates (R := R) β (B / β) p (C * mobEpsilon B) y)
    (htrace : ∀ a : Site R R, TraceBound (n := n) β B a s
      ((s : ℝ) * B ^ (-p₀)) p (C * mobEpsilon B)) :
    |(∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
      (rotField (planeGen q.1 q.2))) / (((n : ℝ) - 1) * (R : ℝ) ^ 2) - B / β| ≤
      torusConstant n L C * mobEpsilon B * (B / β) := by
  let ε := mobEpsilon B
  let t := B / β
  let δ := C * ε
  let K := torusConstant n L C
  let d := (n : ℝ) - 1
  let P : ℝ := (planes n).card
  let X := ∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
    (rotField (planeGen q.1 q.2))
  have hBp : 0 < B := by linarith
  have hε : 0 ≤ ε := Real.rpow_nonneg hBp.le _
  have hε1 : ε ≤ 1 := epsilon_le_one hB
  have ht : 0 < t := div_pos hBp hβ
  have hδ : 0 ≤ δ := mul_nonneg hC hε
  have hδC : δ ≤ C := mul_le_of_le_one_right hC hε1
  have hd : 1 ≤ d := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  have hdR : 0 < d * (R : ℝ) ^ 2 := by
    have : (0 : ℝ) < R := by exact_mod_cast NeZero.pos R
    exact mul_pos (by linarith) (pow_pos this _)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hr0 : 0 < r := hsR.trans_le hr
  have hh : 0 < (s : ℝ) * B ^ (-p₀) := mul_pos hsR (Real.rpow_pos_of_pos hBp _)
  have hh' : (s : ℝ) * B ^ (-p₀) ≤ r := by
    have h := Real.rpow_le_rpow_of_exponent_le hB (by linarith : -p₀ ≤ 0)
    rw [Real.rpow_zero] at h
    exact (mul_le_of_le_one_right hsR.le h).trans hr
  have hupper := torusUpper hn hs hdvd hβ hh hh' (by linarith : 1 ≤ p)
    (mul_nonneg ht.le (by linarith : 0 ≤ 1 + δ))
    (fun a => traceRatioMoment hn hs hβ hBp hh (by linarith) hδ a (htrace a))
  obtain ⟨m, hm⟩ := hdvd
  have hlower := lowerRaw hn hs hm.symm hβ hr0 ht.le hp hδ y hy
  have hR : (R : ℝ) = (s : ℝ) * (m : ℝ) := by exact_mod_cast hm
  have hcost : (r ^ 2 / β) * (m : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (R : ℝ) ^ 2 * (ε * t) := by
    have h₁ := pow_le_pow_left₀ hr0.le hr'.le 2
    have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hβ.le)
      (sq_nonneg (m : ℝ))
    have h₃ : 1 / β ≤ ε * t := by
      have h := mul_le_mul_of_nonneg_right (inv_le_epsilon hB) ht.le
      dsimp [t] at h
      rwa [show B⁻¹ * (B / β) = 1 / β by field_simp] at h
    calc
      _ ≤ ((L : ℝ) * s) ^ 2 / β * (m : ℝ) ^ 2 := h₂
      _ = (L : ℝ) ^ 2 * (R : ℝ) ^ 2 * (1 / β) := by rw [hR]; ring
      _ ≤ _ := by gcongr
  have hpen : 16 * (r ^ 2 / β) * (n : ℝ) ^ 2 * P * (m : ℝ) ^ 2 * (1 + δ ^ 2) ≤
      16 * (L : ℝ) ^ 2 * (R : ℝ) ^ 2 * (ε * t) * (n : ℝ) ^ 2 * P * (1 + C ^ 2) := by
    have h₁ := pow_le_pow_left₀ hδ hδC 2
    have h₂ := mul_le_mul hcost (add_le_add_right h₁ 1)
      (by positivity : 0 ≤ 1 + δ ^ 2) (by positivity)
    have h := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 16 * (n : ℝ) ^ 2 * P)
    convert h using 1 <;> ring
  have hK : K = C + P * (12 * C + 16 * (L : ℝ) ^ 2 * (n : ℝ) ^ 2 * (1 + C ^ 2)) := rfl
  have hKC : C ≤ K := by
    rw [hK]
    exact le_add_of_nonneg_right (by positivity)
  change |X / (d * (R : ℝ) ^ 2) - t| ≤ K * ε * t
  rw [abs_le]
  constructor
  · have herror :
        (R : ℝ) ^ 2 * (ε * t) *
          (P * (12 * C + 16 * (L : ℝ) ^ 2 * (n : ℝ) ^ 2 * (1 + C ^ 2))) ≤
            (d * (R : ℝ) ^ 2) * (K * ε * t) := by
      have hK0 : 0 ≤ K := hC.trans hKC
      have hK' : P * (12 * C + 16 * (L : ℝ) ^ 2 * (n : ℝ) ^ 2 * (1 + C ^ 2)) ≤ d * K := by
        calc
          _ ≤ K := by rw [hK]; exact le_add_of_nonneg_left hC
          _ ≤ _ := le_mul_of_one_le_left hK0 hd
      have hh := mul_le_mul_of_nonneg_left hK' (by positivity : 0 ≤ (R : ℝ) ^ 2 * (ε * t))
      convert hh using 1
      ring
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hdR).2
    change t * (R : ℝ) ^ 2 * (d - P * (12 * δ)) -
      16 * (r ^ 2 / β) * (n : ℝ) ^ 2 * P * (m : ℝ) ^ 2 * (1 + δ ^ 2) ≤ X at hlower
    dsimp only [δ] at *
    nlinarith only [hlower, hpen, herror]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hdR).2
    change X ≤ d * (R : ℝ) ^ 2 * (t * (1 + δ)) at hupper
    have h := mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ ε * t * (d * (R : ℝ) ^ 2))
    dsimp only [δ] at *
    nlinarith only [hupper, h]

end SigmaModel.MobWeakPeriod
