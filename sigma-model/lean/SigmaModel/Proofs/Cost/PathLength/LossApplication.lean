module

public import SigmaModel.Proofs.Cost.PathLength.LossCoefficients
public import SigmaModel.Proofs.Cost.PathLength.LossMoments
public import SigmaModel.Proofs.Cost.PathLength.LossNorm
public import SigmaModel.Proofs.Cost.PathLength.Energy
public import SigmaModel.Proofs.Cost.PathLength.LossScales

/-!
# Applying the fixed rotation estimate to a discarded path rotation,
L5081–L5089
-/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostPathLength.HistoryPath

open FormCalc CostTraceLow

variable {X : TorusChain} {n J : ℕ} (D : HistoryPath X n J)

@[expose] noncomputable def lossSize (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : ℝ :=
  if x ∈ D.S then Real.sqrt (soNormSq (D.V E i x ω)) else 0

theorem V_continuous (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (x : X.Grp 0) :
    Continuous (D.V E i x) := by
  have hs : Continuous (fun ω => D.spin ω x (D.k i)) := by
    unfold spin costAncestorSpin
    exact (continuous_apply _).comp (continuous_apply _)
  have hr : Continuous (D.incoming E i x) := by
    cases i with
    | zero => exact continuous_const
    | succ i => exact D.R_continuous E i x
  exact hr.sub (continuous_horizontal _ _ hs hr)

theorem lossSize_le_one (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (hN : soNormSq E ≤ 1) (i : ℕ) (x : X.Grp 0) (ω : X.LocHistory J n) :
    |D.lossSize E i x ω| ≤ 1 := by
  unfold lossSize
  split_ifs
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((D.V_norm_le E hE i x ω).trans hN)
  · simp

/-- The average of the discarded size at each subsequent step is controlled
by the previous retained moment and the chord moment. -/
theorem lossSize_moment (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (i : ℕ) (hi : i + 1 < D.levels.length) (p Cm K : ℝ) (hp : 0 < p)
    (hCm : 0 ≤ Cm) (_hK : 0 ≤ K)
    (hm : costSpatialMoment D.μ (2 * p) D.Q (D.size E i) ≤ ENNReal.ofReal Cm)
    (hc : ∀ x : X.Grp 0, eLpNorm
      (fun ω => (D.spin ω x (D.k (i + 1)) : Amb n) - (D.spin ω x (D.k i) : Amb n))
      (ENNReal.ofReal (2 * p)) D.μ ≤ ENNReal.ofReal K) :
    costSpatialMoment D.μ p D.Q (D.lossSize E (i + 1)) ≤
      ENNReal.ofReal (Real.sqrt (D.B D.m / D.B (D.k i)) * Cm * K) := by
  have hi' : i < D.levels.length := by omega
  let a := Real.sqrt (D.B D.m / D.B (D.k i))
  let f := D.size E i
  let g (x : X.Grp 0) (ω : X.LocHistory J n) :=
    ‖(D.spin ω x (D.k (i + 1)) : Amb n) - (D.spin ω x (D.k i) : Amb n)‖
  have hf (x : X.Grp 0) (_ : x ∈ D.Q) : AEStronglyMeasurable (f x) D.μ :=
    (D.size_continuous E i x).aestronglyMeasurable
  have hgc (x : X.Grp 0) : Continuous (fun ω =>
      (D.spin ω x (D.k (i + 1)) : Amb n) - (D.spin ω x (D.k i) : Amb n)) := by
    have hs (j : ℕ) : Continuous (fun ω => D.spin ω x j) := by
      unfold spin costAncestorSpin
      exact (continuous_apply _).comp (continuous_apply _)
    exact (continuous_subtype_val.comp (hs _)).sub (continuous_subtype_val.comp (hs _))
  have hg (x : X.Grp 0) (_ : x ∈ D.Q) : AEStronglyMeasurable (g x) D.μ :=
    (hgc x).norm.aestronglyMeasurable
  have hg' (x : X.Grp 0) (_ : x ∈ D.Q) : eLpNorm (g x) (ENNReal.ofReal (2 * p)) D.μ ≤
      ENNReal.ofReal K := by
    unfold g
    rw [eLpNorm_norm _ (hgc x).aestronglyMeasurable]
    exact hc x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hprod : ∀ x ∈ D.Q, ∀ ω, |D.lossSize E (i + 1) x ω| ≤ |a * (f x ω * g x ω)| := by
    intro x hx ω
    by_cases hs : x ∈ D.S
    · have hb := D.stiffness_pos _ (D.k_le hi')
      have hm₀ := D.stiffness_pos _ le_rfl
      have he : a * Real.sqrt (D.B (D.k i) / D.B D.m) = 1 := by
        unfold a
        rw [← Real.sqrt_mul (by positivity), show (D.B D.m / D.B (D.k i)) *
          (D.B (D.k i) / D.B D.m) = 1 by field_simp, Real.sqrt_one]
      simp only [lossSize, f, size, hs, ite_true, abs_of_nonneg (Real.sqrt_nonneg _)]
      have he' : a * ((Real.sqrt (D.B (D.k i) / D.B D.m) *
          Real.sqrt (soNormSq (D.R E i x ω))) * g x ω) =
          Real.sqrt (soNormSq (D.R E i x ω)) * g x ω := by
        rw [← mul_assoc a, ← mul_assoc a, he, one_mul]
      rw [he', abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      exact D.V_chord E hE i hi x ω
    · simp [lossSize, f, size, hs]
  have hprod' := spatial_mono (μ := D.μ) hp.le D.Q hprod
  rw [spatial_smul hp D.Q (fun x ω => f x ω * g x ω)
    (fun x hx => (hf x hx).mul (hg x hx)) a ha] at hprod'
  refine hprod'.trans ?_
  have h := spatial_mul_uniform hp D.Q f g hf hg _ hg'
  rw [ENNReal.ofReal_mul (mul_nonneg ha hCm), ENNReal.ofReal_mul ha, mul_assoc]
  gcongr
  exact h.trans (by gcongr)

/-- The lower-level chord estimate, evaluated on a microscopic descendant. -/
theorem chord_micro (l h : ℕ) (hk : l + h ≤ J) (p C : ℝ)
    (hch : ∀ y : X.Grp l, eLpNorm
      (fun ω => (ω ⟨l, by omega⟩ y : Amb n) -
        ω ⟨l + h, Nat.lt_succ_of_le hk⟩ (X.liftAncestor D.g l h y))
      (ENNReal.ofReal p) D.μ ≤ ENNReal.ofReal C) (x : X.Grp 0) :
    eLpNorm (fun ω => (D.spin ω x l : Amb n) - D.spin ω x (l + h))
      (ENNReal.ofReal p) D.μ ≤ ENNReal.ofReal C := by
  have hh := hch (ancestorAt X D.g l x)
  rw [← ancestorAt_add D.Lpos D.compatible l h hk] at hh
  have he : (fun ω => (D.spin ω x l : Amb n) - D.spin ω x (l + h)) =
      (fun ω : X.LocHistory J n => (ω ⟨l, by omega⟩ (ancestorAt X D.g l x) : Amb n) -
        ω ⟨l + h, Nat.lt_succ_of_le hk⟩ (ancestorAt X D.g (l + h) x)) := by
    funext ω
    unfold spin
    rw [ancestorSpin_eq ω (by omega : l ≤ J), ancestorSpin_eq ω hk]
  rw [he]
  exact hh

/-- The discarded microscopic action at one path level. -/
@[expose] noncomputable def lossField (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (ω : X.LocHistory J n) : Idx (X.Grp 0) n 1 → ℝ :=
  rotArr (𝕜 := ℝ) (fun x => if x ∈ D.S then 1 else 0) (fun x => D.V E i x ω) (ω 0)

theorem lossField_continuous (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    Continuous (D.lossField E i) :=
  rotation_history_continuous (fun ω : X.LocHistory J n => ω 0) (continuous_apply _)
    _ _ (D.V_continuous E i)

/-- The sum of the component fields is the total path loss. -/
theorem lossField_sum (E : Matrix (Fin n) (Fin n) ℝ) (ω : X.LocHistory J n) :
    (∑ i ∈ Finset.range D.levels.length, D.lossField E i ω) =
      rotArr (𝕜 := ℝ) (fun x => if x ∈ D.S then 1 else 0)
        (fun x => E - costPathFinal (D.spin ω x) D.B D.m E) (ω 0) := by
  funext I
  let x := (I 0).1
  let k := (I 0).2
  simp only [lossField, rotArr, oneArr, Finset.sum_apply]
  rw [← Finset.mul_sum]
  congr 1
  let e : Amb n →L[ℝ] ℝ := EuclideanSpace.proj k
  have h := congrArg (fun M => e (Matrix.toEuclideanLin M (ω 0 x : Amb n)))
    (D.V_telescope E x ω)
  change (∑ i ∈ Finset.range D.levels.length, e (Matrix.toEuclideanLin (D.V E i x ω)
    (ω 0 x : Amb n))) = e (Matrix.toEuclideanLin (E - costPathFinal (D.spin ω x) D.B D.m E)
      (ω 0 x : Amb n))
  simpa only [map_sum, LinearMap.sum_apply] using h

end SigmaModel.CostPathLength.HistoryPath

namespace SigmaModel.CostPathLength

open FormCalc
open HistoryPath

/-- Identify the copy of the coarse signed coefficients with the microscopic
discarded rotation field. -/
theorem lossField_copy {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (D : HistoryPath (rectChain t t) n J) (E : Matrix (Fin n) (Fin n) ℝ)
    (hE : E.transpose = -E) {i : ℕ} (hi : i < D.levels.length)
    (ω : (rectChain t t).LocHistory J n) :
    costOneAction ((rectChain t t).liftCopy D.g 0 (D.k i))
      (fun a => D.coeff E hi a ω) (ω 0) = D.lossField E i ω := by
  funext I
  let x := (I 0).1
  let y := ancestorAt (rectChain t t) D.g (D.k i) x
  have hcoeff : ∀ τ : Bg.RotPlane n,
      ((rectChain t t).liftCopy D.g 0 (D.k i) *ᵥ fun a => D.coeff E hi a ω) (x, τ) =
        -D.coarseV E hi y ω τ.1.1 τ.1.2 := by
    intro τ
    rw [CostLabelOne.copy_mulVec]
    rfl
  simp only [costOneAction, oneArr, liftGenerator, sum_apply, smul_apply]
  simp only [show (I 0).1 = x from rfl, hcoeff]
  rw [coefficient_action _ (D.coarseV_skew E hE hi _ ω), D.coarseV_read E hi x ω]
  by_cases hx : x ∈ D.S <;> simp [lossField, rotArr, oneArr, x, hx]

end SigmaModel.CostPathLength
