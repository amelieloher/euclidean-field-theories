module

public import SigmaModel.Proofs.Cost.FixedRotation.Core
public import SigmaModel.Proofs.Cost.FixedPrediction.Proof
public import SigmaModel.Proofs.Cost.AngleTensor.Scales
public import SigmaModel.Proofs.Lift.Chords.Lag
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Cost.LiftOne.Period

/-! Bounds for the local kernels and the support margins at L4958–L4986. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel.CostFixedRotation

open FormCalc Bg.MixedNorm CostLiftOne

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "g" => fun _ => ordinaryGrid φ L

noncomputable def chordWeight (b : ℕ → ℝ) (rate : ℝ) (i : ℕ) (x : (X).Grp i) (ω : Ξ) : ℝ :=
  if hi : i < J then
    let l : Fin J := ⟨i,hi⟩
    min (Real.log (b i)) ((X).liftChordWeight (g i) (b i) (b (i+1)) rate i x
      (ω l.castSucc) (ω l.succ))
  else 0

omit [NeZero L] in
theorem chord_moment {β q C c : ℝ} (_hq : 0 < q) (hC : 0 < C) (hc : 0 < c)
    (b : ℕ → ℝ) (rate : ℝ) (i : ℕ) (_hi : i < J) (x : (X).Grp i)
    (hb : 1 ≤ b i) [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (h : MemLp (chordWeight (L := L) (φ := φ) b rate i x) (ENNReal.ofReal (2*q))
      ((X).locHistoryLaw (n := n) g b β J) ∧
      eLpNorm (chordWeight (L := L) (φ := φ) b rate i x) (ENNReal.ofReal (2*q))
        ((X).locHistoryLaw (n := n) g b β J) ≤
        ENNReal.ofReal C + ENNReal.ofReal (C * Real.exp (-c*Real.log (b i)^5))) :
    MemLp (chordWeight (L := L) (φ := φ) b rate i x) (ENNReal.ofReal (2*q))
      ((X).locHistoryLaw (n := n) g b β J) ∧
    lpNorm (chordWeight (L := L) (φ := φ) b rate i x) (ENNReal.ofReal (2*q))
      ((X).locHistoryLaw (n := n) g b β J) ≤ 2*C := by
  refine ⟨h.1,?_⟩
  have he : Real.exp (-c*Real.log (b i)^5) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have he : 0 ≤ c * Real.log (b i)^5 :=
        mul_nonneg hc.le (pow_nonneg (Real.log_nonneg hb) _)
      linarith)
  have h' := h.2.trans (add_le_add_right
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC.le he)) _)
  rw [← ENNReal.ofReal_add hC.le hC.le] at h'
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

omit [NeZero L] in
theorem prediction_of_matrix {β q Cp : ℝ} {b : ℕ → ℝ} {i h : ℕ} (hk : i+1+h ≤ J)
    (F : FutureArray X n J (i+1+h))
    (P : (X).Grp i → (X).Grp (i+1) → ℝ)
    (hPred : ∀ (M : (X).Grp (i+1+h) → Ξ → Matrix (Fin n) (Fin n) ℝ),
      (∀ y, (X).IsLocFuture (i+1+h) (M y) ∧
        MemLp (fun ω => Real.sqrt (soNormSq (M y ω))) (ENNReal.ofReal (2*q))
          ((X).locHistoryLaw g b β J)) →
      (∀ y ω, (M y ω).transpose = -M y ω ∧
        Matrix.toEuclideanLin (M y ω) (ω ⟨i+1+h,by omega⟩ y : Amb n) = 0) →
      let E := (X).liftAncestor g (i+1) h
      let e := (X).liftAncestor g i 1
      squareNorm ((X).locHistoryLaw g b β J) q
        (fun x ω => Matrix.toEuclideanLin (M (E (e x)) ω - ∑ y, P x y • M (E y) ω)
          (ω ⟨i,by omega⟩ x : Amb n)) ≤
        Cp * squareNorm ((X).locHistoryLaw g b β J) (2*q)
          (fun x ω => Real.sqrt (soNormSq (M x ω))))
    (hfix : ∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨i+1+h,by omega⟩ x) = 0)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)] :
    let M := fun y ω => Bg.spinMatrix (liftGenerator (F.coeff ω) y)
    let E := (X).liftAncestor g (i+1) h
    let e := (X).liftAncestor g i 1
    squareNorm ((X).locHistoryLaw g b β J) q
      (fun x ω => Matrix.toEuclideanLin (M (E (e x)) ω - ∑ y, P x y • M (E y) ω)
        (ω ⟨i,by omega⟩ x : Amb n)) ≤
      Cp * squareNorm ((X).locHistoryLaw g b β J) (2*q)
        (fun x ω => liftAtSite (F.coeff ω) x) := by
  intro M E e
  have hsize (y : (X).Grp (i+1+h)) (ω : Ξ) :
      Real.sqrt (soNormSq (M y ω)) = ‖liftAtSite (F.coeff ω) y‖ := by
    rw [rotation_matrix_norm, Real.sqrt_sq (norm_nonneg _)]
  have hM (y : (X).Grp (i+1+h)) : (X).IsLocFuture (i+1+h) (M y) := by
    refine ⟨?_,fun ω ω' he => by dsimp [M];rw [F.future.2 he]⟩
    apply Measurable.of_eval
    intro u
    apply Measurable.of_eval
    intro v
    have hF := F.continuous
    apply Continuous.measurable
    dsimp [M,Bg.spinMatrix,liftGenerator]
    fun_prop
  have hp := hPred M (fun y => ⟨hM y, by
    simp_rw [hsize]
    exact (F.size_memLp _ _ y).norm⟩) (fun y ω =>
      ⟨rotation_matrix_skew _ _, (rotation_matrix_action _ _ _).trans (hfix ω y)⟩)
  simp_rw [hsize] at hp
  rw [size_squareNorm] at hp
  exact hp

theorem noise_le {B b : ℝ} (hB : 0 < B) (hb : B/2 ≤ b) :
    spinNoise b ≤ 2 * B^(-1/2 : ℝ) := by
  have hb' : 0 < b := by linarith
  rw [spinNoise, Real.sqrt_eq_rpow, ← Real.rpow_neg hb'.le,
    show -(1/2 : ℝ) = -1/2 by ring]
  calc
    _ ≤ (B/2)^(-1/2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)
    _ = B^(-1/2 : ℝ) / (2 : ℝ)^(-1/2 : ℝ) := Real.div_rpow hB.le (by norm_num) _
    _ ≤ _ := by
      rw [show (-1/2 : ℝ) = -(1/2) by ring,
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
      have h : (2 : ℝ)^(1/2 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1/2 : ℝ) ≤ 1)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left h (by positivity)

omit [NeZero L] in
theorem chordWeight_at (b : ℕ → ℝ) (rate : ℝ) (i : ℕ) (hi : i < J)
    (x : (X).Grp i) (ω : Ξ) :
    chordWeight (L := L) (φ := φ) b rate i x ω =
      min (Real.log (b i)) ((X).liftChordWeight (g i) (b i) (b (i+1)) rate i x
        (ω (⟨i,hi⟩ : Fin J).castSucc) (ω (⟨i,hi⟩ : Fin J).succ)) := by
  unfold chordWeight
  rw [dite_eq_left hi]

/-- Pointwise one-observation estimates, with the normalized strength comparison
supplied independently of the history. -/
structure LocalKernel (D : ℕ → LiftStepData n L) (b : ℕ → ℝ)
    (ρ H Ke rate : ℝ) (k : ℕ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ) : Prop where
  smooth : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)
  major : ∀ i < k, LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H
  range : ∀ i < k, ∀ x y q V, (D i).kernel X i q V x y ≠ 0 →
    (X).liftParentDist (g i) i x.1 y.1 ≤ Real.log (b i)^18
  edge : ∀ i < k, ∀ q V (A : LiftLabel ((X).Grp (i+1)) n → ℝ) x,
    ‖liftAtSite (((D i).kernel X i q V - liftPlaneKernel (P i)) *ᵥ A) x‖ ≤
      Ke*spinNoise (b i) *
      min (Real.log (b i)) ((X).liftChordWeight (g i) (b i) (b (i+1)) rate i x q V) *
      ∑ e : EdgeOf ((X).Grp (i+1)), (1+((X).per (i+1)).dist
        (((X).per i).blockOf (g i) ((X).per (i+1)) x) e.1)⁻¹^10 *
          ‖liftSpatialGrad ((X).per (i+1)).step (fun y (_ : Unit) => liftAtSite A y) e ()‖

/-- Transfer the pointwise local estimates and the law-dependent chord estimates
to the history interfaces of the horizontal estimate. -/
theorem stepData_of (D : ℕ → LiftStepData n L) (b B : ℕ → ℝ)
    (β q ρ H R Z Ke rate Cp : ℝ) (k : ℕ) (hk : k ≤ J)
    (hL : 0 < L) (hR : 0 < R) (hKe : 0 < Ke)
    (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (localK : LocalKernel (t := t) (φ := φ) D b ρ H Ke rate k P)
    (hB : 0 < B k) (hb : ∀ i < k, 1 ≤ b i ∧ B k/2 ≤ b i)
    (hMass : ∀ i < k, ∀ y : (X).Grp (i+1),
      ∑ z : (X).Grp (i+1), (1+((X).per (i+1)).dist y z)⁻¹^10 ≤ R)
    (hChord : ∀ i < k, ∀ x, MemLp (chordWeight (L := L) (φ := φ) b rate i x)
        (ENNReal.ofReal (2*q)) ((X).locHistoryLaw (n := n) g b β J) ∧
      lpNorm (chordWeight (L := L) (φ := φ) b rate i x)
        (ENNReal.ofReal (2*q)) ((X).locHistoryLaw (n := n) g b β J) ≤ Z)
    (hPred : ∀ i h (he : i+1+h = k) (F : FutureArray X n J (i+1+h)),
      (∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨i+1+h,by omega⟩ x) = 0) →
      let M := fun y ω => Bg.spinMatrix (liftGenerator (F.coeff ω) y)
      let E := (X).liftAncestor g (i+1) h
      let e := (X).liftAncestor g i 1
      squareNorm ((X).locHistoryLaw g b β J) q
        (fun x ω => Matrix.toEuclideanLin (M (E (e x)) ω - ∑ y, P i x y • M (E y) ω)
          (ω ⟨i,by omega⟩ x : Amb n)) ≤
        Cp * B k^(-1/2 : ℝ) * (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)) *
          squareNorm ((X).locHistoryLaw g b β J) (2*q) (fun x ω => liftAtSite (F.coeff ω) x)) :
    StepData (J := J) (φ := φ) D b B β q ρ H R Z (2*Ke) Cp k P
      (chordWeight (J := J) (L := L) (φ := φ) b rate) := by
  refine ⟨localK.smooth,localK.major,?_,?_,hChord,hMass,?_,?_⟩
  · intro i hi ω a b' hne
    rw [TorusChain.liftHistoryStep,dite_eq_left (show i < J by omega)] at hne
    exact localK.range i hi a b' _ _ hne
  · intro i hi ω A x
    let l : Fin J := ⟨i,by omega⟩
    have h := localK.edge i hi (ω l.castSucc) (ω l.succ) A x
    rw [← chordWeight_at (L := L) (φ := φ) b rate i l.isLt x ω] at h
    rw [TorusChain.liftHistoryStep,dite_eq_left l.isLt]
    have hz : 0 ≤ chordWeight (L := L) (φ := φ) b rate i x ω := by
      rw [chordWeight_at b rate i l.isLt]
      apply le_min (Real.log_nonneg (hb i hi).1)
      unfold TorusChain.liftChordWeight TorusChain.liftFineChord TorusChain.liftParentChord
      have h₁ : 0 ≤ b i := by linarith [(hb i hi).1]
      positivity
    have hnoise := noise_le hB (hb i hi).2
    have hcoeff : Ke*spinNoise (b i) ≤ (2*Ke)*B k^(-1/2 : ℝ) :=
      (mul_le_mul_of_nonneg_left hnoise hKe.le).trans_eq (by ring)
    refine h.trans ?_
    gcongr
  · intro i _
    rw [DriftSchur.ordinaryBlock_card (ordinaryGrid_isLawful φ hL),Nat.cast_pow]
    rw [show 2*R*((L : ℝ)^2*R) = 2*((L : ℝ)*R)^2 by ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),Real.sqrt_sq (by positivity)]
    rw [mul_assoc]
  · intro i h he F hfix M E e hiJ
    exact hPred i h he F (fun ω x => hfix ω x hk)

end SigmaModel.CostFixedRotation

