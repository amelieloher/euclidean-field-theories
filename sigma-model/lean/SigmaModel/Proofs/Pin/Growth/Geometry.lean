module

public import SigmaModel.Proofs.Pin.Growth.Setup

/-! Folded prediction rows and local estimates on the explicit offered family,
L4653–L4659 and L4679. -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.PinGrowthProof

variable {n L J m : ℕ} [NeZero L]
  {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {F : FormClass} {K : StepRules}
  {CL : ℝ} {σ : ℕ → ℕ → ℝ} {d : ℕ → ℕ} {c C : ℝ}
  {Jorder J' : ℕ} {Cjet : ℕ → ℝ}
  {b bB : ℕ → ℝ} {κ : ℕ → Lattice → ℝ} {Cfree : ℕ → Lattice → Lattice → ℝ}
  {D : ℕ → LiftStepData n L} {X : TorusChain} {β : ℝ}
  {transport rate B S M₀ T Bpoly : ℝ}

theorem family_geometry (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hr : LocRegularRules K φ L Ag CL σ) (hκ : ∀ i, IsForm F (κ i))
    (hfree : IsFreeTower K.grid κ Cfree) (hcomp : X.IsCompatible K.grid J)
    (hm : m < J) (hsc : LiftPreliminary.ScaleData n L X β M₀ T b bB J m)
    (hT : 1 ≤ T) (hTM : M₀ ≤ T) (hpoly : CL ≤ Bpoly)
    (hfam : LiftProductFamily D K φ Ag F σ CL d c C Jorder m Cjet b κ Cfree)
    (hbudget : ∀ k ≤ m, ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, (b j)⁻¹) ≤
      S*(1+Real.log (bB i / bB k)))
    {bv bp a Bt : ℝ} (hbv : bv ≤ T) (hbp : bp ≤ T)
    (hV : ∀ D₀ : LiftStepData n L, bv ≤ D₀.strength → D₀.order = Jorder →
      D₀.upper = C → D₀.IsLocal φ Ag F σ Bpoly d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D₀.chart.precision V)) →
      ∀ X i, LiftPatchPeriod D₀ X i → D₀.strength/2 ≤ D₀.nextStrength →
      D₀.nextStrength ≤ 2*D₀.strength → PinTransportMajorized D₀ J' X i transport rate B)
    (hPatch : ∀ D₀ : LiftStepData n L, bp ≤ D₀.strength → D₀.order = Jorder →
      D₀.upper = C → D₀.IsLocal φ Ag F σ Bpoly d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D₀.chart.precision V)) →
      ∀ X i, LiftPatchPeriod D₀ X i → D₀.strength/2 ≤ D₀.nextStrength →
      D₀.nextStrength ≤ 2*D₀.strength → PinPatchCoefficients D₀ J' X i)
    (ha : 0 < a) (hPred : ∀ i, KernelLe (ordinaryGrid φ L).centreDist a
      ((ordinaryGrid φ L).pred (Cfree i)) Bt Bt)
    (hTail : ∀ b ≥ T, 2*(Real.exp (-a*Real.log b^6)*Bt) ≤ spinNoise b^2)
    {Bp : ℝ} (hBp : Bp ≤ B) (hsmall : Bp / (L:ℝ) ≤ 1/2)
    (hRows : ∀ i l, i+l ≤ m →
      KernelLe (fun _ _ => 0) 0 (X.liftPred K.grid Cfree i l) Bp (Bp*((L:ℝ)^l)^2) ∧
        ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+l))) ℝ,
          X.liftGradPred K.grid Cfree i l = P * Matrix.of (gradKer (X.per (i+l)).step) ∧
          KernelLe (fun _ _ => 0) 0 P (Bp/(L:ℝ)^l) (Bp*(L:ℝ)^l)) :
    RunGeometry (⟨K.grid,b,β,D,J',transport⟩ : PinRun n L) X J m Cfree bB rate B S := by
  let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
  have hreg (i : ℕ) : (K.grid i).IsRegular Ag := by rw [hr.2.1]; exact hr.1
  have hstr (i : ℕ) (hi : i < m) : (D i).strength = b i := (hfam i hi).1.2.2.1
  have hnext (i : ℕ) (hi : i < m) : (D i).nextStrength = b (i+1) := (hfam i hi).1.2.2.2.1
  have hloc (i : ℕ) (hi : i < m) : (D i).IsLocal φ Ag F σ Bpoly d Cjet :=
    (hfam i hi).2.2.2.1.mono_poly hpoly
  have hperiod (i : ℕ) (hi : i < m) : LiftPatchPeriod (D i) X i := by
    constructor
    · rw [(hloc i hi).1, ← congrFun hr.2.1 i]
      exact hcomp i (hi.trans hm)
    · rw [hstr i hi]
      exact hsc.long i hi.le
  have hratio (i : ℕ) (hi : i < m) :
      (D i).strength/2 ≤ (D i).nextStrength ∧ (D i).nextStrength ≤ 2*(D i).strength := by
    rw [hstr i hi, hnext i hi]
    exact hsc.ratio i hi
  have htail (i : ℕ) (hi : i < m) (x : X.Grp i) :
      ∑ y, |clippedPred (R := R) (X := X) i x y - X.liftPred K.grid Cfree i 1 x y| ≤
        spinNoise (b i)^2 := by
    have hcoarse : (X.per i).IsCoarse (ordinaryGrid φ L) (X.per (i+1)) := by
      rw [← congrFun hr.2.1 i]
      exact hcomp i (hi.trans hm)
    have hf : (ordinaryGrid φ L).IsCovariance (κ i) (Cfree i) := by
      rw [← congrFun hr.2.1 i]
      exact hfree.cov i
    have hh := (LiftSource.folded_compensated_prediction hr.1 (hκ i) hf ha.le (hPred i)
      X i hcoarse (Real.log (b i))).2 x
    have he : (D i).covariance = Cfree i := (hfam i hi).1.2.2.2.2.2
    rw [pred_one]
    simpa only [clippedPred, R, (hloc i hi).1, he, hstr i hi, LiftPreliminary.onePred,
      hr.2.1, Matrix.of_apply, Real.norm_eq_abs] using hh.trans (hTail (b i) (hsc.large i hi.le))
  refine make_geometry hn hL hsc hm.le hT hTM ⟨Ag,hreg⟩ hbudget hstr ?_ ?_ ?_ ?_ htail
  · intro i hi
    exact hV (D i) (by rw [hstr i hi]; exact hbv.trans (hsc.large i hi.le))
      (hfam i hi).2.1 (hfam i hi).2.2.1 (hloc i hi) (hfam i hi).2.2.2.2
      X i (hperiod i hi) (hratio i hi).1 (hratio i hi).2
  · intro i hi
    exact hPatch (D i) (by rw [hstr i hi]; exact hbp.trans (hsc.large i hi.le))
      (hfam i hi).2.1 (hfam i hi).2.2.1 (hloc i hi) (hfam i hi).2.2.2.2
      X i (hperiod i hi) (hratio i hi).1 (hratio i hi).2
  · intro i l hi x
    exact (finite_row (hRows i l hi).1 x).trans hBp
  · intro i hi
    obtain ⟨P,hP,hR⟩ := (hRows i 1 (by omega)).2
    exact ⟨P,hP,fun e => (finite_row hR e).trans (by simpa using hsmall)⟩

end SigmaModel.PinGrowthProof
