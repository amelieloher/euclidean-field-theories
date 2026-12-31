module

public import YMFlow.M456.Proofs.SeparatedTest.Level
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Torus.Torus01

/-!
# l.separatedtest, helper: the claim at one level

The cube `Y_s` around `w = R̄e₄`, `s = a + 1`, the test function `F̃` and the bounds of the lemma at one level
`m`, with `α = β_m ≥ 1`, from: x.sixth (the tree claims and (e.sixth) at `p`), the SU estimate, `C_m = covKernel T`
with `T` good (l.km) and the cone (l.maxwell), a realisation `A` of the Gaussian field with Wick's formula,
and part (i) of l.movingmoments at every root.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- Wick's formula for the coordinates of `A`, covariance `Γ`. -/
def WickAt {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)) (Γ : Kern) : Prop :=
  ∀ x y z w : Link ℤ × LieIdx N,
    Integrable (fun υ => coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w) P ∧
    ∫ υ, coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w ∂P =
      scalarCov Γ x y * scalarCov Γ z w + scalarCov Γ x z * scalarCov Γ y w + scalarCov Γ x w * scalarCov Γ y z

private theorem fin_arith {d CK X cR A P Q E v u T : ℝ}
    (hc : cR ≤ A) (hcov : A - d ^ 2 * (1 + 2 * CK) * X - d ^ 2 * X ^ 2 ≤ P) (hsu : P - (E + v) / 2 * u ≤ Q)
    (hv : v ≤ d * (d + 2) * CK ^ 2 / 4 + d ^ 2 * X / 4) (hX2 : X ≤ 1) (hX0 : 0 ≤ X) (hu : 0 ≤ u)
    (hT : d ^ 2 * (2 + 2 * CK) * X ≤ T) :
    v ≤ d * (d + 2) * CK ^ 2 / 4 + d ^ 2 / 4 ∧
      cR - T - (E + (d * (d + 2) * CK ^ 2 / 4 + d ^ 2 / 4)) / 2 * u ≤ Q := by
  have h1 : d ^ 2 * X ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hX2 (sq_nonneg d)
  have hv' : v ≤ d * (d + 2) * CK ^ 2 / 4 + d ^ 2 / 4 := by linarith
  refine ⟨hv', ?_⟩
  have h2 : X ^ 2 ≤ X := by nlinarith
  have h3 : d ^ 2 * X ^ 2 ≤ d ^ 2 * X := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
  have h4 := mul_le_mul_of_nonneg_right hv' hu
  have h5 : d ^ 2 * (1 + 2 * CK) * X + d ^ 2 * X ^ 2 ≤ d ^ 2 * (2 + 2 * CK) * X := by nlinarith
  nlinarith

/-- The bounds of the variance and the covariance at one level, for the box `[-a,a]⁴`, root `R̄e₄`. -/
theorem level_cov {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {α C6 Cρ CK CMM εs Rs : ℝ} (hα : 1 ≤ α) (hC6 : 0 ≤ C6) (hCK : 0 ≤ CK) (hCMM : 0 ≤ CMM)
    (hεs : 0 < εs) (hRs : 0 < Rs)
    (h6 : M456.LpLe μ 6 (fun U => absSU (hol U (plaq0 L))) (C6 * α ^ (-(1 / 2 : ℝ))))
    (hρ : ∀ V : SU N, |rho V - ‖skewPart (Lib.SUChart.mat V)‖ ^ 2 / 2| ≤ Cρ * absSU V ^ 3)
    {T : (Dir → ℝ) → Matrix Dir Dir ℂ} (hGS : Lib.SUChart.GoodSym CK T) (hcone : ConeAt εs Rs (covKernel T))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    (hA : IsCentredGaussianField P A (scalarCov (covKernel T))) (hW : WickAt P A (covKernel T))
    {Rb a R : ℕ} (hMM : MMAt μ α CMM (wpt L Rb) P A) (hR : 1 ≤ R)
    (hRbs : Rs ≤ Rb) (haR : R ≤ a) (hae : (a : ℝ) ≤ εs * Rb) (har : a ≤ Rb)
    (hRbK : (Rb : ℝ) ≤ K1 εs Rs * R) (hrα : ((Rb + 1 : ℕ) : ℝ) ≤ α ^ theta0) (h4r : 4 * (Rb + 1) < (L : ℕ))
    (hR8 : (3 * K1 εs Rs) ^ 8 * CMM * (R : ℝ) ^ 8 ≤ α ^ theta0) :
    ∫ U, (tF (fZ α (wpt L Rb) (Rb + 1)) (sY a) (Lib.Torus.cubeN a).card U -
        ∫ V, tF (fZ α (wpt L Rb) (Rb + 1)) (sY a) (Lib.Torus.cubeN a).card V ∂μ) ^ 2 ∂μ ≤ Vb N CK ∧
    Lib.Taylor.nC N / (32 * Real.pi ^ 4 * K1 εs Rs ^ 8) * (R : ℝ) ^ (-4 : ℤ) -
        Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * ((3 * K1 εs Rs) ^ 8 * CMM) * (R : ℝ) ^ 8 * α ^ (-theta0) -
        (Cρ ^ 2 * C6 ^ 6 + Vb N CK) / 2 * α ^ (-(1 / 2 : ℝ)) ≤
      ∫ U, (α * plaqRho U - ∫ V, α * plaqRho V ∂μ) *
        (tF (fZ α (wpt L Rb) (Rb + 1)) (sY a) (Lib.Torus.cubeN a).card U -
          ∫ V, tF (fZ α (wpt L Rb) (Rb + 1)) (sY a) (Lib.Torus.cubeN a).card V ∂μ) ∂μ := by
  classical
  have hα0 : 0 < α := by linarith
  have hK : 0 < K1 εs Rs := by unfold K1; positivity
  have hH := hyp hMM hA hW (r := Rb + 1) (by omega) h4r le_rfl hrα har
  obtain ⟨hvar, hcov⟩ := transfer_bounds hH rfl hGS hCK (by positivity)
    (by positivity) (cone_Y hcone hRbs hae)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRb0 : (0 : ℝ) < Rb := by
    have : 1 ≤ Rb := by omega
    exact_mod_cast this
  obtain ⟨hb1, hb2⟩ := card_Ycube_bounds haR (by omega : 2 * a + 1 ≤ 3 * Rb)
  have hn1 : (R : ℝ) ^ 4 ≤ ((Lib.Torus.cubeN a).card : ℝ) := by exact_mod_cast hb1
  have hn2 : ((Lib.Torus.cubeN a).card : ℝ) ≤ (3 * K1 εs Rs * R) ^ 4 := by
    have h1 : ((Lib.Torus.cubeN a).card : ℝ) ≤ (3 * (Rb : ℝ)) ^ 4 := by exact_mod_cast hb2
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hd : (0 : ℝ) ≤ Lib.Taylor.nC N := by unfold Lib.Taylor.nC; positivity
  obtain ⟨hX1, hX2, hc⟩ := numbers hd hCMM hK hR1 hRb0 hRbK hn1 hn2 hα0 hR8
  have hsu := su_split (μ := μ) hα0 hC6 hρ h6 (continuous_tP α (wpt L Rb) (Rb + 1) (iz Rb))
    (continuous_tF α (wpt L Rb) (Rb + 1) (sY a) (Lib.Torus.cubeN a).card) (tP_eq hα0.le Rb (Rb + 1))
  have hT : Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * (((Lib.Torus.cubeN a).card : ℝ) ^ 2 * (CMM * α ^ (-theta0))) ≤
      Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * ((3 * K1 εs Rs) ^ 8 * CMM) * (R : ℝ) ^ 8 * α ^ (-theta0) := by
    calc _ ≤ Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * ((3 * K1 εs Rs) ^ 8 * CMM * R ^ 8 * α ^ (-theta0)) :=
          mul_le_mul_of_nonneg_left hX1 (mul_nonneg (sq_nonneg _) (by linarith))
      _ = _ := by ring
  exact fin_arith hc hcov hsu hvar hX2 (by positivity) (Real.rpow_pos_of_pos hα0 _).le hT

/-- **The claim at one level**: the cube `Y_{a+1}` around `R̄e₄`, disjoint from the cube of radius `R` around
`0`, and `F̃` with its properties and bounds. -/
theorem level {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] (hT : M456.Sixth.TreeClaims N)
    {α C6 Cρ CK CMM εs Rs : ℝ} (hα : 1 ≤ α) (hC6 : 0 ≤ C6) (hCK : 0 ≤ CK) (hCMM : 0 ≤ CMM)
    (hεs : 0 < εs) (hεs8 : εs ≤ 1 / 8) (hRs : 0 < Rs)
    (h6 : M456.LpLe μ 6 (fun U => absSU (hol U (plaq0 L))) (C6 * α ^ (-(1 / 2 : ℝ))))
    (hρ : ∀ V : SU N, |rho V - ‖skewPart (Lib.SUChart.mat V)‖ ^ 2 / 2| ≤ Cρ * absSU V ^ 3)
    {T : (Dir → ℝ) → Matrix Dir Dir ℂ} (hGS : Lib.SUChart.GoodSym CK T) (hcone : ConeAt εs Rs (covKernel T))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    (hA : IsCentredGaussianField P A (scalarCov (covKernel T))) (hW : WickAt P A (covKernel T))
    (hMM : ∀ z, MMAt μ α CMM z P A) {R : ℕ} (hR : 2 ≤ R)
    (hR8 : (3 * K1 εs Rs) ^ 8 * CMM * (R : ℝ) ^ 8 ≤ α ^ theta0)
    (hRr : K1 εs Rs * R + 1 ≤ α ^ theta0) (hL : 4 * α ^ theta0 < ((L : ℕ) : ℝ)) :
    ∃ (w : Pt (Torus L)) (s : ℕ), (∀ x, InCubeT w s x → x ∉ centredCubeT R) ∧
      ∃ Ft : Field (Torus L) (SU N) → ℝ, DependsOn Ft (linksWithin (InCubeT w s)) ∧
        IsCk ∞ Ft (finLinks (linksWithin (InCubeT w s))) ∧ GaugeInv Ft ∧
        ∫ U, (Ft U - ∫ V, Ft V ∂μ) ^ 2 ∂μ ≤ Vb N CK ∧
        Lib.Taylor.nC N / (32 * Real.pi ^ 4 * K1 εs Rs ^ 8) * (R : ℝ) ^ (-4 : ℤ) -
            Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * ((3 * K1 εs Rs) ^ 8 * CMM) * (R : ℝ) ^ 8 * α ^ (-theta0) -
            (Cρ ^ 2 * C6 ^ 6 + Vb N CK) / 2 * α ^ (-(1 / 2 : ℝ)) ≤
          ∫ U, (α * plaqRho U - ∫ V, α * plaqRho V ∂μ) * (Ft U - ∫ V, Ft V ∂μ) ∂μ := by
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ℕ, Rb = ⌈(R : ℝ) / εs⌉₊ + ⌈Rs⌉₊ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌊εs * Rb⌋₊ := ⟨_, rfl⟩
  obtain ⟨hRbs, haR, hae, hsep, har, hRbK⟩ := radii hεs hεs8 hRs hR hRb ha
  have hRbK' : (Rb : ℝ) ≤ K1 εs Rs * R := hRbK
  have hrα : ((Rb + 1 : ℕ) : ℝ) ≤ α ^ theta0 := by push_cast; linarith
  have h4r : 4 * (Rb + 1) < (L : ℕ) := by
    have : ((4 * (Rb + 1) : ℕ) : ℝ) < ((L : ℕ) : ℝ) := by
      push_cast at hrα ⊢
      linarith
    exact_mod_cast this
  have hFt : tFt α (wpt L Rb) (a + 1) a (Lib.Torus.cubeN a).card =
      tF (fZ α (wpt L Rb) (Rb + 1)) (sY a) (Lib.Torus.cubeN a).card :=
    funext (tFt_eq hT α (wpt L Rb) _ (by omega) (by omega) h4r le_rfl)
  refine ⟨wpt L Rb, a + 1, cube_disjoint (by omega) (by omega),
    tFt α (wpt L Rb) (a + 1) a (Lib.Torus.cubeN a).card, tFt_dependsOn α _ _ le_rfl, tFt_isCk α _ _ _ _ _,
    tFt_gaugeInv hT α _ _ (by omega) (by omega) le_rfl, ?_⟩
  rw [hFt]
  exact level_cov hα hC6 hCK hCMM hεs hRs h6 hρ hGS hcone hA hW (hMM _) (by omega) hRbs haR hae har hRbK'
    hrα h4r hR8

end YMFlow.M456.Proofs.SeparatedTest
