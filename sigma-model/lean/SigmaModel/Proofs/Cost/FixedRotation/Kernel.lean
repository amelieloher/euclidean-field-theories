module

public import SigmaModel.Proofs.Cost.FixedRotation.Local

/-! Assemble the single-observation estimates for the fixed-rotation copy defects,
L4958 and L4978–L4986. -/

public section

open scoped Matrix
namespace SigmaModel.CostFixedRotation

variable {n L k m₀ : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "g" => fun _ => ordinaryGrid φ L

/-- The specialized local kernel estimates are applied at the same strength,
inverse order, and remainder used in the primitive. -/
theorem local_kernel_of (D : ℕ → LiftStepData n L) (K : StepRules) (Ag : ℕ → ℝ)
    (F : FormClass) (σ : ℕ → ℕ → ℝ) (A : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (order : ℕ) (Cjet : ℕ → ℝ) (b : ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
    (Cfree : ℕ → Lattice → Lattice → ℝ)
    (ρ H Ke rate bg be br bs : ℝ) (hc : 0 < c) (hC : c ≤ C)
    (hk : k ≤ m₀) (hg : K.grid = g)
    (hU : LiftProductFamily D K φ Ag F σ A d c C order m₀ Cjet b κ Cfree)
    (hpatch : ∀ i < k, LiftPatchPeriod (D i) X i)
    (hstrength : ∀ i < k, bg ≤ b i ∧ be ≤ b i ∧ br ≤ b i ∧ bs ≤ b i)
    (hratio : ∀ i < k, b i/2 ≤ b (i+1) ∧ b (i+1) ≤ 2*b i)
    (hGrad : ∀ D' : LiftStepData n L, bg ≤ D'.strength → D'.order = order → D'.upper = C →
      D'.IsLocal φ Ag F σ A d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D'.chart.precision V)) →
      D'.strength/2 ≤ D'.nextStrength → D'.nextStrength ≤ 2*D'.strength →
      ∀ (T : TorusChain) i, LiftPatchPeriod D' T i →
        LiftStepMajorized T D'.grid i (D'.kernel T i) ρ H)
    (hEdge : ∀ D' : LiftStepData n L, be ≤ D'.strength → D'.order = order → D'.upper = C →
      D'.IsLocal φ Ag F σ A d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D'.chart.precision V)) →
      D'.strength/2 ≤ D'.nextStrength → D'.nextStrength ≤ 2*D'.strength →
      ∀ (T : TorusChain) i, LiftPatchPeriod D' T i →
      ∀ q V (A : LiftLabel (T.Grp (i+1)) n → ℝ) x,
        ‖liftAtSite ((D'.kernel T i q V - liftPlaneKernel
          (foldKernel (T.per i).lift (T.per (i+1)).proj (D'.grid.pred D'.covariance))) *ᵥ A) x‖ ≤
          Ke * spinNoise D'.strength *
            min (Real.log D'.strength)
              (T.liftChordWeight D'.grid D'.strength D'.nextStrength rate i x q V) *
            ∑ e : EdgeOf (T.Grp (i+1)), (1+(T.per (i+1)).dist
              ((T.per i).blockOf D'.grid (T.per (i+1)) x) e.1)⁻¹^10 *
                ‖liftSpatialGrad (T.per (i+1)).step (fun y (_ : Unit) => liftAtSite A y) e ()‖)
    (hRange : ∀ D' : LiftStepData n L, br ≤ D'.strength → D'.order = order →
      D'.IsLocal φ Ag F σ A d Cjet →
      (∀ V, (liftGaussianCov (Real.log D'.strength) D'.upper (D'.chart.precision V)).PosDef) →
      ∀ (T : TorusChain) i, LiftPatchPeriod D' T i →
      ∀ x y, (Real.log D'.strength^18 < T.liftParentDist D'.grid i x.1 y.1 →
        ∀ q V, D'.kernel T i q V x y = 0) ∧
      ∀ (q q' : Config (T.Grp i) n) (V V' : Config (T.Grp (i+1)) n),
        Set.EqOn q q' {z | (T.per i).dist x.1 z ≤ Real.log D'.strength^18} →
        Set.EqOn V V' {z | T.liftParentDist D'.grid i x.1 z ≤ Real.log D'.strength^18} →
        D'.kernel T i q V x y = D'.kernel T i q' V' x y)
    (hSmooth : ∀ D' : LiftStepData n L, bs ≤ D'.strength → D'.order = order →
      D'.IsLocal φ Ag F σ A d Cjet → D'.upper = C →
      (∀ V, Bg.MatrixInSpectralInterval c C (D'.chart.precision V)) →
      D'.strength ≤ 2*D'.nextStrength → D'.nextStrength ≤ 2*D'.strength →
      ∀ (T : TorusChain) i, LiftPatchPeriod D' T i → LiftSmoothKernel (D'.kernel T i)) :
    LocalKernel (t := t) (φ := φ) D b ρ H Ke rate k (fun i => (X).liftPred g Cfree i 1) := by
  have hlocal (i : ℕ) (hi : i < k) :
      LiftSmoothKernel ((D i).kernel X i) ∧
        LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H ∧
        (∀ x y q V, (D i).kernel X i q V x y ≠ 0 →
          (X).liftParentDist (g i) i x.1 y.1 ≤ Real.log (b i)^18) ∧
        ∀ q V (A : LiftLabel ((X).Grp (i+1)) n → ℝ) x,
          ‖liftAtSite (((D i).kernel X i q V - liftPlaneKernel ((X).liftPred g Cfree i 1))
            *ᵥ A) x‖ ≤ Ke*spinNoise (b i) *
            min (Real.log (b i)) ((X).liftChordWeight (g i) (b i) (b (i+1)) rate i x q V) *
              ∑ e : EdgeOf ((X).Grp (i+1)), (1+((X).per (i+1)).dist
                (((X).per i).blockOf (g i) ((X).per (i+1)) x) e.1)⁻¹^10 *
                  ‖liftSpatialGrad ((X).per (i+1)).step
                    (fun y (_ : Unit) => liftAtSite A y) e ()‖ := by
    obtain ⟨hmatch,hord,hupper,hloc,hspec⟩ := hU i (hi.trans_le hk)
    obtain ⟨hRule,hlev,hb,hbn,_,hcov⟩ := hmatch
    have hgrid : (D i).grid = g i := by rw [LiftStepData.grid,hRule,hlev,hg]
    have hratio1 : (D i).strength/2 ≤ (D i).nextStrength := by rw [hb,hbn];exact (hratio i hi).1
    have hratio2 : (D i).nextStrength ≤ 2*(D i).strength := by rw [hb,hbn];exact (hratio i hi).2
    obtain ⟨hbg,hbe,hbr,hbs⟩ := hstrength i hi
    have hmajor := hGrad (D i) (by rwa [hb]) hord hupper hloc hspec
      hratio1 hratio2 X i (hpatch i hi)
    rw [hgrid] at hmajor
    have hsm := hSmooth (D i) (by rwa [hb]) hord hloc hupper hspec
      (by linarith) hratio2 X i (hpatch i hi)
    refine ⟨hsm,hmajor,?_,?_⟩
    · intro x y q V hne
      by_contra! hfar
      have hpos V : (liftGaussianCov (Real.log (D i).strength) (D i).upper
          ((D i).chart.precision V)).PosDef := by
        rw [hupper]
        exact (LiftGaussian.proof c C hc hC _ _ (hspec V)).1
      exact hne ((hRange (D i) (by rwa [hb]) hord hloc hpos X i (hpatch i hi) x y).1
        (by rwa [hb,hgrid]) q V)
    · intro q V A x
      have he := hEdge (D i) (by rwa [hb]) hord hupper hloc hspec
        hratio1 hratio2 X i (hpatch i hi) q V A x
      rw [hb,hbn,hgrid,hcov] at he
      have hp : (X).liftPred g Cfree i 1 =
          foldKernel ((X).per i).lift ((X).per (i+1)).proj ((g i).pred (Cfree i)) := by
        ext x y
        simp [TorusChain.liftPred,predChain,ObsFold.kerMul_one_left]
      rw [hp]
      exact he
  exact ⟨fun i hi => (hlocal i hi).1,fun i hi => (hlocal i hi).2.1,
    fun i hi => (hlocal i hi).2.2.1,fun i hi => (hlocal i hi).2.2.2⟩

end SigmaModel.CostFixedRotation

