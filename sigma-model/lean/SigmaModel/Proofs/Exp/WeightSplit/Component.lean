module

public import SigmaModel.Proofs.Exp.WeightSplit.Samples
public import SigmaModel.Proofs.Exp.WeightSplit.Gaussian
public import SigmaModel.Proofs.Exp.Region.Proof

/-!
# Retained component marginals for WeightSplit (L1485–L1487, L1505)

The local read comparison established in RegionFree is used with
the product fixed spins and the common Gaussian coordinate restrictions.
-/

@[expose] public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals MeasureTheory Bg

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The Gaussian sites actually read by an isolated component. -/
noncomputable def readFree (C : Finset (StepLabel G G')) : Finset G :=
  X.free (supportUnion X.supp C) (StepOn.patternOf C) ∩ X.sites (ExpRegion.readBlocks X C)

noncomputable def readIncl (C : Finset (StepLabel G G')) :
    readFree X C × Fin n → X.free (supportUnion X.supp C) (StepOn.patternOf C) × Fin n :=
  fun p => (⟨p.1.val,(Finset.mem_inter.mp p.1.property).1⟩,p.2)

/-- The coordinate law used for the isolated component. -/
noncomputable def readCov (C : Finset (StepLabel G G')) :
    Matrix (readFree X C × Fin n) (readFree X C × Fin n) ℝ :=
  (Matrix.kronecker (X.matC (supportUnion X.supp C) (StepOn.patternOf C))
    (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (readIncl X C) (readIncl X C)

/-- Extend the read coordinates by zero on unused free sites. -/
noncomputable def extendRead (C : Finset (StepLabel G G'))
    (z : readFree X C × Fin n → ℝ) :
    X.free (supportUnion X.supp C) (StepOn.patternOf C) × Fin n → ℝ :=
  fun p => if h : p.1.val ∈ readFree X C then z (⟨p.1.val,h⟩,p.2) else 0

theorem extendRead_incl (C : Finset (StepLabel G G'))
    (z : readFree X C × Fin n → ℝ) (p : readFree X C × Fin n) :
    extendRead X C z (readIncl X C p) = z p := by
  simp [extendRead,readIncl,p.1.property]

theorem measurable_extendRead (C : Finset (StepLabel G G')) :
    Measurable (extendRead X C) := by
  apply Measurable.of_eval
  intro p
  by_cases h : p.1.val ∈ readFree X C
  · let k : readFree X C × Fin n := (⟨p.1.val,h⟩,p.2)
    simpa only [extendRead,dite_eq_left h,k] using
      (measurable_pi_apply k : Measurable (fun z : readFree X C × Fin n → ℝ => z k))
  · simp only [extendRead,dite_eq_right h]
    exact measurable_const

/-- The full integrand as a function of the fixed and Gaussian variables. -/
noncomputable def rawIntegrand (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice)
    (p : Config (X.fixed (supportUnion X.supp C) (StepOn.patternOf C)) n ×
      (X.free (supportUnion X.supp C) (StepOn.patternOf C) × Fin n → ℝ)) : 𝕜 :=
  X.integrand (supportUnion X.supp C) C V A
    (X.sample (supportUnion X.supp C) (StepOn.patternOf C) V p.1 p.2)

/-- The integrand after the unused Gaussian coordinates have been removed. -/
noncomputable def readIntegrand (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice)
    (p : Config (X.fixed (supportUnion X.supp C) (StepOn.patternOf C)) n ×
      (readFree X C × Fin n → ℝ)) : 𝕜 :=
  rawIntegrand X C V A (p.1, extendRead X C p.2)

theorem measurable_readIntegrand (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (hm : Measurable (rawIntegrand X C V A)) :
    Measurable (readIntegrand X C V A) := by
  let f (p : Config (X.fixed (supportUnion X.supp C) (StepOn.patternOf C)) n ×
      (readFree X C × Fin n → ℝ)) := (p.1, extendRead X C p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_extendRead X C).comp measurable_snd)
  change Measurable (rawIntegrand X C V A ∘ f)
  exact hm.comp hf

/-- Compare any two configurations agreeing at the read sites, using the
checked pointwise read lemma from the regional restriction proof. -/
theorem integrand_of_reads (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C : Finset (StepLabel G G')} {B : Finset G'}
    (hBS : supportUnion X.supp C ⊆ B) {V : Config G' n} {q q' : Config G n}
    (hq : ∀ x ∈ X.sites (ExpRegion.readBlocks X C), q x = q' x)
    (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    {δ κ : ℝ} {d : ℕ}
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar) (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.integrand B C V A q = X.integrand (supportUnion X.supp C) C V A q' := by
  have hctx : ExpRegion.ReadContext X B C V q q' := ⟨hg,hc,hM,hBS,ha,hq⟩
  exact hctx.integrand_eq A hA hF hK hu hR hradius

theorem readIntegral_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C : Finset (StepLabel G G')} {V : Config G' n} (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    {δ κ : ℝ} {d : ℕ}
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar) (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8)
    (hPSD : (X.matC (supportUnion X.supp C) (StepOn.patternOf C)).PosSemidef)
    (hmeas : Measurable (readIntegrand X C V A))
    (η : Config (X.fixed (supportUnion X.supp C) (StepOn.patternOf C)) n) :
    (∫ z, readIntegrand X C V A (η,z) ∂gaussianCoords 0 (readCov X C)) =
      ∫ Z, X.integrand (supportUnion X.supp C) C V A
        (X.sample (supportUnion X.supp C) (StepOn.patternOf C) V η Z)
        ∂X.noise n (supportUnion X.supp C) (StepOn.patternOf C) := by
  let S := supportUnion X.supp C
  let m := StepOn.patternOf C
  let P := Matrix.kronecker (X.matC S m) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP : P.PosSemidef := hPSD.kronecker Matrix.PosSemidef.one
  have hmarg := SpinContraction.centered_gaussian_marginal (readIncl X C) P hP
  have hmap : (X.noise n S m).map (fun z => z ∘ readIncl X C) =
      gaussianCoords 0 (readCov X C) := hmarg
  have hproj : Measurable (fun z : X.free S m × Fin n → ℝ => z ∘ readIncl X C) :=
    Measurable.of_eval fun i => measurable_pi_apply (readIncl X C i)
  have htest : Measurable (fun z => readIntegrand X C V A (η,z)) :=
    hmeas.comp (measurable_const.prodMk measurable_id)
  rw [← hmap, integral_map hproj.aemeasurable htest.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Z => by
    unfold readIntegrand rawIntegrand
    symm
    apply integrand_of_reads X hg hc ha hM (Finset.Subset.refl S) _ A hA hF hK hu hR hradius
    intro x hx
    apply ExpRegion.sample_eq_at X S S m V η η _ _ rfl x Iff.rfl (fun _ => rfl)
    intro hb hs i
    let p : readFree X C × Fin n := (⟨x,Finset.mem_inter.mpr ⟨hs,hx⟩⟩,i)
    exact (extendRead_incl X C (Z ∘ readIncl X C) p).symm

end SigmaModel.ExpWeightSplit

