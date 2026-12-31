module

public import SigmaModel.Proofs.Exp.WeightSplit.Integrand
public import SigmaModel.Proofs.Exp.WeightSplit.MarginalLaws
public import SigmaModel.Proofs.Exp.WeightSplit.Integration
public import SigmaModel.Proofs.Exp.WeightSplit.Draws

/-!
# Integration of two selections for WeightSplit (L1484–L1487, L1505)

The retained spins and the Gaussian variables are integrated using their
product laws, and the independent choices are summed over the partition.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals MeasureTheory Bg

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

structure IntegralContext (C D : Finset (StepLabel G G')) (V : Config G' n)
    (r : ℕ) (δ κ : ℝ) : Prop where
  scales : ExpRegion.ReadScales X.toStepData
  coarse : X.T.IsCoarse X.g X.T'
  disj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D)
  testC : X.selections.test X.T' X.u' V C
  testD : X.selections.test X.T' X.u' V D
  outputThreshold : 0 < X.u'
  outputMask : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side
  smooth : X.F.IsRegular X.T r X.M X.u 32 δ
  cover : X.K.IsRegular X.T X.M X.u 32 κ
  psd : ∀ B m, (X.matC B m).PosSemidef
  measC : ∀ A : G' → Option Lattice, Measurable (rawIntegrand X C V A)
  measD : ∀ A : G' → Option Lattice, Measurable (rawIntegrand X D V A)

namespace IntegralContext
variable {X} {C D : Finset (StepLabel G G')} {V : Config G' n}
  {r : ℕ} {δ κ : ℝ} (h : IntegralContext X C D V r δ κ)

local notation "S" => supportUnion X.supp C
local notation "T" => supportUnion X.supp D
local notation "B" => S ∪ T
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf D
local notation "mU" => StepOn.patternOf (C ∪ D)
local notation "FC" => X.fixed S m
local notation "FD" => X.fixed T m'
local notation "FU" => X.fixed B mU
local notation "DC" => X.drawn S m
local notation "DD" => X.drawn T m'
local notation "DU" => X.drawn B mU

include h

theorem localC : LocalData X C D (readBlocks X C) :=
  ⟨h.scales.grid,h.coarse,h.scales.avg,h.scales.side,h.disj,
    read_buffer X h.scales.grid h.scales.side C⟩

theorem localD : LocalData X D C (readBlocks X D) :=
  ⟨h.scales.grid,h.coarse,h.scales.avg,h.scales.side,h.disj.symm,
    read_buffer X h.scales.grid h.scales.side D⟩

private theorem hFixed : FU = FC ∪ FD :=
  fixed_union X h.scales.grid h.coarse h.scales.side h.disj

private theorem hFixedD : FU = FD ∪ FC := h.hFixed.trans (Finset.union_comm _ _)

private theorem hDrawn : DU = DC ∪ DD :=
  drawn_union X h.scales.grid h.coarse h.scales.side h.disj

private theorem hDrawnD : DU = DD ∪ DC := h.hDrawn.trans (Finset.union_comm _ _)

private theorem hFixedDisj : Disjoint FC FD :=
  (sites_disjoint X h.scales.grid h.coarse h.disj).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem hDrawnDisj : Disjoint DC DD :=
  h.disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private noncomputable def iC := joinedIncl h.localC rfl rfl
private noncomputable def iD := joinedIncl h.localD (Finset.union_comm S T)
  (congrArg StepOn.patternOf (Finset.union_comm C D))

private theorem pointwise (σ : DU → Option X.g.block) (η : Config FU n)
    (Z : X.free B mU × Fin n → ℝ) :
    X.integrand B (C ∪ D) V (X.choice B mU σ) (X.sample B mU V η Z) =
      readIntegrand X C V (X.choice S m (drawRead X h.hDrawn σ))
        (fixedRead h.hFixed η,Z ∘ h.iC) *
      readIntegrand X D V (X.choice T m' (drawRead X h.hDrawnD σ))
        (fixedRead h.hFixedD η,Z ∘ h.iD) := by
  let A := X.choice B mU σ
  let AC := X.choice S m (drawRead X h.hDrawn σ)
  let AD := X.choice T m' (drawRead X h.hDrawnD σ)
  let q := X.sample B mU V η Z
  have hAC (Y : G') (_ : Y ∈ B) (hY : X.Near m 14 (X.g.blockPlace (X.T'.lift Y))) :
      A Y = AC Y := choice_restrict X h.scales.grid h.coarse h.scales.side h.hDrawn σ hY
  have hAD (Y : G') (_ : Y ∈ T ∪ S) (hY : X.Near m' 14 (X.g.blockPlace (X.T'.lift Y))) :
      A Y = AD Y := choice_restrict X h.scales.grid h.coarse h.scales.side h.hDrawnD σ hY
  have hctxC : AssignedContext X C D V A AC :=
    ⟨h.localC,h.testC,h.scales.radius,h.outputThreshold,h.outputMask,hAC⟩
  have hctxD : AssignedContext X D C V A AD :=
    ⟨h.localD,h.testD,h.scales.radius,h.outputThreshold,h.outputMask,hAD⟩
  rw [integrand_split hctxC hctxD q]
  congr 1
  · unfold readIntegrand rawIntegrand
    apply integrand_of_reads X h.scales.grid h.coarse h.scales.avg h.scales.side
      Finset.subset_union_left _ AC (choice_mem X S m _)
      h.smooth h.cover h.scales.threshold h.scales.radius h.scales.mask
    intro x hx
    apply sample_restrict X h.scales.grid h.coarse h.scales.avg h.scales.side h.disj
      rfl rfl h.hFixed η Z _ (ExpRegion.read_buffer X h.scales.grid h.scales.side C)
      (ExpRegion.read_subset_support X h.scales.grid h.scales.side C) hx
    intro hb hc i
    let p : readFree X C × Fin n := (⟨x,Finset.mem_inter.mpr ⟨hc,hx⟩⟩,i)
    exact (extendRead_incl X C (Z ∘ h.iC) p).symm
  · unfold readIntegrand rawIntegrand
    apply integrand_of_reads X h.scales.grid h.coarse h.scales.avg h.scales.side
      Finset.subset_union_right _ AD (choice_mem X T m' _)
      h.smooth h.cover h.scales.threshold h.scales.radius h.scales.mask
    intro x hx
    apply sample_restrict X h.scales.grid h.coarse h.scales.avg h.scales.side h.disj.symm
      (Finset.union_comm S T) (congrArg StepOn.patternOf (Finset.union_comm C D))
      h.hFixedD η Z _ (ExpRegion.read_buffer X h.scales.grid h.scales.side D)
      (ExpRegion.read_subset_support X h.scales.grid h.scales.side D) hx
    intro hb hc i
    let p : readFree X D × Fin n := (⟨x,Finset.mem_inter.mpr ⟨hc,hx⟩⟩,i)
    exact (extendRead_incl X D (Z ∘ h.iD) p).symm

private noncomputable def componentIntegral (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n)
    (σ : X.drawn (supportUnion X.supp C) (StepOn.patternOf C) → Option X.g.block) : 𝕜 :=
  ∫ η, ∫ Z, X.integrand (supportUnion X.supp C) C V
      (X.choice (supportUnion X.supp C) (StepOn.patternOf C) σ)
      (X.sample (supportUnion X.supp C) (StepOn.patternOf C) V η Z)
    ∂X.noise n (supportUnion X.supp C) (StepOn.patternOf C)
    ∂productUnif (X.fixed (supportUnion X.supp C) (StepOn.patternOf C)) n

private theorem draw_integral (σ : DU → Option X.g.block) :
    (∫ η, ∫ Z, X.integrand B (C ∪ D) V (X.choice B mU σ) (X.sample B mU V η Z)
      ∂X.noise n B mU ∂productUnif FU n) =
    componentIntegral X C V (drawRead X h.hDrawn σ) *
      componentIntegral X D V (drawRead X h.hDrawnD σ) := by
  let AC := X.choice S m (drawRead X h.hDrawn σ)
  let AD := X.choice T m' (drawRead X h.hDrawnD σ)
  let p := fixedRead (n := n) h.hFixed
  let p' := fixedRead (n := n) h.hFixedD
  have hp : Measurable p := Measurable.of_eval fun x => measurable_pi_apply _
  have hp' : Measurable p' := Measurable.of_eval fun x => measurable_pi_apply _
  have hi : Measurable (fun Z : X.free B mU × Fin n → ℝ => Z ∘ h.iC) :=
    Measurable.of_eval fun x => measurable_pi_apply (h.iC x)
  have hj : Measurable (fun Z : X.free B mU × Fin n → ℝ => Z ∘ h.iD) :=
    Measurable.of_eval fun x => measurable_pi_apply (h.iD x)
  have hμ : (productUnif FU n).map (fun η => (p η,p' η)) =
      (productUnif FC n).prod (productUnif FD n) :=
    productUnif_partition n h.hFixed h.hFixedDisj
  have hν := joined_noise_map h.localC h.localD (h.psd B mU)
  have hmeasC := measurable_readIntegrand X C V AC (h.measC AC)
  have hmeasD := measurable_readIntegrand X D V AD (h.measD AD)
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif FC n) := by unfold productUnif; infer_instance
  have : IsFiniteMeasure (productUnif FD n) := by unfold productUnif; infer_instance
  have : IsProbabilityMeasure (gaussianCoords 0 (readCov X C)) := by
    unfold gaussianCoords
    infer_instance
  have : IsProbabilityMeasure (gaussianCoords 0 (readCov X D)) := by
    unfold gaussianCoords
    infer_instance
  calc
    _ = ∫ η, ∫ Z, readIntegrand X C V AC (p η,Z ∘ h.iC) *
        readIntegrand X D V AD (p' η,Z ∘ h.iD) ∂X.noise n B mU ∂productUnif FU n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun η =>
        integral_congr_ae (Filter.Eventually.of_forall fun Z => h.pointwise σ η Z)
    _ = (∫ η, ∫ z, readIntegrand X C V AC (η,z) ∂gaussianCoords 0 (readCov X C)
          ∂productUnif FC n) *
        ∫ η, ∫ z, readIntegrand X D V AD (η,z) ∂gaussianCoords 0 (readCov X D)
          ∂productUnif FD n := by
      exact nested_integral_split (productUnif FU n) (productUnif FC n) (productUnif FD n)
        (X.noise n B mU) (gaussianCoords 0 (readCov X C)) (gaussianCoords 0 (readCov X D))
        p p' hp hp' _ _ hi hj hμ hν _ _ hmeasC hmeasD
    _ = _ := by
      congr 1
      · exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
          readIntegral_eq X h.scales.grid h.coarse h.scales.avg h.scales.side AC
            (choice_mem X S m _) h.smooth h.cover h.scales.threshold h.scales.radius
            h.scales.mask (h.psd S m) hmeasC η)
      · exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
          readIntegral_eq X h.scales.grid h.coarse h.scales.avg h.scales.side AD
            (choice_mem X T m' _) h.smooth h.cover h.scales.threshold h.scales.radius
            h.scales.mask (h.psd T m') hmeasD η)

theorem split_weight :
    X.selections.weight (C ∪ D) V = X.selections.weight C V * X.selections.weight D V := by
  change X.weightIn (supportUnion X.supp (C ∪ D)) (C ∪ D) V =
    X.weightIn S C V * X.weightIn T D V
  rw [support_union X C D, X.weightIn_of_test h.outputThreshold (test_union X h.testC h.testD),
    X.weightIn_of_test h.outputThreshold h.testC, X.weightIn_of_test h.outputThreshold h.testD]
  calc
    _ = ∑ σ : DU → Option X.g.block,
        componentIntegral X C V (drawRead X h.hDrawn σ) *
          componentIntegral X D V (drawRead X h.hDrawnD σ) :=
      Finset.sum_congr rfl fun σ _ => h.draw_integral σ
    _ = ∑ a : DC → Option X.g.block, ∑ b : DD → Option X.g.block,
        componentIntegral X C V a * componentIntegral X D V b :=
      sum_partition h.hDrawn h.hDrawnDisj
        (fun p => componentIntegral X C V p.1 * componentIntegral X D V p.2)
    _ = _ := by
      change _ = (∑ a : DC → Option X.g.block, componentIntegral X C V a) *
        (∑ b : DD → Option X.g.block, componentIntegral X D V b)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

end IntegralContext

end SigmaModel.ExpWeightSplit

