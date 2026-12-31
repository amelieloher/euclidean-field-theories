module

public import SigmaModel.Statements.Lift.ResampleSteps
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Lift.ResampleCoupled.ProductKernel
public import SigmaModel.Proofs.Lift.ResampleCoupled.ProductDensity
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Independent block-product couplings for the transition of L3830–L3842. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} (X : TorusChain) (G : StepGrid) (i : ℕ)

abbrev State (i : ℕ) := Config (X.Grp i) n

/-- Read the fine spins at one output block. -/
@[expose] def readBlock (q : State (n := n) X i) (Y : X.Grp (i + 1)) : Config G.block n :=
  fun k => q ((X.per i).siteOf G (X.per (i + 1)) Y k)

theorem measurable_readBlock (Y : X.Grp (i + 1)) :
    Measurable (fun q : State (n := n) X i => readBlock X G i q Y) :=
  Measurable.of_eval fun k => measurable_pi_apply ((X.per i).siteOf G (X.per (i + 1)) Y k)

@[expose] noncomputable def blockPairKernel
    (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    (Y : X.Grp (i + 1)) :
    Kernel (State (n := n) X i × State (n := n) X i) (Sph n × Sph n) :=
  κ.comap (fun q => (readBlock X G i q.1 Y, readBlock X G i q.2 Y))
    (((measurable_readBlock X G i Y).comp measurable_fst).prodMk
      ((measurable_readBlock X G i Y).comp measurable_snd))

instance (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] (Y : X.Grp (i + 1)) :
    IsMarkovKernel (blockPairKernel X G i κ Y) := by
  unfold blockPairKernel
  infer_instance

/-- The entire coupled transition has at each block the specified paired kernel. -/
@[expose] noncomputable def coupledTransition
    (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] :
    Kernel (State (n := n) X i × State (n := n) X i)
      (State (n := n) X (i + 1) × State (n := n) X (i + 1)) :=
  (piKernel (blockPairKernel X G i κ)).map
    fun z => (fun Y => (z Y).1, fun Y => (z Y).2)

private theorem measurable_assemble :
    Measurable (fun z : X.Grp (i + 1) → Sph n × Sph n =>
      ((fun Y => (z Y).1), (fun Y => (z Y).2))) :=
  (Measurable.of_eval fun _ => measurable_fst.comp (measurable_pi_apply _)).prodMk
    (Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _))

instance (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] : IsMarkovKernel (coupledTransition X G i κ) := by
  unfold coupledTransition
  exact Kernel.IsMarkovKernel.map _ (measurable_assemble X i)

theorem coupledTransition_eval
    (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] (q q' : State (n := n) X i) (Y : X.Grp (i + 1)) :
    (coupledTransition X G i κ (q, q')).map (fun z => (z.1 Y, z.2 Y)) =
      κ (readBlock X G i q Y, readBlock X G i q' Y) := by
  have he : Measurable (fun z : State (n := n) X (i + 1) × State (n := n) X (i + 1) =>
      (z.1 Y, z.2 Y)) :=
    ((measurable_pi_apply Y).comp measurable_fst).prodMk
      ((measurable_pi_apply Y).comp measurable_snd)
  rw [coupledTransition, Kernel.map_apply _ (measurable_assemble X i), Measure.map_map he
    (measurable_assemble X i)]
  change (piKernel (blockPairKernel X G i κ) (q, q')).map (fun z => z Y) = _
  rw [piKernel_eval, blockPairKernel, Kernel.comap_apply]

private theorem blockKernel_eq_read (b : ℝ) (q : State (n := n) X i)
    (Y : X.Grp (i + 1)) (v : Sph n) :
    G.blockKernel b (fun k => if hk : k ∈ G.block then
      (readBlock X G i q Y ⟨k,hk⟩ : Amb n) else 0) v =
    G.blockKernel b (fun k => (q ((X.per i).siteOf G (X.per (i + 1)) Y k) : Amb n)) v := by
  classical
  apply LocDerivative.blockKernel_congr
  intro k hk
  simp only [dite_eq_left hk, readBlock]

theorem productBlockLaw (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hG : (g i).IsRegular A) (hb : 0 < b i) (q : State (n := n) X i) :
    Measure.pi (fun Y => liftBlockLaw (g i) (b i) (readBlock X (g i) i q Y)) =
      (productUnif (X.Grp (i + 1)) n).withDensity
        (fun V => ENNReal.ofReal (X.locTransition g b i q V)) := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let f (Y : X.Grp (i + 1)) (v : Sph n) :=
    (g i).blockKernel (b i) (fun k =>
      (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) v
  have hp := BlockKernel.proof n (g i) A (b i) hn hG hb
  have hpos (Y : X.Grp (i + 1)) (v : Sph n) : 0 < f Y v := by
    exact (hp.2 (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).1 v
  have hint (Y) : Integrable (f Y) (sphUnif n) := by
    have hm : ∫ v, f Y v ∂sphUnif n = 1 :=
      (hp.2 (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).2
    by_contra h
    rw [integral_undef h] at hm
    norm_num at hm
  have he (Y) : liftBlockLaw (g i) (b i) (readBlock X (g i) i q Y) =
      (sphUnif n).withDensity (fun v => ENNReal.ofReal (f Y v)) := by
    unfold liftBlockLaw
    apply congrArg ((sphUnif n).withDensity)
    funext v
    exact congrArg ENNReal.ofReal (blockKernel_eq_read X (g i) i (b i) q Y v)
  simp_rw [he]
  exact pi_withDensity_ofReal (fun _ => sphUnif n) f hint (fun Y v => (hpos Y v).le)

/-- The first projection of the product coupling is the product of the first block laws. -/
theorem coupledTransition_fst
    (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] (q q' : State (n := n) X i) :
    (coupledTransition X G i κ (q, q')).map Prod.fst =
      Measure.pi (fun Y => (κ (readBlock X G i q Y, readBlock X G i q' Y)).map Prod.fst) := by
  rw [coupledTransition, Kernel.map_apply _ (measurable_assemble X i),
    Measure.map_map measurable_fst (measurable_assemble X i), piKernel_apply]
  let μ (Y : X.Grp (i + 1)) := blockPairKernel X G i κ Y (q, q')
  let (Y : X.Grp (i + 1)) : SigmaFinite ((μ Y).map Prod.fst) := inferInstance
  have he := Measure.pi_map_pi (μ := μ) (f := fun _ => Prod.fst)
    (fun _ => measurable_fst.aemeasurable)
  change (Measure.pi μ).map (fun z Y => (z Y).1) = _
  rw [he]
  congr 1

/-- The second projection of the product coupling is the product of the second block laws. -/
theorem coupledTransition_snd
    (κ : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n))
    [IsMarkovKernel κ] (q q' : State (n := n) X i) :
    (coupledTransition X G i κ (q, q')).map Prod.snd =
      Measure.pi (fun Y => (κ (readBlock X G i q Y, readBlock X G i q' Y)).map Prod.snd) := by
  rw [coupledTransition, Kernel.map_apply _ (measurable_assemble X i),
    Measure.map_map measurable_snd (measurable_assemble X i), piKernel_apply]
  let μ (Y : X.Grp (i + 1)) := blockPairKernel X G i κ Y (q, q')
  let (Y : X.Grp (i + 1)) : SigmaFinite ((μ Y).map Prod.snd) := inferInstance
  have he := Measure.pi_map_pi (μ := μ) (f := fun _ => Prod.snd)
    (fun _ => measurable_snd.aemeasurable)
  change (Measure.pi μ).map (fun z Y => (z Y).2) = _
  rw [he]
  congr 1

end SigmaModel.ResampleCoupled


