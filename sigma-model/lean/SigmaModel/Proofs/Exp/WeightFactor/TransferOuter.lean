module

public import SigmaModel.Proofs.Exp.WeightFactor.Transfer
import SigmaModel.Proofs.Exp.Invariant.Sample

/-! # The fixed-spin outer integral of a common-law test (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory IntegralBase Filter
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (Y : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))

local notation "B" => Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "I" => readSites Y B C
local notation "ηType" => Config (Y.fixed B m) n
local notation "ZType" => (Y.free B m × Fin n → ℝ)

/-- Locality of a sampled test follows from locality of the common sampling law. -/
theorem integrateTest_local {r : ℕ} {Ψ : Config G' n → Config G n → 𝕜}
    (hΨ : LawTest Y C r Ψ) (hg : Y.g.IsLawful) (hc : Y.T.IsCoarse Y.g Y.T') (η : ηType) :
    DependsOn (integrateTest Y C Ψ η) (B : Set G') := by
  intro V W hVW
  unfold integrateTest
  apply integral_congr_ae
  filter_upwards with Z
  calc
    _ = Ψ W (Y.sample B m V η Z) := hΨ.output _ hVW
    _ = _ := ?_
  apply hΨ.input
  intro x hx
  have hx' : x ∈ Y.sites B := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp (read_subset_free Y B C hx)).1
    · exact (Finset.mem_filter.mp hx).1
  exact (sample_on_region Y hg hc B m V W (fun y hy => (hVW y hy).symm) η Z x hx').symm

/-- Measurability in the remaining fixed spins. -/
theorem integrateTest_measurable {r : ℕ} {Ψ : Config G' n → Config G n → 𝕜}
    (hΨ : LawTest Y C r Ψ) (V : Config G' n) [SFinite (Y.noise n B m)] :
    Measurable fun η => integrateTest Y C Ψ η V := by
  have hs : Measurable (fun p : ηType × ZType => Y.sample B m V p.1 p.2) :=
    ExpInvariant.measurable_sample Y B m measurable_const measurable_fst measurable_snd
  unfold integrateTest
  exact (StronglyMeasurable.integral_prod_right'
    (hΨ.measurable.comp (measurable_const.prodMk hs)).stronglyMeasurable).measurable

/-- A uniform small marginal jet passes through the probability law of the fixed physical spins. -/
theorem common_outer_jet {r md : ℕ} {Cd M ε : ℝ} (hCd : 0 ≤ Cd) (hbig : 0 ≤ Y.big)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hn : 0 < n) (hu : 0 < Y.u')
    (hg : Y.g.IsLawful) (hc : Y.T.IsCoarse Y.g Y.T')
    (hLaw : LawTransfer Y C r md Cd) (Ψ : Config G' n → Config G n → 𝕜)
    (hΨ : LawTest Y C r Ψ) (base : Config G' n) (Good : Config G' n → Prop)
    (hgood : ∀ j (A : Fin j → G' → Skew n), ∀ᶠ z in nhds 0, Good (rotateSpins A z base))
    (hread : ∀ V, Good V → readGood Y C V)
    (hd : ∀ V, Good V → ∀ q j, j ≤ r → ∀ A : Fin j → G' → Skew n, UnitDirections Y A →
      ‖iteratedFDeriv ℝ j (pullTest Y C Ψ A V q) 0 (fun i => Pi.single i 1)‖ ≤ ε)
    (hi : ∀ V, Good V → Integrable (fun Z => (1+noiseSize Y C V Z)^md) (Y.noise n B m))
    (hm : ∀ V, Good V → ∫ Z, (1+noiseSize Y C V Z)^md ∂Y.noise n B m ≤ M) :
    SigmaModel.JetAt r Y.u' (fun V => ∫ η, integrateTest Y C Ψ η V ∂productUnif (Y.fixed B m) n)
      base (Cd*(Y.big+(I).card)^md*M*ε) := by
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let _ : IsProbabilityMeasure (productUnif (Y.fixed B m) n) := by
    unfold productUnif
    infer_instance
  let _ : IsProbabilityMeasure (Y.noise n B m) := ExpInvariant.probability_noise Y B m
  exact integral_jet_local (productUnif (Y.fixed B m) n) Y.u' _ hu
    (by positivity) B base (fun η V => integrateTest Y C Ψ η V) Good hgood
    (fun V hV η => common_marginal_jet Y C hCd hbig hε hLaw Ψ hΨ V (hread V hV) η
      (hd V hV) (hi V hV) (hm V hV))
    (fun V _ => integrateTest_measurable Y C hΨ V)
    (fun η => integrateTest_local Y C hΨ hg hc η)

end SigmaModel.WeightFactor

