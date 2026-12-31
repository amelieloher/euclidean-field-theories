module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Forward
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Geometry
public import SigmaModel.Proofs.Loc.History.Marginals

/-! FieldLiftLocal, L8014–L8018: the exterior representative of a neighboring observation. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

variable {T : ℕ → ℕ} [∀ i, NeZero (T i)] {n J : ℕ}

local notation "X" => rectChain T T
local notation "Ω" => Config (Site (T 0) (T 0)) n
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n

/-- A coordinate of the forward mean is the scalar forward hat. -/
theorem forwardMean_coord (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (hn : 3 ≤ n)
    (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (f : Hist → Amb n) (hf : Measurable f) (hbound : ∀ h, ‖f h‖ ≤ 1)
    (q : Ω) (i : Fin n) :
    forwardMean g b f q i = (X).liftHat g b (fun h => f h i) q := by
  let ν := (X).liftFutureLaw (J := J) g b q
  let : IsProbabilityMeasure ν := Tools.liftFutureLaw_probability X g b Ag (by omega) hr q
  have hm : Measurable (fun V => f (Fin.cases q V)) := by
    apply hf.comp
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact measurable_const
    · exact measurable_pi_apply i
  have hi : Integrable (fun V => f (Fin.cases q V)) ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun V => hbound _)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm

omit [∀ i, NeZero (T i)] in
/-- A coordinate of the exterior mean is the exterior scalar average. -/
theorem exteriorMean_coord (hn : 0 < n) (β : ℝ) (D : Finset (Site (T 0) (T 0)))
    (V : Ω → Amb n) (hV : Measurable V) (hb : ∀ q, ‖V q‖ ≤ 1)
    (q : Ω) (i : Fin n) :
    exteriorMean β D V q i = liftExteriorAvg β D (fun h => V h i) q := by
  let : IsProbabilityMeasure (condLaw β D q) := isProbabilityMeasure_condLaw hn β D q
  have hi : Integrable (fun r => V (glue D r q)) (condLaw β D q) :=
    Integrable.of_bound (hV.comp (continuous_glue D q).measurable).aestronglyMeasurable
      1 (.of_forall fun _ => hb _)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm

/-- A shared observation in the resampling pair has an exterior forward mean. -/
theorem forwardMean_exterior (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 3 ≤ n)
    (hc : (X).IsCompatible g J) (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (D : Finset (Site (T 0) (T 0))) (ν : Measure (Hist × Hist))
    (hν : LiftResamplePair X g b β ν (fun f => liftExteriorAvg β D ((X).liftHat g b f)))
    (f : Hist → Amb n) (hf : Measurable f) (hb : ∀ h, ‖f h‖ ≤ 1)
    (he : ∀ᵐ z ∂ν, f z.1 = f z.2) :
    forwardMean g b f =ᵐ[torusLaw β (T 0) (T 0) n]
      exteriorMean β D (forwardMean g b f) := by
  let : IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J) :=
    (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  obtain ⟨hm,hbd⟩ := forwardMean_bounded g b Ag β (by omega) hr f hf 1 hb
  have h (i : Fin n) : ∀ᵐ q ∂torusLaw β (T 0) (T 0) n,
      forwardMean g b f q i = exteriorMean β D (forwardMean g b f) q i := by
    have hi : Integrable (fun h => f h i) ((X).locHistoryLaw g b β J) :=
      Integrable.of_bound ((PiLp.continuous_apply 2 _ i).measurable.comp hf).aestronglyMeasurable
        1 (.of_forall fun h => (PiLp.norm_apply_le (f h) i).trans (hb h))
    have h := liftHat_exterior_eq_of_pair g b Ag β (by omega) hr D ν hν _ hi
      (he.mono fun z hz => congrArg (fun v : Amb n => v i) hz)
    rw [LocReflectionProof.rectangular_marginal_zero T T g b β (by omega)] at h
    filter_upwards [h] with q hq
    rw [forwardMean_coord g b Ag (by omega) hr f hf hb,
      exteriorMean_coord (by omega) β D _ hm hbd]
    have eq := funext (fun q => forwardMean_coord g b Ag (by omega) hr f hf hb q i)
    rw [eq]
    exact hq
  filter_upwards [ae_all_iff.mpr h] with q hq
  exact PiLp.ext (fun i => hq i)

/-- The observation at a different coarse site is unchanged by resampling a cell. -/
theorem observed_cell_exterior {L : ℕ} {φ : ℝ → ℝ}
    (hL : 0 < L) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 3 ≤ n)
    (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hr : ∀ j < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j)
    (k : Fin (J+1)) (z : Lattice) (x : (X).Grp k.val)
    (hx : x ≠ ((X).per k.val).proj z) :
    let g := fun _ : ℕ => ordinaryGrid φ L
    let Z := square (fieldCorner (T 0) (T 0) (L^k.val) z) (L^k.val)
    let f := fun h : Hist => (h k x : Amb n)
    forwardMean g b f =ᵐ[torusLaw β (T 0) (T 0) n]
      exteriorMean β Z (forwardMean g b f) := by
  intro g Z f
  have hk : k.val ≤ J := by omega
  let U := LiftInitial.unchanged X g Z
  have hxU : x ∈ U k.val := by
    apply (LiftInitial.mem_unchanged X g Z _ _).mpr
    intro y hy
    rw [LiftInitial.ancestor0_eq]
    change CostLiftOne.owner (φ := φ) (L := L) k.val y ≠ x
    rw [(owner_cell hL hc k.val hk z y).2 hy]
    exact Ne.symm hx
  obtain ⟨ν,hν,hshared⟩ := LiftInitial.initial_pair (n := n) (J := J) T T (by omega) g b Ag β hr Z U
    (fun x hx => LiftInitial.unchanged_zero X g Z x hx)
    (fun i hi y hy d hd => LiftInitial.unchanged_children X g Z i
      (ordinaryGrid_isLawful φ hL) (hc i hi) y hy d hd)
  apply forwardMean_exterior g b Ag β hn hc hr Z ν hν f
  · exact continuous_subtype_val.measurable.comp
      ((measurable_pi_apply x).comp (measurable_pi_apply k))
  · intro h
    exact (mem_sphere_zero_iff_norm.mp (h k x).property).le
  · filter_upwards [hshared] with v hv
    exact congrArg Subtype.val (hv k x hxU)

end SigmaModel.FieldLiftLocalAux
