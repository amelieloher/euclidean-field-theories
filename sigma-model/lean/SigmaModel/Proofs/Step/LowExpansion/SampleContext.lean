module

public import SigmaModel.Proofs.Step.LowExpansion.PlaneSample
public import SigmaModel.Proofs.Step.LowExpansion.WindowGeometry
public import SigmaModel.Proofs.Step.WindowRetained.SampleGerms

/-! Common-pole readout on all sites needed in the interior of the ball (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean ObsFold FarPrediction

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice}
  {V : Config Lattice n}

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

/-- The data used for endpoint readout do not depend on the intermediate fine spin
in the evaluation of an affine source. -/
structure SampleContext
    (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) : Prop where
  gridRegular : ∃ A : ℕ → ℝ, X₀.g.IsRegular A
  avg : (X).O.avg = (X).g.avg
  scale : 1000 * ((X₀.g.side : ℝ)+2) ≤ X₀.M
  root : AbsBound (X).ker.root
  root' : AbsBound (X).ker.root'
  region : Periods.plane.ball X₀.M' Y ⊆ B
  eps : X₀.eps ≠ 0
  chord : ∀ z ∈ Periods.plane.ball X₀.M' Y, ‖(V z : Amb n) - V Y‖ ≤ 1
  cov : ∀ x y : Lattice, planeBall x (3*(X).range+3) ⊆ (X).free B ∅ →
    y ∈ (X).free B ∅ → (X).covK B ∅ x y = (I).ops.cov x y

theorem SampleContext.stepScale {Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ ×
    Fin n → ℝ} (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z) :
    1000 * (((X).g.side : ℝ)+2) ≤ (X).M := D.scale

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)


variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

include D h in
theorem sample_context_readout (o : Lattice)
    (ho : wide (X).g (X).T' (X).M 1 {o} ⊆ Periods.plane.ball X₀.M' Y)
    (q : Config Lattice n) :
    ReadoutContext X (⟨B,∅,V,q⟩ : StepState n Lattice Lattice) o (endpointOut (X₀ := X₀)
        (B := B) Z h) := by
  obtain ⟨A,hA⟩ := D.gridRegular
  refine ⟨hA.lawful, FormalContraction.plane_coarse (X).g, D.avg, D.scale, ?_,
    ?_, ?_, D.root, D.root'⟩
  · simp [StepOn.Near,IsNear]
  · change wide (X).g (X).T' (X).M 1 {o} ⊆ B
    exact ho.trans D.region
  · intro y hy
    exact endpointOut_agree (X₀ := X₀) (B := B) Z h D.eps D.chord y (ho hy)

include D h in
theorem sample_context_sample (x : Lattice)
    (hx : wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y) :
    ((X).calmState B V Z).q x = endpointFine (X₀ := X₀) (B := B) Z h x := by
  obtain ⟨A,hA⟩ := D.gridRegular
  exact endpoint_sample (X₀ := X₀) (B := B) Z h ((I).parent x)
      (sample_context_readout Z D h _ hx) hA D.cov x rfl

include D h in
theorem sample_context_mean (x : Lattice)
    (hx : wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y) :
    (X).mu ((X).calmState B V Z) x = FormalInput.pathMean I
        (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  obtain ⟨A,hA⟩ := D.gridRegular
  exact endpoint_mean (X₀ := X₀) (B := B) Z h _ ((I).parent x)
    (sample_context_readout Z D h _ hx _) hA D.cov x rfl

include D h in
theorem sample_context_parent (x : Lattice)
    (hx : wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y) :
    ((X).parent V x : Amb n) = FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  have hmem := IntegralBase.wide_place_subset (X).g (X).T' (X).M
    (show (0:ℝ) ≤ 1 by norm_num) {(I).parent x} (Finset.mem_singleton_self _)
  exact congrArg Subtype.val (endpointOut_agree (X₀ := X₀)
      (B := B) Z h D.eps D.chord ((I).parent x) (hx hmem)).symm

include D h in
theorem sample_context_coord (x : Lattice)
    (hx : wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y) :
    (X).coord V ((X).calmState B V Z).q x = FormalInput.pathChart I
        (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  rw [StepOn.coord,sample_context_sample Z D h x hx,sample_context_parent Z D h x hx]
  have ht := FormalInput.pathChart_tangent_at I (readLegs X₀ Y V (B := B) Z) h x
  have hu : inner ℝ (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps)
      (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps) = 1 := by
    rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
  change tang (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps)
      (FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z) x X₀.eps) = _
  unfold FormalInput.pathFineSpin tang
  rw [inner_add_right,real_inner_smul_right,hu,mul_one,ht,add_zero]
  abel

include D in
theorem sample_context_parent_window (o x : Lattice)
    (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)
    (hx : PlaceWithin (X).T ((X).M/2 : ℝ) ((X).g.blockPlace o) ((X).T.sitePlace x)) :
    wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y := by
  obtain ⟨A,hA⟩ := D.gridRegular
  exact (wide_parent_inner X₀ o hA.lawful D.scale x hx).trans ho

include D h in
theorem sample_context_free (o x : Lattice)
    (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)
    (hx : PlaceWithin (X).T ((X).M/2 : ℝ) ((X).g.blockPlace o) ((X).T.sitePlace x)) :
    x ∈ (X).free B ∅ := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hW := sample_context_parent_window Z D o x ho hx
  have hR := sample_context_readout Z D h ((I).parent x) hW ((X).calmState B V Z).q
  have hp := site_parent_within hA.lawful hR.coarse x
  exact free_of_close X _ ((I).parent x) hA.lawful hR.coarse hR.region hR.far
    (by linarith [hR.scale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    (hp.symm.mono (by
      change (X₀.g.side:ℝ) ≤ X₀.M/2
      linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]))

end SigmaModel.LowExpansionAux
