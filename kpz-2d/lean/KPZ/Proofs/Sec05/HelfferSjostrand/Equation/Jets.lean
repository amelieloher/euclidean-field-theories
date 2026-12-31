module

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import KPZ.Proofs.Foundations.Flow.Existence.Drift

/-!
# Spatial derivatives restricted to a compact ball

The drift of (2.2) is a continuous function of the height and its first two spatial
derivatives. Restriction to a compact ball allows the moment estimates for (2.4) to use the
supremum norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations.FlowExistence

/-- The closed ball of radius `l` about zero, which contains the fundamental cell for a finite
positive period. -/
public abbrev Representatives (l : ℝ≥0∞) := Metric.closedBall (0 : Plane) l.toReal

/-- The continuous spatial derivatives of orders zero, one and two on the closed ball of radius
`l`. -/
public abbrev SpatialJets (l : ℝ≥0∞) := (j : Fin 3) → C(Representatives l, Jet j.1)

/-- The finite tuple of continuous spatial derivatives has a countable base. -/
public theorem secondCountable_spatialJets (l : ℝ≥0∞) :
    SecondCountableTopology (SpatialJets l) := inferInstance

/-- The spatial derivatives of orders zero, one and two of a height, restricted to the closed ball
of radius `l`. -/
public noncomputable def jetsOn (l : ℝ≥0∞) (u : Height) : SpatialJets l :=
  fun j => (spatialJet j.1 u).restrict _

public theorem jetsOn_apply {l : ℝ≥0∞} {u : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 3) (x : Representatives l) :
    jetsOn l u j x = iteratedFDeriv ℝ j.1 u x :=
  spatialJet_apply j.1 hu x

public theorem measurable_jetsOn (l : ℝ≥0∞) : Measurable (jetsOn l) := by
  apply Measurable.of_eval
  intro j
  exact (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩).measurable.comp
    (measurable_spatialJet j.1)

public theorem continuousOn_jetsOn {l : ℝ≥0∞} {U : ℝ → Height} {S : Set ℝ}
    (hs : ∀ t ∈ S, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hU : ∀ j ≤ 2, ContinuousOn
      (fun p : ℝ × Plane => iteratedFDeriv ℝ j (U p.1) p.2) (S ×ˢ univ)) :
    ContinuousOn (fun t => jetsOn l (U t)) S := by
  apply continuousOn_pi.mpr
  intro j
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let f (p : ℝ × Representatives l) : ℝ × Plane := (p.1, p.2)
  have hc : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : MapsTo f (S ×ˢ univ) (S ×ˢ univ) := fun _ h => ⟨h.1, mem_univ _⟩
  have H := (hU j.1 (by omega)).comp hc.continuousOn hm
  exact H.congr fun p hp => jetsOn_apply (hs p.1 hp.1) j p.2

/-- The orthonormal basis of the two coordinate directions in the plane. -/
public noncomputable def axis : OrthonormalBasis (Fin 2) ℝ Plane :=
  EuclideanSpace.basisFun _ _

private noncomputable def jetEval {l : ℝ≥0∞} (j : Fin 3) (a : Fin j.1 → Plane)
    (J : SpatialJets l) : C(Representatives l, ℝ) :=
  (⟨fun z : Jet j.1 => z a, continuous_eval_const a⟩ : C(Jet j.1, ℝ)).comp (J j)

private theorem continuous_jetEval {l : ℝ≥0∞} (j : Fin 3) (a : Fin j.1 → Plane) :
    Continuous (jetEval (l := l) j a) :=
  (ContinuousMap.continuous_postcomp _).comp (continuous_apply j)

private theorem norm_jetEval_le {l : ℝ≥0∞} (j : Fin 3) (a : Fin j.1 → Plane)
    (ha : ∀ i, ‖a i‖ ≤ 1) (J : SpatialJets l) : ‖jetEval j a J‖ ≤ ‖J‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖J j x a‖ ≤ ‖J‖
  calc
    ‖J j x a‖ ≤ ‖J j x‖ * ∏ i, ‖a i‖ := (J j x).le_opNorm a
    _ ≤ ‖J j x‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i)
    _ ≤ ‖J‖ := (mul_one _).trans_le
      ((ContinuousMap.norm_coe_le_norm (J j) x).trans (norm_le_pi_norm J j))

/-- The spatial derivative of order zero is the height itself. -/
public noncomputable def jetValue {l : ℝ≥0∞} (J : SpatialJets l) :
    C(Representatives l, ℝ) := jetEval 0 0 J

public theorem jetValue_jetsOn {l : ℝ≥0∞} {u : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Representatives l) :
    jetValue (jetsOn l u) x = u x := by
  change jetsOn l u 0 x 0 = u x
  rw [jetsOn_apply hu]
  exact iteratedFDeriv_zero_apply _

public theorem continuous_jetValue {l : ℝ≥0∞} : Continuous (jetValue (l := l)) :=
  continuous_jetEval _ _

public theorem norm_jetValue_le {l : ℝ≥0∞} (J : SpatialJets l) : ‖jetValue J‖ ≤ ‖J‖ :=
  norm_jetEval_le _ _ (fun i => Fin.elim0 i) J

private noncomputable def firstJet {l : ℝ≥0∞} (i : Fin 2) :=
  jetEval (l := l) 1 (fun _ => axis i)

private noncomputable def secondJet {l : ℝ≥0∞} (i : Fin 2) :=
  jetEval (l := l) 2 ![axis i, axis i]

private theorem norm_firstJet_le {l : ℝ≥0∞} (i : Fin 2) (J : SpatialJets l) :
    ‖firstJet i J‖ ≤ ‖J‖ :=
  norm_jetEval_le _ _ (fun _ => (axis.orthonormal.norm_eq_one i).le) J

private theorem norm_secondJet_le {l : ℝ≥0∞} (i : Fin 2) (J : SpatialJets l) :
    ‖secondJet i J‖ ≤ ‖J‖ :=
  norm_jetEval_le _ _ (by intro k; fin_cases k <;> exact (axis.orthonormal.norm_eq_one i).le) J

/-- The spatial drift of (2.2) as a function of the first and second spatial derivatives. -/
public noncomputable def driftOfJets {l : ℝ≥0∞} (c : ℝ) (J : SpatialJets l) :
    C(Representatives l, ℝ) :=
  (2 : ℝ)⁻¹ • ((∑ i : Fin 2, (secondJet i J + firstJet i J * firstJet i J)) -
    ContinuousMap.const _ c)

public theorem driftOfJets_jetsOn {l : ℝ≥0∞} {u : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (c : ℝ) (x : Representatives l) :
    driftOfJets c (jetsOn l u) x = kpzDrift c u x := by
  have h₁ (i : Fin 2) : firstJet i (jetsOn l u) x = fderiv ℝ u x (axis i) := by
    change jetsOn l u 1 x (fun _ => axis i) = _
    rw [jetsOn_apply hu]
    exact iteratedFDeriv_one_apply (fun _ => axis i)
  have h₂ (i : Fin 2) :
      secondJet i (jetsOn l u) x = iteratedFDeriv ℝ 2 u x ![axis i, axis i] :=
    congrFun (congrArg DFunLike.coe (jetsOn_apply hu 2 x)) _
  simp only [driftOfJets, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.sum_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.const_apply, smul_eq_mul, h₁, h₂, kpzDrift,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis, axis.norm_dual,
    Finset.sum_add_distrib, pow_two]
  ring

public theorem continuous_driftOfJets {l : ℝ≥0∞} (c : ℝ) :
    Continuous (driftOfJets (l := l) c) := by
  unfold driftOfJets
  have h₁ (i : Fin 2) : Continuous (firstJet (l := l) i) := continuous_jetEval _ _
  have h₂ (i : Fin 2) : Continuous (secondJet (l := l) i) := continuous_jetEval _ _
  exact ((continuous_finsetSum _ fun i _ => (h₂ i).add ((h₁ i).mul (h₁ i))).sub
    continuous_const).const_smul ((2 : ℝ)⁻¹)

public theorem norm_driftOfJets_le {l : ℝ≥0∞} (c : ℝ) (J : SpatialJets l) :
    ‖driftOfJets c J‖ ≤ ‖J‖ + ‖J‖ ^ 2 + |c| / 2 := by
  have hterm (i : Fin 2) : ‖secondJet i J + firstJet i J * firstJet i J‖ ≤ ‖J‖ + ‖J‖ ^ 2 :=
    (norm_add_le _ _).trans (add_le_add (norm_secondJet_le i J)
      ((norm_mul_le _ _).trans
        (by rw [pow_two]; gcongr <;> exact norm_firstJet_le i J)))
  rw [driftOfJets, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs := (norm_sum_le (Finset.univ : Finset (Fin 2)) _).trans
    (Finset.sum_le_sum fun i _ => hterm i)
  have hc : ‖ContinuousMap.const (Representatives l) c‖ ≤ ‖c‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  have H := (norm_sub_le (∑ i : Fin 2, (secondJet i J + firstJet i J * firstJet i J))
    (ContinuousMap.const (Representatives l) c)).trans (add_le_add hs hc)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul, Real.norm_eq_abs] at H
  linarith only [H]

end KPZ.HelfferSjostrand.Equation
