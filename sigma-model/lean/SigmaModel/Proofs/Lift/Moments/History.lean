module

public import SigmaModel.Proofs.Lift.Moments.Derivation
public import SigmaModel.Proofs.Lift.Moments.Parameters

/-! The twisted moment identity after inserting the realised future, L4111–L4117 and L4129. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.LiftMomentProof

open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem continuous_parameter_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {F : (LiftLabel H n → ℝ) × (Config G n × Config H n) → ℝ} (hF : Continuous F)
    {a : Ω → LiftLabel H n → ℝ} {q : Ω → Config G n} {V : Ω → Config H n}
    (ha : Measurable a) (hq : Measurable q) (hV : Measurable V)
    (T : ℝ) (hT : ∀ ω γ, |a ω γ| ≤ T) :
    MemLp (fun ω => F (a ω, q ω, V ω)) p μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S : Set ((LiftLabel H n → ℝ) × (Config G n × Config H n)) :=
    Set.Icc (fun _ => -T) (fun _ => T) ×ˢ Set.univ
  have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound (hF.measurable.comp (ha.prodMk (hq.prodMk hV))).aestronglyMeasurable
    C (ae_of_all _ fun ω => hC _ ?_)
  exact ⟨⟨fun γ => (abs_le.mp (hT ω γ)).1, fun γ => (abs_le.mp (hT ω γ)).2⟩, trivial⟩

/-- Bounded measurable arrays give finite moments of every fixed-array score derivative. -/
theorem score_iterate_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D)
    {a : Ω → LiftLabel H n → ℝ} {q : Ω → Config G n} {V : Ω → Config H n}
    (ha : Measurable a) (hq : Measurable q) (hV : Measurable V)
    (T : ℝ) (hT : ∀ ω γ, |a ω γ| ≤ T) (h : ℕ) :
    MemLp (fun ω => (liftAlong U (a ω))^[h] (liftJointDiv D U (a ω)) (q ω) (V ω)) p μ :=
  continuous_parameter_memLp μ p (score_iterate_continuous hU hD h) ha hq hV T hT

private theorem correction_continuous {S : Type*} [TopologicalSpace S]
    (F : ℕ → S → ℝ) (hF : ∀ h, Continuous (F h)) (ts : List (ℤ × List ℕ)) :
    Continuous (fun s => (ts.map fun t => (t.1 : ℝ) * (t.2.map fun h => F h s).prod).sum) := by
  have hprod (l : List ℕ) : Continuous (fun s => (l.map fun h => F h s).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons h l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hF h).mul ih
  induction ts with
  | nil => exact continuous_const
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (hprod t.2)).add ih

theorem history_expansion_identity {n J : ℕ} (hn : 3 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (hU : LiftSmoothKernel U)
    (a : X.LocHistory J n → LiftLabel (X.Grp (i.val + 1)) n → ℝ)
    (ha : X.IsLocFuture (i.val + 1) a) (T : ℝ) (hT : ∀ q γ, |a q γ| ≤ T)
    (p : ℕ) (hp : 0 < p) (he : Even p) (terms : List (ℤ × List ℕ))
    (hex : ∀ (R : Type) [CommRing R] [Algebra ℝ R] (D : Derivation ℝ R R) (s : R),
      (fun f => D f - s * f)^[p] 1 = (-s) ^ p +
        (terms.map fun t => (t.1 : R) * (t.2.map fun h => ((fun f => D f)^[h]) s).prod).sum) :
    let μ := X.locHistoryLaw (n := n) g b β J
    let F := fun h q => (liftAlong U (a q))^[h] (X.liftError g b β i U (a q))
      (q i.castSucc) (q i.succ)
    (∫ q, F 0 q ^ p ∂μ) +
      ∫ q, (terms.map fun t => (t.1 : ℝ) * (t.2.map fun h => F h q).prod).sum ∂μ = 0 := by
  intro μ F
  let D := X.liftReverseAction (n := n) g b β i
  have hD : Smooth D := reverse_smooth (by omega) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  let I := LiftLabel (X.Grp (i.val + 1)) n → ℝ
  let E := I × (Config (X.Grp i) n × Config (X.Grp (i.val + 1)) n)
  let R (h : ℕ) (z : E) := (liftAlong U z.1)^[h]
    (X.liftError g b β i U z.1) z.2.1 z.2.2
  let P (z : E) := R 0 z ^ p
  let Q (z : E) := (terms.map fun t => (t.1 : ℝ) * (t.2.map fun h => R h z).prod).sum
  have hR (h : ℕ) : Continuous (R h) := score_iterate_continuous hU hD h
  have hP : Continuous P := (hR 0).pow p
  have hQ : Continuous Q := correction_continuous R hR terms
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  have hPm := continuous_parameter_memLp μ 1 hP ha.1
    (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ) T hT
  have hQm := continuous_parameter_memLp μ 1 hQ ha.1
    (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ) T hT
  have hi := memLp_one_iff_integrable.mp (hPm.add hQm)
  change (∫ q, P (a q, q i.castSucc, q i.succ) ∂μ) +
    ∫ q, Q (a q, q i.castSucc, q i.succ) ∂μ = 0
  rw [← integral_add (memLp_one_iff_integrable.mp hPm) (memLp_one_iff_integrable.mp hQm)]
  have hf := future_integral hn X g A b β hc hr i a ha
    (fun a q v => P (a, q, v) + Q (a, q, v)) (hP.add hQ).measurable hi
  rw [hf]
  have hz (a : I) (v : Config (X.Grp (i.val + 1)) n) :
      (∫ q, P (a,q,v) + Q (a,q,v) ∂X.locBelow g b β i v) = 0 := by
    let Z := X.liftError g b β i U a
    have hZ : Smooth Z := jointDiv_smooth hU a hD
    have hz := (LiftTwistedNormalization.proof n hn g A b β J X hc hr i i.isLt U hU
      a v (p - 1)).2
    have hp' : p - 1 + 1 = p := by omega
    simp only [hp'] at hz
    have hEq (q : Config (X.Grp i) n) :
        ((fun F q V => liftAlong U a F q V - Z q V * F q V)^[p] (fun _ _ => 1)) q v =
          P (a,q,v) + Q (a,q,v) := by
      rw [trace_expansion hU a hZ p terms hex q v, he.neg_pow]
      rfl
    change (∫ q, ((fun F q V => liftAlong U a F q V - Z q V * F q V)^[p]
      (fun _ _ => 1)) q v ∂X.locBelow g b β i v) = 0 at hz
    simp only [hEq] at hz
    exact hz
  simp only [hz, integral_zero]

end
end SigmaModel.LiftMomentProof
