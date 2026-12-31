module

public import SigmaModel.Proofs.Cal.Trace.Readout
public import SigmaModel.Proofs.Cal.Cancel.Proof
public import SigmaModel.Proofs.Cal.DeepNorm.General
public import SigmaModel.Proofs.Cal.ScalarLong.Norms

/-!
# Constant and arbitrary starts in CalTrace, P2:L5147,L5153–5157
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

theorem clock_bounds (hE : E.Valid r) : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩ := hE.1
  exact h

theorem dirac_supported (w : Fin (s.J+1)) {V : Level s true w}
    (hV : V ∈ levelSupport D r.t true w) :
    Supported (Measure.dirac V) (levelSupport D r.t true w) :=
by
  refine ⟨inferInstance, ?_⟩
  have hS : MeasurableSet (levelSupport D r.t true w) := isClosed_closure.measurableSet
  rw [Measure.dirac_apply' _ hS.compl]
  simp [hV]

theorem restart_dirac (w : Fin (s.J+1)) (V : Level s true w) :
    E.restart w (Measure.dirac V) = E.givenV w V := by
  exact Measure.dirac_bind (E.givenV w).measurable V

theorem const_bondLp (hE : E.Valid r) (w : Fin (s.J+1)) (e : Sph s.n)
    (he : (fun _ => e) ∈ levelSupport D r.t true w) (p : ℝ≥0) :
    bondLp true w hs (E.givenV w (fun _ => e)) p = 0 := by
  unfold bondLp euclidLp
  have hv := CalScalarBump.givenV_ae hE w _ he
  have hz (a : Bond (s.sideAt true w)) :
      (fun z : Run s true => chord (z.v w) a) =ᵐ[E.givenV w fun _ => e] 0 :=
    hv.mono fun z hz => by
      change chord (z.v w) a = 0
      rw [hz.1]
      simp [chord]
  have heq (a : Bond (s.sideAt true w)) :
      (eLpNorm (fun z : Run s true => chord (z.v w) a) (p : ℝ≥0∞)
        (E.givenV w (fun _ => e))).toReal = 0 := by
    rw [eLpNorm_congr_ae (hz a), eLpNorm_zero, ENNReal.toReal_zero]
  simp only [heq, ciSup_const]

/-- Sum the successive parent-spin errors along a fixed ancestor path. -/
theorem path_spin_bound {μ : Measure (Run s true)} {p : ℝ≥0} (hp : 1 ≤ p)
    {i w : Fin (s.J+1)} (hiw : i ≤ w) (x : s.LevelSite true i) {B : ℝ}
    (hstep : ∀ k : Fin s.J, i ≤ k.castSucc → k.succ ≤ w →
      fieldLpLe μ p (fun z (y : (s.grid hs true k).X) =>
        (z.v k.castSucc y : Amb s.n) - (z.v k.succ ((s.grid hs true k).index y) : Amb s.n)) B) :
    MemLp (fun z => (z.v i x : Amb s.n) -
        (z.v w (Cal.ancestor s true i w x) : Amb s.n)) (p : ℝ≥0∞) μ ∧
    euclidLp μ p (fun z => (z.v i x : Amb s.n) -
        (z.v w (Cal.ancestor s true i w x) : Amb s.n)) ≤ (w.val-i.val : ℕ)*B := by
  refine CalScalarBump.level_induction (i := i) (j := w) (P := fun j _ => j ≤ w →
    MemLp (fun z => (z.v i x : Amb s.n) -
        (z.v j (Cal.ancestor s true i j x) : Amb s.n)) (p : ℝ≥0∞) μ ∧
    euclidLp μ p (fun z => (z.v i x : Amb s.n) -
        (z.v j (Cal.ancestor s true i j x) : Amb s.n)) ≤ (j.val-i.val : ℕ)*B)
        ?_ ?_ hiw le_rfl
  · intro _
    simp [CalScalarBump.anc_self hs, euclidLp]
  · intro k hik ih hkw
    have hprev := ih ((Fin.castSucc_le_succ k).trans hkw)
    have hnext := hstep k hik hkw (Cal.ancestor s true i k.castSucc x)
    dsimp only at hnext
    rw [← CalScalarBump.anc_succ hs k hik] at hnext
    have he : (fun z : Run s true => (z.v i x : Amb s.n) -
        (z.v k.succ (Cal.ancestor s true i k.succ x) : Amb s.n)) =
        (fun z => (z.v i x : Amb s.n) - (z.v k.castSucc (Cal.ancestor s true i k.castSucc x) :
          Amb s.n)) +
        (fun z => (z.v k.castSucc (Cal.ancestor s true i k.castSucc x) : Amb s.n) -
          (z.v k.succ (Cal.ancestor s true i k.succ x) : Amb s.n)) := by
      funext z
      dsimp
      abel
    rw [he]
    refine ⟨hprev.1.add hnext.1,
      (CalScalarLong.euclidLp_add_le hp hprev.1 hnext.1).trans ?_⟩
    have hval : k.succ.val - i.val = (k.castSucc.val - i.val) + 1 := by
      have : i.val ≤ k.castSucc.val := hik
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
    rw [hval, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add hprev.2 hnext.2

theorem fromEnd_prob (hE : E.Valid r) {ν : Measure (Level s true (Fin.last s.J))}
    (hν : IsProbabilityMeasure ν) : IsProbabilityMeasure (E.fromEnd ν) := by
  have := hE.2.2.2.1.2.2.2.2.2.2.1 (Fin.last s.J)
  unfold Reference.fromEnd Reference.restart
  infer_instance

theorem integral_fromEnd_condition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hE : E.Valid r) (hsupp : CalScalarBump.StepSupport E r)
    {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J))) (w : Fin (s.J+1))
    {f : Level s true 0 → F} (hf : Continuous f) :
    (∫ z, f z.q ∂E.fromEnd ν) =
      ∫ V, ∫ z, f z.q ∂E.givenV w V ∂(E.fromEnd ν).map (Run.v w) := by
  have : IsProbabilityMeasure (E.fromEnd ν) := fromEnd_prob hE hν.1
  let μ := (E.fromEnd ν).map (Run.v w)
  have hμ := (CalScalarBump.end_supported hE ν hν w).1
  have hκ := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have hprefix := CalScalarBump.end_restart hE hsupp ν hν w
  have hfst : Measurable (Prod.fst : Prefix s true w → Level s true 0) := measurable_fst
  have hm := CalScalarBump.measurable_prefix (s := s) w
  have he : (E.fromEnd ν).map Run.q = (E.restart w μ).map Run.q := by
    have h := congrArg (Measure.map (Prod.fst : Prefix s true w → Level s true 0)) hprefix
    rw [Measure.map_map hfst hm, Measure.map_map hfst hm] at h
    exact h
  have hfm := hf.stronglyMeasurable
  have hq : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have hInt : Integrable (fun z : Run s true => f z.q) (E.restart w μ) := by
    unfold Reference.restart
    exact integrable_micro hf _
  rw [← integral_map hq.aemeasurable hfm.aestronglyMeasurable, he,
    integral_map hq.aemeasurable hfm.aestronglyMeasurable]
  exact Kernel.integral_comp (η := E.givenV w) (κ := Kernel.const Unit μ) (a := ()) hInt

/-- The restart from the marginal at its starting level has the same bond norms. -/
theorem restart_bondLp (hE : E.Valid r) {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J))) (w : Fin (s.J+1)) (p : ℝ≥0) :
    bondLp true w hs (E.restart w ((E.fromEnd ν).map (Run.v w))) p =
      bondLp true w hs (E.fromEnd ν) p := by
  have hsupp := CalScalarBump.end_supported hE ν hν w
  have hmap := CalCancel.restart_map_v hE w _ hsupp.2
  unfold bondLp euclidLp
  congr 1
  funext e
  have hm := CalScalarBump.measurable_v (s := s) w
  have hg : StronglyMeasurable (fun q : Level s true w => chord q e) :=
    (CalCancel.measurable_chord e).stronglyMeasurable
  have he (μ : Measure (Run s true)) :
      eLpNorm (fun z => chord (z.v w) e) (↑p : ℝ≥0∞) μ =
        eLpNorm (fun q => chord q e) (↑p : ℝ≥0∞) (μ.map (Run.v w)) :=
    (eLpNorm_map_measure hg.aestronglyMeasurable hm.aemeasurable).symm
  rw [he, he, hmap]

end
end SigmaModel.CalTrace
