module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Proofs.Cal.RestrictedCoupling.ObservationLaw

/-!
# The joint law of the input and the result of a forward transition of the reference
For `CalRestrictedCoupling`, P2:L4780–4793: the forward equations of the reference for a change of
level (read from the reverse kernels) and for the appended and terminal observations.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Stiff Cal Hist

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The reverse kernel of a step, between the fields of the two levels. -/
abbrev levelStep (E : Reference D true) (i : Fin s.J) :
    Kernel (Level s true i.succ) (Level s true i.castSucc) :=
  E.reverse.steps i

/-- The joint law of two consecutive levels, from the coarse law and the reverse kernel. -/
theorem levels_law {r : Cal.Rules} (E : Reference D true) (hM : E.Markov)
    (hL : E.LawEquations r.t) (i : Fin s.J)
    (hsnd : ((D.laws true).LevelLaw r.t D.b i.succ ⊗ₘ levelStep E i).map Prod.snd =
      (D.laws true).LevelLaw r.t D.b i.castSucc) :
    E.P.map (fun z => (z.v i.succ, z.v i.castSucc)) =
      (D.laws true).LevelLaw r.t D.b i.succ ⊗ₘ levelStep E i := by
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true i.castSucc
  obtain ⟨hP, -, -, hsteps, -, -, hgiven, -⟩ := hM
  have := hgiven i.succ
  have := hgiven i.castSucc
  set ν₁ := (D.laws true).LevelLaw r.t D.b i.succ with hν₁
  set ν₀ := (D.laws true).LevelLaw r.t D.b i.castSucc with hν₀
  set K := levelStep E i with hKdef
  have : IsMarkovKernel K := hsteps i
  have hvm : ∀ k : Fin (s.J+1), Measurable (Run.v (s := s) (ref := true) k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst.snd
  have hlaw₁ : E.P.map (Run.v i.succ) = ν₁ := hL.2.1 i.succ
  have : IsProbabilityMeasure ν₁ := by
    rw [← hlaw₁]
    exact (Measure.isProbabilityMeasure_map_iff (hvm _).aemeasurable).mpr hP
  have hmem₁ : ∀ᵐ V ∂ν₁, V ∈ levelSupport D r.t true i.succ :=
    ae_mem_fieldSupport r.t (D.b (i.succ.val : ℕ)) ((D.laws true).U i.succ)
  have hmem₀ : ∀ᵐ U ∂ν₀, U ∈ levelSupport D r.t true i.castSucc :=
    ae_mem_fieldSupport r.t (D.b (i.castSucc.val : ℕ)) ((D.laws true).U i.castSucc)
  have hclosed : MeasurableSet (levelSupport D r.t true i.castSucc) :=
    isClosed_closure.measurableSet
  have hKsupp : ∀ᵐ V ∂ν₁, ∀ᵐ U ∂K V, U ∈ levelSupport D r.t true i.castSucc := by
    have h0 : (ν₁ ⊗ₘ K) (Prod.snd ⁻¹' (levelSupport D r.t true i.castSucc)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hclosed.compl, hsnd]
      exact hmem₀
    rw [Measure.compProd_apply (hclosed.compl.preimage measurable_snd),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
        (hclosed.compl.preimage measurable_snd))] at h0
    exact h0.mono fun V hV => hV
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hpair : Measurable (fun z : Run s true => (z.v i.succ, z.v i.castSucc)) :=
    (hvm _).prodMk (hvm _)
  have hself : Measurable (fun z : Run s true => (z.v i.succ, z)) :=
    (hvm _).prodMk measurable_id
  let F : Level s true i.succ × Run s true → ℝ≥0∞ := fun p => f (p.1, p.2.v i.castSucc)
  have hF : Measurable F := hf.comp (measurable_fst.prodMk ((hvm _).comp measurable_snd))
  have e1 : ∫⁻ p, f p ∂E.P.map (fun z => (z.v i.succ, z.v i.castSucc)) =
      ∫⁻ V, ∫⁻ z, f (V, z.v i.castSucc) ∂E.givenV i.succ V ∂ν₁ := by
    have h1 : ∫⁻ p, F p ∂E.P.map (fun z => (z.v i.succ, z)) =
        ∫⁻ z, f (z.v i.succ, z.v i.castSucc) ∂E.P := lintegral_map hF hself
    rw [lintegral_map hf hpair, ← h1, hL.2.2.1 i.succ, hlaw₁, Measure.lintegral_compProd hF]
  rw [e1, Measure.lintegral_compProd hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hmem₁, hKsupp] with V hV hKV
  have hpre : Measurable (Run.prefix (s := s) (ref := true) i.castSucc) :=
    measurable_fst.fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply k.val).comp measurable_fst.snd)
  have hfV : Measurable (fun U => f (V, U)) := hf.comp measurable_prodMk_left
  let G : Prefix s true i.castSucc → ℝ≥0∞ := fun p => f (V, p.2 ⟨i.castSucc, le_rfl⟩)
  have hG : Measurable G := hfV.comp ((measurable_pi_apply _).comp measurable_snd)
  have e2 : ∫⁻ z, f (V, z.v i.castSucc) ∂E.givenV i.succ V =
      ∫⁻ p, G p ∂(E.givenV i.succ V).map (Run.prefix i.castSucc) :=
    (lintegral_map hG hpre).symm
  have h6 : (E.givenV i.succ V).map (Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Run.prefix i.castSucc)) ∘ₘ levelStep E i V :=
    hL.2.2.2.2.2.1 i V hV
  rw [e2, h6,
    Measure.lintegral_bind (Kernel.measurable _).aemeasurable hG.aemeasurable]
  refine lintegral_congr_ae (hKV.mono fun U hU => ?_)
  change ∫⁻ p, G p ∂((E.givenV i.castSucc).map (Run.prefix i.castSucc)) U = f (V, U)
  rw [Kernel.map_apply _ hpre, lintegral_map hG hpre]
  have h1 : ∀ᵐ z ∂E.givenV i.castSucc U, G (Run.prefix i.castSucc z) = f (V, U) :=
    (hL.2.2.2.1 i.castSucc U hU).mono fun z hz => by
      change f (V, z.v i.castSucc) = f (V, U)
      rw [hz.1]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

/-- The joint law of the fields at two consecutive levels of the reference is the joint law of the
observation step. -/
theorem forward_law {r : Cal.Rules} (hr : r.Valid) (E : Reference D true) (hE : E.Valid r)
    (i : Fin s.J) :
    letI := (D.steps true i).order
    E.P.map (fun z => (z.v i.castSucc, z.v i.succ)) =
      (D.steps true i).data.jointLaw.map
        (fun z => (((D.steps true i).data.weights ∅).undo z.1 z.2, z.1.2)) := by
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true i.castSucc
  have hn : 3 ≤ s.n := hs.1
  have hφ : IsBump r.φ := hr.2.2.2.1
  obtain ⟨hC, -, -, hM, hR, hL, -⟩ := hE
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, hist, -, hobs, -, -, hlevel, -⟩ := hC
  obtain ⟨heq, -, hsteps, -⟩ := hist true
  obtain ⟨hstr, -, hU⟩ := heq
  have hbpos : 0 < D.b (i.val : ℕ) := hstr.2.2.1 _ i.isLt.le
  have hθ := hstr.2.2.2 i.val i.isLt
  have : NeZero (s.grid hs true i).fine := (s.grid hs true i).fine_pos
  have : NeZero (s.grid hs true i).coarse := (s.grid hs true i).coarse_pos
  have hfine : CutoffGuards (R := (s.grid hs true i).fine) (n := s.n) r.t :=
    (hlevel true i.castSucc).1
  have hcoarse : CutoffGuards (R := (s.grid hs true i).coarse) (n := s.n) r.t :=
    (hlevel true i.succ).1
  have hrevEq := hR.2.1 i
  let := (D.steps true i).order
  obtain ⟨hprop, hsm, hstep, -, hb, hZ⟩ := hsteps i
  obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcent⟩, -⟩ := hobs true i
  have hmul : (D.steps true i).data.b * s.trialRatio D.b i = D.b (i.val + 1 : ℕ) := by
    rw [hb]
    unfold Schedule.trialRatio
    push_cast
    field_simp
  have hW : ∀ V ∈ chart r.t.τ, (D.laws true).U i.succ V =
      (s.grid hs true i).nextEnergy r.φ r.t (D.steps true i).data.b (D.b (i.val + 1 : ℕ))
        ((D.laws true).U i.castSucc) ((D.laws true).centres i)
        ((D.steps true i).data.Z ∅) V := by
    intro V hV
    rw [(hU i V hV).2, hZ, hb]
    push_cast
    rfl
  have := hM.2.2.2.1 i
  obtain ⟨hpair, hfst⟩ := observation_jointLaw (d := (D.steps true i).data)
    (b' := D.b (i.val + 1 : ℕ)) (W := (D.laws true).U i.succ) hn hφ hleg hprop hsm hfine hcoarse
    hθ.1 hθ.2 hstep hcent.2.1 hmul hW (E.reverse.steps i) (by
      refine (ae_mem_fieldSupport r.t (D.b (i.val + 1 : ℕ)) ((D.laws true).U i.succ)).mono
        fun V hV => ?_
      rw [hb]
      exact hrevEq V hV)
  have hpair' : (D.steps true i).data.jointLaw.map
        (fun z => (z.1.2, ((D.steps true i).data.weights ∅).undo z.1 z.2)) =
      (D.laws true).LevelLaw r.t D.b i.succ ⊗ₘ levelStep E i := hpair
  have hundo : Measurable (fun z : State (s.grid hs true i).X (s.grid hs true i).Y s.n ×
      (D.steps true i).data.Collection => ((D.steps true i).data.weights ∅).undo z.1 z.2) :=
    (HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hprop.positive.1
      hprop.positive.2.2.1 hprop.positive.2.2.2 (s.grid hs true i).coarse hleg.1 _ _ _
      (D.steps true i).data hprop hsm ∅ MeasurableSet.empty).2.2.2.1
  have hg : Measurable (fun z : State (s.grid hs true i).X (s.grid hs true i).Y s.n ×
      (D.steps true i).data.Collection =>
      (z.1.2, ((D.steps true i).data.weights ∅).undo z.1 z.2)) := measurable_fst.snd.prodMk hundo
  have hsnd : ((D.laws true).LevelLaw r.t D.b i.succ ⊗ₘ levelStep E i).map Prod.snd =
      (D.laws true).LevelLaw r.t D.b i.castSucc := by
    have e : (D.laws true).LevelLaw r.t D.b i.castSucc =
        compactLaw r.t (D.steps true i).data.b ((D.laws true).U i.castSucc) := by
      rw [hb]
      rfl
    refine (congrArg (Measure.map Prod.snd) hpair'.symm).trans ?_
    refine (Measure.map_map measurable_snd hg).trans ?_
    exact hfst.trans e.symm
  have hlv := levels_law E hM hL i hsnd
  have hvm : ∀ k : Fin (s.J+1), Measurable (Run.v (s := s) (ref := true) k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst.snd
  have e1 : E.P.map (fun z => (z.v i.castSucc, z.v i.succ)) =
      (E.P.map (fun z => (z.v i.succ, z.v i.castSucc))).map Prod.swap := by
    rw [Measure.map_map measurable_swap ((hvm i.succ).prodMk (hvm i.castSucc))]
    rfl
  refine e1.trans ((congrArg (Measure.map Prod.swap) (hlv.trans hpair'.symm)).trans ?_)
  exact Measure.map_map measurable_swap hg

end SigmaModel.CalRestrictedCoupling
