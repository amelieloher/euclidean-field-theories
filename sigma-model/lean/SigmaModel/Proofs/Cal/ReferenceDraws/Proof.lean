module

public import SigmaModel.Proofs.Cal.ReferenceDraws.History
public import SigmaModel.Proofs.Cal.ReferenceDraws.PosteriorComposition

/-!
# Appended reference draws (P2:L4573–4582, L4604, L4654)

Disintegrate each terminal history pair in the forward direction, then attach the local vertex
posterior. The same construction applies at the terminal level, where the spine uses two draws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceDraws

open Cal Compact Hist Stiff

noncomputable section

private structure TerminalDraws {R n K : ℕ} [NeZero R] [NeZero (R / K)]
    [LinearOrder (Bond R)] (t : Tests) (U : Field R n → ℝ) (a₂ : ℝ) (cut : PassProfile 1 2)
    (d : StepData (Site R R) Empty (Site R R) (Bond R) n) (S : Samplers n) where
  reverse : Kernel (Field R n) (Field R n)
  observe : Kernel (Field R n) (Vertices R K n)
  back : Kernel (Field R n) (Vertices R K n)
  site : Site (R / K) (R / K) → Kernel (Field R n) (Vertex n)
  markov : IsMarkovKernel reverse ∧ IsMarkovKernel observe ∧ IsMarkovKernel back ∧
    ∀ y, IsMarkovKernel (site y)
  reverseOnOutput : ∀ q, Ecut t.rate q < t.T →
    reverse q = (d.weights ∅).reverse (spinState q) ∧
      reverse q (closure {v | 0 < compactWeight t d.b U v})ᶜ = 0
  spinJoint :
    let F := output (R := R) (K := K) S
    let ν := compactLaw t d.b U
    let μ := terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
      (fun e q => terminalPass K 8 a₂ cut q e) ∅
    let J := (ν ⊗ₘ observe).map (fun z => (z.1, F z.2))
    J = historyPair d ∧ J.map Prod.snd = μ ∧ J.map Prod.swap = μ ⊗ₘ reverse
  vertexLaw :
    let F := output (R := R) (K := K) S
    let W := terminalEnergy t d.b U (fun q => d.Z ∅ (spinState q))
    let ρ := Cal.vertexLaw (K := K) S W a₂ cut
    (observe ∘ₘ compactLaw t d.b U) = ρ ∧ (ρ.map F) ⊗ₘ back = ρ.map (fun ω => (F ω, ω))
  productBack : ∀ q, back q = Measure.pi fun y => site y q
  observeBack : ∀ q, observe q = back ∘ₘ ((observe q).map (output (R := R) (K := K) S))
  localBack : ∀ y q q', outputAdmissible (K := K) a₂ q → outputAdmissible (K := K) a₂ q' →
    Set.EqOn q q' (incident (R := R) (K := K) y) → site y q = site y q'

private theorem terminal_draws (law : CalSamplingLaw.Stmt) (posterior : CalSamplingPosterior.Stmt)
    {R n K : ℕ} [NeZero R] [NeZero (R / K)] [LinearOrder (Bond R)]
    {t : Tests} {U : Field R n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C c₀ cPath : ℝ} {P : ℕ}
    {cK : ℝ} {S : Samplers n}
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hmesh : K = t.mesh) (hK : 2 ≤ K) (hcell : 3 ≤ R / K)
    (ha : 8 ≤ a₂) (hcK : 0 < cK) (hS : S.PiecesValid K a₂ cut cK)
    (hg : CutoffGuards (R := R) (n := n) t)
    (hguard : ∀ q : Field R n, outputAdmissible (K := K) a₂ q →
      q ∈ chart t.τ ∧ Ecut t.rate q < t.T)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (h : TerminalStep d t U a₂ cut) :
    Nonempty (TerminalDraws (K := K) t U a₂ cut d S) := by
  subst K
  obtain ⟨hJ, hleft, hright, rev, hrev, hswap, hformula⟩ := terminal_history hn hR hg hp hs h
  obtain ⟨hm, hbound, heq, hZ⟩ := samplingEnergy_facts hn hR hp hs h fun q hq => (hguard q hq).1
  obtain ⟨hF, -, -, hpush, hseed, -⟩ :=
    law n hn t.mesh R hK hcell a₂ cut ha cK hcK S hS (samplingEnergy d) hm hbound
  obtain ⟨κ, κy, hκ, hκy, hprod, hlocal, hpost⟩ :=
    posterior n hn t.mesh R hK hcell a₂ cut ha cK hcK S hS
  let F := output (R := R) (K := t.mesh) S
  let ρ := Cal.vertexLaw (K := t.mesh) S (samplingEnergy d) a₂ cut
  have hin : IsProbabilityMeasure (compactLaw t d.b U) :=
    hleft ▸ (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hJ
  have hout : IsProbabilityMeasure (terminalOutput d t U a₂ cut) :=
    hright ▸ (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hJ
  have hh := samplingEnergy_output ha (by omega : 0 < t.mesh) hguard heq hZ hin hout
  have hpush' : ρ.map F = terminalOutput d t U a₂ cut := hpush.trans hh
  have hback : (ρ.map F) ⊗ₘ κ = ρ.map (fun ω => (F ω, ω)) := by
    rw [show ρ.map F = spinOutputLaw t.mesh (samplingEnergy d) a₂ cut from hpush]
    exact hpost _ hm hbound
  have := GapChainReverse.config_nonempty (Site R R) hn
  obtain ⟨O, hO, hjoint, hOρ, hpoint⟩ :=
    exists_posterior_lift (historyPair d) ρ hF κ (hright.trans hpush'.symm) hback
  rw [hleft] at hjoint hOρ
  have hρ : ρ = Cal.vertexLaw (K := t.mesh) S
      (terminalEnergy t d.b U (fun q => d.Z ∅ (spinState q))) a₂ cut := by
    have hE : Cal.energy (K := t.mesh) S (samplingEnergy d) a₂ cut =
        Cal.energy (K := t.mesh) S (terminalEnergy t d.b U (fun q => d.Z ∅ (spinState q)))
          a₂ cut := by
      funext ω
      unfold Cal.energy
      rw [heq (F ω) (hguard _ (hseed ω).1).1]
    unfold ρ Cal.vertexLaw
    rw [hE]
  refine ⟨⟨rev, O, κ, κy, ⟨hrev, hO, hκ, hκy⟩, hformula, ?_, ?_, hprod, hpoint, hlocal⟩⟩
  · exact ⟨hjoint, hjoint ▸ hright, hjoint ▸ hswap⟩
  · dsimp only
    rw [← hρ]
    exact ⟨hOρ, hback⟩

private theorem draw_guards {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hr : r.Valid) (hD : r.ChainInput D) (ref : Bool) (i : Fin (s.J + 1)) :
    letI := s.levelNeZero hs ref i
    ∀ q : Level s ref i, outputAdmissible (K := s.mesh) r.a₂ q →
      q ∈ chart r.t.τ ∧ Ecut r.t.rate q < r.t.T := by
  let := s.levelNeZero hs ref i
  have hg := (hD.2.2.2.2.2.2.2.2.2.2.2.1 ref i).2.2
  obtain ⟨_, _, _, _, ht, _, _, _, _, _, _, ha, _⟩ := hr
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  intro q hq
  have he (e : Bond (s.sideAt ref i)) : chord q e ≤ 2 * r.a₂ / s.mesh := by
    refine (hq e).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    split_ifs <;> linarith
  obtain ⟨hE, hc⟩ := hg q he
  exact ⟨fun e => (hc e).trans_le (by linarith), by linarith⟩

/-- The appended observations and vertex draws of the reference experiment. -/
theorem proof_of (law : CalSamplingLaw.Stmt) (posterior : CalSamplingPosterior.Stmt) :
    CalReferenceDraws.Stmt := by
  classical
  intro r hr
  refine ⟨1, le_rfl, ?_⟩
  intro s hs D _ hD ref A hA S cK hcK hS
  have hmesh := hD.2.2.1
  have hr' := hr
  obtain ⟨hn', _, _, _, _, _, _, _, _, _, _, ha, hK', _⟩ := hr
  have hn : 3 ≤ s.n := hD.1.symm ▸ hn'
  have hK : 2 ≤ s.mesh := hmesh.symm ▸ hK'
  have hcell (i : Fin (s.J + 1)) : 3 ≤ s.sideAt ref i / s.mesh := by
    rw [hmesh]
    exact hD.2.2.2.2.2.1 ref i (by omega)
  let cells (i : Fin (s.J + 1)) : NeZero (s.sideAt ref i / s.mesh) :=
    ⟨by have := hcell i; omega⟩
  let f (i : Fin (s.J + 1)) :
      letI := s.levelNeZero hs ref i
      letI := cells i
      letI := (A i).order
      TerminalDraws (K := s.mesh) r.t ((D.laws ref).U i) r.a₂ r.cut (A i).data S := by
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    obtain ⟨hp, hsm, -, hstep, -, -⟩ := hA.2 i
    have hR := (hcell i).trans (Nat.div_le_self _ _)
    exact Classical.choice (terminal_draws law posterior hn hR hmesh hK (hcell i)
      ha.le hcK hS (hD.2.2.2.2.2.2.2.2.2.2.2.1 ref i).1 (draw_guards hr' hD ref i) hp hsm hstep)
  let E : Reference D ref :=
    { samplers := S
      appended := A
      P := 0
      reverse := ⟨0, fun _ => 0, 0⟩
      appendReverse := fun i => by
        let := s.levelNeZero hs ref i
        let := cells i
        let := (A i).order
        exact (f i).reverse
      observe := fun i => by
        let := s.levelNeZero hs ref i
        let := cells i
        let := (A i).order
        exact (f i).observe
      vertexBack := fun i => by
        let := s.levelNeZero hs ref i
        let := cells i
        let := (A i).order
        exact (f i).back
      vertexSite := fun i => by
        let := s.levelNeZero hs ref i
        let := cells i
        let := (A i).order
        exact (f i).site
      givenV := fun _ => 0
      jointDraws := 0 }
  have hout (i : Fin (s.J + 1)) (V : Level s ref i) :
      letI := s.levelNeZero hs ref i
      V ∈ outputSupport s ref i r.a₂ r.cut → Ecut r.t.rate V < r.t.T := by
    let := s.levelNeZero hs ref i
    intro hV
    have hAdm := closure_minimal
      (fun q hq => outputAdmissible_of_pass_ne ha.le (by omega : 0 < s.mesh) q
        (fun e => (hq e).ne'))
      (GapResamplePair.outputAdmissible_closed
        (R := s.sideAt ref i) (K := s.mesh) (n := s.n) r.a₂) hV
    exact (draw_guards hr' hD ref i V hAdm).2
  refine ⟨E, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    exact (f i).markov
  · intro i V hV
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    exact ((f i).reverseOnOutput V (hout i V hV)).1
  · intro i
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    dsimp only [Reference.appendZ, E, LawData.LevelLaw]
    rw [← (hA.2 i).2.2.2.2.1]
    exact (f i).spinJoint
  · intro i _
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    have hb := (hA.2 i).2.2.2.2.1
    have hW : E.W r.t i = terminalEnergy r.t (A i).data.b ((D.laws ref).U i)
        (fun q => (A i).data.Z ∅ (spinState q)) := by
      unfold Reference.W
      rw [← hb]
      rfl
    simp only [hW]
    dsimp only [E, LawData.LevelLaw]
    rw [← hb]
    obtain ⟨hO, hκ⟩ := (f i).vertexLaw
    exact ⟨hO, hκ, (f i).productBack, fun q _ => (f i).observeBack q, (f i).localBack⟩
  · intro i V hV
    let := s.levelNeZero hs ref i
    let := cells i
    let := (A i).order
    dsimp only [levelSupport, E]
    rw [← (hA.2 i).2.2.2.2.1]
    exact ((f i).reverseOnOutput V (hout i V hV)).2

end
end SigmaModel.CalReferenceDraws
