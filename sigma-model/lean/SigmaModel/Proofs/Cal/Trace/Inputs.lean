module

public import SigmaModel.Proofs.Cal.Trace.Tests
public import SigmaModel.Proofs.Cal.Trace.Starts
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.Support.Step

/-!
# Rule-level inputs to CalTrace, P2:L5147,L5153–5157
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Cal Compact Stiff
open scoped ENNReal NNReal

noncomputable section

/-- The Cb constants are fixed for all orders before asking for cancellation. -/
structure Inputs (r : Rules) where
  H₀ : ℝ
  hH₀ : 1 ≤ H₀
  B : ℝ≥0 → ℝ
  posB : ∀ p ≥ 1, 0 < B p
  K : ℝ≥0 → ℝ
  posK : ∀ p ≥ 1, 0 < K p
  U : ℝ
  posU : 0 < U
  CA : ℝ
  cA : ℝ
  PA : ℕ
  posCA : 0 < CA
  poscA : 0 < cA
  CC : ℝ
  cC : ℝ
  PC : ℕ
  posCC : 0 < CC
  poscC : 0 < cC
  support : ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r → CalScalarBump.StepSupport E r
  agree : ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r → MicroAgreement E r CA cA PA
  cov : ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r → MicroCovariance E r CC cC PC
  bonds : ∀ p ≥ 1, ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r →
    ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
    Supported ν (levelSupport D r.t true w) →
    let μ := E.restart w ν
    (∀ i : Fin (s.J+1), i ≤ w →
      bondLp true i hs μ p ≤ B p*spinNoise (D.b i.val) +
        (1/2 : ℝ)^(w.val-i.val)*bondLp true w hs μ p) ∧
    ∀ i : Fin s.J, i.succ ≤ w →
      let g := s.grid hs true i
      fieldLpLe μ p (fun z (x : g.X) =>
        (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
        (B p*(spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p))
  moments : ∀ p ≥ 1, ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r →
    ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
    ∀ i : Fin (s.J+1), fieldLpLe (E.givenV w V) p (fun z x => z.X hs i x)
      (K p * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1)
  controlled : ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r →
    ∀ w (V : Level s true w), Supported (Measure.dirac V) (levelSupport D r.t true w) →
    (∀ p ≥ 1, bondLp true w hs (E.givenV w V) p ≤ spinNoise (D.b w.val)) →
    ∀ i ≤ w, fieldLpLe (E.givenV w V) 2 (fun z x => z.U D i x - (z.v i x : Amb s.n))
      (U * spinNoise (D.b i.val))
  cancel : ∀ (N : ℝ), 0 < N → ∀ (l : ℕ) (B₀ C c : ℝ) (P : ℕ), 0 < B₀ → 0 < C → 0 < c →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dlag ≥ Dmin,
    ∃ b₀ C₁ : ℝ, 1 ≤ b₀ ∧ 0 < C₁ ∧
    ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, H₀ ≤ s.H →
    ∀ {E : Reference D true}, E.Valid r →
    ∀ (i w : Fin (s.J+1)), i < w → b₀ ≤ D.b i.val →
    w.val-i.val = ⌈Dlag*Real.log (D.b i.val)⌉₊ →
    ∀ (child : ∀ j : Fin s.J, s.LevelSite true j.succ → s.LevelSite true j.castSucc)
      (F : TensorTests s l), TestPropagation r E none child l i w F →
    TestBounds D r l i w B₀ C c P F →
    (∀ y e, F w y (fun _ => e) = 0) →
    ∀ ν : Measure (Level s true w), Supported ν (levelSupport D r.t true w) →
    (∀ q ≥ 1, bondLp true w hs (E.restart w ν) q ≤ (B q + 2) * spinNoise (D.b w.val)) →
    fieldLpLe (E.restart w ν) 1 (fun z y => F w y (z.v w)) (C₁*(D.b i.val)^(-N))

theorem inputs_of (bonds : CalBonds.Stmt) (moments : CalScalarMoments.Stmt)
    (controlled : CalScalarControlled.Stmt) (cancel : CalCancel.Stmt)
    (agree : CalPosteriorAgreement.Stmt) (cov : CalPosteriorCovariance.Stmt) :
    ForLargeRules (fun r => Nonempty (Inputs r)) := by
  unfold CalBonds.Stmt at bonds
  unfold CalScalarMoments.Stmt at moments
  unfold CalScalarControlled.Stmt at controlled
  unfold CalCancel.Stmt at cancel
  unfold CalPosteriorAgreement.Stmt at agree
  unfold CalPosteriorCovariance.Stmt at cov
  refine Cal.forLargeRules_mono (fun r hr h => ?_) (Cal.forLargeRules_and bonds
    (Cal.forLargeRules_and moments (Cal.forLargeRules_and controlled
      (Cal.forLargeRules_and cancel (Cal.forLargeRules_and agree cov)))))
  obtain ⟨⟨HB, hHB, hB⟩, ⟨HK, hHK, hK⟩, ⟨HU, hHU, hU⟩, ⟨HX, hHX, hX⟩,
    ⟨CA, cA, PA, hCA, hcA, HA, hHA, hA⟩, ⟨CC, cC, PC, hCC, hcC, HC, hHC, hC⟩⟩ := h
  obtain ⟨HS, _, hS⟩ := CalScalarBump.stepSupport_of CalReverseStepSupport.proof hr
  choose! B hBp hB using hB
  choose! K hKp hK using hK
  obtain ⟨U, hUp, hU⟩ := hU (fun _ => 1) (fun _ _ => zero_lt_one) 2 (by norm_num)
  let H₀ := max HB (max HK (max HU (max HX (max HA (max HC HS)))))
  have hH₀ : 1 ≤ H₀ := hHB.trans (le_max_left _ _)
  have leB : HB ≤ H₀ := le_max_left _ _
  have leK : HK ≤ H₀ := by unfold H₀; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have leU : HU ≤ H₀ := by
    unfold H₀
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have leX : HX ≤ H₀ := by
    unfold H₀
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have leA : HA ≤ H₀ := by
    unfold H₀
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have leC : HC ≤ H₀ := by
    unfold H₀
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have leS : HS ≤ H₀ := by
    unfold H₀
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  refine ⟨⟨H₀, hH₀, B, hBp, K, hKp, U, hUp, CA, cA, PA, hCA, hcA, CC, cC, PC, hCC, hcC,
    fun {s hs D} hH {E} hE => hS s hs D (leS.trans hH) E hE,
    ?_, ?_, fun p hp {s hs D} hH {E} hE => hB p hp s hs D (leB.trans hH) E hE,
    fun p hp {s hs D} hH {E} hE => hK p hp s hs D (leK.trans hH) E hE, ?_, ?_⟩⟩
  · intro s hs D hH E hE k A hA' f hf h4 V V' hV hV' radius hag
    exact hA s hs D (leA.trans hH) E hE false k A hA' none (Fin.zero_le _) f hf h4
      V V' hV hV' radius hag
  · intro s hs D hH E hE k A B' hA' hB' f g hf hg h4f h4g V hV
    exact hC s hs D (leC.trans hH) E hE false k A B' hA' hB' none none
      (Fin.zero_le _) (Fin.zero_le _) f g hf hg h4f h4g V hV
  · intro s hs D hH E hE w V hV hnoise i hi
    simpa only [restart_dirac, one_mul] using hU s hs D (leU.trans hH) E hE w
      (Measure.dirac V) hV (by simpa only [restart_dirac, one_mul] using hnoise) i hi
  · intro N hN l B₀ C c P hB₀ hC' hc
    obtain ⟨Dmin, hDmin, hLag⟩ := hX (fun q => B q+2) (fun q hq => by linarith [hBp q hq])
      1 le_rfl N hN l B₀ C c P hB₀ hC' hc
    refine ⟨Dmin, hDmin, fun Dlag hDlag => ?_⟩
    obtain ⟨b₀,C₁,hb₀,hC₁,h⟩ := hLag Dlag hDlag
    exact ⟨b₀,C₁,hb₀,hC₁,fun {s hs D} hH {E} hE i w hiw hb hw child F hp hb' hz ν hν hm =>
      h s hs D (leX.trans hH) E hE i w hiw hb (.inl hw) none child F hp hb' hz ν hν hm⟩

end
end SigmaModel.CalTrace
