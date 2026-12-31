module

public import SigmaModel.Statements.Stiff.ClockSupply
public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Proofs.Stiff.RegularAgreement.Jets
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# t.grad.scales, P2:L2993–3032: one step of a pair of grids from the parts
Assembly for fixed rules: the trial data, the first stage, and the complete step.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix ContDiff

namespace SigmaModel.ClockSupply

noncomputable section

variable {d : ℕ} {r : ClockRules d}

theorem le_room {B N x : ℝ} {m : ℕ} (hB : 0 ≤ B) (hN : N ≤ B) (hx : 1 ≤ x) :
    N ≤ B*(1+Real.log x)^m := by
  have h1 : (1 : ℝ) ≤ (1+Real.log x)^m :=
    one_le_pow₀ (by have := Real.log_nonneg hx; linarith)
  nlinarith

theorem room_mono {B B' x y : ℝ} {m : ℕ} (hB : B' ≤ B) (hx : 1 ≤ x)
    (h : B*(1+Real.log x)^m ≤ y) : B'*(1+Real.log x)^m ≤ y := by
  refine le_trans ?_ h
  have := Real.log_nonneg hx
  gcongr

/-- The trial data of a pair from the systems, the conditional data and the histories. -/
theorem trials_of {P : PassConstants r.t.τ} {K : MoveConstants} (hC : r.Centres)
    (hS : r.Systems P K) {Ch ch vh b₁ N₁ b₂ N₂ : ℝ}
    (h₁ : ∀ g g' : Grid, r.Pair g g' → N₁ ≤ g.coarse → ∀ b ≥ b₁,
      ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
        r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
      ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
        r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
      ∃ (W : ℝ → ConditionalData g d) (W' : ℝ → ConditionalData g' d),
        r.Trial b I Ch ch vh (T.stage r.φ r.t P.cm b) W ∧
        r.Trial b I' Ch ch vh (T'.stage r.φ r.t P.cm b) W' ∧
        ∀ θ ∈ trialRange, ReferenceSymmetry r.t.τ ((W' θ).output θ))
    (h₂ : ∀ g g' : Grid, r.Pair g g' → N₂ ≤ g.coarse → ∀ b ≥ b₂,
      ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
        r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
      ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
        r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
      ∀ θ ∈ trialRange, ∀ (W : ConditionalData g d) (W' : ConditionalData g' d),
        W.tests = r.t → W'.tests = r.t → W.b = b → W'.b = b →
        W.Z = (T.stage r.φ r.t P.cm b θ).Z → W'.Z = (T'.stage r.φ r.t P.cm b θ).Z →
        HistoryIncrement W W true Ch ch vh ∧ HistoryIncrement W' W' true Ch ch vh ∧
          HistoryIncrement W W' false Ch ch vh) : r.Trials Ch ch vh := by
  obtain ⟨b₃, hb₃, hC⟩ := hC
  obtain ⟨b₄, B₄, m, hb₄, hB₄, hS⟩ := hS
  refine ⟨max b₁ (max b₂ (max b₃ b₄)), max B₄ (max N₁ N₂), m, by simp [hb₄],
    lt_max_of_lt_left hB₄, ?_⟩
  intro g g' hp b hb hside k I I' κ hlev
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  have hb0 : 1 ≤ b := hb₄.trans hb4
  have hB : 0 ≤ max B₄ (max N₁ N₂) := hB₄.le.trans (le_max_left _ _)
  obtain ⟨S, S', hSS⟩ := hC g g' hp b hb3 k I I' κ hlev
  obtain ⟨T, T', hTT⟩ := hS g g' hp b hb4 (room_mono (le_max_left _ _) hb0 hside)
    k I I' κ hlev S S' hSS
  obtain ⟨W, W', hW, hW', hsym⟩ := h₁ g g' hp
    ((le_room hB ((le_max_left _ _).trans (le_max_right _ _)) hb0).trans hside) b hb1
    k I I' κ hlev S S' hSS T T' hTT
  refine ⟨T.stage r.φ r.t P.cm b, T'.stage r.φ r.t P.cm b, W, W', hW, hW', ?_, ?_, ?_⟩
  · intro θ hθ
    have e := hW.data θ hθ
    have e' := hW'.data θ hθ
    have a1 : (W θ).centres = S := e.2.2.2.2.1
    have a2 : (W' θ).centres = S' := e'.2.2.2.2.1
    obtain ⟨c1, c2, c3⟩ := hSS.agree
    refine ⟨?_, ?_, ?_⟩ <;> intro V hV V' hV' x x' s hs m hm hsite hag
    · rw [e.2.1] at hV hV'
      rw [a1]
      exact c1 V hV V' hV' x x' s hs m hm hsite hag
    · rw [e'.2.1] at hV hV'
      rw [a2]
      exact c2 V hV V' hV' x x' s hs m hm hsite hag
    · rw [e.2.1] at hV
      rw [e'.2.1] at hV'
      rw [a1, a2]
      exact c3 V hV V' hV' x x' s hs m hm hsite hag
  · intro θ hθ
    have e := hW.data θ hθ
    have e' := hW'.data θ hθ
    exact h₂ g g' hp
      ((le_room hB ((le_max_right _ _).trans (le_max_right _ _)) hb0).trans hside) b hb2
      k I I' κ hlev S S' hSS T T' hTT θ hθ (W θ) (W' θ) e.2.1 e'.2.1 e.2.2.1 e'.2.2.1
      e.2.2.2.2.2 e'.2.2.2.2.2
  · intro θ hθ
    exact ⟨hSS.symmetric, hTT.translations θ hθ, hsym θ hθ⟩

/-- The first stage from its marked data, its histories and `CompactInitialGrid`. -/
theorem starts_of (hF : r.Firsts) {v : ℝ}
    (hH : ∀ l₀ : ℕ, ∃ C c b₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ β ≥ b₀, ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 3 ≤ R' → ∀ N N',
        r.FirstPair β l₀ (R := R) (R' := R') N N' →
        InitialHistoryBound r.t.τ β C c v (endZ N) ∧
        InitialHistoryBound r.t.τ β C c v (endZ N') ∧
        ReferenceSymmetry r.t.τ (endZ N') ∧
        IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (endZ N q)) (fun q => Real.log (endZ N q)) ∧
        IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (endZ N' q)) (fun q => Real.log (endZ N' q)) ∧
        IncrementMatch false r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (endZ N q)) (fun q => Real.log (endZ N' q)))
    (hL : ∀ C c : ℝ, 0 < C → 0 < c → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
      ∀ β ≥ b₀, ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' →
      ∀ (Z : Config (Site R R) (d+1) → ℝ) (Z' : Config (Site R' R') (d+1) → ℝ),
        InitialHistoryBound r.t.τ β C c v Z → InitialHistoryBound r.t.τ β C c v Z' →
        ReferenceSymmetry r.t.τ Z' →
        IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (Z q)) (fun q => Real.log (Z q)) →
        IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (Z' q)) (fun q => Real.log (Z' q)) →
        IncrementMatch false r.t.τ (C*Real.exp (-c*β)) v 0
          (fun q => Real.log (Z q)) (fun q => Real.log (Z' q)) →
      ∃ K K', r.Level 0 β (initialEnergy β Z) K (initialEnergy β Z') K'
        (referenceLift R' laplaceForm K')) : r.Starts := by
  obtain ⟨b₁, N₀, l₀, hb₁, hF⟩ := hF
  obtain ⟨C, c, b₂, hC, hc, hb₂, hH⟩ := hH l₀
  obtain ⟨b₃, hb₃, hL⟩ := hL C c hC hc
  refine ⟨max b₁ (max b₂ b₃), N₀ + 1, 0, le_max_of_le_left hb₁, by positivity, ?_⟩
  intro R R' _ _ hR hRR β hβ hside
  simp only [ge_iff_le, max_le_iff] at hβ
  have hN : N₀ ≤ R := by
    have : (N₀ : ℝ) + 1 ≤ R := by simpa using hside
    exact_mod_cast (le_add_of_nonneg_right zero_le_one).trans this
  obtain ⟨N, N', hNN⟩ := hF β hβ.1 R R' hN (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hH β hβ.2.1 R R' hR (by omega) N N' hNN
  obtain ⟨K, K', hK⟩ := hL β hβ.2.2 R R' hR hRR (endZ N) (endZ N') h1 h2 h3 h4 h5 h6
  refine ⟨N, N', K, K', hNN.actual, hNN.reference, ?_, h1.1, h2.1, hK⟩
  let _ := N'.order
  intro a
  obtain ⟨S, hS, -, hf⟩ := hNN.symmetric (Equiv.addRight a) (Or.inl ⟨a, fun _ => rfl⟩)
  exact ⟨S, hS, fun x => by rw [hf]; rfl⟩

/-- The output is the next energy of the literal data. -/
theorem output_eq {g : Grid} {D : ConditionalData g d} {φ : ℝ → ℝ} {t : Tests} {b : ℝ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    {Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ} (h1 : D.φ = φ) (h2 : D.tests = t)
    (h3 : D.b = b) (h4 : D.incoming = I) (h5 : D.centres = S) (h6 : D.Z = Z) (θ : ℝ) :
    D.output θ = g.nextEnergy φ t b (θ*b) I.U S Z := by
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem factor_pos {g : Grid} {D : ConditionalData g d} {φ : ℝ → ℝ} {t : Tests} {b θ : ℝ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    {Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ} (h1 : D.φ = φ) (h2 : D.tests = t)
    (h3 : D.b = b) (h4 : D.incoming = I) (h5 : D.centres = S) (h6 : D.Z = Z)
    (ht : 0 < t.τ) (h : D.outputRegular θ) :
    ∀ V ∈ chart t.τ, 0 < g.regularFactor φ t b I.U S Z V := by
  subst h1 h2 h3 h4 h5 h6
  intro V hV
  exact (h.1 V (fun e => (hV e).trans (by linarith))).2

/-- A tangent unit vector at the pole. -/
theorem exists_tangent (hd : 2 ≤ d) :
    ∃ v : Amb (d+1), v ∈ Bg.SpinTangent (poleSpin d) ∧ inner ℝ v v = (1 : ℝ) := by
  let i : Fin (d+1) := ⟨1, by omega⟩
  refine ⟨EuclideanSpace.single i 1, ?_, by simp⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h : (0 : Fin (d+1)) ≠ i := by
    intro h
    have := congrArg Fin.val h
    simp [i] at this
  simp [poleSpin, EuclideanSpace.inner_single_left, h]

theorem const_mem_chart {R : ℕ} {τ : ℝ} (hτ : 0 < τ) (e : Sph (d+1)) :
    (fun _ : Site R R => e) ∈ chart τ := fun b => by simpa [chord] using hτ

/-- The entries of θ K₁(θ) are continuous in the ratio, by the clause `continuous`. -/
theorem entries_continuous (hd : 2 ≤ d) {g : Grid} {b Ch ch vh : ℝ} {I : Incoming g (d+1)}
    {N : ℝ → StageData g d} {W : ℝ → ConditionalData g d} (hτ : 0 < r.t.τ)
    (hW : r.Trial b I Ch ch vh N W) {K₁ : ℝ → Matrix g.Y g.Y ℝ}
    (hout : ∀ θ ∈ trialRange, (W θ).outputRegular θ)
    (hK : ∀ θ ∈ trialRange, IsScalarHessian ((W θ).output θ) (K₁ θ)) (Y Z : g.Y) :
    ContinuousOn (fun θ => θ * K₁ θ Y Z) trialRange := by
  obtain ⟨v, hv, h1⟩ := exists_tangent hd
  refine (hW.continuous (poleSpin d) ![Y, Z] ![v, v]).congr fun θ hθ => ?_
  have h2 := hK θ hθ (poleSpin d) Y Z ⟨v, hv⟩ ⟨v, hv⟩
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (n := d+1) (R := g.coarse) (2*(W θ).tests.τ))
  have hm : (fun _ : g.Y => poleSpin d) ∈ chart (2*(W θ).tests.τ) := by
    rw [(hW.data θ hθ).2.1]
    exact const_mem_chart (by linarith) _
  have hs : ContDiffAt ℝ (2 : ℕ) (normalizedExtension ((W θ).output θ))
      (fun _ => (poleSpin d : Amb (d+1))) := ((hout θ hθ).2.contDiffAt
    (ho.mem_nhds (CompactLocalCentres.ambientChart_coe _ _ hm))).of_le
      (by simp)
  have h3 := RegularAgreement.jet_const_mul θ ((W θ).output θ) (fun _ => poleSpin d) ![Y, Z]
    ![v, v] hs
  simp only [h1, mul_one] at h2
  rw [h2] at h3
  exact h3.symm

/-- One complete step for fixed rules. P2:L2993–3032. -/
theorem steps_of (hd : 2 ≤ d) {Cinc ρ : ℝ} (h : r.Supplies Cinc ρ) : r.Steps Cinc ρ := by
  obtain ⟨hS, hL, -, -, -, Creg, rate, Ch, ch, vh, hCreg, hCL, hrate, -, -, -, hT, hE, hI, hR,
    hSt⟩ := h
  have hτ : 0 < r.t.τ := hL.valid.2.2.2.2.1
  obtain ⟨b₁, B₀, m, hb₁, hB₀, hT⟩ := hT
  obtain ⟨b₂, -, hE⟩ := hE
  obtain ⟨b₃, -, hI⟩ := hI
  obtain ⟨b₄, c₀, -, hc₀, hR⟩ := hR
  obtain ⟨b₅, -, hSt⟩ := hSt
  refine ⟨max b₁ (max b₂ (max b₃ (max b₄ b₅))), B₀, c₀, m, le_max_of_le_left hb₁, hB₀, hc₀, ?_⟩
  intro g g' hp b hb hside hexp k I I' κ hlev
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hb0 : 0 < b := zero_lt_one.trans_le (hb₁.trans hb1)
  obtain ⟨N, N', W, W', tp⟩ := hT g g' hp b hb1 hside k I I' κ hlev
  have hdata := tp.actual.data
  have hdata' := tp.reference.data
  have eE := fun θ hθ => hE g hp.block.1 (W θ) (hdata θ hθ).1 (hdata θ hθ).2.1
    (by rw [(hdata θ hθ).2.2.1]; exact hb2) (tp.actual.input θ hθ) θ hθ
  have eE' := fun θ hθ => hE g' hp.block.2 (W' θ) (hdata' θ hθ).1 (hdata' θ hθ).2.1
    (by rw [(hdata' θ hθ).2.2.1]; exact hb2) (tp.reference.input θ hθ) θ hθ
  choose! K₁ hK₁ using fun θ hθ => (eE θ hθ).2
  choose! K₁' hK₁' using fun θ hθ => (eE' θ hθ).2
  have hreg : ∀ θ ∈ trialRange, StepRegular r.t.τ r.csp (θ*b) r.M r.M' r.p ((W θ).output θ)
      (K₁ θ) := fun θ hθ => by have := (hK₁ θ hθ).1; rwa [(hdata θ hθ).2.2.1] at this
  have hreg' : ∀ θ ∈ trialRange, StepRegular r.t.τ r.csp (θ*b) r.M r.M' r.p ((W' θ).output θ)
      (K₁' θ) := fun θ hθ => by have := (hK₁' θ hθ).1; rwa [(hdata' θ hθ).2.2.1] at this
  have hcont := entries_continuous hd hτ tp.reference (fun θ hθ => (eE' θ hθ).1)
    (fun θ hθ => (hreg' θ hθ).2.2.1)
  obtain ⟨θ, hθ, κ', hbound, hker, haff, hjets, hschur, hinc⟩ :=
    hR g' hp.legal.2 hp.block.2 hp.reference b hb4 hexp k I' κ hlev.reference.1 hlev.symmetry
      hlev.bound hlev.kernel hlev.affine hlev.jets hlev.first W' K₁'
      (fun θ hθ => ⟨(hdata' θ hθ).1, (hdata' θ hθ).2.1, (hdata' θ hθ).2.2.1,
        (hdata' θ hθ).2.2.2.1, (eE' θ hθ).1, (tp.symmetric θ hθ).2.2, hreg' θ hθ,
        (hK₁' θ hθ).2.1, (hK₁' θ hθ).2.2.1, (hK₁' θ hθ).2.2.2⟩) hcont
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hdata θ hθ
  obtain ⟨e1', e2', e3', e4', e5', e6'⟩ := hdata' θ hθ
  have hs₀ : 100*r.s₀ ≤ g.coarse := by have := hp.margin; omega
  have hs₀' : 100*r.s₀ ≤ g'.coarse := by have := hp.room.2; omega
  have hin := tp.actual.input θ hθ
  have hin' := tp.reference.input θ hθ
  have i1 := hI g g hp.block.1 hp.block.1 (le_min hs₀ hs₀) (W θ) (W θ) e1 e1 e2 e2 rfl
    (by rw [e3]; exact hb3) hin hin true (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h)
    (by rw [e4]; exact hlev.actual.2) (tp.centres θ hθ).1 (tp.histories θ hθ).1 θ hθ
  have i2 := hI g' g' hp.block.2 hp.block.2 (le_min hs₀' hs₀') (W' θ) (W' θ) e1' e1' e2' e2' rfl
    (by rw [e3']; exact hb3) hin' hin' true (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h)
    (by rw [e4']; exact hlev.reference.2) (tp.centres θ hθ).2.1 (tp.histories θ hθ).2.1 θ hθ
  have i3 := hI g g' hp.block.1 hp.block.2 (le_min hs₀ hs₀') (W θ) (W' θ) e1 e1' e2 e2'
    (e3.trans e3'.symm) (by rw [e3]; exact hb3) hin hin' false (fun h => by simp at h)
    (fun _ => ⟨hp.room.1, hp.room.2, hp.reference⟩) (by rw [e4, e4']; exact hlev.pair)
    (tp.centres θ hθ).2.2 (tp.histories θ hθ).2.2 θ hθ
  have serr : ∀ Y Z, |(θ • K₁ θ - GridSchur g r.φ I.K) Y Z| ≤
      Creg / b * Real.exp (-rate * siteDist Y Z) := by
    have := (hK₁ θ hθ).2.2.2.2
    rwa [e1, e3, e4] at this
  have serr' : ∀ Y Z, |(θ • K₁' θ - GridSchur g' r.φ I'.K) Y Z| ≤
      Creg / b * Real.exp (-rate * siteDist Y Z) := by
    have := (hK₁' θ hθ).2.2.2.2
    rwa [e1', e3', e4'] at this
  have hweak : ∀ n : ℕ, Creg / b * Real.exp (-rate * n) ≤
      r.CL / b * Real.exp (-r.csp * n) := by
    intro n
    have h1 : -rate * (n : ℝ) ≤ -r.csp * n := by
      have := hS.space.1
      have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    have h3 : Creg / b ≤ r.CL / b := by gcongr
    exact mul_le_mul h3 (Real.exp_le_exp.2 h1) (Real.exp_pos _).le (by
      have := hCreg.trans_le hCL; positivity)
  have hstrip := hSt g g' hp b hb5 k I I' κ hlev θ hθ ((W θ).output θ) (K₁ θ)
    ((W' θ).output θ) κ' (hreg θ hθ) (by rw [← hker]; exact hreg' θ hθ) i3
    (tp.symmetric θ hθ).2.2 hbound hschur serr
  have o := output_eq e1 e2 e3 e4 e5 e6 θ
  have o' := output_eq e1' e2' e3' e4' e5' e6' θ
  refine ⟨θ, hθ, N θ, N' θ, κ', K₁ θ, K₁' θ, tp.actual.stage θ hθ, tp.reference.stage θ hθ,
    (tp.symmetric θ hθ).1, (tp.symmetric θ hθ).2.1, factor_pos e1 e2 e3 e4 e5 e6 hτ (eE θ hθ).1,
    factor_pos e1' e2' e3' e4' e5' e6' hτ (eE' θ hθ).1, fun Y Z => ?_, fun Y Z => ?_, ?_, hinc⟩
  · simpa using (serr Y Z).trans (hweak _)
  · simpa using (serr' Y Z).trans (hweak _)
  · rw [← o, ← o']
    exact { actual := ⟨hreg θ hθ, i1⟩, reference := ⟨hreg' θ hθ, i2⟩,
            symmetry := (tp.symmetric θ hθ).2.2, pair := i3, bound := hbound, kernel := hker,
            strip := hstrip, affine := fun _ => haff, jets := hjets,
            first := fun h => absurd h (Nat.succ_ne_zero k) }

end
end SigmaModel.ClockSupply
