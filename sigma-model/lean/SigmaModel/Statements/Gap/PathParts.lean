module

public import SigmaModel.Statements.Gap.Last

/-!
# p.gap.last/higher, Step 3 in parts, P2:L6208–6228
Three arcs join the two fields of a pair: a random rotation, the rotated extension over the four
faces, and the rotation back. At every time the law of the field is dominated by the terminal law
without the bonds which touch the moving sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Gap Compact Hist Grad Stiff Del

/-- The density of the terminal law without the bonds in B, relative to product area. -/
noncomputable def Gap.finalDensity {s : Schedule} {hs : s.Valid} (D : Chain s hs) (t : Tests)
    (a₂ : ℝ) (cut : PassProfile 1 2) (B : Finset (Bond (s.sideAt false s.J)))
    (q : Config (s.LevelSite false (Fin.last s.J)) s.n) : ℝ≥0∞ := by
  classical
  letI : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
  letI : NeZero (s.sideAt false s.J) := s.levelNeZero hs false (Fin.last s.J)
  exact ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
    Real.exp (-(D.b s.J) * ((D.laws false).U (Fin.last s.J) q + t.V q)) *
      (D.laws false).Zterminal q *
      (∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) /
        compactZ t (D.b s.J) ((D.laws false).U (Fin.last s.J)) else 0)

/-- Energies of two fields with short chords which differ on four faces only, P2:L6217–6218.
The path of ProbRectSpinPath stays in the chart and only O(K²) spins move along it. -/
def GapTerminalDensity.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a₂ : ℝ, 8 < a₂ → ∀ d₀ ≥ 3*a₂,
  ∃ (a₃ : ℝ) (K₀ : ℕ), d₀ ≤ a₃ ∧ 2 ≤ K₀ ∧
  ∀ L : ℕ, ∀ r : Del.Rules n L, r.Valid → r.a₂ = a₂ → K₀ ≤ r.t.mesh →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C : ℝ, 0 < C ∧
  ∀ β R, ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    let i := Fin.last s.J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    finalLaw D r.t r.a₂ r.cut =
        (fun B => (productUnif (s.LevelSite false i) n).withDensity
          (finalDensity D r.t r.a₂ r.cut B)) ∧
    ∀ z : Site (s.sideAt false i/r.t.mesh) (s.sideAt false i/r.t.mesh),
    ∀ q v : Config (s.LevelSite false i) n,
      (∀ e, chord q e ≤ d₀/r.t.mesh) → (∀ e, chord v e ≤ d₀/r.t.mesh) →
      agreesOff (incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z) q v →
      finalDensity D r.t r.a₂ r.cut ∅ q ≤ ENNReal.ofReal C*
        finalDensity D r.t r.a₂ r.cut (incidentBonds (R := s.sideAt false i) (K := r.t.mesh) z) v

/-- The random path, P2:L6209–6225. Uses ProbRectSpinPath, ProbRestrictedRotation, ProbHaarOrbit
and GapTerminalDensity. -/
def GapTerminalPathLaw.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a₂ : ℝ, 8 < a₂ →
  ∃ (a₃ : ℝ) (K₀ : ℕ), 3*a₂ ≤ a₃ ∧ 2 ≤ K₀ ∧
  ∀ L : ℕ, ∀ r : Del.Rules n L, r.Valid → r.a₂ = a₂ → K₀ ≤ r.t.mesh →
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    let i := Fin.last s.J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    let ν := finalLaw D r.t r.a₂ r.cut
    let U₀ : Set (Config (s.LevelSite false i) n) := {q | q ∈ chart r.t.τ ∧ Ecut r.t.rate q < r.t.T}
    IsOpen U₀ ∧
    ∀ z : Site (s.sideAt false i/r.t.mesh) (s.sideAt false i/r.t.mesh),
    let I := incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z
    let B := incidentBonds (R := s.sideAt false i) (K := r.t.mesh) z
    (I.card : ℝ) ≤ C ∧
    ∀ pair : Measure (Config (s.LevelSite false i) n × Config (s.LevelSite false i) n),
      pair.map Prod.fst = ν ∅ → pair.map Prod.snd = ν ∅ →
      (∀ᵐ w ∂pair, Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.1 ∧
        Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.2 ∧ agreesOff I w.1 w.2) →
      ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
        (y : Fin 3 → S × ℝ → Config (s.LevelSite false i) n),
        (∀ k, Measurable (y k)) ∧
        P.map (fun p => (y 0 (p,0),y 2 (p,1))) = pair ∧
        (∀ᵐ p ∂P, y 0 (p,1) = y 1 (p,0) ∧ y 1 (p,1) = y 2 (p,0)) ∧
        ∀ k, (∀ᵐ p ∂P, (∀ t ∈ Set.Icc (0:ℝ) 1, y k (p,t) ∈ U₀) ∧
            (∀ x, LipschitzOnWith C.toNNReal (fun t => y k (p,t) x) (Set.Icc 0 1)) ∧
            ∀ x ∉ I, ∀ t ∈ Set.Icc (0:ℝ) 1, y k (p,t) x = y k (p,0) x) ∧
          ∀ t ∈ Set.Icc (0:ℝ) 1, P.map (fun p => y k (p,t)) ≤ ENNReal.ofReal C • ν B

/-- Integration of the derivative along random Lipschitz paths, P2:L6225–6228. -/
def GapPathIntegral.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 2 ≤ n → ∀ (I : Finset (Site R R)) (U₀ : Set (Config (Site R R) n)),
    IsOpen U₀ → ∀ g : Config (Site R R) n → ℂ, Measurable g →
    ContDiffOn ℝ ∞ (normalizedExtension g) (ambientChart U₀) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (y : S × ℝ → Config (Site R R) n), Measurable y → ∀ C : ℝ, 0 ≤ C →
      (∀ᵐ p ∂P, (∀ t ∈ Set.Icc (0:ℝ) 1, y (p,t) ∈ U₀) ∧
        (∀ x, LipschitzOnWith C.toNNReal (fun t => y (p,t) x) (Set.Icc 0 1)) ∧
        ∀ x ∉ I, ∀ t ∈ Set.Icc (0:ℝ) 1, y (p,t) x = y (p,0) x) →
      ∀ (M : ℝ) (ν : Measure (Config (Site R R) n)), 0 ≤ M →
      (∀ t ∈ Set.Icc (0:ℝ) 1, P.map (fun p => y (p,t)) ≤ ENNReal.ofReal M • ν) →
      ∫⁻ p, ENNReal.ofReal (‖g (y (p,1)) - g (y (p,0))‖^2) ∂P ≤
        ENNReal.ofReal (C^2*I.card*M)*∑ x ∈ I, ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ν

/-- Step 3 from the path law and the integration. -/
theorem assembleGapTerminalPathEstimate (law : GapTerminalPathLaw.Stmt)
    (int : GapPathIntegral.Stmt) : GapTerminalPathEstimate.Stmt := by
  intro n hn a₂ ha₂
  obtain ⟨a₃,K₀,h1,h2,law⟩ := law n hn a₂ ha₂
  refine ⟨a₃,K₀,h1,h2,fun L r hr hra hK a ha => ?_⟩
  obtain ⟨H₀,hH₀,law⟩ := law L r hr hra hK a ha
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨C,β₀,hC,hβ₀,law⟩ := law H hH
  refine ⟨9*(C^2*C*C),β₀,by positivity,hβ₀,?_⟩
  intro β hβ R hR hs D hD hmar s i ν z I B pair m1 m2 m3 g hg hgs
  obtain ⟨hopen,law⟩ := law β hβ R hR hs D hD hmar
  obtain ⟨hI,law⟩ := law z
  obtain ⟨S,iS,P,iP,y,y1,y2,y3,y4⟩ := law pair m1 m2 m3
  let i1 : NeZero (s.sideAt false i) := s.levelNeZero hs false i
  let G := ∑ x ∈ I, ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ν B
  have arc : ∀ k, ∫⁻ p, ENNReal.ofReal (‖g (y k (p,1)) - g (y k (p,0))‖^2) ∂P ≤
      ENNReal.ofReal (C^2*C*C)*G := by
    intro k
    refine (int n (s.sideAt false i) (by omega) I _ hopen g hg hgs S P (y k) (y1 k) C hC.le
      (y4 k).1 C (ν B) hC.le (y4 k).2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
  have meas : ∀ k (t : ℝ), Measurable fun p => y k (p,t) := fun k t =>
    (y1 k).comp (measurable_id.prodMk measurable_const)
  have mm : ∀ k, Measurable fun p => ENNReal.ofReal (‖g (y k (p,1)) - g (y k (p,0))‖^2) := fun k =>
    (((hg.comp (meas k 1)).sub (hg.comp (meas k 0))).norm.pow_const 2).ennreal_ofReal
  have mg : Measurable fun w : Config (s.LevelSite false i) n × Config (s.LevelSite false i) n =>
      ENNReal.ofReal (‖g w.1 - g w.2‖^2) :=
    (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  have e0 : pairCost g pair =
      ∫⁻ p, ENNReal.ofReal (‖g (y 0 (p,0)) - g (y 2 (p,1))‖^2) ∂P := by
    rw [← y2]; exact lintegral_map mg ((meas 0 0).prodMk (meas 2 1))
  refine e0.trans_le ?_
  calc _ ≤ ∫⁻ p, 3*(ENNReal.ofReal (‖g (y 0 (p,1)) - g (y 0 (p,0))‖^2) +
          ENNReal.ofReal (‖g (y 1 (p,1)) - g (y 1 (p,0))‖^2) +
          ENNReal.ofReal (‖g (y 2 (p,1)) - g (y 2 (p,0))‖^2)) ∂P := by
        refine lintegral_mono_ae (y3.mono fun p hp => ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_ofNat 3,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hp.1,hp.2]
        have e : g (y 0 (p,0)) - g (y 2 (p,1)) = -((g (y 1 (p,0)) - g (y 0 (p,0))) +
            (g (y 2 (p,0)) - g (y 1 (p,0))) + (g (y 2 (p,1)) - g (y 2 (p,0)))) := by ring
        rw [e,norm_neg]
        have t1 := norm_add₃_le (a := g (y 1 (p,0)) - g (y 0 (p,0)))
          (b := g (y 2 (p,0)) - g (y 1 (p,0))) (c := g (y 2 (p,1)) - g (y 2 (p,0)))
        refine (pow_le_pow_left₀ (norm_nonneg _) t1 2).trans ?_
        nlinarith [sq_nonneg (‖g (y 1 (p,0)) - g (y 0 (p,0))‖-‖g (y 2 (p,0)) - g (y 1 (p,0))‖),
          sq_nonneg (‖g (y 1 (p,0)) - g (y 0 (p,0))‖-‖g (y 2 (p,1)) - g (y 2 (p,0))‖),
          sq_nonneg (‖g (y 2 (p,0)) - g (y 1 (p,0))‖-‖g (y 2 (p,1)) - g (y 2 (p,0))‖)]
    _ ≤ 3*(ENNReal.ofReal (C^2*C*C)*G+ENNReal.ofReal (C^2*C*C)*G+ENNReal.ofReal (C^2*C*C)*G) := by
        refine (lintegral_const_mul 3 (((mm 0).add (mm 1)).add (mm 2))).trans_le
          (mul_le_mul_right ?_ _)
        refine (lintegral_add_left ((mm 0).add (mm 1)) _).trans_le (add_le_add ?_ (arc 2))
        exact (lintegral_add_left (mm 0) _).trans_le (add_le_add (arc 0) (arc 1))
    _ = ENNReal.ofReal (9*(C^2*C*C))*G := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_ofNat]; ring

end SigmaModel
