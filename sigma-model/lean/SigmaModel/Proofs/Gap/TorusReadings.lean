module

public import SigmaModel.Statements.Gap.Readout
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Grad.Initial
public import SigmaModel.Proofs.Point.SlowTests.Cylinder

/-!
# Readings for the torus bounds
P2:L6246–6264. From bounded smooth tests to L2 cylinder pairs, and from the reference vertex law
to the terminal vertex law of the chain.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- The integrated square gradient of a smooth cylinder function is the squared norm of its form
component. -/
theorem Gap.energyReading (read : GradLocalFunReading.Stmt) {R n : ℕ} [NeZero R]
    (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ]
    (F : LocalFun (Site R R) n) (p : WithLp 2 (FunL2 μ × FormL2 μ))
    (hp : p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2) :
    ∫ q, ∑ x, complexSiteSq F.val q x ∂μ = ‖p.snd‖^2 := by
  have hs : p.snd = (PointSlow.cylinderPair μ F).snd :=
    Lp.ext (hp.trans (PointSlow.cylinderPair_grad μ F).symm)
  rw [hs,PointSlow.cylinderPair_energy]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  simp only [(read R n F).2]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [PointSlow.grad_off F q hx]
  simp

/-- Carry the inequality for microscopic tests across an equality of torus sides. -/
theorem Gap.transport {n R R' : ℕ} (h : R' = R) [i₁ : NeZero R] [i₂ : NeZero R'] (β K : ℝ)
    (hyp : ∀ f : Config (Site R' R') n → ℂ, boundedTest f → Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      varL2 (torusLaw β R' R' n) f ≤ K*microscopicEnergy β f) :
    ∀ f : Config (Site R R) n → ℂ, boundedTest f → Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      varL2 (torusLaw β R R n) f ≤ K*microscopicEnergy β f := by
  subst h
  have : i₁ = i₂ := Subsingleton.elim _ _
  subst this
  exact hyp

/-- The inequality for bounded smooth tests gives the one for smooth cylinder pairs. -/
theorem Gap.localFun_bound (read : GradLocalFunReading.Stmt) {R n : ℕ} [NeZero R]
    (β K : ℝ)
    (hyp : ∀ f : Config (Site R R) n → ℂ, boundedTest f → Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      varL2 (torusLaw β R R n) f ≤ K*microscopicEnergy β f)
    (F : LocalFun (Site R R) n)
    (p : WithLp 2 (FunL2 (torusLaw β R R n) × FormL2 (torusLaw β R R n)))
    (hF : p.fst =ᵐ[torusLaw β R R n] F.val)
    (hD : p.snd =ᵐ[(torusLaw β R R n).prod Measure.count] (fun z => F.grad z.1 z.2)) :
    varL2 (torusLaw β R R n) p.fst ≤ K*‖p.snd‖^2 := by
  have hbd : boundedTest F.val := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (ModelClosable.continuous_val F).continuousOn
    exact ⟨|C|,abs_nonneg _,fun q => (hC q trivial).trans (le_abs_self _)⟩
  have h := hyp F.val hbd (ModelClosable.continuous_val F).measurable (read R n F).1
  have hv : varL2 (torusLaw β R R n) p.fst = varL2 (torusLaw β R R n) F.val := by
    unfold varL2
    rw [integral_congr_ae hF]
    apply integral_congr_ae
    filter_upwards [hF] with q hq
    rw [hq]
  rw [hv,← Gap.energyReading read _ F p hD]
  exact h

/-- The terminal energy of the Cal experiment at the last level is that of the chain. -/
theorem Gap.terminalEnergy_eq {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D false) (r : Cal.Rules) (hE : E.Valid r) :
    E.W r.t (Fin.last s.J) = terminalW D r.t false := by
  have h₁ : E.appended (Fin.last s.J) = D.terminal false := hE.2.1.1
  have hz : E.appendZ (Fin.last s.J) = (D.laws false).Zterminal := by
    let := s.levelNeZero hs false (Fin.last s.J)
    have h₂ := (hE.1.2.2.2.2.2.2.1 false).2.2.2.2.2.2.2
    have h₃ : E.appendZ (Fin.last s.J) = fun q =>
        (let := (D.terminal false).order; (D.terminal false).data.Z ∅ (Hist.spinState q)) := by
      funext q
      exact congrArg (fun m : MarkedStage (s.LevelSite false (Fin.last s.J)) Empty
        (s.LevelSite false (Fin.last s.J)) (Bond (s.sideAt false (Fin.last s.J))) s.n =>
          (let := m.order; m.data.Z ∅ (Hist.spinState q))) h₁
    rw [h₃]
    exact h₂.symm
  funext q
  unfold Cal.Reference.W terminalW
  rw [hz]
  rfl

/-- The resampling inequality depends on the terminal energy only through its values. -/
theorem Gap.resamples_congr {R K n : ℕ} [NeZero (R/K)] (hn : 0 < n) (S : Cal.Samplers n)
    {W W' : Config (Site R R) n → ℝ} (h : W = W') (a₂ : ℝ) (cut : PassProfile 1 2) (C : ℝ)
    (hyp : ∀ hm, (actualVertexLaw (K := K) hn S W a₂ cut hm).resamples C) :
    ∀ hm, (actualVertexLaw (K := K) hn S W' a₂ cut hm).resamples C := by
  subst h; exact hyp

/-- The resampling inequality of the reference vertex law is that of the terminal vertex law. -/
theorem Gap.resamples_terminal {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D false) (r : Cal.Rules) (hE : E.Valid r)
    [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)] (C : ℝ)
    (h : ∀ hm, (referenceVertex E r hm).resamples C) :
    ∀ hm, (actualVertexLaw (R := s.sideAt false (Fin.last s.J)) (K := s.mesh)
      (by have := hs.1; omega) E.samplers (terminalW D r.t false) r.a₂ r.cut hm).resamples C :=
  Gap.resamples_congr _ _ (Gap.terminalEnergy_eq E r hE) _ _ C h

/-- Measurable terminal energy, and the resampling inequality for the terminal vertex law,
at fixed H. -/
theorem Gap.terminalResamples {n L : ℕ} (r : Del.Rules n L) (a H C₀ β₀ : ℝ)
    (hincr : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ (ref : Bool) (E : Cal.Reference D ref), E.Valid (calRules r a) →
      ∀ i : Fin (s.J+1), Cal.depth i = 0 →
      ∀ [NeZero (s.sideAt ref i / s.mesh)],
      let A := Cal.energy (K := s.mesh) E.samplers (E.W (calRules r a).t i)
          (calRules r a).a₂ (calRules r a).cut
      Measurable A ∧
      ∀ (v : Cal.VArray s ref i) (z w : Site (s.sideAt ref i/s.mesh) (s.sideAt ref i/s.mesh))
        (u' v' : Cal.Vertex s.n), z ≠ w →
        let ωz := Function.update v z u'
        let ωw := Function.update v w v'
        let ωzw := Function.update ωz w v'
        |A ωz - A v| +
          Real.exp (c * siteDist z w) * |A ωzw - A ωw - A ωz + A v| ≤ C)
    (hres : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
        ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
          E.Valid (calRules r a) → E'.Valid (calRules r a) → E.samplers = E'.samplers →
          D.TerminalMatched (calRules r a).t (calRules r a).Cmove
              (calRules r a).Pmove (calRules r a).s₀ →
        ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)],
        ∀ hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W (calRules r a).t (Fin.last s.J)) (calRules r a).a₂ (calRules r a).cut),
          let v := referenceVertex E (calRules r a) hm
          ∀ f : v.Array → ℝ, MemLp f 2 v.law →
            ProbabilityTheory.variance f v.law ≤ C₀*∑ z, v.siteVariance v.law f z)
    {β : ℝ} {R : ℕ} (hβ : β₀ ≤ β) {hs : (r.schedule H β R).Valid}
    (D : Chain (r.schedule H β R) hs) (S : Cal.Samplers n)
    (A : Cal.Reference D false) (A' : Cal.Reference D true)
    (hA : A.Valid (calRules r a)) (hA' : A'.Valid (calRules r a))
    (hAS : A.samplers = S) (hAS' : A'.samplers = S)
    (hmat : D.TerminalMatched r.t r.Cmove r.Pmove r.s₀)
    [NeZero ((r.schedule H β R).sideAt false (r.schedule H β R).J/r.t.mesh)] :
    ∃ hm : Measurable (Cal.energy (K := r.t.mesh) S (terminalW D r.t false) r.a₂ r.cut),
      (terminalVertex D r.t false S r.a₂ r.cut hm).resamples C₀ := by
  obtain ⟨C,c,-,-,hincr⟩ := hincr
  have : NeZero ((r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J)/
      (r.schedule H β R).mesh) := by assumption
  have h₁ := (hincr (r.schedule H β R) hs D rfl false A hA (Fin.last _) (by simp [Cal.depth])).1
  have h₂ := Gap.resamples_terminal A (calRules r a) hA C₀
    (fun hm => hres (r.schedule H β R) hs D rfl hβ A A' hA hA' (hAS.trans hAS'.symm) hmat hm)
  rw [Gap.terminalEnergy_eq A (calRules r a) hA] at h₁
  subst hAS
  exact ⟨h₁,h₂ h₁⟩

/-- The number of mesh cells of the terminal level is positive. -/
theorem Gap.meshNeZero {n L : ℕ} (r : Del.Rules n L) {H β a₃ : ℝ} {R : ℕ}
    (hs : (r.schedule H β R).Valid) (h : TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀) :
    NeZero ((r.schedule H β R).sideAt false (r.schedule H β R).J/r.t.mesh) := by
  have h₁ := h.1
  have h₂ := (h.2 false).1
  refine ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos ?_ (by omega))⟩
  omega

end SigmaModel
