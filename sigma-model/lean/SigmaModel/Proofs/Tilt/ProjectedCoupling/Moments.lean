module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Atoms
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Chords
public import SigmaModel.Proofs.Tilt.PathGain.Windows
public import SigmaModel.Statements.Tilt.Chord
public import SigmaModel.Statements.Cal.Entropy
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Noise
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Strength
import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
import SigmaModel.Proofs.Tilt.MeansStep

/-!
# The moments of the atoms on the mixture space

Support for `TiltProjectedCoupling` (P2:L5626–5643): the noise moment of a drawn observation,
the parent-child chords of `U_i` through the joint windows of the anchors, and the passage from
sums over the anchors to norms on the mixture space.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- A bound of the sum over the anchors of the moments is a norm bound on the mixture space. -/
theorem lpb_mix {G Ω : Type*} [Fintype G] [Nonempty G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace Ω] {Q : G → Measure Ω} {f : G × Ω → ℝ}
    {q B : ℝ} (hq : 0 < q) (hf : ∀ x, Measurable fun ω => f (x, ω)) (h0 : ∀ z, 0 ≤ f z)
    (h : ∑ x, ∫⁻ ω, ENNReal.ofReal (f (x, ω)) ^ q ∂Q x ≤
      (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal B ^ q) : Lpb (mix Q) q f B := by
  have hfm : Measurable f := measurable_mix hf
  refine Lpb.of_lintegral hq hfm h0 ?_
  rw [lintegral_mix _ (by fun_prop)]
  exact ENNReal.div_le_of_le_mul' h

/-- The noise moment of one step along the descent, for the run `j` of the two. -/
theorem noise_moment {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {i t : Fin (s.J+1)} {π : Measure (FieldPair s i)} {Q : Measure (DescentSample D)}
    (hr : r.ChainInput D) (hn : 3 ≤ s.n) (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hQ : IsDescent D i t κ π Q) (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
    (hsup : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).1 ∈ Cal.levelSupport D r.t true l.castSucc ∧
      (ω.1 l.castSucc).2 ∈ Cal.levelSupport D r.t true l.castSucc)
    (y : (s.grid hs true l).Y) (q : ℝ) (A : ℝ≥0∞)
    (hA : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      ∫⁻ w, ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v w y) ^ q
        ∂(s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v ≤ A)
    (hN : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      IsProbabilityMeasure ((s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v)) :
    letI := (D.steps true l).order
    (∫⁻ ω, ENNReal.ofReal
        ((s.grid hs true l).noiseChord r.φ (ω.1 l.castSucc).1 (ω.2 l).1.1.1 y) ^ q ∂Q) ≤ A ∧
      (∫⁻ ω, ENNReal.ofReal
        ((s.grid hs true l).noiseChord r.φ (ω.1 l.castSucc).2 (ω.2 l).1.2.1 y) ^ q ∂Q) ≤
          A := by
  let := (D.steps true l).order
  obtain ⟨h1, h2, h3, -⟩ := (hr.2.2.2.2.2.2.1 true).2.2.1 l
  have hb : (D.steps true l).data.b = D.b l.val :=
    ((hr.2.2.2.2.2.2.1 true).2.2.1 l).2.2.2.2.1
  have hg : (s.grid hs true l).Legal := (hr.2.2.2.2.2.2.2.2.1 true l).1
  have := hQ.1
  have hm : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      ∀ y, 1/2 ≤ ‖(s.grid hs true l).mean r.φ v y‖ := fun v hv y =>
    Tilt.StepAsm.half_le_mean r hr l v hv y
  -- the integral against the kernel is an integral against the noise law
  have key : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      ∫⁻ o, ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v o.1 y) ^ q
        ∂forwardDraw (D.steps true l).data r.φ r.t v ≤ A := by
    intro v hv
    have hprob : IsProbabilityMeasure
        ((s.grid hs true l).noiseLaw r.φ r.t (D.steps true l).data.b v) := by
      rw [hb]; exact hN v hv
    have hsup := Tilt.ReplayAsm.noise_support h3 (D.b l.val) v hv (hm v hv)
    refine (lintegral_forwardDraw_chord hn hg h1 h2 r.φ r.t v hsup y q).trans_le ?_
    rw [hb]
    exact hA v hv
  have hbound : ∀ (F : StepInput s hs l × StepDraw D l → ℝ≥0∞), Measurable F →
      (∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
        ∀ v' ∈ Cal.levelSupport D r.t true l.castSucc,
        ∫⁻ z, F ((v, v'), z) ∂κ l (v, v') ≤ A) →
      ∫⁻ ω, F (ω.1 l.castSucc, ω.2 l) ∂Q ≤ A := by
    intro F hF h
    rw [lintegral_step (fun l => (hκ l).1) hQ l hil hlt F hF]
    refine (lintegral_mono_ae (g := fun _ => A) ?_).trans (by rw [lintegral_const, measure_univ,
      mul_one])
    filter_upwards [hsup] with ω hω
    exact h _ hω.1 _ hω.2
  constructor
  · have hF : Measurable fun p : StepInput s hs l × StepDraw D l =>
        ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ p.1.1 p.2.1.1.1 y) ^ q :=
      measurable_noiseChord (s.grid hs true l) r.φ y q _ _ measurable_fst.fst
        measurable_snd.fst.fst.fst
    refine hbound _ hF fun v hv v' hv' => ?_
    obtain ⟨hcoup, -⟩ := (hκ l).2 v v' hv hv'
    have hf : Measurable fun o : Config (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word =>
          ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v o.1 y) ^ q :=
      measurable_noiseChord (s.grid hs true l) r.φ y q (fun _ => v) _ measurable_const
        measurable_fst
    have h := key v hv
    rw [← hcoup.1, lintegral_map hf measurable_fst, lintegral_map
      (by exact hf.comp measurable_fst) measurable_fst] at h
    exact h
  · have hF : Measurable fun p : StepInput s hs l × StepDraw D l =>
        ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ p.1.2 p.2.1.2.1 y) ^ q :=
      measurable_noiseChord (s.grid hs true l) r.φ y q _ _ measurable_fst.snd
        measurable_snd.fst.snd.fst
    refine hbound _ hF fun v hv v' hv' => ?_
    obtain ⟨hcoup, -⟩ := (hκ l).2 v v' hv hv'
    have hf : Measurable fun o : Config (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word =>
          ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v' o.1 y) ^ q :=
      measurable_noiseChord (s.grid hs true l) r.φ y q (fun _ => v') _ measurable_const
        measurable_fst
    have h := key v' hv'
    rw [← hcoup.2, lintegral_map hf measurable_snd, lintegral_map
      (by exact hf.comp measurable_snd) measurable_fst] at h
    exact h

/-- The parent-child chords of `U_i`, averaged over the anchors, from those of `T0` and the
stability of the joint windows. -/
theorem sum_chord_le (G : Finset (s.LevelSite true (Fin.last s.J))) [Nonempty G]
    (i : Fin (s.J+1)) (N : ℕ) (l : Fin s.J) (hil : i ≤ l.castSucc) (hlJ : l.succ.val < s.J)
    (hg : ∀ l : Fin s.J, (s.grid hs true l).Legal)
    (child parent : G → Site 0 0) (hchild : ∀ x, child x ∈ offsetBox N)
    (hparent : ∀ x, parent x ∈ offsetBox N) (q : ℝ) (hq : 0 ≤ q)
    (U T T0 : Measure (Cal.Run s true)) [IsProbabilityMeasure U] [IsProbabilityMeasure T]
    [IsProbabilityMeasure T0] (A : ℝ≥0∞)
    (hA : ∀ x : G, ∫⁻ z, ENNReal.ofReal ‖(z.v l.castSucc (placed s.L (s.J - l.castSucc.val)
          x.val (child x)) : Amb s.n) - (z.v l.succ (placed s.L (s.J - l.succ.val) x.val
          (parent x)) : Amb s.n)‖ ^ q ∂T0 ≤ A)
    (ε : ℝ)
    (hU : (∑ x : G, (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
      (U.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal) /
        (Fintype.card G : ℝ) ≤ ε)
    (h0 : (∑ x : G, (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
      (T0.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal) /
        (Fintype.card G : ℝ) ≤ ε) :
    ∑ x : G, ∫⁻ z, ENNReal.ofReal ‖(z.v l.castSucc (placed s.L (s.J - l.castSucc.val)
          x.val (child x)) : Amb s.n) - (z.v l.succ (placed s.L (s.J - l.succ.val) x.val
          (parent x)) : Amb s.n)‖ ^ q ∂U ≤
      (Fintype.card G : ℝ≥0∞) * (A + 2 * (ENNReal.ofReal 2 ^ q * ENNReal.ofReal ε)) := by
  have hil' : i ≤ l.succ := hil.trans (Fin.castSucc_lt_succ).le
  have hcJ : l.castSucc.val < s.J := l.isLt
  have mc : ∀ x : G, (placed s.L (s.J - l.castSucc.val) x.val (child x) :
      s.LevelSite true l.castSucc) ∈
      (TiltPathGain.anchorWindows hs i N x.val).1 ⟨l.castSucc, hil⟩ := fun x =>
    placed_mem_window hs i l.castSucc hil hcJ (hg _) N x.val (hchild x)
  have mp : ∀ x : G, (placed s.L (s.J - l.succ.val) x.val (parent x) :
      s.LevelSite true l.succ) ∈
      (TiltPathGain.anchorWindows hs i N x.val).1 ⟨l.succ, hil'⟩ := fun x =>
    placed_mem_window hs i l.succ hil' hlJ (hg _) N x.val (hparent x)
  refine sum_lintegral_le_of_tv
    (fun x : G => (TiltPathGain.anchorWindows hs i N x.val).read E)
    (fun x => TiltPathGain.measurable_read_anchorWindows E i N x.val)
    (fun x w => ENNReal.ofReal ‖(w.1 ⟨l.castSucc, hil⟩ ⟨_, mc x⟩ : Amb s.n) -
      (w.1 ⟨l.succ, hil'⟩ ⟨_, mp x⟩ : Amb s.n)‖ ^ q)
    (fun x => ?_) (ENNReal.ofReal 2 ^ q) (fun x w => ?_) U T T0 A hA ε hU h0
  · have h1 : ∀ (j : {j : Fin (s.J+1) // i ≤ j})
        (z : (TiltPathGain.anchorWindows hs i N x.val).1 j),
        Measurable fun w : ((j : {j : Fin (s.J+1) // i ≤ j}) →
          Config ((TiltPathGain.anchorWindows hs i N x.val).1 j) s.n) ×
          Config (TiltPathGain.anchorWindows hs i N x.val).2 s.n => (w.1 j z : Amb s.n) :=
      fun j z => measurable_subtype_coe.comp ((measurable_pi_apply z).comp
        ((measurable_pi_apply j).comp measurable_fst))
    exact ((h1 _ _).sub (h1 _ _)).norm.ennreal_ofReal.pow_const q
  · refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq
    exact (norm_sub_le _ _).trans (le_of_eq (by
      rw [spinNorm, spinNorm, one_add_one_eq_two]))
where
  spinNorm (a : Sph s.n) : ‖(a : Amb s.n)‖ = 1 := by
    rw [norm_eq_of_mem_sphere]

/-- The joint window stability for the anchors of a finite set. -/
theorem sum_tv_anchors (G : Finset (s.LevelSite true (Fin.last s.J))) (i : Fin (s.J+1))
    (N : ℕ) (T S : Measure (Cal.Run s true)) (m₀ : ℕ) (δ ε : ℝ) (hm₀ : m₀ ≤ G.card)
    (hent : ∀ m ≥ m₀, ∀ A : Fin m → Cal.JointWindows s true i,
      Cal.JointWindows.valid A (4*N) ((4*N+1)^2) → klDiv T E.P ≤ ENNReal.ofReal (δ*m) →
      (∑ a : Fin m, (Bg.tv (T.map ((A a).read E)) (S.map ((A a).read E))).toReal) / m ≤ ε)
    (hkl : klDiv T E.P ≤ ENNReal.ofReal (δ * G.card)) :
    (∑ x : G, (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
      (S.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal) /
        (Fintype.card G : ℝ) ≤ ε := by
  have hcard : Fintype.card G = G.card := Fintype.card_coe G
  have hinj : Function.Injective fun a : Fin G.card => (G.equivFin.symm a).val :=
    Subtype.val_injective.comp G.equivFin.symm.injective
  have h := hent G.card hm₀ (TiltPathGain.anchorWindows hs i N ∘
    fun a => (G.equivFin.symm a).val)
    (TiltPathGain.anchorWindows_valid i N G.card _ hinj) hkl
  rw [hcard]
  refine le_of_eq_of_le (congrArg (· / (G.card : ℝ)) ?_) h
  exact (Equiv.sum_comp G.equivFin.symm fun x : G =>
    (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
      (S.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal).symm

end SigmaModel.TiltProjectedCoupling
