module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Instance
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Lift
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Estimate

/-!
# The bound for one cutoff and one square of anchors

Support for `TiltProjectedCoupling` (P2:L5626–5659): from a coupling of level `i` with the moment
bounds of its initial discrepancy, of its bump average, of the bonds, of the noise and of the
failure patches, a coupling of the runs whose chord at level `t` is cubic in the noise scale.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The coupling of the runs for one cutoff, with the cubic bound at all offsets of `A`. -/
theorem instance_bound (hr : r.Valid) (hE : E.Valid r) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    {Pm : Measure (RecordedRun D)} (hPm : IsRecorded r E Pm)
    {i t : Fin (s.J+1)} (hit : i ≤ t) (htJ : t.val < s.J)
    {T : Measure (Cal.Run s true)} [IsProbabilityMeasure T] (hT : T ≪ E.P)
    {G : Finset (s.LevelSite true (Fin.last s.J))} [Nonempty G]
    (π : G → Measure (Cal.Run s true × Cal.Run s true))
    (hπ : ∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x))
    {A : Finset (Site 0 0)} {N : ℕ}
    (haN : ∀ a ∈ A, ∀ d ≤ t.val - i.val, desc s.L a d ⊆ offsetBox N)
    {p K g Cr M ε : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hCr0 : 0 ≤ Cr)
    (hM : ENNReal.ofReal M ^ (4*p) + 2 * (ENNReal.ofReal 2 ^ (4*p) * ENNReal.ofReal ε) ≤
      ENNReal.ofReal (K*g) ^ (4*p))
    (hbond : ∀ μ : Measure (Cal.Level s true (Fin.last s.J)),
      Cal.Supported μ (Cal.levelSupport D r.t true (Fin.last s.J)) →
      ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ x : (s.grid hs true l).X,
        Lpb (E.restart (Fin.last s.J) μ) (4*p) (fun z => ‖(z.v l.castSucc x : Amb s.n) -
          (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖) M)
    (htv : ∀ S, S = E.T0 T ∨ S = E.Uk i T →
      (∑ x : G, (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
        (S.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal) /
          (Fintype.card G : ℝ) ≤ ε)
    (hinit : ∀ b ∈ offsetBox N, ∀ f : G → FieldPair s i → ℝ,
      (∀ x p, f x p = ‖(p.1 (placed s.L (s.J - i.val) x.val b) : Amb s.n) -
        (p.2 (placed s.L (s.J - i.val) x.val b) : Amb s.n)‖) →
      ∑ x : G, ∫⁻ z, ENNReal.ofReal (f x (Cal.Run.v i z.1, Cal.Run.v i z.2)) ^ (4*p) ∂π x ≤
        (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal (K*g) ^ (4*p))
    (havg : ∀ a ∈ A, ∀ f : G → FieldPair s i → ℝ,
      (∀ x q, f x q = ‖Cal.bumpAverage s hs true r.φ i t
        (fun y => (q.1 y : Amb s.n) - (q.2 y : Amb s.n)) (placed s.L (s.J - t.val) x.val a)‖) →
      ∑ x : G, ∫⁻ z, ENNReal.ofReal (f x (Cal.Run.v i z.1, Cal.Run.v i z.2)) ^ (4*p) ∂π x ≤
        (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal (K*g^4) ^ (4*p))
    (hnoise : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
      ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
        IsProbabilityMeasure ((s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v) ∧
        ∀ y, ∫⁻ w, ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v w y) ^ (3*p)
          ∂(s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v ≤
            ENNReal.ofReal (K*g) ^ (3*p))
    (hbad : ∀ Q : G → Measure (DescentSample D), (∀ x, IsProbabilityMeasure (Q x)) →
      (∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x)) →
      ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ b : Site 0 0,
        ∑ x : G, Q x {ω | inPatch D l (ω.2 l) (placed s.L (s.J - l.succ.val) x.val b)} ≤
          (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal (K*g^3) ^ p)
    (hCr : ∀ (u u' v w : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb s.n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb s.n) - (u : Amb s.n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb s.n)) η)‖ ≤
        Cr * a * ‖η‖ * (‖η‖ + a + dist u v)) :
    ∃ γ : G → Measure (Cal.Run s true × Cal.Run s true),
      (∀ x, Bg.IsCoupling (E.Uk i T) E.P (γ x)) ∧ ∀ a ∈ A,
      ∑ x : G, ∫⁻ z, ENNReal.ofReal (dist (z.1.v t (placed s.L (s.J - t.val) x.val a))
          (z.2.v t (placed s.L (s.J - t.val) x.val a))) ^ p ∂γ x ≤
        (Fintype.card G : ℝ≥0∞) *
          ENNReal.ofReal ((48*Cr+118) * K^3 * (1 + ((t.val - i.val : ℕ) : ℝ))^3 * g^3) ^ p := by
  have hCI := hE.1
  have hp0 : 0 < p := by linarith
  have h4p : 0 < 4*p := by linarith
  have hK0 : 0 ≤ K := by linarith
  let : MeasurableSpace G := ⊤
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hprob : ∀ x, IsProbabilityMeasure (π x) := fun x => by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure (Cal.Run s true) => μ Set.univ) (hπ x).2
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using h
  obtain ⟨Q, hQ⟩ := exists_descents hr hE hit (fun l => (hκ l).1) π
  have hQp : ∀ x, IsProbabilityMeasure (Q x) := fun x => (hQ x).1
  have : IsProbabilityMeasure (mix Q) := isProbabilityMeasure_mix hQp
  have hlift := fun x => exists_lift hr hE hit hκ hT (hπ x) (hQ x)
  choose γ hγ hγint using hlift
  refine ⟨γ, hγ, fun a ha => ?_⟩
  replace haN := haN a ha
  replace havg := havg a ha
  have haN0 : a ∈ offsetBox N := haN 0 (Nat.zero_le _) (Finset.mem_singleton_self a)
  have hchord := fun (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
      (b : Site 0 0) (hb : b ∈ desc s.L a (t.val - l.succ.val)) (e : Fin s.L × Fin s.L) => by
    have h1 : i.val ≤ l.val := hil
    have h2 : l.succ.val ≤ t.val := hlt
    have hbN : b ∈ offsetBox N := by
      refine haN _ ?_ hb
      simp only [Fin.val_succ]
      omega
    have hcN : childOffset b e ∈ offsetBox N := by
      refine haN (t.val - l.succ.val + 1) ?_ (childOffset_mem hb e)
      simp only [Fin.val_succ] at h2 ⊢
      omega
    exact atoms_chord (E := E) (Q := Q) hE hr hκ hPm hit htJ hT hπ hQ N (4*p) M ε (K*g)
      h4p hM hbond htv l hil hlt b e hbN hcN
  have hinitial : ∀ b ∈ desc s.L a (t.val - i.val),
      Lpb (mix Q) (4*p) (fun z => ‖((z.2.1 i).1 (placed s.L (s.J - i.val) z.1.val b) : Amb s.n) -
        ((z.2.1 i).2 (placed s.L (s.J - i.val) z.1.val b) : Amb s.n)‖) (K*g) := by
    intro b hb
    have hbN : b ∈ offsetBox N := haN _ le_rfl hb
    obtain ⟨f, hf⟩ : ∃ f : G → FieldPair s i → ℝ, f = fun x q =>
        ‖(q.1 (placed s.L (s.J - i.val) x.val b) : Amb s.n) -
          (q.2 (placed s.L (s.J - i.val) x.val b) : Amb s.n)‖ := ⟨_, rfl⟩
    have hfm : ∀ x, Measurable (f x) := fun x => by
      rw [hf]
      exact ((measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_fst)).sub
        (measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_snd))).norm
    have h := atoms_initial (π := π) (Q := Q) hQ (4*p) h4p f hfm
      (fun _ _ => by rw [hf]; exact norm_nonneg _) (K*g)
      (hinit b hbN f fun _ _ => by rw [hf])
    simp only [hf] at h
    exact h
  have haverage : Lpb (mix Q) p (fun z => ‖Cal.bumpAverage s hs true r.φ i t
      (fun y => ((z.2.1 i).1 y : Amb s.n) - ((z.2.1 i).2 y : Amb s.n))
      (placed s.L (s.J - t.val) z.1.val a)‖) (K*g^4) := by
    refine Lpb.exponent (r' := 4*p) (by linarith) ?_
    obtain ⟨f, hf⟩ : ∃ f : G → FieldPair s i → ℝ, f = fun x q =>
        ‖Cal.bumpAverage s hs true r.φ i t
          (fun y => (q.1 y : Amb s.n) - (q.2 y : Amb s.n)) (placed s.L (s.J - t.val) x.val a)‖ :=
      ⟨_, rfl⟩
    have hsp : ∀ y : s.LevelSite true i,
        Measurable fun q : FieldPair s i => (q.1 y : Amb s.n) - (q.2 y : Amb s.n) := fun y => by
      have h1 : Measurable fun q : FieldPair s i => (q.1 y : Amb s.n) :=
        measurable_subtype_coe.comp ((measurable_pi_apply y).comp measurable_fst)
      have h2 : Measurable fun q : FieldPair s i => (q.2 y : Amb s.n) :=
        measurable_subtype_coe.comp ((measurable_pi_apply y).comp measurable_snd)
      exact h1.sub h2
    have hfm : ∀ x, Measurable (f x) := fun x => by
      rw [hf]
      have := s.levelNeZero hs true i
      unfold Cal.bumpAverage
      refine Measurable.norm ?_
      refine Finset.measurable_fun_sum _ fun y _ => ?_
      exact (hsp y).const_smul (M := ℝ) _
    have h := atoms_initial (π := π) (Q := Q) hQ (4*p) h4p f hfm
      (fun _ _ => by rw [hf]; exact norm_nonneg _) (K*g^4)
      (havg f fun _ _ => by rw [hf])
    simp only [hf] at h
    exact h
  have hN := fun (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t) (b : Site 0 0) =>
    atoms_noise (E := E) (π := π) (Q := Q) hE hr hκ hPm hit hT hπ hQ l hil hlt
      (fun x => placed s.L (s.J - l.succ.val) x.val b) (3*p) (K*g) (by linarith)
      (hnoise l hil hlt)
  have hB := fun (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t) (b : Site 0 0) =>
    atoms_bad (Q := Q) l (fun x => placed s.L (s.J - l.succ.val) x.val b) p (K*g^3) hp0
      (mul_nonneg hK0 (pow_nonneg hg _)) (hbad Q hQp hQ l hil hlt b)
  have hfacts := fun x : G => ae_stepFacts hCI hκ (hQ x) Cr hCr
    (ae_support hr hE hPm hκ hit hT (coupling_fields (hπ x)) (hQ x))
  have hatoms : Atoms (sample r D G) (mix Q) i t a p K g Cr := by
    have hae := ae_mix (Q := Q) (P := fun z => ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
      StepFacts r D Cr l z.2) hfacts
    have hφ : IsBump r.φ := by
      have hv := hr
      unfold Cal.Rules.Valid at hv
      exact hv.2.2.2.1
    have hL : 10 ≤ s.L := by
      have hv := hr
      unfold Cal.Rules.Valid at hv
      exact hCI.2.1 ▸ hv.2.1
    refine
      { level := hit
        bump := hφ
        legal := fun l => (hCI.2.2.2.2.2.2.2.2.1 true l).1
        side := hL
        measV := measurable_sample_V _
        measV' := measurable_sample_V' _
        measW := measurable_sample_W _
        measW' := measurable_sample_W' _
        chord := fun l hil hlt b hb e => (hchord l hil hlt b hb e).1
        chord' := fun l hil hlt b hb e => (hchord l hil hlt b hb e).2
        initial := hinitial
        average := haverage
        noise := fun l hil hlt b _ => (hN l hil hlt b).1
        noise' := fun l hil hlt b _ => (hN l hil hlt b).2
        bad := fun l hil hlt b _ => hB l hil hlt b
        good := ?_
        mean0 := ?_
        rot := ?_ }
    · filter_upwards [hae] with z hz l hil hlt y hy
      obtain ⟨h1, h2⟩ := (hz l hil hlt).1 y hy
      exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · filter_upwards [hae] with z hz l hil hlt y
      exact ⟨((hz l hil hlt).2 y).1, ((hz l hil hlt).2 y).2.1⟩
    · filter_upwards [hae] with z hz l hil hlt y
      exact ((hz l hil hlt).2 y).2.2
  have hest := (hatoms.estimate hp hK hg hg1 hCr0).lintegral_le hp0
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ,
      B = (48*Cr+118) * K^3 * (1 + ((t.val - i.val : ℕ) : ℝ))^3 * g^3 := ⟨_, rfl⟩
  rw [← hBdef] at hest ⊢
  have hmeas : Measurable fun z : G × DescentSample D =>
      ENNReal.ofReal ‖(sample r D G).err t z a‖ ^ p :=
    ((measurable_sample_V (r := r) (D := D) G t a).sub
      (measurable_sample_V' (r := r) (D := D) G t a)).norm.ennreal_ofReal.pow_const p
  rw [lintegral_mix _ hmeas] at hest
  have hc0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_le_iff hc0 (ENNReal.natCast_ne_top _), mul_comm] at hest
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) hest
  have hF : Measurable fun f : FieldPair s t => ENNReal.ofReal
      ‖(f.1 (placed s.L (s.J - t.val) x.val a) : Amb s.n) -
        (f.2 (placed s.L (s.J - t.val) x.val a) : Amb s.n)‖ ^ p :=
    (((measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_fst)).sub
      (measurable_subtype_coe.comp
        ((measurable_pi_apply _).comp measurable_snd))).norm.ennreal_ofReal).pow_const p
  refine Eq.trans ?_ (hγint x _ hF)
  refine lintegral_congr fun z => ?_
  rw [Subtype.dist_eq, dist_eq_norm]

end SigmaModel.TiltProjectedCoupling
