module

public import SigmaModel.Proofs.Pin.RotationSource.Germ

/-! Pull a physical rotation derivative back through the common graph chart,
L4413–L4427. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftSource LiftUncutSmoothProof ContinuousLinearMap
open scoped Matrix RealInnerProductSpace Topology
open Filter

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

abbrev AmbientStep (D : LiftStepData n L) :=
  (LiftSource.Fine D → Amb n) × (LiftSource.Coarse D → Amb n)

def joinAmbient (D : LiftStepData n L) : AmbientStep D →L[ℝ] AmbientPair D :=
  ContinuousLinearMap.pi (Sum.elim
    (fun x => (ContinuousLinearMap.proj x).comp (fst ℝ _ _))
    (fun Y => (ContinuousLinearMap.proj Y).comp (snd ℝ _ _)))

theorem joinAmbient_apply (q : Config (LiftSource.Fine D) n)
    (V : Config (LiftSource.Coarse D) n) :
    joinAmbient D (ambientConfig q, ambientConfig V) = ambientConfig (joint q V) := by
  ext i j
  cases i <;> rfl

/-- Ambient coefficient and its positive-hemisphere trace. -/
structure KernelTrace (D : LiftStepData n L) (e : Sph n) (p : D.CommonCoords)
    (x : FineLabel D) (β : CoarseLabel D) where
  f : AmbientStep D → ℝ
  smooth : ContDiffAt ℝ (⊤ : ENat) f
    (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2)
  trace : ∀ q V, (∀ Y, 0 < inner ℝ (e : Amb n) (V Y : Amb n)) →
    (∀ y, 0 < inner ℝ (V (D.chart.parent y) : Amb n) (q y : Amb n)) →
    f (ambientConfig q, ambientConfig V) = D.uncut q V x β

theorem kernel_trace (H : BoxReady D) (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55)
    (x : FineLabel D) (β : CoarseLabel D) : Nonempty (KernelTrace D e p x β) := by
  let R : RawReady D := ⟨H.ready, raw_cov_posDef D c C hc hcC hupper hspec,
    raw_polynomial_jets D hn H.ready hl⟩
  refine ⟨⟨ambientUncut D e x β ∘ joinAmbient D, ?_, ?_⟩⟩
  · have h := ambient_smooth H hn hc hcC hl hupper hspec e p hp x β
    dsimp only at h
    rw [← joinAmbient_apply] at h
    exact h.comp _ (joinAmbient D).contDiff.contDiffAt
  · intro q V hV hq
    change ambientUncut D e x β (joinAmbient D (ambientConfig q, ambientConfig V)) = _
    rw [joinAmbient_apply]
    exact ambientUncut_trace D R e x β (joint q V) hV hq

open Classical in
def fineDirection (e : Sph n) (b : FineLabel D) (p : D.CommonCoords) : D.CommonCoords :=
  coordField e (spinNoise D.strength) D.chart.parent (planeGenerator b.2)
    (Pi.single b.1 1) 0 p

open Classical in
def coarseDirection (e : Sph n) (b : CoarseLabel D) (p : D.CommonCoords) : D.CommonCoords :=
  coordField e (spinNoise D.strength) D.chart.parent (planeGenerator b.2)
    0 (Pi.single b.1 1) p

namespace KernelTrace

variable {e : Sph n} {p : D.CommonCoords} {x : FineLabel D} {β : CoarseLabel D}
    (H : BoxReady D) (hp : p ∈ D.commonBox 55) (T : KernelTrace D e p x β)

include H hp

theorem graph_germ :
    (fun t => T.f (graphRead e (spinNoise D.strength) D.chart.parent t)) =ᶠ[𝓝 p]
      (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) := by
  classical
  let Q := graphRead e (spinNoise D.strength) D.chart.parent
  have hq := graphRead_germ D e p H.ready.hs H.wide H.small (H.box58 hp)
  have ht := small_tangent D e p H.ready.hs H.small
    (LiftFlat.commonBox_subset_open D H.ready.hs (H.box58 hp))
  have hd := (graphRead_deriv_field e H.noise_pos.ne' D.chart.parent
    (0 : Amb n →L[ℝ] Amb n) (by simp [SpinSkew]) (fun _ => 0) (fun _ => 0)
    p ht.1 ht.2).1.continuousAt
  obtain ⟨hV,hf⟩ := H.positive_pair e p hp
  have hV' : ∀ᶠ t in 𝓝 p, ∀ Y, 0 < inner ℝ (e : Amb n) ((Q t).2 Y) := by
    apply eventually_all.mpr
    intro Y
    have h := (continuousAt_const (y := (e : Amb n))).inner (𝕜 := ℝ)
      ((continuous_apply Y).continuousAt.comp hd.snd)
    exact continuousAt_const.eventually_lt h (by dsimp only [Q]; rw [hq.eq_of_nhds]; exact hV Y)
  have hf' : ∀ᶠ t in 𝓝 p, ∀ y, 0 < inner ℝ ((Q t).2 (D.chart.parent y)) ((Q t).1 y) := by
    apply eventually_all.mpr
    intro y
    have h := ((continuous_apply (D.chart.parent y)).continuousAt.comp hd.snd).inner (𝕜 := ℝ)
      ((continuous_apply y).continuousAt.comp hd.fst)
    exact continuousAt_const.eventually_lt h (by dsimp only [Q]; rw [hq.eq_of_nhds]; exact hf y)
  filter_upwards [hq,hV',hf'] with t ht h₁ h₂
  change T.f (Q t) = _
  dsimp only [Q] at h₁ h₂ ⊢
  rw [ht]
  rw [ht] at h₁ h₂
  exact T.trace _ _ h₁ h₂

/-- Chain rule for the derivative of the scalar coefficient along a single plane field. -/
theorem graph_deriv (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (P : LiftSource.Fine D → ℝ) (B : LiftSource.Coarse D → ℝ) :
    fderiv ℝ (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) p
      (coordField e (spinNoise D.strength) D.chart.parent A P B p) =
    fderiv ℝ T.f (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2)
      (physicalField A P B
        (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2)) := by
  have hq := graphRead_germ D e p H.ready.hs H.wide H.small (H.box58 hp)
  have ht := small_tangent D e p H.ready.hs H.small
    (LiftFlat.commonBox_subset_open D H.ready.hs (H.box58 hp))
  obtain ⟨hd,he⟩ := graphRead_deriv_field e H.noise_pos.ne' D.chart.parent A hA P B p ht.1 ht.2
  have hs := T.smooth.differentiableAt (by simp)
  rw [← hq.eq_of_nhds] at hs
  rw [← (T.graph_germ H hp).fderiv_eq, show
    (fun t => T.f (graphRead e (spinNoise D.strength) D.chart.parent t)) =
      T.f ∘ graphRead e (spinNoise D.strength) D.chart.parent from rfl,
    (hs.hasFDerivAt.comp p hd.hasFDerivAt).fderiv, comp_apply, he, hq.eq_of_nhds]

/-- The trace can be differentiated along any physical curve through the pair. -/
theorem along_curve (q : ℝ → Config (LiftSource.Fine D) n)
    (V : ℝ → Config (LiftSource.Coarse D) n) (w : AmbientStep D)
    (hq : q 0 = (D.commonRead e p).1) (hV : V 0 = (D.commonRead e p).2)
    (hd : HasDerivAt (fun t => (ambientConfig (q t), ambientConfig (V t))) w 0) :
    HasDerivAt (fun t => D.uncut (q t) (V t) x β)
      (fderiv ℝ T.f (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2) w)
      0 := by
  classical
  let Q := fun t : ℝ => (ambientConfig (q t), ambientConfig (V t))
  obtain ⟨hv,hf⟩ := H.positive_pair e p hp
  have hV' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Y, 0 < inner ℝ (e : Amb n) ((Q t).2 Y) := by
    refine eventually_all.mpr fun Y => ?_
    have h := (continuousAt_const (y := (e : Amb n))).inner (𝕜 := ℝ)
      ((continuous_apply Y).continuousAt.comp hd.continuousAt.snd)
    exact continuousAt_const.eventually_lt h (by dsimp [Q]; rw [hV]; exact hv Y)
  have hq' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y,
      0 < inner ℝ ((Q t).2 (D.chart.parent y)) ((Q t).1 y) := by
    refine eventually_all.mpr fun y => ?_
    have h := ((continuous_apply (D.chart.parent y)).continuousAt.comp hd.continuousAt.snd).inner
      (𝕜 := ℝ) ((continuous_apply y).continuousAt.comp hd.continuousAt.fst)
    exact continuousAt_const.eventually_lt h (by dsimp [Q]; rw [hq,hV]; exact hf y)
  have he : (fun t => T.f (Q t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => D.uncut (q t) (V t) x β) := by
    filter_upwards [hV',hq'] with t ht hu
    exact T.trace _ _ ht hu
  have hs := T.smooth.differentiableAt (by simp)
  have h0 : Q 0 = (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2) := by
    simp [Q,hq,hV]
  rw [← h0] at hs
  have hc := hs.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h0] at hc
  exact hc.congr_of_eventuallyEq he.symm

include T

theorem fine_derivative (b : FineLabel D) :
    liftBasisDeriv b (fun q => D.uncut q (D.commonRead e p).2 x β) (D.commonRead e p).1 =
      fderiv ℝ (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) p
        (fineDirection e b p) := by
  classical
  let q := (D.commonRead e p).1
  let V := (D.commonRead e p).2
  let A := planeGenerator b.2
  let P : LiftSource.Fine D → ℝ := Pi.single b.1 1
  let γ := LocScore.siteCurve b.1 A q
  have hA := Bg.Harmonics.plane_skew b.2
  have hγ : HasDerivAt (fun t => ambientConfig (γ t))
      (fun y => P y • A (q y)) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    have h := LocScore.hasDerivAt_siteCurve b.1 hA q y
    change HasDerivAt (fun t => (γ t y : Amb n)) (P y • A (q y)) 0
    by_cases hy : y = b.1
    · subst y; simpa [γ,P] using h
    · simpa [γ,P,hy] using h
  have h := T.along_curve H hp γ (fun _ => V)
    (physicalField A P 0 (ambientConfig q, ambientConfig V))
    (LocScore.siteCurve_zero b.1 hA q) rfl (by
      have hh := hγ.prodMk (hasDerivAt_const 0 (ambientConfig V))
      convert hh using 1
      ext y <;> simp [physicalField, ambientConfig])
  rw [fineDirection, T.graph_deriv H hp A hA P 0]
  exact LocScore.wordDeriv_singleton b.1 A q _ h

theorem coarse_derivative (b : CoarseLabel D) :
    liftBasisDeriv b (fun V => D.uncut (D.commonRead e p).1 V x β) (D.commonRead e p).2 =
      fderiv ℝ (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) p
        (coarseDirection e b p) := by
  classical
  let q := (D.commonRead e p).1
  let V := (D.commonRead e p).2
  let A := planeGenerator b.2
  let B : LiftSource.Coarse D → ℝ := Pi.single b.1 1
  let γ := LocScore.siteCurve b.1 A V
  have hA := Bg.Harmonics.plane_skew b.2
  have hγ : HasDerivAt (fun t => ambientConfig (γ t))
      (fun y => B y • A (V y)) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    have h := LocScore.hasDerivAt_siteCurve b.1 hA V y
    change HasDerivAt (fun t => (γ t y : Amb n)) (B y • A (V y)) 0
    by_cases hy : y = b.1
    · subst y; simpa [γ,B] using h
    · simpa [γ,B,hy] using h
  have h := T.along_curve H hp (fun _ => q) γ
    (physicalField A 0 B (ambientConfig q, ambientConfig V))
    rfl (LocScore.siteCurve_zero b.1 hA V) (by
      have hh := (hasDerivAt_const 0 (ambientConfig q)).prodMk hγ
      convert hh using 1
      ext y <;> simp [physicalField, ambientConfig])
  rw [coarseDirection, T.graph_deriv H hp A hA 0 B]
  exact LocScore.wordDeriv_singleton b.1 A V _ h

end KernelTrace

/-- The scaled joint velocity of one output label, in the moving common frame. -/
def scaledDirection (e : Sph n) (α : CoarseLabel D) (p : D.CommonCoords) : D.CommonCoords :=
  spinNoise D.strength •
    ((∑ b : FineLabel D, D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α •
        fineDirection e b p) + coarseDirection e α p)

theorem KernelTrace.along_eq {e : Sph n} {p : D.CommonCoords} {x : FineLabel D}
    {β : CoarseLabel D} (H : BoxReady D) (hp : p ∈ D.commonBox 55)
    (T : KernelTrace D e p x β) (α : CoarseLabel D) :
    spinNoise D.strength * liftAlong D.uncut (pinBasis α)
      (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
      (D.commonRead e p).1 (D.commonRead e p).2 =
      fderiv ℝ (fun t => D.uncutCorrection (D.commonRead e t).1 (D.commonRead e t).2 x β)
        p (scaledDirection e α p) := by
  classical
  unfold liftAlong scaledDirection
  simp only [basis_mulVec, T.fine_derivative H hp, T.coarse_derivative H hp]
  rw [show (∑ a : CoarseLabel D, pinBasis α a *
      fderiv ℝ (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) p
        (coarseDirection e a p)) =
      fderiv ℝ (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) p
        (coarseDirection e α p) by
    rw [Finset.sum_eq_single α]
    · simp [pinBasis]
    · intro b _ hb
      simp [pinBasis,hb]
    · simp]
  have he : (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) =
    fun t => predEntry D x β +
      D.uncutCorrection (D.commonRead e t).1 (D.commonRead e t).2 x β := rfl
  rw [he, fderiv_const_add]
  simp only [map_smul, map_add, map_sum, smul_eq_mul]



end

end SigmaModel.PinRotationSource
