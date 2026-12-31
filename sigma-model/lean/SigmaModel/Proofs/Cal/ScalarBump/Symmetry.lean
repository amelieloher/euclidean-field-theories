module

public import SigmaModel.Proofs.Cal.ScalarBump.Grid
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Hist.Rotation.Proof
public import SigmaModel.Proofs.Hist.Symmetry.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Reverse
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Symmetries of the pointwise reverse kernels, for `CalScalarBump` (P2:L5016–5018)

A change of all levels which preserves the closed supports and carries each reverse step to
itself. Rotations and block translations of the reference grid give such changes.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open scoped ENNReal

theorem map_bind_measure {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {κ : α → Measure β} (hκ : Measurable κ)
    {f : β → γ} (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun a => (κ a).map f) := by
  have h : Measurable (fun a => (κ a).map f) := (Measure.measurable_map f hf).comp hκ
  ext A hA
  rw [Measure.map_apply hf hA, Measure.bind_apply (hf hA) hκ.aemeasurable,
    Measure.bind_apply hA h.aemeasurable]
  exact lintegral_congr fun a => (Measure.map_apply hf hA).symm

theorem bind_map_measure {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {T : α → β} (hT : Measurable T)
    {κ : β → Measure γ} (hκ : Measurable κ) :
    (μ.map T).bind κ = μ.bind (fun a => κ (T a)) := by
  ext A hA
  have h : Measurable (fun a => κ (T a)) := hκ.comp hT
  rw [Measure.bind_apply hA hκ.aemeasurable, Measure.bind_apply hA h.aemeasurable]
  exact lintegral_map ((Measure.measurable_coe hA).comp hκ) hT

theorem bind_congr_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {κ κ' : α → Measure β} (hκ : Measurable κ) (hκ' : Measurable κ')
    (h : ∀ᵐ a ∂μ, κ a = κ' a) : μ.bind κ = μ.bind κ' := by
  ext A hA
  rw [Measure.bind_apply hA hκ.aemeasurable, Measure.bind_apply hA hκ'.aemeasurable]
  exact lintegral_congr_ae (h.mono fun a ha => congrArg (fun m : Measure β => m A) ha)

/-- Symmetry of one observation step, from the invariances of its data on the chart. -/
theorem observation_symm {n : ℕ} {g : Grid} [LinearOrder g.TestLabel]
    (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (U : Config g.X n → ℝ)
    (S : Config g.Y n → Config g.X n) {Γ : Type*} [MeasurableSpace Γ]
    (h : HistoryWeights (Config g.X n × Config g.Y n) Γ (Config g.X n))
    [SFinite h.reference] (hw : Measurable (Function.uncurry h.weight))
    (hundo : Measurable (fun z : (Config g.X n × Config g.Y n) × Γ => h.undo z.1 z.2))
    (T : Config g.X n ≃ᵐ Config g.X n) (T' : Config g.Y n → Config g.Y n)
    (V : Config g.Y n)
    (hμ : MeasurePreserving T (productUnif g.X n) (productUnif g.X n))
    (hchart : ∀ q : Config g.X n, T q ∈ chart t.τ ↔ q ∈ chart t.τ)
    (hint : ∀ q ∈ chart t.τ,
      g.regularIntegrand φ t b U S h.Z (T q) (T' V) = g.regularIntegrand φ t b U S h.Z q V)
    (hrev : ∀ q ∈ chart t.τ, (h.reverse (q, V)).map T = h.reverse (T q, T' V)) :
    (g.reverseJoint φ t b U S h (T' V)).map (fun z => h.undo z.1 z.2) =
      ((g.reverseJoint φ t b U S h V).map (fun z => h.undo z.1 z.2)).map T := by
  have hjm : Measurable h.joint := HistoryObservationKernel.measurable_joint h hw
  have hR (W : Config g.Y n) : Measurable (fun q => h.reverse (q, W)) := by
    have he : (fun q => h.reverse (q, W)) =
        fun q => (h.joint (q, W)).map (fun z => h.undo z.1 z.2) := by
      funext q
      unfold HistoryWeights.reverse HistoryWeights.joint
      rw [Measure.map_map hundo measurable_prodMk_left]
      rfl
    rw [he]
    exact (Measure.measurable_map _ hundo).comp (hjm.comp measurable_prodMk_right)
  have hform (W : Config g.Y n) :
      (g.reverseJoint φ t b U S h W).map (fun z => h.undo z.1 z.2) =
        (g.conditionalFine φ t b U S h.Z W).bind (fun q => h.reverse (q, W)) := by
    have hj : Measurable (fun q => h.joint (q, W)) := hjm.comp measurable_prodMk_right
    unfold Grid.reverseJoint
    rw [map_bind_measure _ hj hundo]
    congr 1
    funext q
    unfold HistoryWeights.reverse HistoryWeights.joint
    rw [Measure.map_map hundo measurable_prodMk_left]
    rfl
  have hc : MeasurableSet (chart t.τ : Set (Config g.X n)) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  have hae : ∀ᵐ q ∂(productUnif g.X n).restrict (chart t.τ), q ∈ chart t.τ := ae_restrict_mem hc
  have hpre : T ⁻¹' chart t.τ = chart t.τ := Set.ext hchart
  have hP : MeasurePreserving T ((productUnif g.X n).restrict (chart t.τ))
      ((productUnif g.X n).restrict (chart t.τ)) := by
    have h1 := hμ.restrict_preimage hc
    rwa [hpre] at h1
  have hfac : g.regularFactor φ t b U S h.Z (T' V) = g.regularFactor φ t b U S h.Z V := by
    unfold Grid.regularFactor
    rw [← hP.integral_comp T.measurableEmbedding
      (fun q => g.regularIntegrand φ t b U S h.Z q (T' V))]
    exact integral_congr_ae (hae.mono hint)
  have hcond : g.conditionalFine φ t b U S h.Z (T' V) =
      (g.conditionalFine φ t b U S h.Z V).map T := by
    unfold Grid.conditionalFine
    rw [hfac]
    let G : Config g.X n → ℝ≥0∞ := fun q => ENNReal.ofReal
      (g.regularIntegrand φ t b U S h.Z q (T' V) / g.regularFactor φ t b U S h.Z V)
    refine (HistoryRotation.map_withDensity_equiv T hP (fun q => G (T q)) G fun _ => rfl).symm.trans
      (congrArg (Measure.map T) (withDensity_congr_ae (hae.mono fun q hq => ?_)))
    exact congrArg (fun v => ENNReal.ofReal (v / g.regularFactor φ t b U S h.Z V)) (hint q hq)
  have hm (W : Config g.Y n) : Measurable (fun q => (h.reverse (q, W)).map T) :=
    (Measure.measurable_map _ T.measurable).comp (hR W)
  rw [hform, hform, hcond, bind_map_measure _ T.measurable (hR _),
    map_bind_measure _ (hR V) T.measurable]
  refine bind_congr_measure _ ((hR (T' V)).comp T.measurable) (hm V) ?_
  have hac : g.conditionalFine φ t b U S h.Z V ≪
      (productUnif g.X n).restrict (chart t.τ) := withDensity_absolutelyContinuous _ _
  have h2 : ∀ᵐ q ∂g.conditionalFine φ t b U S h.Z V, q ∈ chart t.τ := hac.ae_le hae
  exact h2.mono fun q hq => (hrev q hq).symm

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- A change of all levels up to `w` which carries the reverse steps to themselves. -/
structure Sym (E : Reference D true) (r : Rules) (w : Fin (s.J+1)) where
  T : ∀ l : Fin (s.J+1), Level s true l → Level s true l
  meas : ∀ l, Measurable (T l)
  supp : ∀ l, l ≤ w → ∀ V ∈ levelSupport D r.t true l, T l V ∈ levelSupport D r.t true l
  step : ∀ k : Fin s.J, k.succ ≤ w → ∀ V ∈ levelSupport D r.t true k.succ,
    E.reverse.steps k (T k.succ V) = (E.reverse.steps k V).map (T k.castSucc)
  initial : ∀ V ∈ levelSupport D r.t true 0,
    E.reverse.initial (T 0 V) = (E.reverse.initial V).map (T 0)

theorem guards (hE : E.Valid r) (i : Fin (s.J+1)) :
    letI := s.levelNeZero hs true i
    CutoffGuards (R := s.sideAt true i) (n := s.n) r.t :=
  (hE.1.2.2.2.2.2.2.2.2.2.2.2.1 true i).1

theorem support_chart (hE : E.Valid r) (i : Fin (s.J+1)) :
    levelSupport D r.t true i ⊆ chart r.t.τ :=
  CalReverseMGF.levelSupport_subset_chart i (guards hE i)

theorem grid_legal (hE : E.Valid r) (k : Fin s.J) : (s.grid hs true k).Legal :=
  (hE.1.2.2.2.2.2.2.2.2.1 true k).1

/-- A level change preserving the compact weight preserves the closed support. -/
theorem support_map (i : Fin (s.J+1)) (T : Level s true i → Level s true i)
    (hT : Continuous T)
    (hw : letI := s.levelNeZero hs true i
      ∀ q, compactWeight r.t (D.b i.val) ((D.laws true).U i) (T q) =
        compactWeight r.t (D.b i.val) ((D.laws true).U i) q)
    (V : Level s true i) (hV : V ∈ levelSupport D r.t true i) :
    T V ∈ levelSupport D r.t true i := by
  let := s.levelNeZero hs true i
  refine map_mem_closure hT hV fun q hq => ?_
  change 0 < compactWeight r.t (D.b i.val) ((D.laws true).U i) (T q)
  rw [hw]
  exact hq

section Rotation

variable {n : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n)

theorem chord_rot {R : ℕ} (q : Config (Site R R) n) (e : Bond R) :
    chord (rotConfig a q) e = chord q e := by
  change ‖a (q e.1 : Amb n) - a (q e.tip : Amb n)‖ = _
  rw [← map_sub, a.norm_map]
  rfl

theorem chart_rot {R : ℕ} (τ : ℝ) (q : Config (Site R R) n) :
    rotConfig a q ∈ chart τ ↔ q ∈ chart τ :=
  forall_congr' fun e => by rw [chord_rot]

theorem Ecut_rot {R : ℕ} [NeZero R] (rate : ℝ) (q : Config (Site R R) n) :
    Ecut rate (rotConfig a q) = Ecut rate q := by
  simp only [Ecut, weightedEnergy, chord_rot]

theorem V_rot {R : ℕ} [NeZero R] (t : Tests) (q : Config (Site R R) n) :
    t.V (rotConfig a q) = t.V q := by
  simp only [Tests.V, chord_rot]

theorem chi_rot {R : ℕ} [NeZero R] (t : Tests) (q : Config (Site R R) n) (x : Site R R) :
    t.χ (rotConfig a q) x = t.χ q x := by
  simp only [Tests.χ, Tests.Ezero, chord_rot]

theorem residual_rot {X : Type*} (q S : Config X n) (x : X) :
    residualChord (rotConfig a q) (rotConfig a S) x = residualChord q S x := by
  change ‖a (q x : Amb n) - a (S x : Amb n)‖ = _
  rw [← map_sub, a.norm_map]
  rfl

theorem noise_rot {g : Grid} (φ : ℝ → ℝ) (q : Config g.X n) (V : Config g.Y n) (Y : g.Y) :
    g.noiseChord φ (rotConfig a q) (rotConfig a V) Y = g.noiseChord φ q V Y := by
  have hm : g.mean φ (rotConfig a q) Y = a (g.mean φ q Y) := by
    unfold Grid.mean
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul]
    rfl
  have hh : hat (a (g.mean φ q Y)) = a (hat (g.mean φ q Y)) := by
    simp only [hat, a.norm_map, map_smul]
  unfold Grid.noiseChord
  rw [hm, hh]
  change ‖a (V Y : Amb n) - _‖ = _
  rw [← map_sub, a.norm_map]

theorem torusEnergy_rot {R : ℕ} [NeZero R] (β : ℝ) (q : Config (Site R R) n) :
    torusEnergy β (rotConfig a q) = torusEnergy β q := by
  have h (x : Site R R) (i : Fin 2) : bondEnergy β (rotConfig a q) x i = bondEnergy β q x i := by
    change β / 2 * ‖a (q x : Amb n) - a (q (x + step R R i) : Amb n)‖ ^ 2 = _
    rw [← map_sub, a.norm_map]
    rfl
  unfold torusEnergy energyOn
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => h x i

end Rotation

section Shift

variable {n R : ℕ} (c : Site R R)

/-- The configuration read after a translation. -/
@[expose] def shift (q : Config (Site R R) n) : Config (Site R R) n := fun x => q (x + c)

@[expose] def shiftBond : Bond R ≃ Bond R := (Equiv.addRight c).prodCongr (Equiv.refl _)

theorem chord_shift (q : Config (Site R R) n) (e : Bond R) :
    chord (shift c q) e = chord q (shiftBond c e) := by
  change ‖(q (e.1 + c) : Amb n) - (q (e.1 + step R R e.2 + c) : Amb n)‖ =
    ‖(q (e.1 + c) : Amb n) - (q (e.1 + c + step R R e.2) : Amb n)‖
  rw [add_right_comm]

theorem chart_shift (τ : ℝ) (q : Config (Site R R) n) :
    shift c q ∈ chart τ ↔ q ∈ chart τ := by
  change (∀ e, chord (shift c q) e < τ) ↔ ∀ e, chord q e < τ
  simp only [chord_shift]
  exact (shiftBond c).forall_congr_left.trans (forall_congr' fun e => by
    rw [Equiv.apply_symm_apply])

theorem sum_shift [NeZero R] {M : Type*} [AddCommMonoid M] (f : Bond R → M) :
    ∑ e : Bond R, f (shiftBond c e) = ∑ e : Bond R, f e :=
  Equiv.sum_comp (shiftBond c) f

theorem V_shift [NeZero R] (t : Tests) (q : Config (Site R R) n) :
    t.V (shift c q) = t.V q := by
  unfold Tests.V
  simp only [chord_shift]
  rw [sum_shift c (fun e => t.B t.δ (chord q e))]

theorem bondDistance_shift (x : Site R R) (e : Bond R) :
    bondDistance (x + c) (shiftBond c e) = bondDistance x e := by
  have hd (y z : Site R R) : siteDist (y + c) (z + c) = siteDist y z := by
    simp only [siteDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  unfold bondDistance
  have h1 : (shiftBond c e).1 = e.1 + c := rfl
  have h2 : (shiftBond c e).tip = e.tip + c := add_right_comm e.1 c (step R R e.2)
  rw [h1, h2, hd, hd]

theorem chi_shift [NeZero R] (t : Tests) (q : Config (Site R R) n) (x : Site R R) :
    t.χ (shift c q) x = t.χ q (x + c) := by
  unfold Tests.χ Tests.Ezero
  simp only [chord_shift]
  rw [← sum_shift c (fun e => if bondDistance (x + c) e ≤ t.rcut then
    Real.exp (-t.rate * bondDistance (x + c) e) * chord q e ^ Compact.p *
      (1 - t.chordCut.f (chord q e)) else 0)]
  simp only [bondDistance_shift]

theorem continuous_shift : Continuous (shift c : Config (Site R R) n → Config (Site R R) n) :=
  continuous_pi fun x => continuous_apply (x + c)

/-- Translation as a measurable equivalence. -/
@[expose] def shiftEquiv (n : ℕ) (c : Site R R) :
    Config (Site R R) n ≃ᵐ Config (Site R R) n :=
  MeasurableEquiv.piCongrLeft (fun _ : Site R R => Sph n) (Equiv.addRight c).symm

theorem shiftEquiv_apply (c : Site R R) (q : Config (Site R R) n) :
    shiftEquiv n c q = shift c q := by
  funext x
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site R R => Sph n)
    (Equiv.addRight c).symm q (x + c)
  have he : (Equiv.addRight c).symm (x + c) = x := (Equiv.addRight c).symm_apply_apply x
  rwa [he] at h

theorem preserving_shift [NeZero R] (c : Site R R) :
    MeasurePreserving (shiftEquiv n c) (productUnif (Site R R) n)
      (productUnif (Site R R) n) := by
  unfold productUnif shiftEquiv
  have : IsFiniteMeasure (sphUnif n) := HistoryRotation.isFiniteMeasure_sphUnif
  exact measurePreserving_piCongrLeft (fun _ : Site R R => sphUnif n) (Equiv.addRight c).symm

end Shift

end SigmaModel.CalScalarBump
