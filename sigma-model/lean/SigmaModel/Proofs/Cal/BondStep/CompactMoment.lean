module

public import SigmaModel.Proofs.Cal.BondStep.Moments
public import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments
public import SigmaModel.Proofs.Grad.HistoryCoupling.Joint
public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame

/-!
# Conditional compact spin moments for CalBondStep, P2:L4850–4854.
The cubic term comes from the minimizer. Only the error of the compact coupling needs
an upgrade from its second moment.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Grad

private theorem zero_variation {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) :
    gradVariation D V E 0 = ⟨0,0⟩ := by
  have hgen (x v : Amb (d+1)) : Bg.spinGenerator x 0 v = 0 := by
    simp [Bg.spinGenerator]
  have hvel (x : g.X) : frameVelocity D V 0 x = 0 := by
    ext v
    simp [frameVelocity, meanGenerator, generator, dotT, Bg.spinProj,
      show ∀ a : Amb (d+1), Bg.spinGenerator a 0 = 0 from
        fun a => ContinuousLinearMap.ext (hgen a)]
  simp [gradVariation, hvel, ← Pi.zero_def]

theorem zero_response {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) :
    IsResponse D V E 0 (fun _ => 0) := by
  have hd : dotPotential D V E 0 = 0 := by
    funext z
    rw [dotPotential, zero_variation]
    unfold ConditionalData.variationW
    have he : (fun t : ℝ =>
        normalizedExtension (fun V' => D.W V' ((⟨0,0⟩ : Variation g d).frames E t) z)
          ((⟨0,0⟩ : Variation g d).field V t)) =
          fun _ => normalizedExtension (fun V' => D.W V' E z) (fun Y => (V Y : Amb (d+1))) := by
      funext t
      congr 1
      · funext V'
        congr 1
        funext x u
        simp [Variation.frames]
      · funext Y
        simp [Variation.field]
    simp only [he, deriv_const, Pi.zero_apply]
  refine ⟨fun _ _ _ => 0, ?_⟩
  simp [hd, EuclidSolves, EuclidWeakJet, euclidMass, euclidGrad, Bg.coordDeriv]

private theorem spin_coordinate {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1) (x : g.X) (z : EuclidCoords g.X d) :
    ‖D.q V E z x - D.pred V x‖ ≤ 2 * ‖euclidSite z x‖ := by
  let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
  obtain ⟨hT, ⟨e, he⟩, _⟩ := hE x
  have hle : ‖u‖ ≤ 1 :=
    (RegularSizeEstimate.norm_cutCoord_le_upper _ hτ _).trans (by linarith)
  refine (RegularSizeEstimate.norm_spinAt_sub_prediction hT (by rw [he, e.norm_map]) hle).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold u cutCoord
  rw [norm_smul, Real.norm_of_nonneg (D.trunc.bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.trunc.bounds _).2

/-- The positive excess over the cubic displacement has inverse square-root scale
in the compact residual law. The supplied coordinate tail and joint coupling are pointwise. -/
theorem compact_excess {A c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 0 < c₀)
    {p : ℝ≥0} (hp : 1 ≤ p) :
    ∃ N > 0, ∀ {g : Grid} {d : ℕ} (D : ConditionalData g d)
      (V : Config g.Y (d+1)) (E : Frame d g.X) (x : g.X) (zstar : EuclidCoords g.X d),
      0 < D.tests.τ → D.tests.τ < 1 → 1 ≤ D.b → Stiff.IsFrame (D.pred V) E →
      (∀ u ≥ 0, euclidLaw D.b (D.W V E) {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (A * Real.exp (-c₀*D.b*u^2))) →
      ∀ (ν : Measure (EuclidCoords g.X d × SpinVelocity g d)) [IsProbabilityMeasure ν],
        ν.map Prod.fst = euclidLaw D.b (D.W V E) →
        ν.map (fun z => z.2.1) = compactResidual D V →
      ∀ B c : ℝ, 0 < B → 0 < c →
      (∀ z, ‖D.q V E z x‖ = 1) →
      MemLp (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) 2 ν →
      euclidLp ν 2 (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) ≤
        B * Real.exp (-c * D.b) →
      ∀ a : ℝ, 2 * ‖euclidSite zstar x‖ ≤ a →
      let f := fun q : Config g.X (d+1) => max (‖(q x : Amb (d+1)) - D.pred V x‖ - a) 0
      MemLp f (p : ℝ≥0∞) (compactResidual D V) ∧
        euclidLp (compactResidual D V) p f ≤
          (2*N + 2*B^(1/(p : ℝ))*(p : ℝ)/c) / Real.sqrt D.b := by
  obtain ⟨N,hN,h⟩ := RegularSizeEstimate.scaled_gaussian_moment hA hc₀ (zero_lt_one.trans_le hp)
  refine ⟨N,hN,?_⟩
  intro g d D V E x zstar hτ hτ₁ hb hE ht ν hν hfst hqmap B c hB hc hq hmem herr a ha f
  let φ := fun z : EuclidCoords g.X d => ‖euclidSite (z-zstar) x‖
  let φ' := fun z : EuclidCoords g.X d × SpinVelocity g d => 2 * φ z.1
  let ε := fun z : EuclidCoords g.X d × SpinVelocity g d =>
    ‖(z.2.1 x : Amb (d+1)) - D.q V E z.1 x‖
  have hφ : Continuous φ := ((EuclidPair.site_continuous x).comp
    (continuous_id.sub continuous_const)).norm
  have hx : Measurable (fun q : Config g.X (d+1) => (q x : Amb (d+1))) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  have hqread : Measurable (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.1) :=
    measurable_snd.fst
  have hread := (GradHistoryCoupling.continuous_q D V E hE x).measurable
  have hε : Measurable ε :=
    ((hx.comp hqread).sub (hread.comp measurable_fst)).norm
  have hf : Measurable f := ((hx.sub measurable_const).norm.sub measurable_const).max
    measurable_const
  have hμ := h _ φ hφ.aestronglyMeasurable (fun _ => norm_nonneg _)
    D.b (zero_lt_one.trans_le hb) ht
  have hmp : MeasurePreserving Prod.fst ν (euclidLaw D.b (D.W V E)) := ⟨measurable_fst,hfst⟩
  have hφmem : MemLp φ' (p : ℝ≥0∞) ν := (hμ.1.comp_measurePreserving hmp).const_smul (2 : ℝ)
  have hφbound : euclidLp ν p φ' ≤ 2*N / Real.sqrt D.b := by
    have he : φ' = (2 : ℝ) • (φ ∘ Prod.fst) := rfl
    rw [he, euclidLp, toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm,
      Real.norm_of_nonneg (by norm_num), ← toReal_eLpNorm, ← euclidLp,
      ← lp_map measurable_fst hφ.measurable, hfst]
    exact (mul_le_mul_of_nonneg_left hμ.2 (by norm_num)).trans_eq (by ring)
  have hε1 : euclidLp ν 1 ε ≤ B * Real.exp (-c*D.b) := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν) (f := ε)
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hε.aestronglyMeasurable
    have he : eLpNorm ε 2 ν =
        eLpNorm (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) 2 ν :=
      eLpNorm_norm _ hmem.aestronglyMeasurable
    rw [measure_univ, ENNReal.one_rpow, mul_one, he] at hle
    simpa only [euclidLp, ENNReal.coe_one, ENNReal.coe_ofNat] using
      (ENNReal.toReal_mono hmem.eLpNorm_ne_top hle).trans herr
  obtain ⟨hεmem,hεb⟩ := bounded_exp_moment hp hε (fun _ => norm_nonneg _) (fun z => by
    exact (norm_sub_le _ _).trans_eq (by norm_num [hq])) hB hc hb hε1
  have hsum := hεmem.add hφmem
  have hple (z : EuclidCoords g.X d × SpinVelocity g d) : ‖f z.2.1‖ ≤ ‖ε z + φ' z‖ := by
    rw [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (by dsimp [ε,φ',φ]; positivity)]
    apply max_le _ (by dsimp [ε,φ',φ]; positivity)
    have hq' := norm_sub_le_norm_sub_add_norm_sub (z.2.1 x : Amb (d+1)) (D.q V E z.1 x)
      (D.pred V x)
    have hcoord := spin_coordinate D V E hE hτ hτ₁ x z.1
    have htri := norm_le_norm_sub_add (euclidSite z.1 x) (euclidSite zstar x)
    rw [← EuclidPair.site_sub] at htri
    dsimp [f, ε, φ', φ]
    linarith
  have hmono := lp_mono_bound (hf.comp measurable_snd.fst).aestronglyMeasurable
    hsum (ae_of_all _ hple)
  rw [← hqmap]
  refine ⟨(memLp_map_measure_iff hf.aestronglyMeasurable hqread.aemeasurable).mpr hmono.1, ?_⟩
  rw [lp_map hqread hf]
  exact hmono.2.trans ((lp_add_bound hp hεmem hφmem).trans
    ((add_le_add hεb hφbound).trans_eq (by ring)))

end SigmaModel.CalBondStep
