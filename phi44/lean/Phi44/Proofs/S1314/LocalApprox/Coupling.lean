module

public import Phi44.Proofs.S1314.LocalApprox.BoxFlow
public import Phi44.Proofs.S1314.LocalApprox.Conditional
public import Phi44.Proofs.S1314.LocalApprox.WienerRestriction
public import Phi44.Proofs.P1.Walk.Geometry
import Phi44.Proofs.S1314.LocalApprox.SpinComparison
import Phi44.Proofs.S1314.LocalApprox.PotentialComparison
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Invariance

/-!
The same-noise coupling in paper line 4983. Read the initial spins and the
Wiener path of the box from the torus coordinates. The two drift equations
then have exactly the same additive increments inside the box.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Gradient

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L ρ : ℕ} [NeZero L]

/-- The box sites inject into the torus when there is room for the box. -/
@[expose] public def boxEmbedding (hL : 2 * ρ < L) : box ρ ↪ TorusSite L :=
  ⟨fun x => toTorusSite L x, fun a b h =>
    Subtype.ext (Walk.toTorusSite_injOn_box hL a.2 b.2 h)⟩

/-- The same-noise driver of the box, with the Langevin noise normalization. -/
@[expose] public def coupledBoxDriver (hL : 2 * ρ < L) (w : Wiener.WienerPath (TorusSite L)) :
    BoxDriver ρ := Real.sqrt 2 • restrictWiener (boxEmbedding hL) w

/-- Restrict the initial torus spins to the box. -/
@[expose] public def coupledBoxInitial (a : TorusE L) : BoxE (box ρ) :=
  WithLp.toLp 2 (fun z => a (toTorusSite L z))

/-- Periodic extension of the torus path to lattice sites. -/
@[expose] public def periodicTorusPath (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (t : ℝ) : Field :=
  fun x => torusPath m g hg t.toNNReal a w (toTorusSite L x)

public theorem continuous_periodicTorusPath_time (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (x : Site) :
    Continuous (fun t => periodicTorusPath m g hg a w t x) :=
  (PiLp.continuous_apply 2 _ (toTorusSite L x)).comp
    ((gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g)
      (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w)).continuous.comp continuous_real_toNNReal)

private theorem torusDrift_periodic (m g : ℝ) (u : TorusField L) (x : Site) :
    torusLangevinDrift L m g u (toTorusSite L x) =
      langevinDrift m g (fun y => u (toTorusSite L y)) x := by
  have hsub (y z : Site) : toTorusSite L (y - z) = toTorusSite L y - toTorusSite L z := by
    funext j
    exact Int.cast_sub (y j) (z j)
  simp only [torusLangevinDrift, laplacian_mulVec_apply, langevinDrift, latticeLaplacian,
    Walk.toTorusSite_add, hsub, Walk.toTorusSite_unit]

private theorem periodicTorusPath_integral_eq (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (x : Site) {t : ℝ} (ht : 0 ≤ t) :
    periodicTorusPath m g hg a w t x =
      a (toTorusSite L x) + (Real.sqrt 2 * w t.toNNReal (toTorusSite L x) -
        Real.sqrt 2 * w 0 (toTorusSite L x)) +
        ∫ s in (0 : ℝ)..t, langevinDrift m g (periodicTorusPath m g hg a w s) x := by
  let Ψ := torusPot L m g
  let W : Wiener.WienerPath (TorusSite L) := Real.sqrt 2 • w
  let X := gradientDiffusionPath Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a W
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) (toTorusSite L x)
  have hc : Continuous (fun s : ℝ => ∇ Ψ (X s.toNNReal)) :=
    (HelfferSjostrand.contDiff_gradient (contDiff_torusPot m g) (m := 1) (by norm_num)).continuous.comp
      (X.continuous.comp continuous_real_toNNReal)
  have he := congrArg p (gradientDiffusionPath_apply Ψ (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) a W t.toNNReal)
  simp only [map_add, map_sub, Real.coe_toNNReal _ ht] at he
  rw [← p.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), sub_eq_add_neg,
    ← intervalIntegral.integral_neg] at he
  change p (X t.toNNReal) = _ at he
  refine he.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  rw [gradient_torusPot]
  change -(-torusLangevinDrift L m g (WithLp.ofLp (X s.toNNReal)) (toTorusSite L x)) = _
  rw [neg_neg, torusDrift_periodic]
  rfl

/-- The box and torus paths agree initially on the box. -/
public theorem coupled_initial_eq (hL : 2 * ρ < L) (mb m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) {x : Site} (hx : x ∈ box ρ) :
    boxFlow ρ mb g hg (coupledBoxInitial a) (coupledBoxDriver hL w) 0 x =
      periodicTorusPath m g hg a w 0 x := by
  rw [boxFlow_integral_eq _ _ _ _ _ _ hx le_rfl, periodicTorusPath_integral_eq _ _ _ _ _ _ le_rfl]
  simp only [Real.toNNReal_zero, sub_self, add_zero, intervalIntegral.integral_same]
  rfl

/-- The increments left after subtracting the drifts are equal on the box. -/
public theorem coupled_noise_eq (hL : 2 * ρ < L) (mb m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) {x : Site} (hx : x ∈ box ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := boxFlow ρ mb g hg (coupledBoxInitial a) (coupledBoxDriver hL w)
    let v := periodicTorusPath m g hg a w
    u t x - u 0 x - ∫ s in (0 : ℝ)..t, langevinDrift mb g (u s) x =
      v t x - v 0 x - ∫ s in (0 : ℝ)..t, langevinDrift m g (v s) x := by
  dsimp only
  rw [coupled_initial_eq hL mb m g hg a w hx,
    boxFlow_integral_eq _ _ _ _ _ _ hx ht, periodicTorusPath_integral_eq _ _ _ _ _ _ ht]
  have hbase := periodicTorusPath_integral_eq m g hg a w x (t := 0) le_rfl
  simp only [Real.toNNReal_zero, sub_self, add_zero, intervalIntegral.integral_same] at hbase
  rw [hbase]
  change a (toTorusSite L x) + (_ : ℝ) + _ - _ - _ =
    a (toTorusSite L x) + (_ : ℝ) + _ - _ - _
  have he (s : ℝ≥0) : coupledBoxDriver hL w s ⟨x, hx⟩ =
      Real.sqrt 2 * w s (toTorusSite L x) := rfl
  rw [he, he]
  ring

/-- The box driver in the coupling has the scaled canonical box Wiener law. -/
public theorem map_coupledBoxDriver (hL : 2 * ρ < L) :
    (Wiener.wienerMeasure (TorusSite L)).map (coupledBoxDriver hL) =
      (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w) := by
  have hm : Measurable (restrictWiener (boxEmbedding hL)) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun j => Wiener.measurable_eval_coord t (boxEmbedding hL j))
  have hs : Measurable (fun w : BoxDriver ρ => Real.sqrt 2 • w) :=
    (continuous_id.const_smul (Real.sqrt 2)).measurable
  rw [← map_restrictWiener (boxEmbedding hL), Measure.map_map hs hm]
  rfl

/-- Under the initial Gibbs law and an independent driver, the torus path
has the Gibbs law at every time. -/
public theorem torusPath_product_law (m g : ℝ) (hg : 0 < g) (t : ℝ≥0) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    let W := Wiener.wienerMeasure (TorusSite L)
    (μ.prod W).map (fun p => torusPath m g hg.le t p.1 p.2) = μ := by
  let Ψ := torusPot L m g
  let μ := HelfferSjostrand.gibbs Ψ
  let W := Wiener.wienerMeasure (TorusSite L)
  let κ := gradientBrownianKernel Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) t
  have hZ := integrable_exp_neg_torusPot (L := L) m g hg
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let : IsMarkovKernel κ := gradientBrownianKernel_isMarkov _ _ _ _ _
  have hinv : κ ∘ₘ μ = μ :=
    (semigroupBrownian_invariant Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) hZ t).def
  let X (p : TorusE L × Wiener.WienerPath (TorusSite L)) := torusPath m g hg.le t p.1 p.2
  have hX : Measurable X := (continuous_torusPath m g hg.le t).measurable
  change (μ.prod W).map X = μ
  refine (show (μ.prod W).map X = κ ∘ₘ μ from ?_).trans hinv
  ext A hA
  rw [Measure.map_apply hX hA, Measure.prod_apply (hX hA)]
  change _ = (μ.bind κ) A
  rw [Measure.bind_apply hA κ.measurable.aemeasurable]
  have hκ (a : TorusE L) : κ a = W.map (torusPath m g hg.le t a) :=
    gradientBrownianKernel_apply Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) t a
  apply lintegral_congr
  intro a
  have ha : Measurable (torusPath m g hg.le t a) :=
    ((continuous_torusPath m g hg.le t).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [hκ a, Measure.map_apply ha hA]
  rfl

private theorem continuous_coupledBoxDriver (hL : 2 * ρ < L) :
    Continuous (coupledBoxDriver hL) := by
  have hc : Continuous (restrictWiener (boxEmbedding hL)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    exact (PiLp.continuous_apply 2 _ (boxEmbedding hL j)).comp continuous_eval
  exact hc.const_smul (Real.sqrt 2)

omit [NeZero L] in
private theorem continuous_coupledBox_initial : Continuous (coupledBoxInitial (L := L) (ρ := ρ)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => PiLp.continuous_apply 2 _ (toTorusSite L j.1))

private theorem measurable_coupledBox_spin (hL : 2 * ρ < L) (mb g : ℝ) (hg : 0 ≤ g)
    (s : ℝ) (x : Site) :
    Measurable (fun p : TorusE L × Wiener.WienerPath (TorusSite L) =>
      boxFlow ρ mb g hg (coupledBoxInitial p.1) (coupledBoxDriver hL p.2) s x) := by
  by_cases hx : x ∈ box ρ
  · have hc := continuous_gradientDiffusionPath_eval (boxPotential (S := box ρ) mb g)
      (contDiff_boxPotential mb g) (-mb) (boxPotential_hess mb g hg) s.toNNReal
    simp only [boxFlow, boxExtend, dite_eq_left hx]
    exact ((PiLp.continuous_apply 2 _ ⟨x, hx⟩).comp (hc.comp
      ((continuous_coupledBox_initial (L := L) (ρ := ρ) |>.comp continuous_fst).prodMk
        ((continuous_coupledBoxDriver hL).comp continuous_snd)))).measurable
  · simp only [boxFlow, boxExtend, dite_eq_right hx]
    exact measurable_const

/-- The expected difference of the two onsite potentials on the inner box,
with only an initial torus moment bound as input. -/
public theorem coupled_potential_L1 (hwalk : WalkBounds.Stmt) (hL : 2 * ρ < L)
    {r : ℕ} (hr : r ≤ ρ) {x : Site} (hx : x ∈ box r) (mb m g : ℝ) (hg : 0 < g)
    {T t : ℝ} (ht : t ∈ Icc 0 T) {B : ℝ≥0∞}
    (hB : ∀ y : TorusSite L, eLpNorm (fun a : TorusE L => a y) 2
      (HelfferSjostrand.gibbs (torusPot L m g)) ≤ B) :
    let P := (HelfferSjostrand.gibbs (torusPot L m g)).prod (Wiener.wienerMeasure (TorusSite L))
    let u (p : TorusE L × Wiener.WienerPath (TorusSite L)) :=
      boxFlow ρ mb g hg.le (coupledBoxInitial p.1) (coupledBoxDriver hL p.2) t x
    let v (p : TorusE L × Wiener.WienerPath (TorusSite L)) :=
      periodicTorusPath m g hg.le p.1 p.2 t x
    let d := ENNReal.ofReal (Real.exp ((|mb| + 16) * T)) * (box ρ).card * ENNReal.ofReal T *
        ((ENNReal.ofReal |mb - m| + 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (ρ - r))) * B)
    eLpNorm (fun p => mb + 3 * g * u p ^ 2 - (m + 3 * g * v p ^ 2)) 1 P ≤
      ENNReal.ofReal |mb - m| + ENNReal.ofReal (3 * g) * (d * (d + 2 * B)) := by
  dsimp only
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let P := μ.prod W
  let Ω := TorusE L × Wiener.WienerPath (TorusSite L)
  let u (s : ℝ) (p : Ω) := boxFlow ρ mb g hg.le (coupledBoxInitial p.1) (coupledBoxDriver hL p.2) s
  let v (s : ℝ) (p : Ω) := periodicTorusPath m g hg.le p.1 p.2 s
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod W))
  have hu (s : ℝ) (y : Site) : Measurable (fun p => u s p y) :=
    measurable_coupledBox_spin hL mb g hg.le s y
  have hm (s : ℝ) : Measurable (fun p : Ω => torusPath m g hg.le s.toNNReal p.1 p.2) :=
    (continuous_torusPath m g hg.le s.toNNReal).measurable
  have hv (s : ℝ) (y : Site) : Measurable (fun p => v s p y) :=
    (PiLp.continuous_apply 2 _ (toTorusSite L y)).measurable.comp (hm s)
  have hnorm (s : ℝ) (y : Site) : eLpNorm (fun p => v s p y) 2 P ≤ B := by
    have hmap := torusPath_product_law (L := L) m g hg s.toNNReal
    have hy := hB (toTorusSite L y)
    dsimp only at hmap
    rw [← hmap, eLpNorm_map_measure (PiLp.continuous_apply 2 _ _).measurable.aestronglyMeasurable
      (hm s).aemeasurable] at hy
    exact hy
  have hd := box_torus_spin_comparison (P := P) hwalk hr hx hg.le u v ht
    (fun s _ y => (hu s y).aemeasurable) (fun s _ y => (hv s y).aemeasurable)
    (fun p y => ⟨continuous_boxFlow ρ mb g hg.le _ _ y, continuous_periodicTorusPath_time m g hg.le _ _ y⟩)
    (fun s p y hy => by simp only [u, boxFlow, boxExtend, dite_eq_right hy])
    (fun p y hy => coupled_initial_eq hL mb m g hg.le p.1 p.2 hy)
    (fun p y hy s hs => coupled_noise_eq hL mb m g hg.le p.1 p.2 hy hs)
    (fun s _ y => hnorm s y)
  exact potential_difference_L1 (hu t x).aemeasurable (hv t x).aemeasurable hg.le (hnorm t x) hd

end Phi44.Proofs.LocalApprox
