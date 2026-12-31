module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.NoiseCoupling.DensityKernel
public import SigmaModel.Proofs.Tilt.NoiseCoupling.KernelMap
public import SigmaModel.Proofs.Tilt.NoiseCoupling.NoiseLaw
public import SigmaModel.Proofs.Tilt.NoiseCoupling.Rotation

/-!
# TiltNoiseCoupling (P2:L5594–5603, L5668–5671)
Sample the first observation field and rotate each block's observation to the second mean.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel

namespace TiltNoiseCoupling

noncomputable section

private def meanDirection {n : ℕ} (e : Sph n) (w : Amb n) : Sph n :=
  if h : w ≠ 0 then unitSpin w h else e

private theorem measurable_meanDirection {n : ℕ} (e : Sph n) :
    Measurable (meanDirection e) := by
  classical
  let S := ({0} : Set (Amb n))ᶜ
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have h : Measurable (fun w : S => unitSpin w.val w.2) :=
    (measurable_subtype_coe.norm.inv.smul measurable_subtype_coe).subtype_mk
  exact h.dite (measurable_const (a := e)) hS

private theorem meanDirection_coe {n : ℕ} (e : Sph n) {w : Amb n} (hw : w ≠ 0) :
    (meanDirection e w : Amb n) = hat w := by
  rw [meanDirection, dite_eq_left hw]
  rfl

private theorem measurable_mean {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (y : g.Y) :
    Measurable (fun v : Config g.X n => g.mean φ v y) := by
  unfold Grid.mean
  refine Finset.measurable_sum _ fun x _ => ?_
  have hx : Measurable (fun v : Config g.X n => (v x : Amb n)) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  exact (measurable_const (a := g.Q φ y x)).smul hx

private theorem graph_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableEq B] (μ : Measure A) {r : A → B} (hr : Measurable r) :
    let f := fun x => (x, r x)
    ((μ.map f).map Prod.fst = μ) ∧
    ((μ.map f).map Prod.snd = μ.map r) ∧
    ∀ᵐ z ∂μ.map f, r z.1 = z.2 := by
  have hf : Measurable (fun x => (x, r x)) := measurable_id.prodMk hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · exact Measure.map_map measurable_snd hf
  · have hgraph : MeasurableSet {z : A × B | r z.1 = z.2} :=
      measurableSet_eq_fun (hr.comp measurable_fst) measurable_snd
    exact (ae_map_iff hf.aemeasurable hgraph).2 (ae_of_all _ fun _ => rfl)

end

end TiltNoiseCoupling

open TiltNoiseCoupling in
theorem TiltNoiseCoupling.proof : TiltNoiseCoupling.Stmt := by
  intro n hn φ _ t ht g _ b hb
  let hn0 : 0 < n := by omega
  let μ := productUnif g.Y n
  let _ := isProbabilityMeasure_sphUnif hn0
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let A := Config g.X n × Config g.X n
  let W := Config g.Y n
  let f (z : A × W) := CalRestrictedCoupling.noiseDensity g φ t b (z.1.1, z.2)
  have hproj : Measurable (fun z : A × W => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f :=
    (CalRestrictedCoupling.measurable_noiseDensity (n := n) (g := g) φ t b).comp hproj
  obtain ⟨K, hK, hKlaw⟩ := exists_normalized_density_kernel μ hf
  let e : Sph n := ⟨EuclideanSpace.single ⟨0, hn0⟩ 1, by simp⟩
  let u (v : Config g.X n) (y : g.Y) := meanDirection e (g.mean φ v y)
  have hu (y : g.Y) : Measurable (fun v => u v y) :=
    (measurable_meanDirection e).comp (measurable_mean φ y)
  obtain ⟨R, hRm, hR⟩ := exists_pole_isometry n
  let S (a : A) (y : g.Y) := R (u a.1 y) (u a.2 y)
  have hrot : Measurable (fun z : A × W => siteRot (S z.1) z.2) := by
    refine Measurable.of_eval fun y => ?_
    exact hRm.comp ((((hu y).comp (measurable_fst.comp measurable_fst)).prodMk
      ((hu y).comp (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_pi_apply y).comp measurable_snd))
  obtain ⟨N, hN, hNlaw⟩ := exists_parameter_map_kernel K (measurable_snd.prodMk hrot)
  refine ⟨N, hN, fun v v' h => ?_⟩
  have hv (y : g.Y) : g.mean φ v y ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) (h y).1))
  have hv' (y : g.Y) : g.mean φ v' y ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) (h y).2))
  have hleft : K (v, v') = g.noiseLaw φ t b v := by
    rw [noiseLaw_eq_density]
    obtain ⟨h0, htop⟩ := noise_mass hn0 φ ht hb.le v hv
    exact hKlaw (v, v') h0 htop
  rw [hNlaw (v, v'), hleft]
  have hmap := graph_map (g.noiseLaw φ t b v) (hrot.comp (measurable_prodMk_left (x := (v, v'))))
  refine ⟨⟨hmap.1, hmap.2.1.trans ?_⟩, ?_⟩
  · refine map_noiseLaw φ t b (S (v, v')) fun y => ?_
    rw [← meanDirection_coe e (hv y), ← meanDirection_coe e (hv' y)]
    exact (hR (u v y) (u v' y)).1
  · filter_upwards [hmap.2.2] with z hz y
    have hRy := hR (u v y) (u v' y)
    refine ⟨u v y, u v' y, (S (v, v') y).toContinuousLinearMap,
      meanDirection_coe e (hv y), meanDirection_coe e (hv' y),
      (S (v, v') y).norm_map, hRy.1, hRy.2.1, hRy.2.2.1, ?_⟩
    exact congrArg (fun w : W => (w y : Amb n)) hz

end SigmaModel

