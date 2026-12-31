module

public import SigmaModel.Defs.Spin.Chart
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Lift.FlatKinetic.Jets

/-!
# The unscaled sphere graph for `SpinAuxPotentialBound.Stmt`
L3293–L3295 and L3322–L3326. The smooth remainder is differentiated in the
sphere graph before composing with the global clipping map.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore

noncomputable section

/-- Ambient graph expression on a pair of an axis and an unprojected input. -/
def ambientGraph {n : ℕ} (p : Amb n × Amb n) : Amb n :=
  let v := Bg.spinProj p.1 p.2
  Real.sqrt (1 - ‖v‖ ^ 2) • p.1 + v

private theorem graph_profile (n k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (e : Sph n) (u : Amb n), ‖u‖ ≤ 1 / 2 → JetAt k ambientGraph (e, u) C := by
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) (1 / 2)
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hs (p : Amb n × Amb n) (hp : p ∈ S) : ContDiffAt ℝ k ambientGraph p := by
    let e : Sph n := ⟨p.1, hp.1⟩
    have hu : ‖p.2‖ ≤ 1 / 2 := by simpa using hp.2
    have hproj : ‖Bg.spinProj p.1 p.2‖ ≤ ‖p.2‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖Bg.spinProj p.1 p.2‖ ^ 2 = ‖p.2‖ ^ 2 -
          Bg.ZonalWeighted.height e p.2 ^ 2 from Bg.ZonalWeighted.norm_sq_proj e p.2]
      exact sub_le_self _ (sq_nonneg _)
    have hpos : 1 - ‖Bg.spinProj p.1 p.2‖ ^ 2 ≠ 0 := by
      have h := hproj.trans hu
      nlinarith [norm_nonneg (Bg.spinProj p.1 p.2)]
    have hj : ContDiffAt ℝ k (fun p : Amb n × Amb n => Bg.spinProj p.1 p.2) p :=
      contDiffAt_snd.sub ((contDiffAt_fst.inner ℝ contDiffAt_snd).smul contDiffAt_fst)
    have hn : ContDiffAt ℝ k (fun p : Amb n × Amb n => ‖Bg.spinProj p.1 p.2‖ ^ 2) p := by
      simpa only [← real_inner_self_eq_norm_sq] using hj.inner ℝ hj
    exact (((contDiffAt_const.sub hn).sqrt hpos).smul contDiffAt_fst).add hj
  obtain ⟨C, hC, h⟩ := JetAt.compact hS hs
  exact ⟨C, hC, fun e u hu => h (e, u) ⟨e.property, by simpa using hu⟩⟩

/-- Total sphere-valued graph readout. -/
def graphSpin {n : ℕ} (e : Sph n) (u : Amb n) : Sph n :=
  open Classical in
  if h : ambientGraph ((e : Amb n), u) ∈ Metric.sphere (0 : Amb n) 1 then
    ⟨_, h⟩
  else e

theorem graphSpin_coe {n : ℕ} (e : Sph n) (u : Amb n) (hu : ‖u‖ ≤ 1) :
    (graphSpin e u : Amb n) = ambientGraph ((e : Amb n), u) := by
  have hproj : ‖Bg.spinProj (e : Amb n) u‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Bg.ZonalWeighted.norm_sq_proj]
    exact sub_le_self _ (sq_nonneg _)
  have hs : ambientGraph ((e : Amb n), u) ∈ Metric.sphere (0 : Amb n) 1 :=
    mem_sphere_zero_iff_norm.mpr
      (Bg.ZonalWeighted.graph_norm e (Bg.ZonalWeighted.height_proj e u) (hproj.trans hu))
  rw [graphSpin, dite_eq_left hs]

/-- Each differentiation before clipping gains one factor of the physical scale. -/
theorem graphSpin_jet (n k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : E →L[ℝ] Amb n) (e : Sph n) (p : E) (t : ℝ), ‖L‖ ≤ 1 → 0 ≤ t →
      ‖t • L p‖ < 1 / 2 →
      let f := fun q => (graphSpin e (t • L q) : Amb n)
      ContDiffAt ℝ k f p ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f p‖ ≤ C * t ^ j := by
  obtain ⟨C, hC, h⟩ := graph_profile n k
  refine ⟨C, hC, ?_⟩
  intro E _ _ L e p t hL ht hp f
  let A : E →L[ℝ] (Amb n × Amb n) := (0 : E →L[ℝ] Amb n).prod (t • L)
  let a : Amb n × Amb n := (e, 0)
  have hA : ‖A‖ ≤ t := by
    apply opNorm_le_bound _ ht fun q => ?_
    change max ‖(0 : Amb n)‖ ‖t • L q‖ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ((L.le_opNorm q).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)) ht
  have ha (q : E) : a + A q = ((e : Amb n), t • L q) := by
    simp [a, A]
  have hJ : JetAt k ambientGraph (a + A p) C := by rw [ha]; exact h e _ hp.le
  have he : f =ᶠ[𝓝 p] fun q => ambientGraph (a + A q) := by
    have hc : ContinuousAt (fun q : E => ‖t • L q‖) p :=
      ((L.continuous.const_smul t).norm).continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const (hp.trans (by norm_num : 1 / 2 < (1 : ℝ)))]
      with q hq
    rw [ha]
    exact graphSpin_coe e _ hq.le
  have hd : ContDiffAt ℝ k (fun q : E => a + A q) p := contDiffAt_const.add A.contDiff.contDiffAt
  have hs : ContDiffAt ℝ k (fun q => ambientGraph (a + A q)) p :=
    ContDiffAt.comp p (g := @ambientGraph n) (f := fun q => a + A q) hJ.smooth hd
  refine ⟨hs.congr_of_eventuallyEq he, fun j hj => ?_⟩
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (LiftFlatProof.norm_jet_affine A a p j (hJ.smooth.of_le (by exact_mod_cast hj))).trans
    (mul_le_mul (hJ.norm_le j hj) (pow_le_pow_left₀ (norm_nonneg _) hA _) (by positivity)
      (zero_le_one.trans hC))

/-- For a tangent vector the ambient graph uses the vector itself. -/
theorem graphSpin_tangent {n : ℕ} (e : Sph n) (u : Amb n) {t : ℝ}
    (hu : inner ℝ (e : Amb n) u = 0) (ht : ‖t • u‖ ≤ 1) :
    (graphSpin e (t • u) : Amb n) =
      Real.sqrt (1 - t ^ 2 * ‖u‖ ^ 2) • (e : Amb n) + t • u := by
  rw [graphSpin_coe e _ ht]
  simp [ambientGraph, Bg.spinProj, real_inner_smul_right, hu, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

end

end SigmaModel.SpinAuxPotential
