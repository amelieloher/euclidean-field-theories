module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.Gibbs
public import Phi44.Proofs.S9.Flow.LocalFourier
import Phi44.Proofs.S9.Flow.LocalNoise
import Phi44.Proofs.S9.Flow.LocalStencils
import Mathlib.Tactic.FunProp

/-!
# Local Fourier convergence of the tuned level laws

The initial smoothing and each centered block average pull a finite
test back to a test of finitely many preceding spins. The independent
Gaussian factors converge, so the spin limit propagates up the chain
at each fixed level (paper line 2940).
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem smooth_phase (s : Finset Site) (a : Site → ℝ) :
    ∃ (t : Finset Site) (F : (t → ℝ) → ℝ), Continuous F ∧ ∀ φ : Field,
      F (restrictTo t φ) = ∑ i ∈ s, a i * criticalFlow_smoothStencil φ i := by
  classical
  let t := s ∪ s.biUnion fun i => (Finset.univ.image fun k : Fin 4 => i + Pi.single k 1) ∪
    (Finset.univ.image fun k : Fin 4 => i - Pi.single k 1)
  let fill (z : t → ℝ) (i : Site) := if hi : i ∈ t then z ⟨i, hi⟩ else 0
  let F (z : t → ℝ) := ∑ i ∈ s, a i * criticalFlow_smoothStencil (fill z) i
  have hc (i : Site) : Continuous (fun z : t → ℝ => fill z i) := by
    by_cases hi : i ∈ t
    · simpa only [fill, dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : t) :
        Continuous fun z : t → ℝ => z ⟨i, hi⟩)
    · simpa only [fill, dite_eq_right hi] using (continuous_const : Continuous fun _ : t → ℝ => (0 : ℝ))
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((hc i).add (continuous_const.mul
      (continuous_finsetSum _ fun k _ => ((hc (i + Pi.single k 1)).add (hc (i - Pi.single k 1))).sub
        (continuous_const.mul (hc i)))))
  refine ⟨t, F, hF, fun φ => Finset.sum_congr rfl fun i hi => ?_⟩
  have ht (x : Site) (hx : x ∈ t) : fill (restrictTo t φ) x = φ x := by
    rw [show fill (restrictTo t φ) x = restrictTo t φ ⟨x, hx⟩ from dite_eq_left hx]
    rfl
  have hi' : i ∈ t := Finset.mem_union_left _ hi
  have hp (k : Fin 4) : i + Pi.single k 1 ∈ t := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hm (k : Fin 4) : i - Pi.single k 1 ∈ t := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  simp only [criticalFlow_smoothStencil, ht _ hi', ht _ (hp _), ht _ (hm _)]

private theorem periodize_continuous (N : ℕ) [NeZero N] : Continuous (periodize N) :=
  continuous_pi fun _ => continuous_apply _

private theorem torus_fourier_sum {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    (μ : Measure X) (ν : Measure (TorusField N)) [SFinite μ] [SFinite ν]
    {L : X → TorusField N} (hL : Measurable L) (s : Finset Site) (a : Site → ℝ) :
    (∫ z, criticalFlow_fourierTest s a (periodize N z)
      ∂((μ.prod ν).map fun p => L p.1 + p.2)) =
      (∫ x, criticalFlow_fourierTest s a (periodize N (L x)) ∂μ) *
        ∫ y, criticalFlow_fourierTest s a (periodize N y) ∂ν := by
  let T (p : X × TorusField N) := L p.1 + p.2
  have hT : Measurable T := (hL.comp measurable_fst).add measurable_snd
  have hP := (periodize_continuous N).measurable
  calc
    _ = ∫ z, criticalFlow_fourierTest s a z ∂(((μ.prod ν).map T).map (periodize N)) :=
      (integral_map hP.aemeasurable (criticalFlow_fourierTest_continuous s a).aestronglyMeasurable).symm
    _ = _ := by
      rw [Measure.map_map hP hT]
      exact criticalFlow_fourierTest_independent μ ν (hP.comp hL) hP s a

private theorem side_tendsto {b Q : ℕ} [NeZero b] [NeZero Q] (hb : 1 < b) (m : ℕ) :
    Tendsto (fun M => levelSide Q b M m) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_sub_atTop_nat m)
  refine tendsto_atTop_mono (fun n => ?_) h
  change b ^ (n - m) ≤ Q * b ^ (n - m)
  exact Nat.le_mul_of_pos_left _ (NeZero.pos Q)

/-- Along the tuned spin limit, each level has convergent
finite-coordinate Fourier expectations. -/
public theorem criticalFlow_levelFourier_limit {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 1 < b) (ho : Odd b) (hChain : LevelLawChain.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℕ → ℝ) {ρ : Measure Field}
    (hSpin : ConvergesLocallyWithMoments
      (fun M => torusLaw (levelSide Q b M 0) (spinLaw b Q M (lam M) g)) ρ) (m : ℕ)
    (s : Finset Site) (a : Site → ℝ) :
    ∃ l : ℂ, Tendsto (fun M => ∫ z,
      criticalFlow_fourierTest s a (periodize (levelSide Q b M m) z)
        ∂levelLaw b Q M (lam M) g m) atTop (𝓝 l) := by
  induction m generalizing s a with
  | zero =>
    let N (M : ℕ) := levelSide Q b M 0
    obtain ⟨t, F, hF, hFφ⟩ := smooth_phase s a
    have ht := criticalFlow_localPhase_limit hSpin t hF
    have hSpin' (M : ℕ) :
        (∫ φ, Complex.exp ((F (restrictTo t φ) : ℂ) * Complex.I)
          ∂torusLaw (N M) (spinLaw b Q M (lam M) g)) =
        ∫ z, criticalFlow_fourierTest s a (periodize (N M) (smoothing (N M) *ᵥ z))
          ∂spinLaw b Q M (lam M) g := by
      have hR : Continuous (restrictTo t) := continuous_pi fun _ => continuous_apply _
      have hG : Continuous (fun φ => Complex.exp ((F (restrictTo t φ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hF.comp hR)).mul continuous_const)
      rw [torusLaw, integral_map (periodize_continuous (N M)).measurable.aemeasurable hG.aestronglyMeasurable]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [criticalFlow_fourierTest, criticalFlow_periodize_smooth, hFφ]
    obtain ⟨k, hk⟩ := criticalFlow_firstNoise_local (side_tendsto (Q := Q) hb 0) s a
    refine ⟨_, ((ht.congr hSpin').mul hk).congr fun M => ?_⟩
    have hd := hChain b Q M (lam M) g hg
    rw [hd.2.2.2.1, firstObservationLaw_levelSide b Q M (lam M) g hd.1]
    have hL : Measurable (fun z => smoothing (N M) *ᵥ z) := by fun_prop
    have : IsProbabilityMeasure (spinLaw b Q M (lam M) g) :=
      isProbabilityMeasure_tilted hd.1.1
    have : IsProbabilityMeasure (noiseLaw (N M)) := by unfold noiseLaw; infer_instance
    exact (torus_fourier_sum (spinLaw b Q M (lam M) g) (noiseLaw (N M)) hL s a).symm
  | succ m ih =>
    let N (M : ℕ) := levelSide Q b M (m + 1)
    obtain ⟨t, d, hTest⟩ := criticalFlow_blockStencil_test b s a
    obtain ⟨l, hl⟩ := ih t d
    obtain ⟨k, hk⟩ := criticalFlow_stdNoise_local (side_tendsto (Q := Q) hb (m + 1)) s a
    refine ⟨_, (hl.mul hk).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (m + 1)] with M hM
    let e := (levelSide_succ Q b M m hM).symm
    let γ := levelLaw b Q M (lam M) g m
    let cast (φ : TorusField (levelSide Q b M m)) := φ ∘ siteCast e
    have hcast : Measurable cast := Measurable.of_eval fun _ => measurable_pi_apply _
    have : IsProbabilityMeasure γ :=
      ((hChain b Q M (lam M) g hg).2.1.1 m (by omega)).isProbabilityMeasure
    have hL : Measurable (fun z => blockAvg b (N M) *ᵥ z) := by fun_prop
    rw [(hChain b Q M (lam M) g hg).2.2.2.2 m hM,
      torus_fourier_sum (γ.map cast) (stdGaussianField (TorusSite (N M))) hL]
    have hPost : Continuous (fun x : TorusField (b * N M) =>
        criticalFlow_fourierTest s a (periodize (N M) (blockAvg b (N M) *ᵥ x))) :=
      (criticalFlow_fourierTest_continuous s a).comp
        ((periodize_continuous (N M)).comp (by fun_prop))
    rw [integral_map hcast.aemeasurable hPost.aestronglyMeasurable]
    congr 1
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    change criticalFlow_fourierTest t d (periodize _ z) =
      criticalFlow_fourierTest s a (periodize _ (blockAvg b (N M) *ᵥ (z ∘ siteCast e)))
    simp only [criticalFlow_fourierTest, criticalFlow_periodize_block ho, hTest]

end Phi44.Proofs
