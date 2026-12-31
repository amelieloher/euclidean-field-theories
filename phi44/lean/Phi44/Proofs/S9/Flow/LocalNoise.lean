module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Defs.Fnd.Defs
public import Phi44.Proofs.S9.Flow.LocalFourier
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Tactic.FunProp

/-!
# Local Gaussian noise limits in the level law

The characteristic function of a local test depends on finitely many
covariance entries. For the block noise these entries are Kronecker
deltas, and for the first observation they are nearest-neighbour
entries of the smoothing matrix.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem residue_eq {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) (x y : Site) :
    ∀ᶠ n in atTop, refZ4Reduce (N n) x = refZ4Reduce (N n) y ↔ x = y := by
  filter_upwards [refZ4_eventually_coord x hN, refZ4_eventually_coord y hN] with n hx hy
  exact ⟨fun h => by rw [← refZ4_torusLift_reduce x hx, ← refZ4_torusLift_reduce y hy, h],
    fun h => congrArg (refZ4Reduce (N n)) h⟩

private theorem residue_add (N : ℕ) (x y : Site) :
    refZ4Reduce N (x + y) = refZ4Reduce N x + refZ4Reduce N y :=
  funext fun _ => Int.cast_add _ _

private theorem residue_sub (N : ℕ) (x y : Site) :
    refZ4Reduce N (x - y) = refZ4Reduce N x - refZ4Reduce N y :=
  funext fun _ => Int.cast_sub _ _

private theorem residue_unit (N : ℕ) (k : Fin 4) :
    refZ4Reduce N (Pi.single k 1) = unitSite k := by
  funext i
  by_cases h : i = k
  · subst i
    simp [refZ4Reduce, unitSite, Pi.single]
  · simp [refZ4Reduce, unitSite, Pi.single, h]

private theorem noise_fourier {N : ℕ} [NeZero N] {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hD : D.PosSemidef) (s : Finset Site) (a : Site → ℝ) :
    (∫ z, criticalFlow_fourierTest s a (periodize N z) ∂(multivariateGaussian 0 D).map ofLp) =
      Complex.exp (-(↑(∑ i ∈ s, ∑ j ∈ s,
        a i * D (refZ4Reduce N i) (refZ4Reduce N j) * a j) : ℂ) / 2) := by
  classical
  let A (k : TorusSite N) := ∑ i ∈ s, if refZ4Reduce N i = k then a i else 0
  let v : EuclideanSpace ℝ (TorusSite N) := toLp 2 A
  have hsum (f : TorusSite N → ℝ) :
      ∑ k, A k * f k = ∑ i ∈ s, a i * f (refZ4Reduce N i) := by
    simp only [A, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hsum' (f : TorusSite N → ℝ) :
      ∑ k, f k * A k = ∑ i ∈ s, f (refZ4Reduce N i) * a i := by
    simpa only [mul_comm] using hsum f
  have hQ : v ⬝ᵥ D *ᵥ v = ∑ i ∈ s, ∑ j ∈ s,
      a i * D (refZ4Reduce N i) (refZ4Reduce N j) * a j := by
    change (∑ k, A k * (∑ l, D k l * A l)) = _
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hsum', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hm : Continuous (periodize N) := continuous_pi fun _ => continuous_apply _
  have hmc : Continuous (fun z : TorusField N => criticalFlow_fourierTest s a (periodize N z)) :=
    (criticalFlow_fourierTest_continuous s a).comp hm
  rw [integral_map (by fun_prop) hmc.aestronglyMeasurable]
  have he (z : EuclideanSpace ℝ (TorusSite N)) :
      ∑ i ∈ s, a i * periodize N (ofLp z) i = inner ℝ z v := by
    rw [PiLp.inner_apply]
    change (∑ i ∈ s, a i * z (refZ4Reduce N i)) = ∑ k, A k * z k
    rw [hsum]
  simp_rw [criticalFlow_fourierTest, he]
  rw [← charFun_apply, charFun_multivariateGaussian hD, hQ, inner_zero_right]
  simp [neg_div]

private theorem noise_fourier_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (D : ∀ n, Matrix (TorusSite (N n)) (TorusSite (N n)) ℝ) (hD : ∀ n, (D n).PosSemidef)
    (hlim : ∀ i j : Site, ∃ l : ℝ, Tendsto (fun n =>
      D n (refZ4Reduce (N n) i) (refZ4Reduce (N n) j)) atTop (𝓝 l))
    (s : Finset Site) (a : Site → ℝ) :
    ∃ l : ℂ, Tendsto (fun n => ∫ z, criticalFlow_fourierTest s a (periodize (N n) z)
      ∂(multivariateGaussian 0 (D n)).map ofLp) atTop (𝓝 l) := by
  choose L hL using hlim
  have h := tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ =>
    ((hL i j).const_mul (a i)).mul_const (a j)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp h).neg).div_const 2)
  exact ⟨_, he.congr fun n => (noise_fourier (hD n) s a).symm⟩

/-- At fixed sites, the Fourier tests of the periodic block noise converge. -/
public theorem criticalFlow_stdNoise_local {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) (s : Finset Site) (a : Site → ℝ) :
    ∃ l : ℂ, Tendsto (fun n => ∫ z, criticalFlow_fourierTest s a (periodize (N n) z)
      ∂stdGaussianField (TorusSite (N n))) atTop (𝓝 l) := by
  classical
  have hlim (i j : Site) : ∃ l : ℝ, Tendsto (fun n =>
      (1 : Matrix (TorusSite (N n)) (TorusSite (N n)) ℝ)
        (refZ4Reduce (N n) i) (refZ4Reduce (N n) j)) atTop (𝓝 l) := by
    refine ⟨if i = j then 1 else 0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [residue_eq hN i j] with n hn
    rw [Matrix.one_apply, if_congr hn rfl rfl]
  obtain ⟨l, hl⟩ := noise_fourier_limit (N := N) (fun _ => 1) (fun _ => Matrix.PosSemidef.one) hlim s a
  refine ⟨l, hl.congr fun n => ?_⟩
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (ofLp ∘ toLp 2 : TorusField (N n) → TorusField (N n)) = id from rfl,
    Measure.map_id, stdGaussianField]

/-- At fixed sites, the Fourier tests of the first observation noise converge. -/
public theorem criticalFlow_firstNoise_local {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) (s : Finset Site) (a : Site → ℝ) :
    ∃ l : ℂ, Tendsto (fun n => ∫ z, criticalFlow_fourierTest s a (periodize (N n) z)
      ∂noiseLaw (N n)) atTop (𝓝 l) := by
  classical
  let D (n : ℕ) : Matrix (TorusSite (N n)) (TorusSite (N n)) ℝ := (64 : ℝ)⁻¹ • smoothing (N n)
  have hD (n : ℕ) : (D n).PosSemidef :=
    (referenceMatricesPosDef (N n)).1.posSemidef.smul (by norm_num)
  apply noise_fourier_limit D hD _ s a
  intro i j
  let l := (64 : ℝ)⁻¹ * ((if i = j then 1 else 0) + (64 : ℝ)⁻¹ *
    ((∑ k : Fin 4, ((if j = i + Pi.single k 1 then 1 else 0) +
      (if j = i - Pi.single k 1 then 1 else 0))) - (if j = i then 8 else 0)))
  refine ⟨l, tendsto_const_nhds.congr' ?_⟩
  have hp : ∀ᶠ n in atTop, ∀ k : Fin 4,
      (refZ4Reduce (N n) j = refZ4Reduce (N n) (i + Pi.single k 1) ↔ j = i + Pi.single k 1) ∧
      (refZ4Reduce (N n) j = refZ4Reduce (N n) (i - Pi.single k 1) ↔ j = i - Pi.single k 1) := by
    rw [eventually_all]
    exact fun k => (residue_eq hN j _).and (residue_eq hN j _)
  filter_upwards [residue_eq hN i j, residue_eq hN j i, hp] with n hij hji hk
  have hplus (k : Fin 4) :
      refZ4Reduce (N n) j = refZ4Reduce (N n) i + unitSite k ↔ j = i + Pi.single k 1 := by
    simpa only [residue_add, residue_unit] using (hk k).1
  have hminus (k : Fin 4) :
      refZ4Reduce (N n) j = refZ4Reduce (N n) i - unitSite k ↔ j = i - Pi.single k 1 := by
    simpa only [residue_sub, residue_unit] using (hk k).2
  simp only [D, smoothing, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul, laplacian, Matrix.of_apply, hij, hji, hplus, hminus, l]

end Phi44.Proofs
