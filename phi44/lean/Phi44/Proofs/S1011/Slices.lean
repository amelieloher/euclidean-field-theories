module

public import Phi44.Statements.S1011.PoissonSlices
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S1011.FreeState
import Phi44.Proofs.S1011.Slices.Critical
import Phi44.Proofs.S1011.Slices.SiteReflection
import Phi44.Proofs.S1011.Slices.SliceFourier
import Phi44.Proofs.S1011.Slices.SlicePeriod
import Phi44.Proofs.S1011.Slices.Hankel
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FinCases

/-!
# Lemma 10.2: Poisson slices

Site and bond reflection positivity give the unshifted and shifted
Hankel forms. The moment representation and the Poisson formula then
hold for almost every transverse frequency (paper, lines 3135–3170).
-/

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Phi44.Proofs

open Poisson
open Poisson.SliceReflection

private theorem reflected_separation (r : SliceReflection) (x y : Site) :
    siteReflection 0 (match r with | .diagonalSite => 1 | _ => 0) (r.reflect y - x) =
      -(r.reflect x - y) := by
  funext i
  cases r <;> fin_cases i <;>
    simp [SliceReflection.reflect, siteReflection, Poisson.axisBond, Pi.sub_apply, Pi.neg_apply,
      Equiv.swap_apply_of_ne_of_ne] <;> omega

private theorem covariance_reflected_symmetric {g : ℝ} (hf : CriticalFieldDefined g)
    (ht : IsTranslationInvariant (criticalLaw g)) (r : SliceReflection) (x y : Site) :
    twoPoint g (r.reflect y - x) = twoPoint g (r.reflect x - y) := by
  rw [← twoPoint_site_reflect hf 0 (match r with | .diagonalSite => 1 | _ => 0)
    (r.reflect y - x), reflected_separation, twoPoint_neg ht]

private theorem layer_covariance_nonneg {g : ℝ} (hg : 0 < g) (hf : CriticalFieldDefined g)
    (ht : IsTranslationInvariant (criticalLaw g)) (D : TunedSetup)
    (hb : 3 ≤ D.b) (hD : IsDepthRatio D.b D.θ D.Q) (mass : ℕ → ℝ)
    (hm : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g))
    (hrp : TorusBondReflectionPositive.Stmt) (r : SliceReflection) (M : ℕ)
    (a : (Fin 3 → ℤ) →₀ ℂ) (v : Fin M × a.support → ℝ) :
    0 ≤ ∑ j, ∑ k, (v j * v k) *
      twoPoint g (r.reflect (r.layerSite (k.1 : ℕ) k.2) - r.layerSite (j.1 : ℕ) j.2) := by
  let x (k : Fin M × a.support) := r.layerSite (k.1 : ℕ) k.2
  change 0 ≤ ∑ j, ∑ k, (v j * v k) * twoPoint g (r.reflect (x k) - x j)
  have he (j k : Fin M × a.support) :
      twoPoint g (r.reflect (x k) - x j) = twoPoint g (x j - r.reflect (x k)) := by
    rw [← twoPoint_neg ht (x j - r.reflect (x k)), neg_sub]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (v _) (v _)]
  cases r
  · exact site_covariance_nonneg hf ht 0 0 x v (by
      intro k
      simp [x, layerSite, siteLayer])
  · exact bond_covariance_nonneg hg D hD.2.2.1 hb mass hm hrp ht x v (by
      intro k
      simp [x, layerSite])
  · exact site_covariance_nonneg hf ht 0 1 x v (by
      intro k
      simp [x, layerSite, siteLayer])

private theorem cons_coordinates {A : Type*} (t : A) (q : Fin 3 → A) :
    Fin.cons (α := fun _ : Fin 4 => A) t q = ![t, q 0, q 1, q 2] := by
  funext i
  fin_cases i <;> rfl

private theorem slice_periodic (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (q : Fin 3 → ℝ) :
    Function.Periodic (r.slice G q) (2 * Real.pi) := by
  intro t
  let z : Site := match r with
    | .diagonalSite => ![1, 1, 0, 0]
    | _ => ![1, 0, 0, 0]
  have he : r.coordinates (Fin.cons (t + 2 * Real.pi) q) =
      (fun i => (z i : ℝ) * (2 * Real.pi)) + r.coordinates (Fin.cons t q) := by
    funext i
    cases r <;> fin_cases i <;>
      simp [z, coordinates, diagCoordinates, cons_coordinates, Pi.add_apply] <;> ring
  exact (congrArg G he).trans (periodic_lattice hG.2.1 z _)

private theorem axis_transverse_period {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (z : Fin 3 → ℤ) (q : Fin 3 → ℝ) :
    axisSite.slice G ((fun i => (z i : ℝ) * (2 * Real.pi)) + q) = axisSite.slice G q := by
  funext t
  have he : (Fin.cons (α := fun _ : Fin 4 => ℝ) t ((fun i => (z i : ℝ) * (2 * Real.pi)) + q)) =
      (fun i => ((Fin.cons (α := fun _ : Fin 4 => ℤ) 0 z i : ℤ) : ℝ) * (2 * Real.pi)) +
        Fin.cons t q := by
    funext i
    fin_cases i <;> simp [cons_coordinates, Pi.add_apply]
  unfold SliceReflection.slice coordinates id
  rw [he, periodic_lattice hG.2.1]

private theorem diagonal_transverse_period {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (z : Fin 3 → ℤ) (q : Fin 3 → ℝ) :
    diagonalSite.slice G ((fun i => (z i : ℝ) * (2 * Real.pi)) + q) =
      fun t => diagonalSite.slice G q (t + (z 0 : ℝ) * Real.pi) := by
  funext t
  let n : Site := ![0, -z 0, z 1, z 2]
  have he : diagCoordinates (Fin.cons t ((fun i => (z i : ℝ) * (2 * Real.pi)) + q)) =
      (fun i => (n i : ℝ) * (2 * Real.pi)) +
        diagCoordinates (Fin.cons (t + (z 0 : ℝ) * Real.pi) q) := by
    funext i
    fin_cases i <;> simp [diagCoordinates, cons_coordinates, Pi.add_apply, n] <;> ring
  change G (diagCoordinates (Fin.cons t ((fun i => (z i : ℝ) * (2 * Real.pi)) + q))) =
    G (diagCoordinates (Fin.cons (t + (z 0 : ℝ) * Real.pi) q))
  rw [he, periodic_lattice hG.2.1]

private theorem slices_from_reflections {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (hG₀ : ∀ᵐ p ∂volume, 0 ≤ G p)
    (hs : ∀ (r : SliceReflection) x y,
      twoPoint g (r.reflect y - x) = twoPoint g (r.reflect x - y))
    (hrp : ∀ (r : SliceReflection) (M : ℕ) (a : (Fin 3 → ℤ) →₀ ℂ) (v : Fin M × a.support → ℝ),
      0 ≤ ∑ j, ∑ k, (v j * v k) *
        twoPoint g (r.reflect (r.layerSite (k.1 : ℕ) k.2) - r.layerSite (j.1 : ℕ) j.2)) :
    (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => G (axisSlicePoint q t)) True) ∧
    (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => G (diagSlicePoint q t)) False) := by
  have hax : ∀ᵐ u ∂transverseMeasure, IsPoissonSlice (axisSite.slice G u) True := by
    filter_upwards [axisSite.slice_ae_integrable hG, axisSite.slice_ae_nonneg hG₀,
      axisSite.layer_forms hG (hs .axisSite) (hrp .axisSite),
      axisBond.layer_forms hG (hs .axisBond) (hrp .axisBond)]
      with u hi h₀ hf hb
    let F := axisSite.slice G u
    obtain ⟨hr, he, hp⟩ := hankel_of_forms (sliceCoeff F) (sliceCoeff_neg F) (by
      simpa only [shift, add_zero, F] using hf)
    have hshift := shifted_hankel_of_forms (sliceCoeff F) he fun M x => (hb M x).2
    exact representation_periodic F (slice_periodic .axisSite hG u) hi h₀ hr he hp (fun _ => hshift)
  have hdg : ∀ᵐ u ∂transverseMeasure, IsPoissonSlice (diagonalSite.slice G u) False := by
    filter_upwards [diagonalSite.slice_ae_integrable hG, diagonalSite.slice_ae_nonneg hG₀,
      diagonalSite.layer_forms hG (hs .diagonalSite) (hrp .diagonalSite)]
      with u hi h₀ hf
    let F := diagonalSite.slice G u
    obtain ⟨hr, he, hp⟩ := hankel_of_forms (sliceCoeff F) (sliceCoeff_neg F) (by
      simpa only [shift, add_zero, F] using hf)
    exact representation_periodic F (slice_periodic .diagonalSite hG u) hi h₀ hr he hp False.elim
  have ha := ae_periodic_box (fun z q => by rw [axis_transverse_period hG z q]) hax
  have hd := ae_periodic_box (fun z q => by
    rw [diagonal_transverse_period hG z q]
    exact poisson_shift_diagonal (slice_periodic .diagonalSite hG q) (z 0)) hdg
  constructor
  · filter_upwards [ha] with q hq
    have he : axisSite.slice G q = fun t => G (axisSlicePoint q t) := by
      funext t
      change G (Fin.cons t q) = G (axisSlicePoint q t)
      rw [cons_coordinates, axisSlicePoint]
    rwa [he] at hq
  · filter_upwards [ae_diagonal_undouble hd] with q hq
    have he : diagonalSite.slice G ![2 * q 0, q 1, q 2] = fun t => G (diagSlicePoint q t) := by
      funext t
      change G (diagCoordinates (Fin.cons t ![2 * q 0, q 1, q 2])) = G (diagSlicePoint q t)
      congr 1
      funext i
      fin_cases i <;> simp [diagCoordinates, cons_coordinates, diagSlicePoint] <;> ring
    rwa [he] at hq

/-- Lemma 10.2 (paper lines 3135–3170). The free-state local-moment limit in
Theorem 9.4 gives the site-plane limit directly. -/
public theorem poissonSlices_of (h1 : Phi44.CriticalPoint.Stmt) (_h2 : Phi44.GibbsMoments.Stmt)
    (h3 : Phi44.TunedTori.Stmt) (h4 : Phi44.TunedMass.Stmt)
    (h5 : Phi44.TorusBondReflectionPositive.Stmt) (h6 : Phi44.FreeStateLaw.Stmt)
    (h7 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt) : Phi44.PoissonSlices.Stmt := by
  obtain ⟨g₀, hg₀, hcrit⟩ := critical_inputs h1 h6 h7
  obtain ⟨D, hb, hD, htorus⟩ := tuned_inputs h3 h4
  obtain ⟨δ, hδ, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htorus
  have hδpos : 0 < δ := hδ
  refine ⟨min g₀ (δ / 2), lt_min hg₀ (div_pos hδpos (by norm_num)), fun g hg hg' => ?_⟩
  obtain ⟨hf, htrans, H, hH, hH₀⟩ := hcrit g hg (hg'.trans (min_le_left _ _))
  have hgδ : g < δ := (hg'.trans (min_le_right _ _)).trans_lt (by linarith only [hδpos])
  obtain ⟨mass, hm⟩ := ht ⟨hg, hgδ⟩
  refine ⟨hf, fun G hG => slices_from_reflections hG (density_nonneg hG hH hH₀)
    (covariance_reflected_symmetric hf htrans) (layer_covariance_nonneg hg hf htrans D hb hD mass hm h5)⟩

end Phi44.Proofs
