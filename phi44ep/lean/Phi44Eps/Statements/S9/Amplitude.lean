module

public import Phi44Eps.Statements.S5.KernelStatements
public import Phi44Eps.Defs.Core.Running
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Sources, amplitudes, unit probes and unit tests (paper, Sections 9.2 and 9.5)

Paper `paper/phi44eps.tex`, lines 2728 (sources), 2785–2797 (Definition 9.2, e.src.shift), 3087–3092 (unit tests, the `C²` amplitude e.src.c2amp), 3076 (the amplitude with
differences).

* `IsSource h`: `h : ℤ³ → ℝ` grows at most linearly.
* `sourceAmplitude ε R x h = |h|_{R,x} = sup_z R^{(3+α)/2} |h(z)| / (1 + |z-x|/R)`, for `x ∈ ℝ³`; `torusSourceAmplitude N ε R x h` with the periodic distance. Both are cases of
  `amplitudeFrom`. The supremum is a real number: for `0 < R` and a source, or on a torus, the set is bounded (`IsSource.bddAbove`). For a field on `ℤ³` that is no source Lean's value
  is `0`, so a statement on `ℤ³` that reads the amplitude of `h` has `IsSource h`, as a hypothesis or almost surely.
* `IsUnitProbe ε R x q`, `IsTorusUnitProbe`: `|q| ≤ R^{-(3+α)/2}` and `q = 0` at distances larger than `R` from `x`.
* `coordDeriv i f`: the partial derivative `∂_{i₁}⋯∂_{i_k} f` of a function on `ℝ³`. "Derivatives of order at most two" are those with `k ≤ 2`; every `∂^η` with `|η| ≤ 2` is one of
  them, and conversely, because partial derivatives of a `C²` function commute.
* `IsUnitTest a q`, `IsC2Source h` (`h ∈ C²` and `[h]_0 < ∞`), `c2Amplitude h a = [h]_a` (e.src.c2amp), a real supremum, finite for `IsC2Source h`.
* `differenceAmplitude ε R x h = max_{|η| ≤ 2} |R^{|η|} ∇^η h|_{R,x}` (line 3076).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44Eps

/-! ### Amplitudes and unit probes -/

/-- A *source* is a real function on `ℤ³` of at most linear growth (line 2728). -/
def IsSource (h : Field) : Prop := ∃ a, HasGrowth a 1 h

/-- `sup_z R^{(3+α)/2} |h(z)| / (1 + ρ(z)/R)` for a function `h` on a set `X` of sites and the distances `ρ(z)` of the sites from the point of view. -/
def amplitudeFrom {X : Type*} (ε R : ℝ) (ρ : X → ℝ) (h : X → ℝ) : ℝ := ⨆ z, R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ρ z / R)

/-- **Definition 9.2, Amplitude** (`d.amp`, line 2785): `|h|_{R,x} = sup_z R^{(3+α)/2} |h(z)| / (1 + |z-x|/R)`, the amplitude of a function `h` on `ℤ³` at the length `R > 0`, seen from
the point `x ∈ ℝ³`. For a site `x` the point is `siteToSpace x`. -/
def sourceAmplitude (ε R : ℝ) (x : Space) (h : Field) : ℝ := amplitudeFrom ε R (fun z => ‖siteToSpace z - x‖) h

/-- The amplitude `|h|_{R,x}` on the torus of side `N`, seen from the site `x`: "On a torus `|z-x|` is the periodic distance" (line 2791). -/
def torusSourceAmplitude (N : ℕ) (ε R : ℝ) (x : TorusSite N) (h : TorusField N) : ℝ := amplitudeFrom ε R (fun z => torusNorm (z - x)) h

/-- A *unit probe* at `x ∈ ℝ³` is a function `q` on `ℤ³` with `|q| ≤ R^{-(3+α)/2}` that vanishes at all sites at a distance larger than `R` from `x` (Definition 9.2, line 2791). -/
def IsUnitProbe (ε R : ℝ) (x : Space) (q : Field) : Prop :=
  (∀ z, |q z| ≤ R ^ (-((3 + alphaExp ε) / 2))) ∧ ∀ z, R < ‖siteToSpace z - x‖ → q z = 0

/-- A unit probe at the site `x` of the torus of side `N`, with the periodic distance. -/
def IsTorusUnitProbe (N : ℕ) (ε R : ℝ) (x : TorusSite N) (q : TorusField N) : Prop :=
  (∀ z, |q z| ≤ R ^ (-((3 + alphaExp ε) / 2))) ∧ ∀ z, R < torusNorm (z - x) → q z = 0

/-- The larger amplitude `max_{|η| ≤ 2} |R^{|η|} ∇^η h|_{R,x}` of line 3076, where `∇^η` are lattice differences of order `|η|`. The index is the list of the directions. -/
def differenceAmplitude (ε R : ℝ) (x : Space) (h : Field) : ℝ :=
  ⨆ p : (k : Fin 3) × (Fin k → Fin 3), sourceAmplitude ε R x fun z => R ^ (p.1 : ℕ) * iteratedLatticeDiff (List.ofFn p.2) h z

/-- The difference `h(x + e_k) - h(x)` on the torus of side `N`. -/
def torusDiff {N : ℕ} (k : Fin 3) (h : TorusField N) : TorusField N := fun x => h (x + Pi.single k 1) - h x

/-- The larger amplitude of line 3076 on the torus of side `N`. -/
def torusDifferenceAmplitude (N : ℕ) (ε R : ℝ) (x : TorusSite N) (h : TorusField N) : ℝ :=
  ⨆ p : (k : Fin 3) × (Fin k → Fin 3), torusSourceAmplitude N ε R x fun z => R ^ (p.1 : ℕ) * (List.ofFn p.2).foldr torusDiff h z

/-! ### Unit tests and the `C²` amplitude on `ℝ³` -/

/-- The partial derivative `∂_{i₁} ⋯ ∂_{i_k} f` of a function on `ℝ³`. -/
def coordDeriv {k : ℕ} (i : Fin k → Fin 3) (f : Space → ℝ) (z : Space) : ℝ := iteratedFDeriv ℝ k f z fun j => EuclideanSpace.single (i j) 1

/-- A *unit test* at `a ∈ ℝ³` is a function in `C²(ℝ³)` that vanishes outside the closed unit ball around `a` and whose derivatives of order at most two are bounded by one (line 3087). -/
structure IsUnitTest (a : Space) (q : Space → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 q
  eq_zero : ∀ z, 1 < ‖z - a‖ → q z = 0
  bound : ∀ k ≤ 2, ∀ (i : Fin k → Fin 3) (z : Space), |coordDeriv i q z| ≤ 1

/-- A source `h ∈ C²(ℝ³)` with `[h]_0 < ∞` (lines 3087, 3094): its derivatives of order at most two grow at most linearly. -/
def IsC2Source (h : Space → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ ∃ a : ℝ, ∀ k ≤ 2, ∀ (i : Fin k → Fin 3) (z : Space), |coordDeriv i h z| ≤ a * (1 + ‖z‖)

/-- The `C²` *amplitude* `[h]_a = max_{|η| ≤ 2} sup_z |∂^η h(z)| / (1 + |z-a|)` (e.src.c2amp, line 3090), for `IsC2Source h`. -/
def c2Amplitude (h : Space → ℝ) (a : Space) : ℝ :=
  ⨆ p : (k : Fin 3) × (Fin k → Fin 3), ⨆ z : Space, |coordDeriv p.2 h z| / (1 + ‖z - a‖)

/-- The diameter `diam(z₁,…,z_ℓ)` of a family of points of `ℝ³`. -/
def configDiam {ι : Type*} (z : ι → Space) : ℝ := Metric.diam (Set.range z)

/-- The diameter `diam(x₁,…,x_ℓ)` of a family of sites, for the Euclidean distance. -/
def siteDiam {ι : Type*} (x : ι → Site) : ℝ := configDiam fun i => siteToSpace (x i)

/-! ### First properties -/

theorem siteToSpace_sub (x y : Site) : siteToSpace (x - y) = siteToSpace x - siteToSpace y := by
  ext k
  simp [siteToSpace]

theorem siteNorm_sub (x y : Site) : siteNorm (x - y) = ‖siteToSpace x - siteToSpace y‖ := by
  rw [siteNorm, siteToSpace_sub]

section From

variable {X : Type*} {ε R : ℝ} {ρ ρ' : X → ℝ} {h : X → ℝ}

theorem amplitudeFrom_nonneg (hR : 0 < R) (hρ : ∀ z, 0 ≤ ρ z) : 0 ≤ amplitudeFrom ε R ρ h :=
  Real.iSup_nonneg fun z => div_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (abs_nonneg _)) (add_nonneg zero_le_one (div_nonneg (hρ z) hR.le))

/-- The amplitude bounds the values: `|h(z)| ≤ |h|_{R,x} R^{-(3+α)/2} (1 + |z-x|/R)`. -/
theorem abs_le_amplitudeFrom (hR : 0 < R) (hρ : ∀ z, 0 ≤ ρ z) (hb : BddAbove (Set.range fun z => R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ρ z / R)))
    (z : X) : |h z| ≤ amplitudeFrom ε R ρ h * R ^ (-((3 + alphaExp ε) / 2)) * (1 + ρ z / R) := by
  have h1 : 0 < 1 + ρ z / R := add_pos_of_pos_of_nonneg one_pos (div_nonneg (hρ z) hR.le)
  have h2 : 0 < R ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hR _
  have h3 : R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ amplitudeFrom ε R ρ h * (1 + ρ z / R) := (div_le_iff₀ h1).1 (le_ciSup hb z)
  rw [Real.rpow_neg hR.le]
  calc |h z| = (R ^ ((3 + alphaExp ε) / 2))⁻¹ * (R ^ ((3 + alphaExp ε) / 2) * |h z|) := by rw [inv_mul_cancel_left₀ h2.ne']
    _ ≤ (R ^ ((3 + alphaExp ε) / 2))⁻¹ * (amplitudeFrom ε R ρ h * (1 + ρ z / R)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h2.le)
    _ = _ := by ring

/-- (e.src.shift, line 2796), for two points of view whose distance is at most `d`: `1 + |h|_{R,x} ≤ (1 + d/R)(1 + |h|_{R,y})`. -/
theorem one_add_amplitudeFrom_le [Nonempty X] {d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) (hρ : ∀ z, 0 ≤ ρ z) (hρ' : ∀ z, 0 ≤ ρ' z) (H : ∀ z, ρ' z ≤ d + ρ z)
    (hb : BddAbove (Set.range fun z => R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ρ' z / R))) :
    1 + amplitudeFrom ε R ρ h ≤ (1 + d / R) * (1 + amplitudeFrom ε R ρ' h) := by
  have hdR : 0 ≤ d / R := div_nonneg hd hR.le
  have key : amplitudeFrom ε R ρ h ≤ (1 + d / R) * amplitudeFrom ε R ρ' h := by
    refine ciSup_le fun z => ?_
    have h1 : 0 ≤ ρ z / R := div_nonneg (hρ z) hR.le
    have h2 : 0 ≤ ρ' z / R := div_nonneg (hρ' z) hR.le
    have h3 : ρ' z / R ≤ d / R + ρ z / R := by rw [← add_div]; exact div_le_div_of_nonneg_right (H z) hR.le
    have h4 : 1 + ρ' z / R ≤ (1 + d / R) * (1 + ρ z / R) := by
      have := mul_nonneg hdR h1
      linarith
    have h5 : R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ amplitudeFrom ε R ρ' h * (1 + ρ' z / R) := (div_le_iff₀ (by linarith)).1 (le_ciSup hb z)
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ amplitudeFrom ε R ρ' h * (1 + ρ' z / R) := h5
      _ ≤ amplitudeFrom ε R ρ' h * ((1 + d / R) * (1 + ρ z / R)) := mul_le_mul_of_nonneg_left h4 (amplitudeFrom_nonneg hR hρ')
      _ = _ := by ring
  linarith

end From

/-- For a source the supremum in the amplitude is that of a bounded set. -/
theorem IsSource.bddAbove {h : Field} (hh : IsSource h) (ε : ℝ) {R : ℝ} (hR : 0 < R) (x : Space) :
    BddAbove (Set.range fun z : Site => R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ‖siteToSpace z - x‖ / R)) := by
  obtain ⟨a, ha⟩ := hh
  have ha0 : 0 ≤ a := by
    have := (abs_nonneg _).trans (ha 0)
    simpa [siteNorm_eq] using this
  refine ⟨R ^ ((3 + alphaExp ε) / 2) * (a * (1 + ‖x‖ + R)), ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : 0 ≤ ‖siteToSpace z - x‖ / R := div_nonneg (norm_nonneg _) hR.le
  have h2 : siteNorm z ≤ ‖x‖ + R * (‖siteToSpace z - x‖ / R) := by
    rw [mul_div_cancel₀ _ hR.ne', siteNorm]
    have := norm_add_le (siteToSpace z - x) x
    rw [sub_add_cancel] at this
    linarith
  have h3 : 1 + siteNorm z ≤ (1 + ‖x‖ + R) * (1 + ‖siteToSpace z - x‖ / R) := by
    have := mul_nonneg (add_nonneg zero_le_one (norm_nonneg x)) h1
    linarith [norm_nonneg x, hR.le]
  rw [div_le_iff₀ (by linarith), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)
  have h4 := ha z
  rw [pow_one] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h3 ha0)

/-- (e.src.shift, line 2796) on `ℤ³`: `1 + |h|_{R,x} ≤ (1 + |x-y|/R)(1 + |h|_{R,y})`. -/
theorem one_add_sourceAmplitude_le {h : Field} (hh : IsSource h) (ε : ℝ) {R : ℝ} (hR : 0 < R) (x y : Space) :
    1 + sourceAmplitude ε R x h ≤ (1 + ‖x - y‖ / R) * (1 + sourceAmplitude ε R y h) :=
  one_add_amplitudeFrom_le hR (norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun z => by simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (siteToSpace z) x y) (hh.bddAbove ε hR y)

/-- (e.src.shift, line 2796) on a torus, from the triangle inequality for the periodic distance: `1 + |h|_{R,x} ≤ (1 + |x-y|/R)(1 + |h|_{R,y})`. -/
def TorusAmplitudeShift.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε R : ℝ) (h : TorusField N) (x y : TorusSite N), 0 < R →
    1 + torusSourceAmplitude N ε R x h ≤ (1 + torusNorm (x - y) / R) * (1 + torusSourceAmplitude N ε R y h)

end Phi44Eps
