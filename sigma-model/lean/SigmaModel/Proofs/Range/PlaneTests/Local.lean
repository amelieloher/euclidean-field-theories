module

public import SigmaModel.Defs.Plane
public import SigmaModel.Defs.Gradient
public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Reflection.Neighbour.Local

/-!
# Local observables: dependence, full support of the torus law, plane limit

General facts used for u.range.plane-pair, P2:L6462–6475.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

variable {ι : Type*} {n : ℕ}

/-- The value of a local function depends on the spins of its sites only. -/
theorem LocalFun.val_congr (F : LocalFun ι n) {q q' : Config ι n}
    (h : ∀ x ∈ F.sites, q x = q' x) : F.val q = F.val q' := by
  unfold LocalFun.val
  exact congrArg F.toFun (funext fun x => by rw [h x x.2])

/-- The gradient at a site of a local function depends on the spins of its sites only. -/
theorem LocalFun.grad_congr (F : LocalFun ι n) {q q' : Config ι n}
    (h : ∀ x ∈ F.sites, q x = q' x) {x : ι} (hx : x ∈ F.sites) :
    F.grad q x = F.grad q' x := by
  have he : (fun y : F.sites => (q y : Amb n)) = fun y : F.sites => (q' y : Amb n) :=
    funext fun y => by rw [h y y.2]
  simp only [LocalFun.grad, LocalFun.ambGrad, he, h x hx]

/-- The torus law charges every nonempty open set of configurations. -/
theorem torusLaw_openPos (hn : 0 < n) (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] :
    (torusLaw β t w n).IsOpenPosMeasure := by
  have := isProbabilityMeasure_sphUnif hn
  have := ReflectionNeighbour.sphUnif_openPos hn
  have : (productUnif (Site t w) n).IsOpenPosMeasure := by
    unfold productUnif
    exact Measure.pi.isOpenPosMeasure _
  have hprob := isProbabilityMeasure_torusLaw hn β t w
  have hm : Measurable fun q : Config (Site t w) n =>
      ENNReal.ofReal (Real.exp (-torusEnergy β q)) :=
    ((continuous_energyOn β Finset.univ).neg.rexp.measurable).ennreal_ofReal
  have h1 : productUnif (Site t w) n ≪ (productUnif (Site t w) n).withDensity
      fun q => ENNReal.ofReal (Real.exp (-torusEnergy β q)) :=
    withDensity_absolutelyContinuous' hm.aemeasurable
      (.of_forall fun q => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have h2 : productUnif (Site t w) n ≪ torusLaw β t w n := by
    refine h1.trans (Measure.absolutelyContinuous_smul fun h0 => ?_)
    have h := hprob.measure_univ
    unfold torusLaw normalize at h
    rw [h0, zero_smul] at h
    exact zero_ne_one h
  exact h2.isOpenPosMeasure

/-- The periodic plane limit tests every continuous real local function. -/
theorem IsPlaneLimit.tendsto_local {β : ℝ} {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] (hlim : IsPlaneLimit β μ) (A : Finset (Site 0 0))
    (Φ : Config (Site 0 0) n → ℝ) (hc : Continuous Φ)
    (hd : ∀ q q' : Config (Site 0 0) n, (∀ x ∈ A, q x = q' x) → Φ q = Φ q') :
    Tendsto (fun m : ℕ => ∫ q, Φ (q ∘ toTorus (m + 3)) ∂torusLaw β (m + 3) (m + 3) n)
      atTop (𝓝 (∫ q, Φ q ∂μ)) := by
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure μ
  let φ : C(Config A n, ℝ) := ⟨fun r => Φ (glue A r η), hc.comp (continuous_glue A η)⟩
  have he (q : Config (Site 0 0) n) : φ (fun a => q a) = Φ q :=
    hd _ _ fun x hx => glue_of_mem _ _ hx
  have h := hlim A φ
  have h1 (m : ℕ) : (fun q : Config (Site (m + 3) (m + 3)) n =>
      φ (fun a => q (toTorus (m + 3) a))) = fun q => Φ (q ∘ toTorus (m + 3)) :=
    funext fun q => he (q ∘ toTorus (m + 3))
  simp only [h1, he] at h
  exact h

/-- The periodic plane limit tests every continuous complex local function. -/
theorem IsPlaneLimit.tendsto_local_complex (hn : 0 < n) {β : ℝ}
    {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ] (hlim : IsPlaneLimit β μ)
    (A : Finset (Site 0 0)) (Φ : Config (Site 0 0) n → ℂ) (hc : Continuous Φ)
    (hd : ∀ q q' : Config (Site 0 0) n, (∀ x ∈ A, q x = q' x) → Φ q = Φ q') :
    Tendsto (fun m : ℕ => ∫ q, Φ (q ∘ toTorus (m + 3)) ∂torusLaw β (m + 3) (m + 3) n)
      atTop (𝓝 (∫ q, Φ q ∂μ)) := by
  have hsplit {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℂ)
      (hf : Continuous f) :
      ∫ x, f x ∂ν = ((∫ x, (f x).re ∂ν : ℝ) : ℂ) +
        ((∫ x, (f x).im ∂ν : ℝ) : ℂ) * Complex.I :=
    (integral_re_add_im (𝕜 := ℂ)
      (ReflectionNeighbour.compact_integrable (ν := ν) hf)).symm
  have hre := hlim.tendsto_local A (fun q => (Φ q).re) (Complex.continuous_re.comp hc)
    (fun q q' h => congrArg Complex.re (hd q q' h))
  have him := hlim.tendsto_local A (fun q => (Φ q).im) (Complex.continuous_im.comp hc)
    (fun q q' h => congrArg Complex.im (hd q q' h))
  have h := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  rw [← hsplit μ Φ hc] at h
  refine h.congr fun m => ?_
  have := isProbabilityMeasure_torusLaw hn β (m + 3) (m + 3)
  have hu : Continuous fun q : Config (Site (m + 3) (m + 3)) n => q ∘ toTorus (m + 3) :=
    continuous_pi fun x => continuous_apply _
  exact (hsplit _ (fun q => Φ (q ∘ toTorus (m + 3))) (hc.comp hu)).symm

end SigmaModel
