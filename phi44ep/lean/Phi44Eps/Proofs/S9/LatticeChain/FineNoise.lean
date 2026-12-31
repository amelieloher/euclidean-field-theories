module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.S9.Chain.Noise
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic

/-!
# The noise of the finer observations on an infinite set of sites

Paper `paper/phi44eps.tex`, lines 2992 and 2999. For `s ≤ r` the finer observations are `h_s = h_r + D_{s,r} φ + (ζ_s - ζ_r)`. The process `(ζ_s - ζ_r)_{s ≤ r}` is a centred Gaussian noise
with the covariance `D_{max(s,s'),r}`, and it is independent of the field and of the observations at the lengths `u ≥ r`. In contrast to `S9/Chain/Noise.lean` the set of sites is any
countable set, and the sums over it are infinite.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeChain

variable {X Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ ζ' : ℝ → Ω → X → ℝ} {r : ℝ}

/-- A noise may be changed on a null set, the same for all lengths and sites. -/
theorem isGaussianNoise_congr (h : IsGaussianNoise S C ζ P) (he : ∀ᵐ ω ∂P, ∀ s ∈ S, ∀ x, ζ s ω x = ζ' s ω x) : IsGaussianNoise S C ζ' P := by
  have h1 {s : ℝ} (hs : s ∈ S) (x : X) : (fun ω => ζ s ω x) =ᵐ[P] fun ω => ζ' s ω x := he.mono fun ω hω => hω s hs x
  refine ⟨h.gaussian.congr fun p => h1 p.1.2 p.2, fun s hs x => (integral_congr_ae (h1 hs x)).symm.trans (h.mean_zero s hs x), fun s hs s' hs' x y => ?_, ?_⟩
  · rw [← h.covariance s hs s' hs' x y, covariance, covariance, ← integral_congr_ae (h1 hs x), ← integral_congr_ae (h1 hs' y)]
    refine integral_congr_ae ?_
    filter_upwards [h1 hs x, h1 hs' y] with ω h2 h3
    rw [h2, h3]
  · filter_upwards [h.continuous, he] with ω h2 h3 x
    exact (h2 x).congr fun s hs => (h3 s hs x).symm

private theorem memLp_noise (h : IsGaussianNoise S C ζ P) {s : ℝ} (hs : s ∈ S) (x : X) : MemLp (fun ω => ζ s ω x) 2 P :=
  (h.gaussian.hasGaussianLaw_eval ((⟨s, hs⟩ : S), x)).memLp_two

private theorem gaussian_sub (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) {A : Type} (u : A → S) (x : A → X) (c : A → ℝ) :
    IsGaussianProcess (fun a ω => ζ (u a) ω (x a) - c a * ζ r ω (x a)) P := by
  classical
  refine h.gaussian.of_isGaussianProcess fun a => ?_
  let I : Finset (S × X) := {(u a, x a), (⟨r, hr⟩, x a)}
  have h1 : (u a, x a) ∈ I := by simp [I]
  have h2 : ((⟨r, hr⟩ : S), x a) ∈ I := by simp [I]
  let p (i : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  exact ⟨I, p ⟨_, h1⟩ - c a • p ⟨_, h2⟩, fun ω => by simp [p]⟩

/-- The process `ζ_s - ζ_r`, `s ∈ U`. -/
theorem isGaussianNoise_sub (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) {U : Set ℝ} (hU : U ⊆ S) {C' : ℝ → ℝ → X → X → ℝ}
    (hC : ∀ s ∈ U, ∀ s' ∈ U, ∀ x y, C s s' x y - C s r x y - (C r s' x y - C r r x y) = C' s s' x y) : IsGaussianNoise U C' (fun s ω x => ζ s ω x - ζ r ω x) P := by
  have hP := h.gaussian.isProbabilityMeasure
  have hi {s : ℝ} (hs : s ∈ S) (x : X) : Integrable (fun ω => ζ s ω x) P := (memLp_noise h hs x).integrable one_le_two
  refine ⟨?_, fun s hs x => ?_, fun s hs s' hs' x y => ?_, ?_⟩
  · have h1 := gaussian_sub h hr (fun p : U × X => ⟨p.1, hU p.1.2⟩) (fun p => p.2) fun _ => 1
    simpa only [one_mul] using h1
  · rw [integral_sub (hi (hU hs) x) (hi hr x), h.mean_zero s (hU hs), h.mean_zero r hr, sub_zero]
  · rw [covariance_fun_sub_fun_sub (memLp_noise h (hU hs) x) (memLp_noise h hr x) (memLp_noise h (hU hs') y) (memLp_noise h hr y), h.covariance s (hU hs) s' (hU hs'),
      h.covariance s (hU hs) r hr, h.covariance r hr s' (hU hs'), h.covariance r hr r hr, ← hC s hs s' hs' x y]
    ring
  · filter_upwards [h.continuous] with ω hω x
    exact ((hω x).mono hU).sub continuousOn_const

/-- The noise at the lengths in `V` is independent of `ζ_s - ζ_r`, `s ∈ U`, if the covariances vanish. -/
theorem indepFun_noise_sub (h : IsGaussianNoise S C ζ P) (hm : ∀ s ∈ S, Measurable (ζ s)) (hr : r ∈ S) {U V : Set ℝ} (hU : U ⊆ S) (hV : V ⊆ S)
    (h0 : ∀ v ∈ V, ∀ s ∈ U, ∀ x y, C v s x y = C v r x y) : IndepFun (obsPath ζ V) (obsPath (fun s ω x => ζ s ω x - ζ r ω x) U) P := by
  have hP := h.gaussian.isProbabilityMeasure
  have hme {s : ℝ} (hs : s ∈ S) (x : X) : Measurable fun ω => ζ s ω x := (measurable_pi_apply x).comp (hm s hs)
  have hG : IsGaussianProcess (Sum.elim (fun (p : V × X) ω => ζ p.1 ω p.2) fun (p : U × X) ω => ζ p.1 ω p.2 - ζ r ω p.2) P := by
    have h1 := gaussian_sub h hr (A := (V × X) ⊕ (U × X)) (Sum.elim (fun p => ⟨p.1, hV p.1.2⟩) fun p => ⟨p.1, hU p.1.2⟩) (Sum.elim (fun p => p.2) fun p => p.2)
      (Sum.elim (fun _ => 0) fun _ => 1)
    convert! h1 using 1
    funext t ω
    rcases t with t | t <;> simp
  have h2 := hG.indepFun_of_covariance_eq_zero (fun p => (hme (hV p.1.2) _).aemeasurable) (fun p => ((hme (hU p.1.2) _).sub (hme hr _)).aemeasurable) fun p q => by
    rw [covariance_fun_sub_right (X := fun ω => ζ p.1 ω p.2) (Y := fun ω => ζ q.1 ω q.2) (memLp_noise h (hV p.1.2) _) (memLp_noise h (hU q.1.2) _) (memLp_noise h hr _), h.covariance _ (hV p.1.2) _ (hU q.1.2),
      h.covariance _ (hV p.1.2) r hr, h0 _ p.1.2 _ q.1.2, sub_self]
  have hc (W : Set ℝ) : Measurable fun (f : W × X → ℝ) (w : W) (x : X) => f (w, x) := Measurable.of_eval fun w => Measurable.of_eval fun x => measurable_pi_apply _
  exact h2.comp (hc V) (hc U)

/-- The field and the observations at the lengths in `V` are independent of `ζ_s - ζ_r`, `s ∈ U`. -/
theorem indepFun_obs_sub [Countable X] {φ : Ω → X → ℝ} {H : ℝ → Ω → X → ℝ} {D : ℝ → X → X → ℝ} [IsProbabilityMeasure P] (hφ : Measurable φ)
    (hH : ∀ s ∈ S, Measurable (H s)) (h : IsGaussianNoise S C (obsNoise D (fun _ => 0) φ H) P) (hi : IndepFun φ (obsPath (obsNoise D (fun _ => 0) φ H) S) P) (hr : r ∈ S)
    {U V : Set ℝ} (hU : U ⊆ S) (hV : V ⊆ S) (h0 : ∀ v ∈ V, ∀ s ∈ U, ∀ x y, C v s x y = C v r x y) :
    IndepFun (fun ω => (φ ω, obsPath H V ω)) (obsPath (fun s ω x => obsNoise D (fun _ => 0) φ H s ω x - obsNoise D (fun _ => 0) φ H r ω x) U) P := by
  let Z := obsNoise D (fun _ => 0) φ H
  have hsum (s : ℝ) (x : X) : Measurable fun f : X → ℝ => ∑' y, D s x y * f y :=
    (StronglyMeasurable.tsum fun y => ((measurable_pi_apply y).const_mul (D s x y)).stronglyMeasurable).measurable
  have hm (s : ℝ) (hs : s ∈ S) : Measurable (Z s) := Measurable.of_eval fun x =>
    (((measurable_pi_apply x).comp (hH s hs)).sub_const _).sub ((hsum s x).comp hφ)
  have ev (s : ℝ) (hs : s ∈ S) (x : X) : Measurable fun f : S → X → ℝ => f ⟨s, hs⟩ x := (measurable_pi_apply x).comp (measurable_pi_apply (⟨s, hs⟩ : S))
  have hA : Measurable fun (f : S → X → ℝ) (v : V) => f ⟨v, hV v.2⟩ := Measurable.of_eval fun v => measurable_pi_apply _
  have hB : Measurable fun (f : S → X → ℝ) (s : U) (x : X) => f ⟨s, hU s.2⟩ x - f ⟨r, hr⟩ x :=
    Measurable.of_eval fun s => Measurable.of_eval fun x => (ev s (hU s.2) x).sub (ev r hr x)
  have hZ : Measurable (obsPath Z S) := Measurable.of_eval fun s => hm s s.2
  have h3 : IndepFun φ (fun ω => (obsPath Z V ω, obsPath (fun s ω x => Z s ω x - Z r ω x) U ω)) P := hi.comp measurable_id (hA.prodMk hB)
  have h4 : IndepFun (fun ω => (φ ω, obsPath Z V ω)) (obsPath (fun s ω x => Z s ω x - Z r ω x) U) P :=
    Chain.indepFun_prodMk hφ (hA.comp hZ) (hB.comp hZ) h3 (indepFun_noise_sub h hm hr hU hV h0)
  have hT : Measurable fun p : (X → ℝ) × (V → X → ℝ) => (p.1, fun (v : V) (x : X) => ∑' y, D v x y * p.1 y + p.2 v x) :=
    measurable_fst.prodMk (Measurable.of_eval fun v => Measurable.of_eval fun x =>
      ((hsum v x).comp measurable_fst).add ((measurable_pi_apply x).comp ((measurable_pi_apply v).comp measurable_snd)))
  have h5 := h4.comp hT measurable_id
  have e : (fun p : (X → ℝ) × (V → X → ℝ) => (p.1, fun (v : V) (x : X) => ∑' y, D v x y * p.1 y + p.2 v x)) ∘ (fun ω => (φ ω, obsPath Z V ω)) =
      fun ω => (φ ω, obsPath H V ω) := by
    funext ω
    refine Prod.ext rfl (funext fun v => funext fun x => ?_)
    simp only [Function.comp_apply, obsPath, Z, obsNoise, Pi.zero_apply]
    ring
  rwa [e] at h5

end Phi44Eps.Proofs.LatticeChain
