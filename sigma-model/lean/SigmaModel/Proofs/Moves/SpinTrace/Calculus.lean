module

public import SigmaModel.Statements.Moves.Trace
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Quartic.Normalized
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Projected-curve trace calculus for CompactSpinTrace and CompactInitialTrace,
P2:L1541–1590. -/

public section

namespace SigmaModel.MoveSpinTrace
open Compact Filter
open scoped Topology

noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ}

def curve (η : X → ℝ) (B : Config X n → ℝ) (q : Config X n) (z : Sph n) :
    ℝ → ℝ :=
  fun t => normalizedExtension B (fun x => projectedFlow (η x) t z (q x))

def basisSpin (i : Fin n) : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩

theorem trace_eq (η : X → ℝ) (B : Config X n → ℝ) (q : Config X n) :
    flowTrace η B q = ∑ i : Fin n, deriv (deriv (curve η B q (basisSpin i))) 0 := by
  rfl

theorem projected_zero (η : ℝ) (z q : Sph n) :
    projectedFlow η 0 z q = (q : Amb n) := by
  simp [projectedFlow, sub_add_cancel]

theorem projected_smooth (η : ℝ) (z q : Sph n) :
    ContDiffAt ℝ 2 (fun t => projectedFlow η t z q) 0 := by
  unfold projectedFlow
  have h : ContDiffAt ℝ 2 (fun t : ℝ => η * t) 0 := by fun_prop
  have hc := h.cosh
  have hs := h.sinh
  exact ((hc.add (contDiffAt_const.mul hs)).inv (by simp)).smul
    (contDiffAt_const.add (((contDiffAt_const.mul hc).add hs).smul contDiffAt_const))

theorem curve_smooth (η : X → ℝ) (B : Config X n → ℝ) (q : Config X n)
    (z : Sph n)
    (hB : ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n))) :
    ContDiffAt ℝ 2 (curve η B q z) 0 := by
  have hp : ContDiffAt ℝ 2 (fun t x => projectedFlow (η x) t z (q x)) 0 :=
    contDiffAt_pi.mpr fun x => projected_smooth (η x) z (q x)
  have he : (fun x => projectedFlow (η x) 0 z (q x)) = fun x => (q x : Amb n) := by
    funext x
    exact projected_zero _ _ _
  rw [← he] at hB
  exact hB.comp 0 hp

omit [Fintype X] in
theorem curve_zero (η : X → ℝ) (B : Config X n → ℝ) (q : Config X n) (z : Sph n) :
    curve η B q z 0 = B q := by
  unfold curve
  simp_rw [projected_zero]
  exact CompactLocalCentres.normalizedExtension_coe B q

theorem projected_nonzero_eventually (η : X → ℝ) (q : Config X n) (z : Sph n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, projectedFlow (η x) t z (q x) ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro x
  apply (projected_smooth (η x) z (q x)).continuousAt.eventually_ne
  rw [projected_zero]
  exact CompactLocalCentres.spin_ne_zero (q x)

theorem second_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) 0) :
    deriv (deriv (fun t => ∑ i ∈ S, f i t)) 0 =
      ∑ i ∈ S, deriv (deriv (f i)) 0 := by
  have he : deriv (fun t => ∑ i ∈ S, f i t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i ∈ S, deriv (f i) t := by
    have ha : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ S, ContDiffAt ℝ 2 (f i) t := by
      rw [Filter.eventually_all_finset]
      exact fun i hi => (hf i hi).eventually (by decide)
    filter_upwards [ha] with t ht
    exact (HasDerivAt.fun_sum fun i hi =>
      ((ht i hi).differentiableAt (by decide)).hasDerivAt).deriv
  rw [he.deriv_eq]
  exact (HasDerivAt.fun_sum fun i hi =>
    (((hf i hi).derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)).hasDerivAt).deriv

theorem second_comp (f g : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f (g 0))
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (f ∘ g)) 0 =
      deriv (deriv f) (g 0) * deriv g 0 ^ 2 + deriv f (g 0) * deriv (deriv g) 0 := by
  have he : deriv (f ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv f (g t) * deriv g t := by
    filter_upwards [hg.eventually (by decide),
      hg.continuousAt (hf.eventually (by decide))] with t hgt hft
    change ContDiffAt ℝ 2 f (g t) at hft
    exact (((hft.differentiableAt (by decide)).hasDerivAt).comp t
      ((hgt.differentiableAt (by decide)).hasDerivAt)).deriv
  rw [he.deriv_eq]
  have hdf := ((hf.derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt
  have hdg := ((hg.derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt
  have hd := ((hdf.comp 0 (hg.differentiableAt (by decide)).hasDerivAt).mul hdg).deriv
  change deriv (fun t => deriv f (g t) * deriv g t) 0 = _ at hd
  rw [hd]
  simp only [Function.comp_apply]
  ring

/-- Finite sums of smooth energy curves can be differentiated twice termwise. -/
theorem trace_sum {ι : Type*} (S : Finset ι) (B : ι → Config X n → ℝ)
    (η : X → ℝ) (q : Config X n)
    (hB : ∀ i ∈ S, ∀ z, ContDiffAt ℝ 2 (curve η (B i) q z) 0) :
    flowTrace η (fun v => ∑ i ∈ S, B i v) q = ∑ i ∈ S, flowTrace η (B i) q := by
  simp only [trace_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he : curve η (fun v => ∑ i ∈ S, B i v) q (basisSpin j) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i ∈ S, curve η (B i) q (basisSpin j) t := by
    filter_upwards [projected_nonzero_eventually η q (basisSpin j)] with t ht
    simp [curve, normalizedExtension, ht]
  rw [he.deriv.deriv_eq]
  exact second_sum S _ (fun i hi => hB i hi _)

theorem trace_add (B F : Config X n → ℝ) (η : X → ℝ) (q : Config X n)
    (hB : ∀ z, ContDiffAt ℝ 2 (curve η B q z) 0)
    (hF : ∀ z, ContDiffAt ℝ 2 (curve η F q z) 0) :
    flowTrace η (fun v => B v + F v) q = flowTrace η B q + flowTrace η F q := by
  let C : Fin 2 → Config X n → ℝ := ![B, F]
  have h := trace_sum Finset.univ C η q (by
    intro i _ z
    fin_cases i
    · exact hB z
    · exact hF z)
  simpa [C, Fin.sum_univ_two] using h

/-- The trace of a smooth scalar function of a smooth energy. -/
theorem trace_comp (B : Config X n → ℝ) (F : ℝ → ℝ) (η : X → ℝ) (q : Config X n)
    (hB : ∀ z, ContDiffAt ℝ 2 (curve η B q z) 0)
    (hF : ContDiffAt ℝ 2 F (B q)) :
    flowTrace η (fun v => F (B v)) q =
      deriv F (B q) * flowTrace η B q +
      deriv (deriv F) (B q) * ∑ i : Fin n, (flowFirst η B q (basisSpin i)) ^ 2 := by
  simp only [trace_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let z := basisSpin i
  have he : curve η (fun v => F (B v)) q z =ᶠ[𝓝 (0 : ℝ)] F ∘ curve η B q z := by
    filter_upwards [projected_nonzero_eventually η q z] with t ht
    simp [curve, normalizedExtension, ht]
  rw [he.deriv.deriv_eq, second_comp F _ (by rwa [curve_zero]) (hB z), curve_zero]
  change _ = deriv F (B q) * deriv (deriv (curve η B q z)) 0 +
    deriv (deriv F) (B q) * deriv (curve η B q z) 0 ^ 2
  ring

def pairEnergy (x y : X) (q : Config X n) : ℝ :=
  1 - inner ℝ (q x : Amb n) (q y : Amb n)

omit [Fintype X] in
theorem pairEnergy_chord (q : Config X n) (x y : X) :
    ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 / 2 = pairEnergy x y q := by
  rw [norm_sub_sq_real]
  simp [pairEnergy]
  ring

omit [Fintype X] in
theorem pairEnergy_bounds (q : Config X n) (x y : X) :
    0 ≤ pairEnergy x y q ∧ pairEnergy x y q ≤ 2 := by
  have h₁ := real_inner_le_norm (q x : Amb n) (q y : Amb n)
  have h₂ := real_inner_le_norm (-(q x : Amb n)) (q y : Amb n)
  simp only [norm_neg, mem_sphere_zero_iff_norm.mp (q x).property,
    mem_sphere_zero_iff_norm.mp (q y).property, one_mul, inner_neg_left] at h₁ h₂
  unfold pairEnergy
  constructor <;> linarith

theorem pair_smooth (η : X → ℝ) (q : Config X n) (z : Sph n) (x y : X) :
    ContDiffAt ℝ 2 (curve η (pairEnergy x y) q z) 0 := by
  have h (w : X) : ContDiffAt ℝ 2 (fun t => hat (projectedFlow (η w) t z (q w))) 0 := by
    have hh : ContDiffAt ℝ 2 hat (projectedFlow (η w) 0 z (q w)) := by
      rw [projected_zero]
      exact (CompactQuartic.hat_smooth (CompactLocalCentres.spin_ne_zero (q w))).of_le
        (show (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by decide)
    exact ContDiffAt.comp (g := hat) (f := fun t => projectedFlow (η w) t z (q w))
      0 hh (projected_smooth _ _ _)
  apply ((contDiffAt_const (c := (1 : ℝ))).sub ((h x).inner ℝ (h y))).congr_of_eventuallyEq
  filter_upwards [projected_nonzero_eventually η q z] with t ht
  simp [curve, normalizedExtension, ht, pairEnergy, unitSpin]

theorem pair_trace (hp : CompactPairTrace.Stmt) (hn : 3 ≤ n)
    (η : X → ℝ) (q : Config X n) (x y : X) :
    let s := pairEnergy x y q
    let g := η x - η y
    flowTrace η (pairEnergy x y) q =
      (n - 1 : ℝ) * (1 - s) * g ^ 2 - 2 * η x * η y * s * (n - 3 + s) ∧
    ∑ i : Fin n, (flowFirst η (pairEnergy x y) q (basisSpin i)) ^ 2 =
      s * (2 - s) * (g ^ 2 + 2 * η x * η y * s) := by
  let f : Fin 2 → X := ![x, y]
  let B : Config (Fin 2) n → ℝ := pairEnergy 0 1
  have he (z : Sph n) : curve η (pairEnergy x y) q z =ᶠ[𝓝 (0 : ℝ)]
      curve (η ∘ f) B (q ∘ f) z := by
    filter_upwards [projected_nonzero_eventually η q z] with t ht
    simp [curve, normalizedExtension, ht, pairEnergy, B, f]
  have htrace : flowTrace η (pairEnergy x y) q = flowTrace (η ∘ f) B (q ∘ f) := by
    simp only [trace_eq]
    exact Finset.sum_congr rfl fun i _ => (he (basisSpin i)).deriv.deriv_eq
  have hfirst : ∀ i : Fin n, flowFirst η (pairEnergy x y) q (basisSpin i) =
      flowFirst (η ∘ f) B (q ∘ f) (basisSpin i) := fun i => (he (basisSpin i)).deriv_eq
  dsimp only
  rw [htrace]
  simp_rw [hfirst]
  have hh := hp n hn (q ∘ f) (η ∘ f)
  simpa [B, pairEnergy, f, basisSpin, Function.comp_def] using! hh

theorem curve_comp_smooth (η : X → ℝ) (q : Config X n) (z : Sph n)
    (B : Config X n → ℝ) (F : ℝ → ℝ)
    (hB : ContDiffAt ℝ 2 (curve η B q z) 0) (hF : ContDiffAt ℝ 2 F (B q)) :
    ContDiffAt ℝ 2 (curve η (fun v => F (B v)) q z) 0 := by
  rw [← curve_zero η B q z] at hF
  apply (hF.comp 0 hB).congr_of_eventuallyEq
  filter_upwards [projected_nonzero_eventually η q z] with t ht
  simp [curve, normalizedExtension, ht]

theorem curve_sum_smooth {ι : Type*} (S : Finset ι) (B : ι → Config X n → ℝ)
    (η : X → ℝ) (q : Config X n) (z : Sph n)
    (hB : ∀ i ∈ S, ContDiffAt ℝ 2 (curve η (B i) q z) 0) :
    ContDiffAt ℝ 2 (curve η (fun v => ∑ i ∈ S, B i v) q z) 0 := by
  apply (ContDiffAt.sum hB).congr_of_eventuallyEq
  filter_upwards [projected_nonzero_eventually η q z] with t ht
  simp [curve, normalizedExtension, ht]

theorem curve_quadratic_smooth (K : Matrix X X ℝ)
    (η : X → ℝ) (q : Config X n) (z : Sph n) :
    ContDiffAt ℝ 2 (curve η (spinQuadratic K) q z) 0 := by
  have he : spinQuadratic K = fun v : Config X n =>
      (∑ x, ∑ y, K x y * (1 - pairEnergy x y v)) / 2 := by
    funext v
    simp [spinQuadratic, pairEnergy]
  rw [he]
  apply curve_comp_smooth (F := fun r => r / 2)
  · apply curve_sum_smooth
    intro x _
    apply curve_sum_smooth
    intro y _
    exact curve_comp_smooth η q z _ (fun r => K x y * (1 - r))
      (pair_smooth η q z x y) (by fun_prop)
  · fun_prop

theorem curve_remainder_smooth (U : Config X n → ℝ) (K : Matrix X X ℝ)
    (η : X → ℝ) (q : Config X n) (z : Sph n)
    (hU : ContDiffAt ℝ 2 (curve η U q z) 0) :
    ContDiffAt ℝ 2 (curve η (remainder K U) q z) 0 := by
  apply (hU.sub (curve_quadratic_smooth K η q z)).congr_of_eventuallyEq
  filter_upwards [projected_nonzero_eventually η q z] with t ht
  simp [curve, normalizedExtension, remainder, ht]

end
end SigmaModel.MoveSpinTrace
