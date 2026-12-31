module

public import KPZ.Defs.Growth
public import KPZ.Defs.Semigroup

/-!
# Foundations: deterministic analysis

The Feynman–Kac kernels of Lemma 8.4, the variational form of
the smoothed height (2.3) (Section 2) and the infimum of the disk problem (2.11)
(Section 2.2).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Feynman–Kac kernels: Duhamel.** For a bounded measurable `V ≥ 0` on `(ℝ²)^n`, a drift `α` and
`t > 0`, the kernel `k_t = feynmanKacKernel V α t` solves the Duhamel equation of the semigroup
`e^{t(∑_i (½Δ_{x_i} + α_i·∇_{x_i}) + V)}`:
`k_t(x,y) = q_t(x,y) + ∫_0^t ∫ q_s(x,z) V(z) k_{t-s}(z,y) dz ds`,
`q_s(x,z) = ∏_i p_s(z_i - x_i - sα_i)`, at every `(x, y)`.

Lemma 8.4 and its proof: "The same logarithm
occurs in the integral equation for the kernel from one point." -/
def FeynmanKacDuhamel.Stmt : Prop :=
  ∀ (n : ℕ) (V : (Fin n → Plane) → ℝ), Measurable V → (∀ x, 0 ≤ V x) → (∃ K, ∀ x, V x ≤ K) →
    ∀ (α : Fin n → Plane) (t : ℝ), 0 < t → ∀ x y : Fin n → Plane,
      feynmanKacKernel V α t x y =
        (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) +
          ∫⁻ s in Set.Ioo 0 t, ∫⁻ z,
            (∏ i, ENNReal.ofReal (heatKernel s (z i - x i - s • α i))) * ENNReal.ofReal (V z) *
              feynmanKacKernel V α (t - s) z y

/-- **Feynman–Kac kernels: Gaussian bound and semigroup law.** For a bounded measurable `V` with
`|V| ≤ K`, `k_t(x,y) ≤ e^{Kt} ∏_i p_t(y_i - x_i - tα_i)` and `k_{s+t} = k_s k_t` as kernels.

Lemma 8.4 and Steps 2 to 5 of its proof (the Schur and Duhamel comparisons). -/
def FeynmanKacKernelLaws.Stmt : Prop :=
  ∀ (n : ℕ) (V : (Fin n → Plane) → ℝ), Measurable V →
    ∀ K : ℝ, (∀ x, |V x| ≤ K) → ∀ (α : Fin n → Plane) (s t : ℝ),
      0 < s → 0 < t → ∀ x y : Fin n → Plane,
      feynmanKacKernel V α t x y ≤ ENNReal.ofReal (Real.exp (K * t)) *
        (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) ∧
      feynmanKacKernel V α (s + t) x y =
        ∫⁻ z, feynmanKacKernel V α s x z * feynmanKacKernel V α t z y

/-- **Donsker–Varadhan**, the variational form of (2.3). If `p_s(x-·) e^H` is integrable, then
`∫ H dm - ∫ m log(m/p_s(x-·)) ≤ F_s(H,x)` for every probability density `m` for which both terms
are integrable; and if `H p_s(x-·) e^H` is integrable, the Gibbs density
`m⋆ = p_s(x-·) e^{H - F_s(H,x)}` is a probability density for which both terms are integrable and
equality holds.

Section 2. Certifies that `smoothedHeight` (the closed form) is the maximum in (2.3).
(At points where `m = 0` the integrand `m log(m/p)` is `0`, matching `0 log 0 = 0`.) Every
difference of two integrals is parenthesised: Mathlib's `∫ y, f y` takes everything of precedence
at least `60`, so `∫ y, a - ∫ y, b` would put the second integral inside the first. -/
def DonskerVaradhan.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (H : Plane → ℝ) (x : Plane), Measurable H →
    Integrable (fun y => heatKernel s (x - y) * Real.exp (H y)) →
    (∀ m : Plane → ℝ, Measurable m → (∀ y, 0 ≤ m y) → (∫ y, m y) = 1 →
      Integrable (fun y => H y * m y) →
      Integrable (fun y => m y * Real.log (m y / heatKernel s (x - y))) →
      (∫ y, H y * m y) - (∫ y, m y * Real.log (m y / heatKernel s (x - y))) ≤
        smoothedHeight s H x) ∧
    (Integrable (fun y => H y * (heatKernel s (x - y) * Real.exp (H y))) →
      let m := fun y => heatKernel s (x - y) * Real.exp (H y - smoothedHeight s H x)
      Measurable m ∧ (∀ y, 0 ≤ m y) ∧ (∫ y, m y) = 1 ∧
      Integrable (fun y => H y * m y) ∧
      Integrable (fun y => m y * Real.log (m y / heatKernel s (x - y))) ∧
      (∫ y, H y * m y) - (∫ y, m y * Real.log (m y / heatKernel s (x - y))) =
        smoothedHeight s H x)

/-- **The infimum in (2.11).** The energies of `1 + φ`, `φ ∈ C_c^∞(B_1)`, and those of the
closure of their jets in `L²(B_1) × L²(B_1; ℝ²)` (the graph of `H¹₀(B_1)`) are bounded below
together and have the same infimum.

Section 2.2 takes the minimum over `f - 1 ∈ H¹₀(B_1)`. Both sides are
Lean's `sInf`, `0` for a set unbounded below; the equivalence of boundedness below says that this
happens on both sides at once. The existence and the properties of the minimiser are part of
Proposition 5.4. -/
def DiskInfimum.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ), 0 < d →
    let core := (fun φ => diskEnergy η d v (1 + φ)) '' smoothDiskVariations
    let full := diskJetEnergy η d v '' closure smoothDiskJets
    (BddBelow core ↔ BddBelow full) ∧ sInf core = sInf full

end KPZ.Foundations
