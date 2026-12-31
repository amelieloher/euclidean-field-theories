module

public import Phi44Eps.Statements.S8.Insertion

/-!
# Two copies of the field, and the kernels of the interaction

Paper `paper/phi44eps.tex`, lines 2376–2427: the objects of the proof of Lemma 8.2 that the proof of Lemma 13.4 (lines 4885–4890) uses again.

* `bondKernel ε R = J_R` "without its diagonal" (line 2376): `J_R(x) = -(A + D_R)(x)` for `x ≠ 0`, `J_R(0) = 0`.
* `plusField`, `minusField`: `φ_± = (φ ± φ̃)/√2` for a pair of fields (line 2393).
* `replicaSum μ i j f = 𝒯_{ij}[f] = ∑_{k,l} E[φ₊(k) φ₋(l) φ₊(i) φ₋(j) f]` (line 2399), the expectation for two independent copies with the law `μ`. The set of sites is arbitrary, since the
  proof of Lemma 13.4 uses the same functionals in a finite volume.

Statements (displays without a number): `BondKernelBounds.Stmt` (e.crit.kernels); `ReplicaDerivatives.Stmt`, the formulas for the derivatives of `χ_R` (lines 2397–2405);
`ReplicaIntegrationByParts.Stmt` (e.crit.parts1, e.crit.parts2).
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-- `J_R(x) = -(A + D_R)(x)` for `x ≠ 0` and `J_R(0) = 0` (line 2376), for `0 < R < ∞`. -/
def bondKernel (ε R : ℝ) (x : Site) : ℝ := if x = 0 then 0 else -(kineticKernel ε x + cutKernel ε R x)

section Replica

variable {X : Type*}

/-- `φ₊ = (φ + φ̃)/√2` for the pair `ψ = (φ, φ̃)` (line 2393). -/
def plusField (ψ : (X → ℝ) × (X → ℝ)) (x : X) : ℝ := (ψ.1 x + ψ.2 x) / √2

/-- `φ₋ = (φ - φ̃)/√2` for the pair `ψ = (φ, φ̃)` (line 2393). -/
def minusField (ψ : (X → ℝ) × (X → ℝ)) (x : X) : ℝ := (ψ.1 x - ψ.2 x) / √2

/-- `𝒯_{ij}[f] = ∑_{k,l} E[φ₊(k) φ₋(l) φ₊(i) φ₋(j) f]` (line 2399) for two independent fields `φ`, `φ̃` with the law `μ`. -/
def replicaSum (μ : Measure (X → ℝ)) (i j : X) (f : (X → ℝ) × (X → ℝ) → ℝ) : ℝ :=
  ∑' p : X × X, ∫ ψ, plusField ψ p.1 * minusField ψ p.2 * plusField ψ i * minusField ψ j * f ψ ∂μ.prod μ

end Replica

/-- **The kernels** (e.crit.kernels, line 2380; a display without a number). Paper: "for `x ≠ 0`, `K_{R_*}(x) ≤ C J_R(x)` (`R ≥ 2R_*`), `J_R(x) ≤ C K_{R_*}(x) + ∫_{R_*}^R α d_r K_r(x) dr/r`", "with
constants that depend on `R_*`".

Form. `C` is chosen after `R_* > 0` and before `ε`, `R` and `x`. The second bound holds for `R ≥ R_*`. -/
def BondKernelBounds.Stmt : Prop :=
  ∀ Rstar : ℝ, 0 < Rstar → ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (R : ℝ) (x : Site), x ≠ 0 →
    (2 * Rstar ≤ R → smoothingKernel Rstar x ≤ C * bondKernel ε R x) ∧
    (Rstar ≤ R →
      IntervalIntegrable (fun r => flowKernel ε r x / r) volume Rstar R ∧
      bondKernel ε R x ≤ C * smoothingKernel Rstar x + ∫ r in Rstar..R, flowKernel ε r x / r)

/-- **The derivatives of `χ_R` in terms of two copies** (display of line 2403, with lines 2397–2405; without a number). Paper: "for every function `f ≥ 0` of the absolute values it follows that
`𝒯_{ij}[f] ≥ 0`. Let `𝒯(i-j) := 𝒯_{ij}[1]`. … `-∂_λ χ_R = 𝒯(0)`, `∂_Q χ_R = ∑_i Q(i) 𝒯(i)`, `𝒯(i) ≤ χ_R²`."

Form. The functions `f` that the paper uses are even monomials in `φ₊(a)` and `φ₋(a)`; for these the double sum converges absolutely and is nonnegative (every term is). The second conclusion is the
inequality of Cauchy and Schwarz for the positive functional `𝒯₀₀` in lines 2431–2434. In finite volume `𝒯₀₀[f] ≥ 0` for every even `f ≥ 0` of `φ₊(0)`, `φ₋(0)` (apply `GinibreInequality` to the sites other than `0`). `Q ≥ 0` is even and summable, as in
(e.flow.law), and `∂_Q` is the derivative from the right at `s = 0`. The formula for `∂_λ` is for `g < ∞`; the others hold for the Ising model as well, where `𝒯(0) = 0`. The susceptibility is
differentiable in `λ` from both sides, since `χ_R` is finite near `λ`. -/
def ReplicaDerivatives.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
    let μ := cutLaw ε g lam R 0
    let T : Site → ℝ := fun i => replicaSum μ i 0 fun _ => 1
    (∀ (i j a : Site) (m n : ℕ),
      Summable (fun p : Site × Site =>
        ∫ ψ, plusField ψ p.1 * minusField ψ p.2 * plusField ψ i * minusField ψ j * (plusField ψ a ^ (2 * m) * minusField ψ a ^ (2 * n)) ∂μ.prod μ) ∧
      0 ≤ replicaSum μ i j fun ψ => plusField ψ a ^ (2 * m) * minusField ψ a ^ (2 * n)) ∧
    replicaSum μ 0 0 (fun ψ => plusField ψ 0 ^ 2) ^ 2 ≤ T 0 * replicaSum μ 0 0 (fun ψ => plusField ψ 0 ^ 4) ∧
    (∀ i j : Site, replicaSum μ i j (fun _ => 1) = T (i - j)) ∧
    (∀ i : Site, T i ≤ cutChi ε g lam R ^ 2) ∧
    (g < ⊤ → HasDerivAt (fun l => cutChi ε g l R) (-T 0) lam) ∧
    ∀ Q : Site → ℝ, (∀ x, 0 ≤ Q x) → (∀ x, Q (-x) = Q x) → Summable Q →
      Summable (fun i => Q i * T i) ∧ HasDerivWithinAt (perturbedChi ε g lam R Q) (∑' i : Site, Q i * T i) (Set.Ici 0) 0

/-- **Integration by parts for two copies** (e.crit.parts1, e.crit.parts2, line 2414; displays without a number). For `g < ∞` and `λ̄ = λ + A(0) + D_R(0)`:
`λ̄ 𝒯(i-j) + (g/2) 𝒯_{ij}[φ₋(j)² + 3φ₊(j)²] = χ_R + ∑_m J_R(j-m) 𝒯(i-m)`,
`(g/2) 𝒯₀₀[φ₊(0)⁴] ≤ 3𝒯(0) + |λ̄| 𝒯₀₀[φ₊(0)²] + ∑_m J_R(m) 𝒯_{m0}[φ₊(0)²]`.

Form. The sums over `m` converge absolutely; this is asserted, also in the inequality, where a divergent series would change its meaning. The last clause is "`φ₊` and `φ₋` are exchangeable" (line 2427), in
the form in which it is used. The convergence of the sums in `𝒯_{ij}` is `ReplicaDerivatives.Stmt`. -/
def ReplicaIntegrationByParts.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), 0 < g → g < ⊤ → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    let μ := cutLaw ε g lam R 0
    let T : Site → ℝ := fun i => replicaSum μ i 0 fun _ => 1
    let lamBar := lam + kineticKernel ε 0 + cutKernel ε R 0
    (∀ i j : Site,
      Summable (fun m => bondKernel ε R (j - m) * T (i - m)) ∧
      lamBar * T (i - j) + g.toReal / 2 * replicaSum μ i j (fun ψ => minusField ψ j ^ 2 + 3 * plusField ψ j ^ 2) =
        cutChi ε g lam R + ∑' m : Site, bondKernel ε R (j - m) * T (i - m)) ∧
    Summable (fun m => bondKernel ε R m * replicaSum μ m 0 fun ψ => plusField ψ 0 ^ 2) ∧
    g.toReal / 2 * replicaSum μ 0 0 (fun ψ => plusField ψ 0 ^ 4) ≤
      3 * T 0 + |lamBar| * replicaSum μ 0 0 (fun ψ => plusField ψ 0 ^ 2) +
        ∑' m : Site, bondKernel ε R m * replicaSum μ m 0 (fun ψ => plusField ψ 0 ^ 2) ∧
    replicaSum μ 0 0 (fun ψ => minusField ψ 0 ^ 2) = replicaSum μ 0 0 fun ψ => plusField ψ 0 ^ 2

/-! ### Checks -/

/-- Off the origin `bondKernel` is the interaction kernel of the core, for every mass. -/
theorem bondKernel_eq_interactionKernel (ε lam R : ℝ) {x : Site} (hx : x ≠ 0) : bondKernel ε R x = interactionKernel ε lam (cutKernel ε R) x := by
  simp [bondKernel, interactionKernel, hx]

/-- `φ(i)φ(j) - φ̃(i)φ̃(j) = φ₊(i)φ₋(j) + φ₋(i)φ₊(j)` (line 2401). -/
theorem sub_eq_plusField_mul_minusField {X : Type*} (ψ : (X → ℝ) × (X → ℝ)) (i j : X) :
    ψ.1 i * ψ.1 j - ψ.2 i * ψ.2 j = plusField ψ i * minusField ψ j + minusField ψ i * plusField ψ j := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ (0 : ℝ) := by positivity
  simp only [plusField, minusField]
  field_simp
  rw [pow_two, h]
  ring

end Phi44Eps
