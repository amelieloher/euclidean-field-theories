module

public import SigmaModel.Proofs.FieldLimit.Coupling.FieldTest
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.FieldTest

/-! # Choosing one joint smooth test from scalar graph approximations, L8186. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

variable {n R J : ℕ} [NeZero R]

/-- The coordinate release map for the finite family of tests. -/
def coordinateRelease (τ : Fin J → ℝ) (i : Fin (J * n)) : ℝ :=
  τ (finProdFinEquiv.symm i).1

/-- Joint smooth stopped tests with uniform value, generator and gradient
errors relative to a family of ambient field tests. -/
structure SmoothWindowTests (μ : Measure (Config (Site R R) n))
    (V : (Site R R → Amb n) → ℝ) (θ A B D : ℝ)
    (τ : Fin J → ℝ) (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (f : Fin J → E2 → ℝ) where
  G : ℝ × (Site R R → Amb n) → Amb (J * n)
  smooth : ContDiff ℝ (⊤ : ℕ∞) G
  value : ∀ (i : Fin J) (j : Fin n) t, t ∈ Icc 0 (τ i) →
    eLpNorm (fun q => G (t, ambient q) (finProdFinEquiv (i, j)) -
      Y (backwardProfile (τ i) (f i) t) (ambient q) j) 2 μ ≤ ENNReal.ofReal A
  drift : ∀ (i : Fin J) (j : Fin n) t, t ∈ Icc 0 (τ i) →
    eLpNorm (fun q => deriv (fun s => G (s, ambient q) (finProdFinEquiv (i, j))) t +
      θ * Bg.spinDiffusionGen V (fun w => G (t, w) (finProdFinEquiv (i, j))) (ambient q))
      2 μ ≤ ENNReal.ofReal B
  gradient : ∀ (i : Fin J) (j : Fin n) t, t ∈ Icc 0 (τ i) →
    eLpNorm (Real.sqrt θ • (realGradientArray (fun w => G (t, w) (finProdFinEquiv (i, j))) -
      realGradientArray (fun w => Y (backwardProfile (τ i) (f i) t) w j))) 2 μ ≤ ENNReal.ofReal D

/-- Pack the separately chosen scalar graph approximations without increasing
their coordinate error budgets. -/
theorem assemble_window_tests (μ : Measure (Config (Site R R) n))
    (V : (Site R R → Amb n) → ℝ) (θ A B D : ℝ)
    (τ : Fin J → ℝ) (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (f : Fin J → E2 → ℝ)
    (hscalar : ∀ (i : Fin J) (j : Fin n),
      ∃ G : ℝ × (Site R R → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
        ∀ t ∈ Icc 0 (τ i),
        eLpNorm (fun q => G (t, ambient q) -
          Y (backwardProfile (τ i) (f i) t) (ambient q) j) 2 μ ≤ ENNReal.ofReal A ∧
        eLpNorm (fun q => deriv (fun s => G (s, ambient q)) t +
          θ * Bg.spinDiffusionGen V (fun w => G (t, w)) (ambient q)) 2 μ ≤ ENNReal.ofReal B ∧
        eLpNorm (Real.sqrt θ • (realGradientArray (fun w => G (t, w)) -
          realGradientArray (fun w => Y (backwardProfile (τ i) (f i) t) w j)))
          2 μ ≤ ENNReal.ofReal D) :
    Nonempty (SmoothWindowTests μ V θ A B D τ Y f) := by
  classical
  choose G hG using hscalar
  let H : ℝ × (Site R R → Amb n) → Amb (J * n) :=
    fun p => WithLp.toLp 2 fun k => G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 p
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun k => (hG _ _).1)
  have he (i : Fin J) (j : Fin n) (p : ℝ × (Site R R → Amb n)) :
      H p (finProdFinEquiv (i, j)) = G i j p := by
    simp [H]
  exact ⟨⟨H, hH, fun i j t ht => by simpa only [he] using ((hG i j).2 t ht).1,
    fun i j t ht => by simpa only [he] using ((hG i j).2 t ht).2.1,
    fun i j t ht => by simpa only [he] using ((hG i j).2 t ht).2.2⟩⟩

/-- The named drift input and the anchored-value input supply the graph
approximations for every coordinate of the stopped family. -/
theorem construct_field_window {L : ℕ} [NeZero L] (hn : 3 ≤ n) (hR : 3 ≤ R)
    (β : ℝ) (hβ : 0 < β) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) (m : ℝ)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (θ η c₁ C : ℝ) (hθ : 0 < θ) (hη : 0 < η) (hc₁ : 0 ≤ c₁) (hC : 0 ≤ C)
    (hzero : ∀ f, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal C * eLpNorm f 1 volume)
    (hdual : ∀ (P : (ℝ≥0 → ℂ) → FunL2 (torusLaw β R R n) →L[ℂ] FunL2 (torusLaw β R R n)),
      Bg.Spectrum.IsFormCalculus (gradGraph (torusLaw β R R n)) P →
      ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ y a d : Fin n → FunL2 (torusLaw β R R n),
        (∀ j, (y j : Config (Site R R) n → ℂ) =ᵐ[torusLaw β R R n]
          fun q => (fieldSmooth (L := L) ρ c S k m ζ h f q j : ℂ)) ∧
        (∀ j, Bg.Spectrum.IsGenerator (gradGraph (torusLaw β R R n)) (y j) (a j)) ∧
        (∀ j, (d j : Config (Site R R) n → ℂ) =ᵐ[torusLaw β R R n]
          fun q => (fieldSmooth (L := L) ρ c S k m ζ h (fieldLap f) q j : ℂ)) ∧
        ENNReal.ofReal (Real.sqrt (∑ j, ‖P (fieldDualSymbol θ) (θ • a j - d j)‖ ^ 2)) ≤
          ENNReal.ofReal c₁ * fieldJet 4 f)
    (τ : Fin J → ℝ) (hτ : ∀ i, 0 < τ i) (f : Fin J → E2 → ℝ)
    (hf : ∀ i, ContDiff ℝ 10 (f i)) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ i j, j ≤ 10 → ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B)
    (hd : ∀ i t, t ∈ Icc 0 (τ i) → ContDiff ℝ 6 (backwardProfile (τ i) (f i) t) ∧
      ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ j (backwardProfile (τ i) (f i) t) x‖ ≤ D) :
    Nonempty (SmoothWindowTests (torusLaw β R R n) (fieldTorusPotential β R n) θ
      (c₁ * (5 * D) + η) (c₁ * (5 * (1 + ‖laplacianTrace‖) * D) + (1 + θ) * η)
      (c₁ * (5 * D) + Real.sqrt θ * η) τ
      (fieldSmoothAmbient (L := L) ρ c S k m ζ h) f) := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ) :=
    (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨P, hP⟩ := Bg.SpectrumCalculus.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) hcl
  apply assemble_window_tests
  intro i j
  exact smooth_field_backward hn hR hβ ρ c S k m ζ h hζ hh hm hy μ rfl P hP
    θ (τ i) η c₁ C hθ (hτ i) hη hc₁ hC hzero (hdual P hP)
    (hf i) hB hD (hb i) (hd i) j

/-- Enlarging the scalar error budgets preserves the chosen smooth tests. -/
def SmoothWindowTests.enlarge {μ : Measure (Config (Site R R) n)}
    {V : (Site R R → Amb n) → ℝ} {θ A B D A' B' D' : ℝ} {τ : Fin J → ℝ}
    {Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n} {f : Fin J → E2 → ℝ}
    (tests : SmoothWindowTests μ V θ A B D τ Y f)
    (ha : A ≤ A') (hb : B ≤ B') (hd : D ≤ D') :
    SmoothWindowTests μ V θ A' B' D' τ Y f :=
  ⟨tests.G, tests.smooth,
    fun i j t ht => (tests.value i j t ht).trans (ENNReal.ofReal_le_ofReal ha),
    fun i j t ht => (tests.drift i j t ht).trans (ENNReal.ofReal_le_ofReal hb),
    fun i j t ht => (tests.gradient i j t ht).trans (ENNReal.ofReal_le_ofReal hd)⟩

end SigmaModel.FieldCouplingProof
