module

public import SigmaModel.Statements.FieldLimit.Mesh
public import SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
public import SigmaModel.Proofs.Bg.Paths.Completion.GaussCompletion

/-! # Joining the smooth stopped-test mesh and Gaussian completion, L8186–L8236. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.FieldCouplingProof

noncomputable section

variable {n R d : ℕ} [NeZero R] {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {β θ T : ℝ} {q : ℝ≥0 → Ω → Config (Site R R) n}

/-- The bracket density of the separately stopped smooth tests. -/
def stoppedBracket (θ : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (u : ℝ) (o : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if u ≤ min (τ i) (τ j) then
      2 * θ * ∑ x : Site R R, ∑ a : Fin n,
        fieldGradient (fun w => G (u, w) i) (q ((θ * u).toNNReal) o) (fun _ => (x, a)) *
        fieldGradient (fun w => G (u, w) j) (q ((θ * u).toNNReal) o) (fun _ => (x, a))
    else 0

/-- The unconditioned integrated bracket on one mesh interval. -/
def stoppedBracketStep (θ T : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (m : ℕ) (k : Fin (m + 1)) (o : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ u in Set.Icc (fieldMeshTime T m k.val)
    (fieldMeshTime T m (k.val + 1)), stoppedBracket θ τ G q u o i j

/-- The mesh-limit completion for smooth tests. The only estimate on the
unconditioned bracket needed here is its aggregate mean HS difference from
the target matrices, before conditioning on the mesh history. -/
theorem complete_stopped_tests (hterminal : FieldMeshTerminal.Stmt)
    (hcov : FieldMeshCovariance.Stmt)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hq : IsLangevin β R P q)
    (V : (Site R R → Amb n) → ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
    (τ : Fin d → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hVeq : ∀ x, V (ambient x) = torusEnergy β x)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hτ : ∀ i, τ i ∈ Set.Icc 0 T)
    (E : Ω → Amb n) (hE : Measurable E)
    (B : (m : ℕ) → Fin (m + 1) → Amb n → Matrix (Fin d) (Fin d) ℝ)
    (C : Amb n → Matrix (Fin d) (Fin d) ℝ) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hE₀ : ∀ m, @Measurable Ω (Amb n)
      (fieldMeshFiltration q hq.measurable θ T hθ hT m 0) _ E)
    (hB : ∀ m k, Measurable (B m k) ∧ ∀ᵐ o ∂P,
      (B m k (E o)).PosSemidef ∧ (B m k (E o)).trace ≤ K / (m + 1 : ℝ))
    (hC : ∀ m, (fun o => ∑ k, B m k (E o)) =ᵐ[P] fun o => C (E o))
    (hHint : ∀ m k, Integrable (completionPack ∘ stoppedBracketStep θ T τ G q m k) P)
    (hBint : ∀ m k, Integrable (fun o => completionPack (B m k (E o))) P)
    (hbudget : ∀ m, (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (stoppedBracketStep θ T τ G q m k o - B m k (E o))) ∂P) ≤ ENNReal.ofReal D) :
    ∃ γ : ProbabilityMeasure (Amb n × Amb d × Amb d),
      (γ : Measure (Amb n × Amb d × Amb d)).map (fun z => (z.1, z.2.1)) =
        P.map (fun o => (E o, fieldMeshTerminal θ T τ V G q o)) ∧
      (∀ (ξ : Amb d) (φ : Amb n → ℂ), Measurable φ →
        (∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) →
        (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))
          ∂(γ : Measure (Amb n × Amb d × Amb d))) =
          ∫ o, φ (E o) *
            Complex.exp ((-(∑ i, ∑ j, ξ i * C (E o) i j * ξ j) / 2 : ℝ) : ℂ) ∂P) ∧
      (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(γ : Measure (Amb n × Amb d × Amb d))) ≤
        ENNReal.ofReal (Real.sqrt d * D) := by
  let F := fieldMeshFiltration q hq.measurable θ T hθ hT
  let X := fieldMeshCentered P T F (fieldStoppedTest θ τ G q)
  let U := fieldMeshTerminal θ T τ V G q
  obtain ⟨hU, hX, hcenter, hlim⟩ :=
    hterminal n R d hn hR β θ T hβ hθ hT Ω P q hq V G τ hV hVeq hG hτ
  obtain ⟨hfour, hbracket⟩ := hcov n R d hn hR β θ T hβ hθ hT Ω P q hq G τ hG hτ
  have hBmeas (m : ℕ) (k : Fin (m + 1)) :
      @Measurable Ω _ (F m k.val) _ (fun o => completionPack (B m k (E o))) := by
    exact completionPack_measurable.comp ((hB m k).1.comp
      ((hE₀ m).mono ((F m).mono (Nat.zero_le k.val)) le_rfl))
  let A (m : ℕ) (k : Fin (m + 1)) (o : Ω) :=
    Matrix.of fun i j => condExp (F m k.val) P (fun x => X m k x i * X m k x j) o
  have hdiff := mesh_completion_discrepancy P F A (stoppedBracketStep θ T τ G q)
    (fun m k o => B m k (E o)) D hD hHint (fun m k => ⟨hBint m k, hBmeas m k⟩)
    hbudget hbracket
  exact Bg.GaussCompletion.proof P n d E U hE hU F X B C K D hK hD hE₀ hX hlim
    hcenter hB hC hfour hdiff

end

end SigmaModel.FieldCouplingProof
