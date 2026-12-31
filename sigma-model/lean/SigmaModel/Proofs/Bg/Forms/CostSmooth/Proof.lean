module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Law
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Source
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Rotation

/-!
# CostSmooth

The smooth positive rotation-invariant conditional cost on the outer neighbours of a box,
as required at L5862–L5869.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

open FormCalc CostSmooth

namespace CostSmooth

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Normalized exponential laws transform covariantly under rotations of the potential. -/
theorem normalizedLaw_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {U V : (ι → Amb n) → ℝ} (hV : Continuous V)
    (h : ∀ u, V (fun x => g (u x)) = U u) :
    MeasurePreserving (rotConfig g) (expLaw (normalizedPotential U))
      (expLaw (normalizedPotential V)) := by
  have hg : MeasurePreserving (rotConfig g : Config ι n → Config ι n)
      (productUnif ι n) (productUnif ι n) :=
    ProductRotation.proof n (fun _ : ι => g)
  have he : MeasurableEmbedding (rotConfig g : Config ι n → Config ι n) :=
    (rotationEquiv g).measurableEmbedding
  have hp : partition V = partition U := by
    unfold partition
    rw [← hg.integral_comp he]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change Real.exp (-V (fun x => g (ambient q x))) = Real.exp (-U (ambient q))
      rw [h]
  refine ⟨hg.measurable, ?_⟩
  have hm : Measurable (fun q : Config ι n =>
      ENNReal.ofReal (Real.exp (-normalizedPotential V (ambient q)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((hV.add continuous_const).comp
        Codifferential.continuous_ambient).neg).measurable
  unfold expLaw
  rw [← LawTower.map_withDensity_comp hg hm]
  congr 1
  apply congrArg (productUnif ι n).withDensity
  funext q
  change ENNReal.ofReal (Real.exp (-(U (ambient q) + Real.log (partition U)))) =
    ENNReal.ofReal (Real.exp (-(V (fun x => g (ambient q x)) + Real.log (partition V))))
  rw [h, hp]

variable {t w : ℕ}

/-- The energy before normalization, with arbitrary ambient exterior spins. -/
private noncomputable def boundaryPotential (β : ℝ) (Q X : Finset (Site t w))
    (u : X → Amb n) : (Q → Amb n) → ℝ :=
  pairPotential β (bondCount (Subtype.val : Q → Site t w)) (ambientExterior Q X u)

private theorem boundaryPotential_smooth (β : ℝ) (Q X : Finset (Site t w)) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (X → Amb n) × (Q → Amb n) => boundaryPotential β Q X z.1 z.2) := by
  unfold boundaryPotential
  have he : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (X → Amb n) × (Q → Amb n) => ambientExterior Q X z.1) :=
    (ambientExterior_smooth (n := n) Q X).comp contDiff_fst
  have hpair : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (X → Amb n) × (Q → Amb n) => (ambientExterior Q X z.1, z.2)) :=
    he.prodMk contDiff_snd
  let G : (Q → Amb n) × (Q → Amb n) → ℝ :=
    fun z => pairPotential β (bondCount (Subtype.val : Q → Site t w)) z.1 z.2
  let F : (X → Amb n) × (Q → Amb n) → (Q → Amb n) × (Q → Amb n) :=
    fun z => (ambientExterior Q X z.1, z.2)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) G :=
    pairPotential_joint_smooth (ι := Q) (n := n) β (bondCount (Subtype.val : Q → Site t w))
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) F := hpair
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (G ∘ F)
  exact hg.comp hf

private theorem boundaryPotential_continuous (β : ℝ) (Q X : Finset (Site t w))
    (u : X → Amb n) : Continuous (boundaryPotential β Q X u) := by
  unfold boundaryPotential pairPotential
  fun_prop

private noncomputable def boundaryTrace (β pen : ℝ) (Q X : Finset (Site t w))
    (u : X → Amb n) : ℝ :=
  traceCost (expLaw (normalizedPotential (boundaryPotential β Q X u))) pen

private theorem boundaryTrace_smooth (hn : 0 < n) (β pen : ℝ) (hp : 0 < pen)
    (Q X : Finset (Site t w)) (hcard : 0 < Fintype.card Q) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (boundaryTrace (n := n) β pen Q X) :=
  smooth_trace_cost hcard _ (normalizedPotential_smooth hn _
    (boundaryPotential_smooth β Q X)) pen hp

private theorem boundaryTrace_positive (hn : 2 ≤ n) (β pen : ℝ) (hp : 0 < pen)
    (Q X : Finset (Site t w)) (hcard : 0 < Fintype.card Q) (u : X → Amb n) :
    0 < boundaryTrace β pen Q X u := by
  have hν := normalizedLaw_probability (by omega : 0 < n)
    (boundaryPotential_continuous β Q X u)
  exact trace_cost_positive hn hcard (IsProbabilityMeasure.ne_zero _) pen hp

private theorem boundaryTrace_local (β pen : ℝ) (Q X : Finset (Site t w)) (u v : X → Amb n)
    (h : ∀ x : X, (x : Site t w) ∈ exteriorNeighbours Q → u x = v x) :
    boundaryTrace β pen Q X u = boundaryTrace β pen Q X v := by
  simp only [boundaryTrace, boundaryPotential, ambientExterior_local Q X u v h]

private theorem boundaryTrace_agrees (hn : 0 < n) (β pen : ℝ) (Q X : Finset (Site t w))
    (hX : exteriorNeighbours Q ⊆ (X : Set (Site t w))) (η : Config (Site t w) n) :
    boundaryTrace β pen Q X (fun x => (η x : Amb n)) = traceCost (condLaw β Q η) pen := by
  simp only [boundaryTrace, boundaryPotential, ambientExterior_agrees Q X hX η,
    ← condLaw_normalizedPotential hn β Q η]

private theorem boundaryTrace_rotate (hn : 0 < n) (β pen : ℝ) (hp : 0 < pen)
    (Q X : Finset (Site t w)) (hcard : 0 < Fintype.card Q)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : X → Amb n) :
    boundaryTrace β pen Q X (fun x => g (u x)) = boundaryTrace β pen Q X u := by
  have he (v : Q → Amb n) :
      boundaryPotential β Q X (fun x => g (u x)) (fun x => g (v x)) =
        boundaryPotential β Q X u v := by
    simp only [boundaryPotential, ambientExterior_rotate, pairPotential_rotate]
  have hc := boundaryPotential_continuous β Q X (fun x => g (u x))
  have hm := normalizedLaw_rotate g hc he
  have := normalizedLaw_probability hn (boundaryPotential_continuous β Q X u)
  have := normalizedLaw_probability hn hc
  exact traceCost_rotate hcard g hm pen hp

end CostSmooth

theorem CostSmooth.proof : CostSmooth.Stmt := by
  intro n t w hn β pen _ hp Q X hQ hX
  have hn₀ : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hcard : 0 < Fintype.card Q := by simpa using Finset.card_pos.mpr hQ
  let F := boundaryTrace (n := n) β pen Q X
  have hpos := boundaryTrace_positive hn₂ β pen hp Q X hcard
  have hs := boundaryTrace_smooth hn₀ β pen hp Q X hcard
  refine ⟨fun u => -Real.log (F u), (hs.log fun u => (hpos u).ne').neg, ?_, ?_, ?_⟩
  · intro u v h
    exact congrArg (fun r : ℝ => -Real.log r) (boundaryTrace_local β pen Q X u v h)
  · intro η
    change Real.exp (-(-Real.log (F (fun x => (η x : Amb n))))) = _
    rw [neg_neg, Real.exp_log (hpos _)]
    exact boundaryTrace_agrees hn₀ β pen Q X hX η
  · intro g u
    exact congrArg (fun r : ℝ => -Real.log r) (boundaryTrace_rotate hn₀ β pen hp Q X hcard g u)

end SigmaModel.Bg
