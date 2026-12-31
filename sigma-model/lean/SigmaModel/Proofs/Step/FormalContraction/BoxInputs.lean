module

public import SigmaModel.Proofs.Step.FormalContraction.Data
public import SigmaModel.Proofs.Step.FormalContraction.DifferenceNorm
public import SigmaModel.Proofs.Step.FormalContraction.Contraction
public import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds

/-!
# Diagonal identities and difference estimates for the invariant box
L1970–L1986 and L6845–L6857.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

noncomputable def boxInput (𝒞 : StepClass) (n : ℕ) (g : StepGrid)
    (sym : Finset (Bool × Bool × Bool)) (O : StepOps Lattice Lattice) (a : PolyCoef) :
    FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,𝒞.c₀,sym,a⟩

noncomputable def boxOutput (𝒞 : StepClass) (n : ℕ) (g : StepGrid)
    (sym : Finset (Bool × Bool × Bool)) (O : StepOps Lattice Lattice) (a : PolyCoef) :
    FormalOutput := formalStep (boxInput 𝒞 n g sym O a)

theorem boxInput_eq (𝒞 : StepClass) (n : ℕ) (g : StepGrid)
    (sym : Finset (Bool × Bool × Bool)) (O : StepOps Lattice Lattice) (a : PolyCoef) :
    formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane = boxInput 𝒞 n g sym O a := by
  simp [formalInput,StepOps.fold_plane,boxInput]

noncomputable def diagonalFamily (𝒞 : StepClass) (n : ℕ) (g : StepGrid)
    (sym : Finset (Bool × Bool × Bool)) (O : StepOps Lattice Lattice) (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ :=
  coefFamily p.2 (predictionSlot (boxInput 𝒞 n g sym O 0) 0 p a)

/-- Uniform diagonal identification on any coefficient box. -/
def DiagonalFormulaAt (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (σ : ℕ × ℕ → ℝ) : Prop :=
  ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
    ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      O.IsAdapted 𝒞 g sym κ C ε ε' →
      ∀ (U : ℝ) (a a' : PolyCoef), InBox σ (fun _ => U) a → InBox σ (fun _ => U) a' →
      ∀ p ∈ polyOrders, (∀ q ∈ polyOrders, polyRank q < polyRank p →
        a q.1 q.2 = a' q.1 q.2) →
      (boxOutput 𝒞 n g sym O a).poly p.1 p.2 - (boxOutput 𝒞 n g sym O a').poly p.1 p.2 =
        diagonalFamily 𝒞 n g sym O p (a p.1 p.2-a' p.1 p.2)

/-- Comparison of the diagonal with a fixed input tensor and changed kernels. -/
def DiagonalComparisonAt (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (σ : ℕ × ℕ → ℝ) (c' : ℝ) : Prop :=
  ∀ U : ℝ, 0 < U → ∃ D : ℝ, 0 < D ∧
    ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
      ∀ (O O' : StepOps Lattice Lattice) (κ κ' : Lattice → ℝ) (C C' : Lattice → Lattice → ℝ)
        (ε ε' ε₁ ε₁' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        O'.IsAdapted 𝒞 g sym κ' C' ε₁ ε₁' →
        ∀ p ∈ polyOrders, ∀ (f : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) (t : ℝ),
          FamilyLe (σ p) U f → 0 ≤ t →
          (O.sub O').SmallOn g Periods.plane Periods.plane c' t →
          FamilyLe (σ p) (D*t)
            (diagonalFamily 𝒞 n g sym O p f-diagonalFamily 𝒞 n g sym O' p f)

theorem diagonal_formula (hExact : FormalExact.Stmt) (hBounds : FormalBounds.Stmt)
    (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (σ : ℕ × ℕ → ℝ) (K c B : ℝ) (hK : 0 ≤ K)
    (hc : 0 < c) (hσ : ∀ p, 0 < σ p)
    (hKernel : ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
        (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        O.SmallOn g Periods.plane Periods.plane c B)
    (hRows : ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side →
      g.side ≤ Λ → ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        (∀ p, PredictionRows g O.pred (σ p) K) ∧ (∀ x, HasSum (O.pred x) 1) ∧
          ∀ x μ, HasSum (fun Y => O.pred x Y * g.centre Y μ) (x μ)) :
    DiagonalFormulaAt 𝒞 n ℓ₀ Λ σ := by
  intro g sym hℓ hΛ O κ C ε ε' hO U a a' ha ha'
  obtain ⟨hR,hMass,hAffine⟩ := hRows g sym hℓ hΛ O κ C ε ε' hO
  have hData := adapted_diagonal_data hExact hBounds 𝒞 g sym O κ C ε ε' hO n
    σ K U c B hσ hK hc (hKernel g sym hℓ hΛ O κ C ε ε' hO) hR hMass hAffine a a' ha ha'
  intro p hp hEarlier
  exact hData.output_family p hp hEarlier

private theorem block_card_upper (g : StepGrid) (hg : g.IsLawful) {Λ : ℕ} (hΛ : g.side ≤ Λ) :
    (g.block.card : ℝ) ≤ 25*(Λ : ℝ)^2 := by
  have h := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe] at h
  have he : (ObsEnergy.blockBox g.side).card = (4*g.side+1)^2 := by
    simp [ObsEnergy.blockBox,Pi.card_Icc,Int.card_Icc]
    omega
  rw [he] at h
  have hh : (g.block.card : ℝ) ≤ (4*(g.side : ℝ)+1)^2 := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have h2 : (g.side : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have he' : 4*(g.side : ℝ)+1 ≤ 5*(Λ : ℝ) := by linarith
  exact hh.trans (by nlinarith [pow_le_pow_left₀ (by positivity) he' 2])

theorem diagonal_comparison (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (σ : ℕ × ℕ → ℝ)
    (σ₀ K c' : ℝ) (hK : 0 ≤ K) (hc' : 0 < c')
    (hσ : ∀ p, 0 ≤ σ p ∧ σ p ≤ σ₀ ∧ σ p ≤ c'/2)
    (hRows : ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side →
      g.side ≤ Λ → ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        ∀ p, PredictionRows g O.pred (σ p) K) :
    DiagonalComparisonAt 𝒞 n ℓ₀ Λ σ c' := by
  intro U hU
  let B := differenceFactor K σ₀ c'
  let C := 1 + 2*polyWeight σ₀ (1,0)^2
  let D := 1 + C*(25*(Λ : ℝ)^2*(3*B^3*U))
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro g sym hℓ hΛ O O' κ κ' C₀ C₀' ε ε' ε₁ ε₁' hO hO' p hp f t hf ht hdiff
  let I := boxInput 𝒞 n g sym O 0
  let J := boxInput 𝒞 n g sym O' 0
  have hg := hO.regular.grid.lawful
  have hh : p.2 ≤ 3 := by
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have hR := hRows g sym hℓ hΛ O κ C₀ ε ε' hO p
  have hR' := hRows g sym hℓ hΛ O' κ' C₀' ε₁ ε₁' hO' p
  have hDot := mk_dotDifferenceData (I := I) (J := J) rfl rfl hg rfl rfl
    (hO.symm.imp id And.left) (hσ p).1 (hσ p).2.1 (hσ p).2.2 hK hc' ht hR hR' hdiff.pred
  have hF := predictionSlot_family_difference (I := I) (J := J) rfl rfl rfl rfl hg rfl
    (hσ p).1 hDot hR hR' hK p f hf
  apply bound_mono hF
  have hCσ : 1+2*polyWeight (σ p) (1,0)^2 ≤ C := by
    have hW := pow_le_pow_left₀ (by unfold polyWeight; positivity)
      (polyWeight_mono (hσ p).2.1 (1,0)) 2
    dsimp [C]
    linarith
  have hpow : B^p.2 ≤ B^3 := pow_le_pow_right₀ hB hh
  have hh' : (p.2 : ℝ) ≤ 3 := by exact_mod_cast hh
  calc
    _ ≤ C*(25*(Λ : ℝ)^2*(3*B^3*t*U)) := by
      refine mul_le_mul hCσ (mul_le_mul (block_card_upper g hg hΛ)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hh' hpow (by positivity) (by norm_num)) ht) hU.le)
        (by positivity) (by positivity)) (by positivity) hC
    _ = (C*(25*(Λ : ℝ)^2*(3*B^3*U)))*t := by ring
    _ ≤ D*t := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) ht

end SigmaModel.FormalContraction
