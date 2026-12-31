module

public import SigmaModel.Proofs.Exp.WeightFactor.ReadGeometry
public import SigmaModel.Proofs.Exp.IntegralBase.SelectionTransfer
public import SigmaModel.Proofs.Exp.IntegralBase.OuterLocal
import SigmaModel.Statements.Exp.Assembly

/-! # Transfer of a small localized integrand jet through a common law (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory IntegralBase
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (Y : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))

local notation "B" => Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "I" => readSites Y B C
local notation "I₀" => physicalSites Y B C
local notation "ηType" => Config (Y.fixed B m) n
local notation "ZType" => (Y.free B m × Fin n → ℝ)

@[expose] noncomputable def pullTest (Ψ : Config G' n → Config G n → 𝕜)
    {j : ℕ} (A : Fin j → G' → Skew n) (V : Config G' n) (q : Config G n)
    (z : Fin j → ℝ) : 𝕜 :=
  Ψ (rotateSpins A z V) (Y.moveInput (I₀ ∪ Y.fixed B m) A z q)

@[expose] noncomputable def integrateTest
    (Ψ : Config G' n → Config G n → 𝕜) (η : ηType) (V : Config G' n) : 𝕜 :=
  ∫ Z, Ψ V (Y.sample B m V η Z) ∂Y.noise n B m

/-- Properties of a test of the moving Gaussian law on the read region. -/
structure LawTest (r : ℕ) (Ψ : Config G' n → Config G n → 𝕜) : Prop where
  output : ∀ q, DependsOn (fun V => Ψ V q) (B : Set G')
  measurable : Measurable fun p : Config G' n × Config G n => Ψ p.1 p.2
  input : ∀ V, DependsOn (Ψ V) ((I ∪ Y.fixed B m : Finset G) : Set G)
  cutoff : ∀ V q, Ψ V q ≠ 0 → ∀ x ∈ I₀, Y.turnSq V q x ≤ (3*Y.Kc*Y.u)^2
  smooth : ∀ V, readGood Y C V → ∀ q j (A : Fin j → G' → Skew n),
    ContDiffAt ℝ r (pullTest Y C Ψ A V q) 0
  bounded : ∃ M, ∀ V, readGood Y C V → ∀ q j, j ≤ r →
    ∀ A : Fin j → G' → Skew n, UnitDirections Y A →
    ‖iteratedFDeriv ℝ j (pullTest Y C Ψ A V q) 0 (fun i => Pi.single i 1)‖ ≤ M

/-- The two density statements specialized to a fixed read region. -/
structure LawTransfer (r md : ℕ) (Cd : ℝ) : Prop where
  smooth : ∀ Ψ, LawTest Y C r Ψ → ∀ V, readGood Y C V → ∀ η j (A : Fin j → G' → Skew n),
    ContDiffAt ℝ r (fun z => integrateTest Y C Ψ η (rotateSpins A z V)) 0
  bound : ∀ Ψ, LawTest Y C r Ψ → ∀ V, readGood Y C V → ∀ η (Φ : ZType → ℝ),
    (∀ Z j, j ≤ r → ∀ A : Fin j → G' → Skew n, UnitDirections Y A →
      ‖iteratedFDeriv ℝ j (pullTest Y C Ψ A V (Y.sample B m V η Z)) 0
        (fun i => Pi.single i 1)‖ ≤ Φ Z) →
    Integrable (fun Z => Φ Z*(1+noiseSize Y C V Z)^md) (Y.noise n B m) →
    ∀ j ≤ r, ∀ A : Fin j → G' → Skew n, UnitDirections Y A →
      ‖iteratedFDeriv ℝ j (fun z => integrateTest Y C Ψ η (rotateSpins A z V)) 0
        (fun i => Pi.single i 1)‖ ≤
        Cd*(Y.big+(I).card)^md * ∫ Z, Φ Z*(1+noiseSize Y C V Z)^md ∂Y.noise n B m

/-- Constant derivative majorants give the common Gaussian moment times the input tolerance. -/
theorem common_marginal_jet {r md : ℕ} {Cd M ε : ℝ}
    (hCd : 0 ≤ Cd) (hbig : 0 ≤ Y.big) (hε : 0 ≤ ε)
    (hLaw : LawTransfer Y C r md Cd) (Ψ : Config G' n → Config G n → 𝕜)
    (hΨ : LawTest Y C r Ψ) (V : Config G' n) (hV : readGood Y C V) (η : ηType)
    (hd : ∀ q j, j ≤ r → ∀ A : Fin j → G' → Skew n, UnitDirections Y A →
      ‖iteratedFDeriv ℝ j (pullTest Y C Ψ A V q) 0 (fun i => Pi.single i 1)‖ ≤ ε)
    (hi : Integrable (fun Z => (1+noiseSize Y C V Z)^md) (Y.noise n B m))
    (hm : ∫ Z, (1+noiseSize Y C V Z)^md ∂Y.noise n B m ≤ M) :
    SigmaModel.JetAt r Y.u' (integrateTest Y C Ψ η) V
      (Cd*(Y.big+(I).card)^md*M*ε) := by
  refine ⟨fun j A => hLaw.smooth Ψ hΨ V hV η j A,fun j hj A hA => ?_⟩
  have H := hLaw.bound Ψ hΨ V hV η (fun _ => ε)
    (fun Z j hj A hA => hd _ j hj A hA) (hi.const_mul ε) j hj A hA
  rw [integral_const_mul] at H
  refine H.trans ?_
  calc
    _ ≤ Cd*(Y.big+(I).card)^md * (ε*M) := by
      gcongr
    _ = _ := by ring

/-- Specialize the density estimates to the selection's two read sets. -/
theorem law_transfer_uniform (hSmooth : DensityTransferSmooth.Stmt)
    (hBound : DensityTransferBound.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun md K r _ _ X => ∀ C, LawTransfer X C r md K := by
  obtain ⟨_, L₁, P₁, h₁⟩ := hSmooth n Cl hn hCl
  obtain ⟨md, L₂, P₂, h₂⟩ := hBound n Cl hn hCl
  refine ⟨md,max (max L₁ L₂) 1,max P₁ P₂,?_⟩
  intro L hL σ a
  obtain ⟨W₁,hW₁,h₁⟩ := h₁ L ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) σ a
  obtain ⟨W₂,_,h₂⟩ := h₂ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) σ a
  refine ⟨max W₁ W₂,hW₁.trans (le_max_left _ _),?_⟩
  intro W hW
  obtain ⟨K₁,hK₁,h₁⟩ := h₁ W ((le_max_left _ _).trans hW)
  obtain ⟨K₂,_,h₂⟩ := h₂ W ((le_max_right _ _).trans hW)
  refine ⟨max K₁ K₂,hK₁.trans (le_max_left _ _),?_⟩
  intro Kc hKc
  obtain ⟨C₁,hC₁,h₁⟩ := h₁ Kc ((le_max_left _ _).trans hKc)
  obtain ⟨C₂,hC₂,h₂⟩ := h₂ Kc ((le_max_right _ _).trans hKc)
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro P hP
  obtain ⟨H₁,h₁⟩ := h₁ P ((le_max_left _ _).trans hP)
  obtain ⟨H₂,h₂⟩ := h₂ P ((le_max_right _ _).trans hP)
  refine ⟨max (max H₁ H₂) 2,?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ heq hreg C
  have hS := h₁ H ((le_max_left _ _).trans ((le_max_left _ _).trans hH)) k hk X₀ hX₀
    𝕜 G G' X r δ κ heq (hreg.mono (le_max_left _ _))
  have hD := h₂ H ((le_max_right _ _).trans ((le_max_left _ _).trans hH)) k hk X₀ hX₀
    𝕜 G G' X r δ κ heq (hreg.mono (le_max_right _ _))
  let Sset := X.selections.support C
  let marks := StepOn.patternOf C
  let read := readSites X Sset C
  let read₀ := physicalSites X Sset C
  have hI₀ := physical_subset_read X Sset C
  have hI := read_subset_free X Sset C
  refine ⟨?_,?_⟩
  · intro Ψ hΨ V hV η j A
    exact hS Sset marks η read₀ read Ψ V hI₀ hI hV hΨ.output hΨ.measurable hΨ.input
      hΨ.cutoff hΨ.smooth hΨ.bounded j A
  · intro Ψ hΨ V hV η Φ hΦ hInt j hj A hA
    have H := hD Sset marks η read₀ read Ψ Φ V hI₀ hI hV hΨ.output hΨ.measurable hΨ.input
      hΨ.cutoff hΨ.smooth hΨ.bounded hΦ hInt j hj A hA
    refine H.trans ?_
    have hΦ₀ (Z : X.free Sset marks × Fin n → ℝ) : 0 ≤ Φ Z := by
      exact (norm_nonneg _).trans (hΦ Z 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i))
    have hInt₀ : 0 ≤ ∫ Z, Φ Z*(1+noiseSize X C V Z)^md ∂X.noise n Sset marks :=
      integral_nonneg fun Z => by positivity [hΦ₀ Z,noiseSize_nonneg X C V Z]
    have hbig : 0 ≤ X.big := by
      rw [heq]
      exact zero_le_one.trans (hX₀.isNormal (by omega)
        ((le_max_right _ _).trans hL) ((le_max_right _ _).trans hH)).big
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (by positivity) _)) hInt₀

end SigmaModel.WeightFactor

