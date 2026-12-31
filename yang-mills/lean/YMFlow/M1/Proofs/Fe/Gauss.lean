module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.M1.Proofs.Fe.Poly
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc02

public section

namespace YMFlow.M1.Fe

open YMFlow MeasureTheory

variable {N : ℕ}

/-- `Γ^Λ = (M^Λ)⁻¹` extended by zero is positive semidefinite on all the links. -/
theorem gammaT_posSemidef (p : BlockParams) (Lc Lf : ℕ+) (K : Kern)
    (hM : (stepMatT p Lc Lf K).PosDef) :
    (Matrix.of fun e e' : Link (Torus Lf) => gammaT p Lc Lf K e e').PosSemidef := by
  classical
  have hinv := hM.inv.posSemidef
  have hsymm : ∀ e e', gammaT p Lc Lf K e e' = gammaT p Lc Lf K e' e := fun e e' => by
    unfold gammaT
    by_cases h : ¬ inTreeT p.b e ∧ ¬ inTreeT p.b e'
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
      have h2 := congrFun (congrFun hM.isHermitian.inv.eq ⟨e', h.2⟩) ⟨e, h.1⟩
      simpa [Matrix.conjTranspose_apply] using h2
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext e e'
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact (hsymm e' e)
  · have := hinv.dotProduct_mulVec_nonneg (fun e : FreeT p.b Lf => x e.1)
    refine le_of_le_of_eq this ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply]
    rw [Lib.Gaussian.sum_free (b := p.b) _ (fun e he => ?_)]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Lib.Gaussian.sum_free (b := p.b) _ (fun e' he' => ?_)]
      · refine congrArg₂ _ rfl (Finset.sum_congr rfl fun e' _ => ?_)
        simp [gammaT, e.2, e'.2]
      · simp [gammaT, he']
    · simp [gammaT, he]

open ProbabilityTheory in
/-- The moment bound used for the coordinates of `Z^Λ`. -/
@[expose] noncomputable def Kmom (C : ℝ) (l : ℕ) : ℝ :=
  (max C 1) ^ l * (1 + ∫ y : ℝ, |y| ^ l ∂(gaussianReal 0 1))

open ProbabilityTheory in
theorem Kmom_nonneg (C : ℝ) (l : ℕ) : 0 ≤ Kmom C l := by
  unfold Kmom
  have : 0 ≤ ∫ y : ℝ, |y| ^ l ∂(gaussianReal 0 1) := integral_nonneg fun y => by positivity
  have h1 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  positivity

open ProbabilityTheory in
theorem moment_data (hMom : Facts.Gauss.MomentStmt) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (C : ℝ) (hC : ∀ i, S i i ≤ C) :
    (∀ i (l : ℕ), Integrable (fun x : EuclideanSpace ℝ ι => |x i| ^ l)
        (multivariateGaussian 0 S)) ∧
      ∀ i (l : ℕ), ∫ x : EuclideanSpace ℝ ι, |x i| ^ l ∂(multivariateGaussian 0 S) ≤ Kmom C l := by
  obtain ⟨_, hmom, _, _, _, hint⟩ := hMom ι 0 S hS
  have hone : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  refine ⟨fun i l => ?_, fun i l => ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · have := (hint i l (by exact_mod_cast hl)).1
      simpa [Real.rpow_natCast] using this
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [Kmom]
    · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      have h := hmom i l hl'
      simp only [PiLp.zero_apply, sub_zero, Real.rpow_natCast] at h
      rw [h]
      unfold Kmom
      have hm : 0 ≤ ∫ y : ℝ, |y| ^ l ∂(gaussianReal 0 1) := integral_nonneg fun y => by positivity
      have hSi : 0 ≤ S i i := hS.diag_nonneg
      have h2 : S i i ^ ((l : ℝ) / 2) ≤ (max C 1) ^ l := by
        calc S i i ^ ((l : ℝ) / 2) ≤ (max C 1) ^ ((l : ℝ) / 2) :=
              Real.rpow_le_rpow hSi ((hC i).trans (le_max_left _ _)) (by positivity)
          _ ≤ (max C 1) ^ (l : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hone (by linarith)
          _ = (max C 1) ^ l := Real.rpow_natCast _ _
      calc S i i ^ ((l : ℝ) / 2) * ∫ y : ℝ, |y| ^ l ∂(gaussianReal 0 1)
          ≤ (max C 1) ^ l * ∫ y : ℝ, |y| ^ l ∂(gaussianReal 0 1) :=
            mul_le_mul_of_nonneg_right h2 hm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open ProbabilityTheory in
/-- The coordinates of `Z^Λ` at the free links, as random variables for the Gaussian law. -/
theorem zeta_data (hMom : Facts.Gauss.MomentStmt) {b : ℕ} {L : ℕ+}
    (Γ : Link (Torus L) → Link (Torus L) → ℝ) (h : (Matrix.of Γ).PosSemidef) (C : ℝ)
    (hC : ∀ e, Γ e e ≤ C) :
    ZetaOK (fun (p : FreeT b L × LieIdx N) (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) =>
        x (p.1.1, p.2)) (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
      ∀ (p : FreeT b L × LieIdx N) (l : ℕ),
        ∫ x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N), |x (p.1.1, p.2)| ^ l
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) ≤ Kmom C l := by
  classical
  have hd := moment_data hMom (covMatT (N := N) Γ) (Lib.Misc.covMatT_posSemidef Γ h) C
    (fun i => by simpa [covMatT] using hC i.1)
  exact ⟨⟨fun p => by fun_prop, fun p l => hd.1 _ l⟩, fun p l => hd.2 _ l⟩

end YMFlow.M1.Fe
