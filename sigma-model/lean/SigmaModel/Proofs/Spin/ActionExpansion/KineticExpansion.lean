module

public import SigmaModel.Proofs.Spin.ActionExpansion.Kinetic
public import SigmaModel.Proofs.Spin.ActionExpansion.Templates
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead
public import SigmaModel.Proofs.Spin.ActionExpansion.Leading
public import SigmaModel.Proofs.Spin.ActionExpansion.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Tactic.Ring

/-!
# Folded kinetic expansion for SpinActionExpansion

L3254–L3260 and L3477. Each kinetic term contributes a quartic on the two
endpoints, transported to the torus with the exponential coefficient weight.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

open ObsTorus

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

def pairSelect (T : Periods G) (r : Lattice) (x : G)
    (j : Fin 2 × Fin n) : G × Fin n :=
  (x + T.proj (if j.1 = 0 then 0 else r), j.2)

omit [Fintype G] in
theorem pairSelect_injective (T : Periods G) (r : Lattice) (j : Fin 2 × Fin n) :
    Function.Injective (fun x => pairSelect T r x j) := by
  intro x y h
  exact add_right_cancel (congrArg Prod.fst h)

omit [Fintype G] in
theorem pairSelect_diameter (T : Periods G) (r : Lattice) (x : G) (i j : Fin 2 × Fin n) :
    T.dist (pairSelect T r x i).1 (pairSelect T r x j).1 ≤ euclNorm r := by
  refine (dist_le_offset_sub T x _ _).trans ?_
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
    simp [hi, hj, euclNorm_neg, show euclNorm 0 = 0 by simp [euclNorm], euclNorm_nonneg]

def pairGram (T : Periods G) (e : Sph n) (r : Lattice) (x : G)
    (z : G × Fin n → ℝ) : Fin 2 × Fin 2 → ℝ :=
  localGram (tangentFieldCLM e (z ∘ pairSelect T r x))

theorem pairGram_leading (T : Periods G) (e : Sph n) (r : Lattice) (x : G)
    (z : G × Fin n → ℝ) :
    fderiv ℝ (gramSpin (0 : Fin 2) 1) 0 (pairGram T e r x z) =
      -‖tangentFieldCLM e z x - tangentFieldCLM e z (x + T.proj r)‖ ^ 2 / 2 := by
  unfold pairGram
  rw [kinetic_linear]
  simp only [tangentFieldCLM_apply, spinChartProject, pairSelect, Function.comp_apply, ite_true,
    map_zero]
  simp

/-- The kinetic term after its quadratic, without the exponentially small
difference between the truncated and full kinetic kernels. -/
theorem kinetic_expansion (n : ℕ) (F : FormClass) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
        (κ : Lattice → ℝ) (_hκ : IsForm F κ) (σ : ℝ), 0 ≤ σ →
      (∑ r ∈ spinActionSites σ, spinActionKernel σ κ r) = 0 →
      ∀ e : Sph n, ∃ a₄ : (Fin 4 → G × Fin n) → ℝ,
        (∀ η o, 0 ≤ η → 4 * η ≤ F.rate →
          spinWickIncident (fun i j => T.dist i.1 j.1) η o a₄ ≤ B) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          let err := fun z : G × Fin n → ℝ =>
            (∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r / 2 *
              ((gramSpin 0 1 (s • pairGram T e r x z) - 1) / s -
                inner ℝ (tangentFieldCLM e z x) (tangentFieldCLM e z (x + T.proj r)))) -
              s * spinWickEval a₄ z
          ∀ z, ‖z‖ ≤ R →
            ErrorLe err z ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ 6)) := by
  classical
  let M : ℝ := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨δ, C, B, hδ, hC, hB, H⟩ := sum_analytic_templates
    (J := Fin 2 × Fin n) (E := Amb n) (gramSpin_analyticAt (0 : Fin 2) 1) M hM
  let W : ℝ := (Fintype.card (Fin 2 × Fin n) : ℝ) ^ 5 * B
  refine ⟨δ, (1 + max F.upper 0) * C, 1 + W * max F.upper 0, hδ, by positivity,
    by positivity, ?_⟩
  intro G' _ _ T κ hκ σ hσ hmass e
  let U := spinActionSites σ
  let k (r : Lattice) := spinActionKernel σ κ r / 2
  have hk : ∑ r ∈ U, k r = 0 := by
    simp only [k, ← Finset.sum_div, U, hmass, zero_div]
  have hT : ‖tangentFieldCLM (J := Fin 2) e‖ ≤ M :=
    (tangentFieldCLM_norm_le _).trans (by unfold M; linarith)
  choose A hA hErr using fun r : Lattice => H Finset.univ (pairSelect T r)
    (fun _ => tangentFieldCLM e) (fun _ _ => hT) (fun _ => k r) |k r|
    (abs_nonneg _) (fun _ _ => le_rfl)
  let a₄ := fun v => ∑ r ∈ U, A r v
  refine ⟨a₄, ?_, ?_⟩
  · intro η o hη hηrate
    refine (incident_sum_coefficients U A _ η o).trans ?_
    have hInc (r : Lattice) : spinWickIncident (fun i j => T.dist i.1 j.1) η o (A r) ≤
        W * (|spinActionKernel σ κ r| * Real.exp ((4 * η) * euclNorm r)) / 2 := by
      refine (hA r _ η (euclNorm r) hη (pairSelect_injective T r)
        (fun x _ i j => pairSelect_diameter T r x i j) o).trans_eq ?_
      simp only [W, k, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    refine (Finset.sum_le_sum fun r _ => hInc r).trans ?_
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    have hW : 0 ≤ W := by positivity
    have hs := mul_le_mul_of_nonneg_left (truncated_coeff_weight hκ σ (4 * η) hσ hηrate) hW
    have hmax := mul_le_mul_of_nonneg_left (le_max_left F.upper (0 : ℝ)) hW
    dsimp [U] at *
    linarith only [hs, hmax]
  · intro s R hs hR hsmall err z hz
    let E (r : Lattice) (v : G' × Fin n → ℝ) :=
      (∑ x, k r * ((gramSpin 0 1 (s • pairGram T e r x v) - 1) / s -
        fderiv ℝ (gramSpin (0 : Fin 2) 1) 0 (pairGram T e r x v))) -
        s * spinWickEval (A r) v
    have hE : err = fun v => ∑ r ∈ U, E r v := by
      funext v
      have hQuad := kinetic_quadratic_sum T U k hk (tangentFieldCLM e v)
      simp_rw [← pairGram_leading T e] at hQuad
      simp only [err, E, a₄, eval_sum_coefficients, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      rw [Finset.sum_comm (s := U) (t := Finset.univ)
          (f := fun r x => k r * ((gramSpin 0 1 (s • pairGram T e r x v) - 1) / s)),
        Finset.sum_comm (s := U) (t := Finset.univ)
          (f := fun r x => k r * fderiv ℝ (gramSpin (0 : Fin 2) 1) 0 (pairGram T e r x v)),
        hQuad]
    have he (r : Lattice) : ErrorLe (E r) z
        (Fintype.card G' * |k r| * (C * s ^ 2 * R ^ 6)) := by
      have h := hErr r s R hs hR hsmall z hz
      simpa [E, pairGram, gramSpin_zero, mul_assoc] using h
    rw [hE]
    refine (ErrorLe.sum U fun r _ => he r).mono ?_
    have hnorm : (∑ r ∈ U, |k r|) ≤ max F.upper 0 := by
      have h := truncated_coeff_weight hκ σ 0 hσ F.rate_pos.le
      simp only [zero_mul, Real.exp_zero, mul_one] at h
      simp only [k, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_div, U]
      linarith [le_max_left F.upper (0 : ℝ)]
    simp only [Finset.sum_mul] at *
    calc
      _ = (Fintype.card G' : ℝ) * (∑ r ∈ U, |k r|) * (C * s ^ 2 * R ^ 6) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (Fintype.card G' : ℝ) * (1 + max F.upper 0) * (C * s ^ 2 * R ^ 6) := by
        gcongr
        linarith
      _ = _ := by ring

end

end SigmaModel.SpinActionExpansion

