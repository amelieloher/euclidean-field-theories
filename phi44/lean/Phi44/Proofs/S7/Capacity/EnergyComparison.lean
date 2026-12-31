module

public import Phi44.Proofs.S7.Capacity.Energy
public import Phi44.Proofs.S7.Capacity.Compensated
public import Phi44.Proofs.S7.Capacity.CutoffCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing cutoff capacities with trial energies

Paper lines 1054–1056, 1107–1108 and 1122–1126. The variational
energy is bounded by test fields and scales quadratically.
The minimizers of the capacity cutoffs have a controlled weighted cost.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

public theorem capacity_trial_homogeneous {X : Type} [Fintype X] (Q P : Matrix X X ℝ)
    (a : ℝ) (f u : X → ℝ) :
    capacityTrialEnergy Q P (a • f) (a • u) = a ^ 2 * capacityTrialEnergy Q P f u := by
  simp only [capacityTrialEnergy, ← smul_sub, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Homogeneity of the minimum energy. -/
public theorem capacity_minEnergy_homogeneous_of (hSq : CompletingSquare.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] (Q P : Matrix X X ℝ)
    (hQ : Q.PosDef) (hP : P.IsSymm) (hP₀ : FormLE 0 P)
    (a : ℝ) (f : X → ℝ) :
    capacityMinEnergy Q P (a • f) = a ^ 2 * capacityMinEnergy Q P f := by
  obtain ⟨u, hu, hmin⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ f
  obtain ⟨v, hv, hmin'⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ (a • f)
  rw [hu, hv]
  refine le_antisymm ((hmin' (a • u)).trans (capacity_trial_homogeneous Q P a f u).le) ?_
  by_cases ha : a = 0
  · subst a
    have hh := hP₀ v
    have hq := hQ.posSemidef.dotProduct_mulVec_nonneg v
    simpa only [capacityTrialEnergy, zero_mulVec, dotProduct_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_smul, sub_zero, star_trivial] using
      add_nonneg (show 0 ≤ v ⬝ᵥ (P *ᵥ v) by simpa only [zero_mulVec, dotProduct_zero] using hh)
        (show 0 ≤ v ⬝ᵥ (Q *ᵥ v) by simpa only [star_trivial] using hq)
  · have hh := mul_le_mul_of_nonneg_left (hmin (a⁻¹ • v)) (sq_nonneg a)
    rw [← capacity_trial_homogeneous Q P a f (a⁻¹ • v), smul_smul, mul_inv_cancel₀ ha, one_smul] at hh
    exact hh

/-- Minimum energy is bounded by any trial. -/
public theorem capacity_minEnergy_le_trial_of (hSq : CompletingSquare.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] (Q P : Matrix X X ℝ)
    (hQ : Q.PosDef) (hP : P.IsSymm) (hP₀ : FormLE 0 P) (f u : X → ℝ) :
    capacityMinEnergy Q P f ≤ capacityTrialEnergy Q P f u := by
  obtain ⟨v, hv, hmin⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ f
  rw [hv]
  exact hmin u

/-- A capacity at its minimizer is the normalized cutoff energy. -/
public theorem capacity_cutoff_minEnergy_of (hSq : CompletingSquare.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (ϱ δ : ℝ)
    (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N))
    (hAtt : CapacityAttained b ϱ δ D w) (y : TorusSite N) :
    let Q := -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    let P := D - δ • weightedLaplacian ϱ w
    Q.PosDef → P.IsSymm → FormLE 0 P →
    capacityMinEnergy Q P (blockCutoff b y) =
      (b : ℝ) ^ 2 / capacityConst * capacityWeight b ϱ δ D w y := by
  intro Q P hQ hP hP₀
  obtain ⟨u, hu, hval⟩ := hAtt y
  obtain ⟨v, hv, hvmin⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ (blockCutoff b y)
  have he : capacityTrialEnergy Q P (blockCutoff b y) v = capacityObjective b ϱ δ D w y u :=
    le_antisymm (hvmin u) (hu v)
  rw [hv, he, hval]
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hc : capacityConst ≠ 0 := by norm_num [capacityConst]
  field_simp [hc, hb]

/-- At each cutoff choose a minimizing trial and bound its weighted
square cost by the coarse envelope. -/
public theorem capacity_minimizer_cost_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∀ γ > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (_hb : Odd b),
      (2 * a) / (b : ℝ) ≤ r / 8 →
      ∀ δ Λ ϱ : ℝ, ∀ (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      IsWeight w → CurvatureBounds γ δ Λ ϱ D w →
      CapacityAttained b ϱ δ D w →
      let W := capacityWeight b ϱ δ D w
      (∀ y : TorusSite N, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) →
      (∀ y, 0 ≤ W y) →
      ∃ U : TorusSite N → TorusField (b * N),
        ∀ y, capacityObjective b ϱ δ D w y (U y) = (b : ℝ) ^ 2 / capacityConst * W y ∧
          capacityR r w (U y) ≤ C * (b : ℝ) ^ 2 * env (2 * a) W ![y] := by
  obtain ⟨B, hB, hP⟩ := capacity_P_cutoff_of hT hr ha
  intro γ hγ M hM
  obtain ⟨K, hK, hR⟩ := capacity_compensated_R_cost_of hΔ hr γ hγ
  have hc : 0 < capacityConst := by norm_num [capacityConst]
  let C := K * (capacityConst⁻¹ + B * M)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro b N _ _ hb hbr δ Λ ϱ D w hw hD hAtt W hmean hW
  choose U hU hval using hAtt
  refine ⟨U, fun y => ?_⟩
  have he := hval y
  change W y = capacityConst / (b : ℝ) ^ 2 * capacityObjective b ϱ δ D w y (U y) at he
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hval' : capacityObjective b ϱ δ D w y (U y) = (b : ℝ) ^ 2 / capacityConst * W y := by
    rw [he]
    field_simp [hc.ne', hb₀]
  refine ⟨hval', ?_⟩
  have hcut := hP b N hb hbr w (M • W) (fun x => (hw x).1) hmean y
  have hEnv : env (2 * a) (M • W) ![y] = M * env (2 * a) W ![y] := by
    simp only [env, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
  rw [hEnv] at hcut
  have hcost := hR (b * N) b δ Λ ϱ w (U y) (blockCutoff b y) D hw hD
  change capacityR r w (U y) ≤ K * (capacityObjective b ϱ δ D w y (U y) + capacityP r w (blockCutoff b y)) at hcost
  have hsingle : W y ≤ env (2 * a) W ![y] := by
    simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero]
    have hh := single_le_sum (f := fun z => W z * Real.exp (-(2 * a) * torusDist z y))
      (fun z _ => mul_nonneg (hW z) (Real.exp_pos _).le) (mem_univ y)
    simpa [torusDist, cdist] using hh
  rw [hval'] at hcost
  refine hcost.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) hcut) hK.le).trans_eq ?_)
  dsimp only [C]
  ring

end Phi44.Proofs
