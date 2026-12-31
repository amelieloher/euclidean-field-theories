module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartEnergy

/-! # The clipped energy on marked outputs uses the same value-only comparison (L7087–L7092). -/

public section

namespace SigmaModel.WeightFactor.ChartPair

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {K w : ℝ}

local notation "P" => ChartPair X₀ 0 K w
local notation "tol" => (ChartPair.t : P → ℝ)
local notation "Param" => (Fin 0 → ℝ)

private theorem singleton_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Param → V) {B : ℝ} (hB : ‖f 0‖ ≤ B) : LiftFlatScore.JetAt 0 f 0 B := by
  have he : f = fun _ => f 0 := by
    funext z
    exact congrArg f (Subsingleton.elim z 0)
  rw [he]
  exact (LiftFlatScore.JetAt.const 0 _ 0).mono hB

private theorem common_value {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : P → Param → V} {B : ℝ} (hB : 0 ≤ B) (he : ∀ p z, f p z = g p z)
    (h : ∀ p, ‖f p 0‖ ≤ B) : UniformJets 0 tol f g := by
  have he' : f = g := funext fun p => funext (he p)
  rw [← he']
  exact UniformJets.of_common hB (fun p => singleton_jet _ (h p))

private theorem diff_bound (T : Periods G') (V : Config G' n) (e : EdgeOf G') :
    ‖T.diff V e‖ ≤ 2 := by
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by simp; norm_num)

open Classical in
/-- The three extra clip-dependent inputs are common at fixed output and input spins,
including equality at the clipping threshold. -/
theorem clipped_energy_inputs (B : Finset G') (choice : P → G' → Option Lattice)
    (hK : 0 ≤ K) (hw : 0 ≤ w) :
    EnergyPairInputs (r := 0) (d := tol)
      (fun p => p.energy B (choice p) true) (fun p => p.energy' B (choice p) true) := by
  have H := energy_inputs (r := 0) B choice hK hw
  refine ⟨H.sqrt,H.root,H.root',H.isoM,H.isoN,H.mask,?_,H.grad,H.grad',H.obs,?_,H.surrogate,?_⟩
  · intro e
    apply common_value (B := 1) zero_le_one
    · intro p z
      change p.X.T'.mask p.X.S.rStar p.X.u' (p.output z) e =
        p.Y.T'.mask p.Y.S.rStar p.Y.u' (p.output z) e
      rw [← p.common.rStar,p.common.same]
    · intro p
      change ‖p.X.T'.mask p.X.S.rStar p.X.u' (p.output 0) e‖ ≤ 1
      unfold Periods.mask
      split <;> norm_num
  · intro e
    apply common_value (B := 2) (by norm_num)
    · intro p z
      simp only [clippedGradient,EnergyData.Long,ChartPair.energy,ChartPair.energy',
        regionalEnergy]
      rw [p.common.same]
    · intro p
      simp only [clippedGradient,EnergyData.Long,ChartPair.energy,regionalEnergy,true_and]
      split
      · rename_i hl
        have hpos := lt_of_le_of_lt p.u'Bound.1 hl
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg p.u'Bound.1 hpos.le),
          div_mul_cancel₀ _ hpos.ne']
        linarith [p.u'Bound.2]
      · exact diff_bound _ _ _
  · intro e
    apply common_value (B := 3) (by norm_num)
    · intro p z
      simp only [EnergyData.C,EnergyData.Long,ChartPair.energy,ChartPair.energy',regionalEnergy]
      rw [← p.common.c₀,← p.common.dStar,p.common.same]
    · intro p
      simp only [EnergyData.C,EnergyData.Long,ChartPair.energy,regionalEnergy,true_and]
      split
      · rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        have hcd : |p.X.S.c₀-p.X.S.dStar| ≤ 1 := abs_le.mpr
          ⟨by linarith [p.c₀Bound.1,p.dBound.2],by linarith [p.c₀Bound.2,p.dBound.1]⟩
        have hu := p.u'Bound
        have hgrad := diff_bound p.X.T' (p.output 0) (e : EdgeOf G')
        simp only [abs_mul,abs_div,abs_of_nonneg hu.1,abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg p.c₀Bound.1,abs_of_nonneg (pow_nonneg hu.1 2),
          abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        have h1 := mul_le_mul (mul_le_mul hcd hu.2 hu.1 zero_le_one) hgrad
          (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)*1)
        have h2 := mul_le_mul p.c₀Bound.2
          (pow_le_pow_left₀ hu.1 hu.2 2) (sq_nonneg _) zero_le_one
        norm_num at h1 h2
        linarith
      · simp

end SigmaModel.WeightFactor.ChartPair

