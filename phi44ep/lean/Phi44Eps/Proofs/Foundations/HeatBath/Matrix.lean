module

public import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
public import Phi44Eps.Proofs.Foundations.HeatBath.Flip
import Phi44Eps.Proofs.Foundations.HeatBath.Exp
import Phi44Eps.Proofs.S5.Signs.SignSum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The heat-bath semigroup of a finite Ising model is a finite matrix

Paper `paper/phi44eps.tex`, lines 9342–9346 and 9405. The functions of the configuration are embedded in `L²` of the law by `configLp`. This map intertwines the matrix `isingRate`
and the generator `heatBathGenerator` (`generator_configLp`), so it intertwines their exponentials.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.HeatBath

open Signs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Continuity in the parameters -/

private theorem continuous_plusProb (x : X) (σ : X → Bool) : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => plusProb p.1 p.2.1 p.2.2.1 x σ := by
  have hs : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => √p.1 := Real.continuous_sqrt.comp continuous_fst
  have hJ (y : X) : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => bondMatrix p.2.1 x y := by
    rcases eq_or_ne x y with rfl | hxy
    · simpa only [bondMatrix_self] using continuous_const
    · simp only [bondMatrix_of_ne _ hxy]
      exact (continuous_fst.comp continuous_snd).matrix_elem x y
  have hf (y : X) : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => spinField p.1 σ y := by
    simp only [spinField_apply, spinValue]
    cases σ y
    · simp only [Bool.false_eq_true, ite_false]
      exact hs.neg
    · simp only [ite_true]
      exact hs
  have hh : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => p.2.2.1 x := (continuous_apply x).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hm : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => (bondMatrix p.2.1 *ᵥ spinField p.1 σ) x :=
    continuous_finsetSum _ fun y _ => (hJ y).mul (hf y)
  exact (continuous_const.add (continuous_tanh.comp (hs.mul (hm.add hh)))).div_const 2

private theorem continuous_heatBath_entry (σ τ : X → Bool) :
    Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => isingHeatBath p.1 p.2.1 p.2.2.1 p.2.2.2 σ τ := by
  have hr : Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => isingRate p.1 p.2.1 p.2.2.1 := by
    refine continuous_matrix fun σ τ => ?_
    simp only [isingRate, Matrix.of_apply]
    refine continuous_finsetSum _ fun x _ => Continuous.sub (Continuous.add ?_ ?_) continuous_const
    · split_ifs
      exacts [continuous_plusProb x σ, continuous_const]
    · split_ifs
      exacts [continuous_const.sub (continuous_plusProb x σ), continuous_const]
  exact (continuous_exp.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul hr)).matrix_elem σ τ

/-! ### Exponentials of intertwined operators -/

/-- If a linear map `T` intertwines the matrix `B` and the bounded operator `G`, then it intertwines their exponentials. -/
private theorem exp_apply_intertwine {S V : Type*} [Fintype S] [DecidableEq S] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (G : V →L[ℝ] V)
    (B : Matrix S S ℝ) (T : (S → ℝ) →ₗ[ℝ] V) (hT : ∀ v, G (T v) = T (B *ᵥ v)) (v : S → ℝ) : NormedSpace.exp G (T v) = T (NormedSpace.exp B *ᵥ v) := by
  have hk (k : ℕ) : (G ^ k) (T v) = T (B ^ k *ᵥ v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hT, pow_succ_mulVec]
  have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G
  have h1 := (ContinuousLinearMap.apply ℝ V (T v)).hasSum h0
  have h2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (B ^ k *ᵥ v)) (NormedSpace.exp B *ᵥ v) := Pi.hasSum.2 fun i => hasSum_exp_mulVec B v i
  have h3 : HasSum (fun k : ℕ => T ((k.factorial : ℝ)⁻¹ • (B ^ k *ᵥ v))) (T (NormedSpace.exp B *ᵥ v)) := (LinearMap.toContinuousLinearMap T).hasSum h2
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hk] at h1
  simp only [map_smul] at h3
  exact h1.unique h3

/-! ### Functions of the configuration in `L²` -/

/-- The configuration of a field. -/
private noncomputable def decode (φ : X → ℝ) : X → Bool := fun x => decide (0 < φ x)

omit [Fintype X] [DecidableEq X] in
private theorem decode_spinField {b : ℝ} (hb : 0 < b) (σ : X → Bool) : decode (spinField b σ) = σ := by
  funext x
  have hs := Real.sqrt_pos.2 hb
  rw [decode, spinField_apply]
  cases σ x
  · simp [spinValue, hs.le]
  · simp [spinValue, hs]

omit [DecidableEq X] in
private theorem measurable_comp_decode (f : (X → Bool) → ℝ) : Measurable fun φ => f (decode φ) := by
  have h1 : Measurable (decode : (X → ℝ) → X → Bool) := by
    refine Measurable.of_eval fun x => measurable_to_bool ?_
    have h2 : (fun φ : X → ℝ => decode φ x) ⁻¹' {true} = {φ | 0 < φ x} := by
      ext φ
      simp [decode]
    rw [h2]
    exact measurableSet_lt measurable_const (measurable_pi_apply x)
  exact (measurable_of_countable f).comp h1

variable {b : ℝ} {J : Matrix X X ℝ}

/-- The function `f` of the configuration as an element of `L²`. -/
private noncomputable def configLp (hb : 0 < b) (J : Matrix X X ℝ) (h : X → ℝ) : ((X → Bool) → ℝ) →ₗ[ℝ] Lp ℝ 2 (ferroLaw ⊤ b J h) where
  toFun f := (memLp_law J h hb (measurable_comp_decode f) 2).toLp
  map_add' f g := MemLp.toLp_add (memLp_law J h hb (measurable_comp_decode f) 2) (memLp_law J h hb (measurable_comp_decode g) 2)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_law J h hb (measurable_comp_decode f) 2)

private theorem configLp_apply (hb : 0 < b) (h : X → ℝ) (f : (X → Bool) → ℝ) (σ : X → Bool) : configLp hb J h f (spinField b σ) = f σ := by
  have h1 : configLp hb J h f (spinField b σ) = f (decode (spinField b σ)) :=
    of_ae_law J h hb (memLp_law J h hb (measurable_comp_decode f) 2).coeFn_toLp σ
  rw [decode_spinField hb] at h1
  exact h1

/-- Two elements of `L²` are equal if they agree at every configuration. -/
private theorem lp_ext (hb : 0 < b) (h : X → ℝ) {u v : Lp ℝ 2 (ferroLaw ⊤ b J h)} (huv : ∀ σ, u (spinField b σ) = v (spinField b σ)) : u = v :=
  Lp.ext ((ae_law_iff J h hb).2 huv)

private theorem toLp_eq_configLp (hb : 0 < b) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (ferroLaw ⊤ b J h)) :
    hF.toLp = configLp hb J h fun σ => F (spinField b σ) :=
  lp_ext hb h fun σ => by rw [configLp_apply, of_ae_law J h hb hF.coeFn_toLp σ]

/-- **The generator is the matrix `isingRate`** (line 9342). -/
private theorem generator_configLp (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) (f : (X → Bool) → ℝ) :
    heatBathGenerator (ferroLaw ⊤ b J h) (configLp hb J h f) = configLp hb J h (isingRate b J h *ᵥ f) := by
  have := isProbabilityMeasure_ferroLaw_top b J h
  have h1 (x : X) : ((lpMeas ℝ ℝ (othersSigma x) 2 (ferroLaw ⊤ b J h)).subtypeL ∘L condExpL2 ℝ ℝ (othersSigma_le x) -
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (ferroLaw ⊤ b J h))) (configLp hb J h f) = configLp hb J h (resample b J h x f - f) := by
    rw [map_sub, sub_apply, ContinuousLinearMap.id_apply]
    congr 1
    refine lp_ext hb h fun σ => ?_
    have h2 := (memLp_law J h hb (measurable_comp_decode f) 2).condExpL2_ae_eq_condExp (𝕜 := ℝ) (othersSigma_le x)
    have h3 := of_ae_law J h hb h2 σ
    rw [condExp_spinField hb hJ h x (measurable_comp_decode f)] at h3
    simp only [decode_spinField hb] at h3
    rw [configLp_apply]
    exact h3
  rw [heatBathGenerator, sum_apply, Finset.sum_congr rfl fun x _ => h1 x, ← map_sum]
  congr 1
  funext σ
  rw [Finset.sum_apply, isingRate_mulVec]
  rfl

/-- **The semigroup is the matrix `isingHeatBath`** (line 9344). -/
private theorem semigroup_configLp (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) (t : ℝ) (f : (X → Bool) → ℝ) :
    heatBathSemigroup (ferroLaw ⊤ b J h) t (configLp hb J h f) = configLp hb J h (isingHeatBath b J h t *ᵥ f) := by
  refine exp_apply_intertwine (t • heatBathGenerator (ferroLaw ⊤ b J h)) (t • isingRate b J h) (configLp hb J h) (fun v => ?_) f
  rw [smul_apply, generator_configLp hb hJ, Matrix.smul_mulVec, map_smul]

end Phi44Eps.Proofs.HeatBath

namespace Phi44Eps.Proofs

open HeatBath

/-- The semigroup of the heat-bath dynamics is a finite matrix (lines 9344 and 9405). -/
theorem isingHeatBathMatrix : Phi44Eps.IsingHeatBathMatrix.Stmt := by
  intro X _ _
  refine ⟨continuous_heatBath_entry, fun b J h hb hJ => ⟨Signs.isProbabilityMeasure_ferroLaw_top b J h, fun σ => ?_, ae_exists_spinField b J h, fun t ht =>
    ⟨isingHeatBath_nonneg b J h ht, isingHeatBath_sum b J h t, fun F hF => ⟨memLp_law J h hb hF 2, fun σ => ?_⟩⟩⟩⟩
  · rw [law_real_singleton J h hb]
    exact gibbs_pos b J h σ
  · rw [toLp_eq_configLp hb h, semigroup_configLp hb hJ, configLp_apply]
    rfl

end Phi44Eps.Proofs
