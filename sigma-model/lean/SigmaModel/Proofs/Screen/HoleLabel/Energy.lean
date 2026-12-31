module

public import SigmaModel.Proofs.Screen.HoleLabel.Rotation
public import SigmaModel.Proofs.Screen.HoleLabel.Trace
public import SigmaModel.Statements.Bg.Forms.Fibred
import SigmaModel.Proofs.Bg.Oper.Kernels.Operator
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label energy of the fibre rotations for ScreenHoleLabelEnergy

L5875–L5886. Label energies are squared L² norms on the indicated components
of the minimal pair. Their finite sums are measurable and bounded at fixed data.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ScreenHoleLabelEnergy

open FormCalc Bg

variable {ι κ : Type} [Fintype ι] {n t w p : ℕ}
variable {ν : Measure (Config ι n)}

private theorem coord_integrable (V : FormSp ℝ ν p) (I : Idx ι n p) :
    Integrable (fun q => ‖(V : Config ι n → Arr ℝ ι n p) q I‖ ^ 2) ν := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) I
  have hL := (Lp.memLp V.val).continuousLinearMap_comp L
  exact hL.norm.integrable_sq

private theorem siteEnergy_sum (V : FormSp ℝ ν (p + 1)) : ∑ x, siteEnergy V x = ‖V‖ ^ 2 := by
  classical
  let u : Config ι n → Arr ℝ ι n (p + 1) := V
  have hu : MemLp u 2 ν := Lp.memLp V.val
  have hV : hu.toLp u = V.val := Lp.toLp_coeFn V.val hu
  change _ = ‖V.val‖ ^ 2
  rw [← hV, KernelProof.norm_sq_L2 hu]
  unfold siteEnergy
  have hi (x : ι) (i : Fin n) : Integrable (fun q =>
      ∑ I : Idx ι n p, ‖u q (Fin.cons (x, i) I)‖ ^ 2) ν :=
    integrable_finsetSum _ fun I _ => coord_integrable V _
  rw [← integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun i _ => hi x i)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv (Fin.consEquiv (fun _ => ι × Fin n))
    (fun z => ‖u q (Fin.cons z.1 z.2)‖ ^ 2) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  symm
  exact Fintype.sum_prod_type (fun z : ι × Fin n =>
    ∑ I : Idx ι n p, ‖u q (Fin.cons z I)‖ ^ 2)

theorem label_nonneg (sp : ι → ℝ) (V : FormSp ℝ ν 1) (x : ι) : 0 ≤ labelCost sp V x := by
  exact add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)

theorem label_sum (sp : ι → ℝ) (V : FormSp ℝ ν 1) :
    ∑ x, labelCost sp V x = minCost sp V := by
  unfold minCost labelCost
  rw [Finset.sum_add_distrib, siteEnergy_sum, siteEnergy_sum, WithLp.prod_norm_eq_of_L2,
    Real.sq_sqrt (by positivity)]

theorem energy_nonneg (β : ℝ) (s : ι → ℝ) (V : FormSp ℝ ν 1) (D : Finset ι) :
    0 ≤ screenLabelEnergy β s V D :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (label_nonneg _ _ x)

theorem energy_mono (β : ℝ) (s : ι → ℝ) (V : FormSp ℝ ν 1)
    {D D' : Finset ι} (h : D ⊆ D') : screenLabelEnergy β s V D ≤ screenLabelEnergy β s V D' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ =>
    mul_nonneg (sq_nonneg _) (label_nonneg _ _ x)

private theorem minCost_bound (sp : ι → ℝ) (V : FormSp ℝ ν 1) :
    minCost sp V ≤ ‖V‖ ^ 2 := by
  unfold minCost minPair
  have h := (extGraph ℝ ν sp 1).norm_starProjection_apply_le (WithLp.toLp 2 (V, 0))
  have he : ‖WithLp.toLp 2 (V, (0 : FormSp ℝ ν 2))‖ = ‖V‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  rw [he] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem weighted_kernel (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (W : Config (Site t w) n → ℝ) (hW : Measurable W) :
    ∃ κ : Kernel (Config (Site t w) n) (Config X n), IsSFiniteKernel κ ∧
      ∀ η, κ η = screenWeightedLaw β X η W := by
  obtain ⟨κ, hκ, hκ_apply⟩ := CondLawKernel.proof n t w hn β X
  have h_ext : Measurable (exterior X : Config (Site t w) n → _) := by
    exact Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (exterior X) h_ext
  let density (η : Config (Site t w) n) (q : Config X n) :=
    ENNReal.ofReal (W (glue X q η))
  have hd : Measurable (Function.uncurry density) :=
    (hW.comp (LawKernel.continuous_glue_joint X).measurable).ennreal_ofReal
  refine ⟨κ'.withDensity density, Kernel.IsSFiniteKernel.withDensity κ'
    (fun _ _ => ENNReal.ofReal_ne_top), fun η => ?_⟩
  rw [Kernel.withDensity_apply _ hd, Kernel.comap_apply, hκ_apply]
  rfl

/-- Integrability of each observed label sum and of each total minimum. -/
theorem fibre_integrable (hFibre : FibreLabelsMeasurable.Stmt) (hn : 0 < n)
    {β M : ℝ} (X : Finset (Site t w)) (W : Config (Site t w) n → ℝ)
    (hW : Measurable W) (hWM : ∀ q, W q ≤ M) (hM : 0 ≤ M)
    (s : X → ℝ) (D U : Finset X) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    let ν := fun η => screenWeightedLaw β X η W
    let V := fun η => screenRotation (ν η) β s U A
    Integrable (fun η => screenLabelEnergy β s (V η) D) μ ∧
      Integrable (fun η => minCost (fun x => s x / √β) (V η)) μ ∧
      ∀ x, Integrable (fun η => labelCost (fun y => s y / √β) (V η) x) μ := by
  classical
  intro ν V
  let sp := fun x => s x / √β
  let f := fun x : X => if x ∈ U then √β / s x else 0
  let R : Config X n → Idx X n 1 → ℝ := rotArr f fun _ => A
  have hR : Continuous R := continuous_rot A f
  have hf (η) : IsFiniteMeasure (ν η) := weighted_finite hn X η W hWM
  obtain ⟨κ, hκ, hκ_eq⟩ := weighted_kernel hn β X W hW
  have hκfin (η) : IsFiniteMeasure (κ η) :=
    (hκ_eq η).symm ▸ hf η
  have hmf := hFibre ℝ X n 0 _ κ hκfin sp
    (fun z => R z.2) (hR.measurable.comp measurable_snd)
  have hm (x : X) : Measurable fun η => labelCost sp (V η) x := by
    have h := (hmf x x).2.2.1.add (hmf x x).2.2.2
    have e : (fun η => labelCost sp (V η) x) = fun η =>
        labelCost sp (cls (κ η) R) x := by
      funext η
      exact congrArg (fun m => labelCost sp (cls m R) x) (hκ_eq η).symm
    rw [e]
    exact h
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_arr hR)).isBounded.exists_norm_le
  have hbound (η) : minCost sp (V η) ≤ C ^ 2 * M := by
    let := hf η
    have hrep := rotation_class (ν η) A hA f
    have hU : MemLp (fun q => arr (R q)) 2 (ν η) :=
      (continuous_arr hR).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : hU.toLp _ = (V η).val := Lp.ext (hU.coeFn_toLp.trans hrep.symm)
    have hnorm : ‖V η‖ ^ 2 = ∫ q, ‖arr (R q)‖ ^ 2 ∂ν η := by
      change ‖(V η).val‖ ^ 2 = _
      rw [← he, KernelProof.norm_sq_L2 hU]
    have hν : (ν η) Set.univ ≤ ENNReal.ofReal M := by
      let := cond_probability hn β X η
      change (screenWeightedLaw β X η W) Set.univ ≤ _
      rw [screenWeightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hWM (glue X q η))).trans_eq
        (by simp)
    have hmass : ((ν η) Set.univ).toReal ≤ M := by
      simpa [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hν
    refine (minCost_bound sp (V η)).trans (hnorm ▸ ?_)
    have hi := hU.norm.integrable_sq
    calc
      _ ≤ ∫ _ : Config X n, C ^ 2 ∂ν η := integral_mono hi (integrable_const _) fun q =>
        pow_le_pow_left₀ (norm_nonneg _) (hC _ ⟨q, rfl⟩) 2
      _ = C ^ 2 * ((ν η) Set.univ).toReal := by simp [integral_const, Measure.real, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (sq_nonneg C)
  have hi (x : X) : Integrable (fun η => labelCost sp (V η) x) μ := by
    refine Integrable.of_bound (hm x).aestronglyMeasurable (C ^ 2 * M) (.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (label_nonneg ..)]
    exact (Finset.single_le_sum (fun y _ => label_nonneg sp (V η) y)
      (Finset.mem_univ x)).trans ((label_sum ..).le.trans (hbound η))
  refine ⟨integrable_finsetSum _ (fun x _ => (hi x).const_mul _), ?_, hi⟩
  simpa only [← label_sum] using integrable_finsetSum Finset.univ (fun x _ => hi x)

private theorem weighted_sq (S : Finset κ) (a u : κ → ℝ) (ha : ∀ k ∈ S, 0 < a k) :
    (∑ k ∈ S, u k) ^ 2 ≤ (∑ k ∈ S, a k) * ∑ k ∈ S, (a k)⁻¹ * (u k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => √(a k)) (fun k => u k / √(a k))
  have h₁ (k) (hk : k ∈ S) : √(a k) * (u k / √(a k)) = u k := by
    field_simp [Real.sqrt_ne_zero'.mpr (ha k hk)]
  have h₂ (k) (hk : k ∈ S) : (√(a k)) ^ 2 = a k := Real.sq_sqrt (ha k hk).le
  have h₃ (k) (hk : k ∈ S) : (u k / √(a k)) ^ 2 = (a k)⁻¹ * (u k) ^ 2 := by
    rw [div_pow, h₂ k hk]
    ring
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_congr rfl h₃] at h
  exact h

private theorem siteEnergy_sum_le (S : Finset κ) (a : κ → ℝ)
    (ha : ∀ k ∈ S, 0 < a k) (U : κ → FormSp ℝ ν (p + 1)) (x : ι) :
    siteEnergy (∑ k ∈ S, U k) x ≤
      (∑ k ∈ S, a k) * ∑ k ∈ S, (a k)⁻¹ * siteEnergy (U k) x := by
  classical
  have hrepr : ((∑ k ∈ S, U k : FormSp ℝ ν (p + 1)) :
      Config ι n → Arr ℝ ι n (p + 1)) =ᵐ[ν]
      fun q => ∑ k ∈ S, (U k : Config ι n → Arr ℝ ι n (p + 1)) q := by
    change (↑((∑ k ∈ S, U k : FormSp ℝ ν (p + 1)).val) : Config ι n → _) =ᵐ[ν] _
    simp only [Submodule.coe_sum]
    exact Lp.coeFn_fun_finsetSum _ _
  let c := ∑ k ∈ S, a k
  let g (k : κ) (q : Config ι n) :=
    ∑ i : Fin n, ∑ I : Idx ι n p, ‖(U k : Config ι n → Arr ℝ ι n (p + 1))
      q (Fin.cons (x, i) I)‖ ^ 2
  have hg (k : κ) : Integrable (g k) ν := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun I _ => coord_integrable (U k) (Fin.cons (x, i) I)
  calc
    _ ≤ ∫ q, c * ∑ k ∈ S, (a k)⁻¹ * g k q ∂ν := by
      apply integral_mono_ae
      · exact integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun I _ => coord_integrable (∑ k ∈ S, U k) (Fin.cons (x, i) I)
      · exact (integrable_finsetSum _ fun k _ => (hg k).const_mul _).const_mul _
      · filter_upwards [hrepr] with q hq
        simp only [hq, WithLp.ofLp_sum, Finset.sum_apply, Real.norm_eq_abs, sq_abs]
        have h (i : Fin n) (I : Idx ι n p) := weighted_sq S a
          (fun k => (U k : Config ι n → Arr ℝ ι n (p + 1)) q (Fin.cons (x, i) I)) ha
        refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => h i I).trans_eq ?_
        simp only [g, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        calc
          _ = ∑ i : Fin n, ∑ k ∈ S, ∑ I : Idx ι n p,
              c * ((a k)⁻¹ * ((U k : Config ι n → Arr ℝ ι n (p + 1))
                q (Fin.cons (x, i) I)) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hg k).const_mul _)]
      simp only [integral_const_mul, siteEnergy, g, c]

/-- Weighted Cauchy–Schwarz for the label energy of a finite sum of sources. -/
theorem energy_sum_le (β : ℝ) (s : ι → ℝ) (D : Finset ι) (S : Finset κ) (a : κ → ℝ)
    (ha : ∀ k ∈ S, 0 < a k) (V : κ → FormSp ℝ ν 1) :
    screenLabelEnergy β s (∑ k ∈ S, V k) D ≤
      (∑ k ∈ S, a k) * ∑ k ∈ S, (a k)⁻¹ * screenLabelEnergy β s (V k) D := by
  classical
  let sp := fun x => s x / √β
  let P := fun k => minPair (extGraph ℝ ν sp 1) (V k)
  have hP : minPair (extGraph ℝ ν sp 1) (∑ k ∈ S, V k) = ∑ k ∈ S, P k := by
    clear ha
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, minPair]
      exact map_zero _
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      simp only [minPair, P]
      rw [show WithLp.toLp 2 (V k + ∑ i ∈ S, V i, (0 : FormSp ℝ ν 2)) =
        WithLp.toLp 2 (V k, 0) + WithLp.toLp 2 (∑ i ∈ S, V i, 0) by
          apply congrArg (WithLp.toLp 2)
          simp]
      exact map_add _ _ _
  unfold screenLabelEnergy labelCost
  change (∑ x ∈ D, s x ^ 2 *
    (siteEnergy (minPair (extGraph ℝ ν sp 1) (∑ k ∈ S, V k)).fst x +
      siteEnergy (minPair (extGraph ℝ ν sp 1) (∑ k ∈ S, V k)).snd x)) ≤ _
  rw [hP]
  change (∑ x ∈ D, s x ^ 2 * (siteEnergy (WithLp.ofLp (∑ k ∈ S, P k)).1 x +
    siteEnergy (WithLp.ofLp (∑ k ∈ S, P k)).2 x)) ≤ _
  simp only [WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum]
  refine (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (add_le_add (siteEnergy_sum_le S a ha (fun k => (P k).fst) x)
      (siteEnergy_sum_le S a ha (fun k => (P k).snd) x)) (sq_nonneg _))).trans_eq ?_
  simp_rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm (s _ ^ 2) (∑ k ∈ S, a k),
    ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := D) (t := S)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  change s x ^ 2 * ((a k)⁻¹ * siteEnergy (P k).fst x + (a k)⁻¹ * siteEnergy (P k).snd x) =
    (a k)⁻¹ * (s x ^ 2 * (siteEnergy (P k).fst x + siteEnergy (P k).snd x))
  ring

end SigmaModel.ScreenHoleLabelEnergy
