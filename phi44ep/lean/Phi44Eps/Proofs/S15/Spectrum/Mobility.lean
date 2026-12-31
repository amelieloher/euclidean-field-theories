module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S15.CorrelationLimit.Main
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The mobility is the sum of the response kernel

`paper/phi44eps.tex`, lines 5797–5807. The number under the limit in e.mobility is `κ |𝒬_n|⁻¹ ∑_{x,y ∈ 𝒬_n} Γ_κ(x-y)` (`mobilityRatio_eq`), and the means of the rows over the cubes converge to `∑_z Γ_κ(z)`
(`tendsto_box_mean`). The target is `mobilityOfResponse`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace SpectrumKernel

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem card_pos (n : ℕ) : (0 : ℝ) < (box n).card := by
  rw [Pressure.card_box]
  positivity

/-- The cubes of the sides `n` and `n + m` have the same size in the limit. -/
private theorem tendsto_card_ratio (m : ℕ) : Tendsto (fun n : ℕ => ((box n).card : ℝ) / (box (n + m)).card) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (2 * m : ℝ) / (2 * ((n + m : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop two_pos ?_))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m)
  have h2 := (h1.const_sub 1).pow 3
  rw [sub_zero, one_pow] at h2
  refine h2.congr fun n => ?_
  have h3 : (2 * ((n + m : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [Pressure.card_box, Pressure.card_box]
  push_cast at h3 ⊢
  rw [← div_pow, one_sub_div h3]
  congr 2
  ring

variable {κ : ℝ} {Γ : Site → Site → ℝ}

private theorem row_le (h : IsNonnegativeResponse κ Γ) (S : Finset Site) (x : Site) : ∑ y ∈ S, Γ x y ≤ ∑' z, Γ 0 z := by
  calc ∑ y ∈ S, Γ x y = ∑ z ∈ S.map (Equiv.subRight x).toEmbedding, Γ 0 z := by
        rw [sum_map]
        exact sum_congr rfl fun y _ => h.eq_row x y
    _ ≤ _ := h.summable.sum_le_tsum _ fun z _ => h.nonneg 0 z

private theorem le_row (h : IsNonnegativeResponse κ Γ) {n m : ℕ} {x : Site} (hx : x ∈ box n) : ∑ z ∈ box m, Γ 0 z ≤ ∑ y ∈ box (n + m), Γ x y := by
  calc ∑ z ∈ box m, Γ 0 z = ∑ y ∈ (box m).map (Equiv.addRight x).toEmbedding, Γ x y := by
        rw [sum_map]
        refine sum_congr rfl fun z _ => ?_
        rw [h.eq_row x, Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => h.nonneg x y
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
        refine mem_box.2 fun i => ?_
        have h1 := mem_box.1 hz i
        have h2 := mem_box.1 hx i
        simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, Pi.add_apply, Nat.cast_add]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- The means of the rows over the cubes converge to the sum of a row (paper, line 5799). -/
private theorem tendsto_box_mean (h : IsNonnegativeResponse κ Γ) : Tendsto (fun n : ℕ => (∑ x ∈ box n, ∑ y ∈ box n, Γ x y) / (box n).card) atTop (𝓝 (∑' z, Γ 0 z)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => lt_of_le_of_lt ?_ ha⟩
  · obtain ⟨S, hS⟩ := (h.summable.hasSum.eventually_const_lt ha).exists
    obtain ⟨m, hm⟩ := FiniteSet.exists_subset_box S
    have h1 : a < 1 * ∑ z ∈ box m, Γ 0 z := by
      rw [one_mul]
      exact hS.trans_le (sum_le_sum_of_subset_of_nonneg hm fun z _ _ => h.nonneg 0 z)
    have h2 : ∀ᶠ n in atTop, a < (∑ x ∈ box (n + m), ∑ y ∈ box (n + m), Γ x y) / (box (n + m)).card := by
      filter_upwards [((tendsto_card_ratio m).mul_const _).eventually_const_lt h1] with n hn
      refine hn.trans_le ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (card_pos _).le
      have hsub : box n ⊆ box (n + m) := fun x hx => mem_box.2 fun i => by
        have h3 := mem_box.1 hx i
        push_cast
        constructor <;> linarith only [h3.1, h3.2, Int.natCast_nonneg m]
      calc ((box n).card : ℝ) * ∑ z ∈ box m, Γ 0 z = ∑ _x ∈ box n, ∑ z ∈ box m, Γ 0 z := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ box n, ∑ y ∈ box (n + m), Γ x y := sum_le_sum fun x hx => le_row h hx
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sum_nonneg fun y _ => h.nonneg x y
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    filter_upwards [eventually_ge_atTop (N + m)] with n hn
    have h4 := hN (n - m) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h4
  · rw [div_le_iff₀ (card_pos n), mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => row_le h (box n) x

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → Field}

private theorem blockCorr_eq (h : HasResponse φ P κ) (Q : Finset Site) : blockCorr φ P Q = fun t => ∑ x ∈ Q, ∑ y ∈ Q, timeCorr φ P x y t := funext fun t => by
  simp only [blockCorr, observableCorr, timeCorr, sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h.integrable _ x y]
  exact sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => h.integrable _ x y

private theorem hasDerivAt_blockCorr (h : HasResponse φ P κ) (Q : Finset Site) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (blockCorr φ P Q) (∑ x ∈ Q, ∑ y ∈ Q, deriv (timeCorr φ P x y) t) t := by
  rw [blockCorr_eq h]
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (h.differentiableAt x y t ht).hasDerivAt

/-- The integral in e.mobility is the sum of the response kernel over the cube. -/
private theorem integral_blockCorr (h : HasResponse φ P κ) (Q : Finset Site) :
    IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (blockCorr φ P Q) t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv (blockCorr φ P Q) t = ∑ x ∈ Q, ∑ y ∈ Q, responseKernel φ P κ x y := by
  have e : Set.EqOn (fun t => ∑ x ∈ Q, ∑ y ∈ Q, Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (fun t => Real.exp (-κ * t) * -deriv (blockCorr φ P Q) t) (Set.Ioi 0) := fun t ht => by
    dsimp only
    rw [(hasDerivAt_blockCorr h Q ht).deriv]
    simp only [← mul_sum, sum_neg_distrib]
  have h1 : IntegrableOn (fun t => ∑ x ∈ Q, ∑ y ∈ Q, Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (Set.Ioi 0) :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h.integrableOn x y
  refine ⟨h1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h.integrableOn x y]
  exact sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => h.integrableOn x y

private theorem mobilityRatio_eq (h : HasResponse φ P κ) (n : ℕ) : mobilityRatio φ P κ n = κ * ((∑ x ∈ box n, ∑ y ∈ box n, responseKernel φ P κ x y) / (box n).card) := by
  rw [mobilityRatio, (integral_blockCorr h _).2]
  ring

/-- The last claim of Theorem F and e.vol.length for a process with a nonnegative response. -/
private theorem mobility_of_response (hκ : 0 < κ) (h : HasResponse φ P κ) (h' : IsNonnegativeResponse κ (responseKernel φ P κ)) :
    HasMobility φ P κ ∧ dynMobility φ P κ = κ * ∑' x, responseKernel φ P κ 0 x := by
  have h1 : Tendsto (mobilityRatio φ P κ) atTop (𝓝 (κ * ∑' x, responseKernel φ P κ 0 x)) := by
    rw [funext (mobilityRatio_eq h)]
    exact (tendsto_box_mean h').const_mul κ
  have h2 : dynMobility φ P κ = κ * ∑' x, responseKernel φ P κ 0 x := h1.limUnder_eq
  refine ⟨⟨h.integrable, fun n t ht => (hasDerivAt_blockCorr h _ ht).differentiableAt, fun n => (integral_blockCorr h _).1, by rwa [h2], ?_, ?_⟩, h2⟩
  · rw [h2]
    exact mul_pos hκ h'.sum_pos
  · rw [h2]
    exact (mul_le_mul_of_nonneg_left h'.sum_le hκ.le).trans_eq (mul_one_div_cancel hκ.ne')

end SpectrumKernel

open SpectrumKernel

/-- **The mobility is the sum of the response kernel** (`Phi44Eps.MobilityOfResponse.Stmt`; paper, lines 5797–5807). -/
theorem mobilityOfResponse : Phi44Eps.MobilityOfResponse.Stmt := by
  intro ε hε g hg hg' Ω _ P _ W φ hφ κ hκ
  obtain ⟨h, h'⟩ := responseKernelCritical ε hε g hg hg' Ω P W φ hφ κ hκ
  obtain ⟨h1, h2⟩ := mobility_of_response hκ h h'
  refine ⟨h1, h2, ?_⟩
  have hα : alphaExp ε ≠ 0 := by
    have := hε.1
    unfold alphaExp
    positivity
  have e : κ * invMobility φ P κ = (∑' x, responseKernel φ P κ 0 x)⁻¹ := by
    rw [invMobility, h2, mul_inv, mul_inv_cancel_left₀ hκ.ne']
  rw [relaxLength, e, Real.inv_rpow h'.sum_pos.le, neg_div, Real.rpow_neg h'.sum_pos.le, inv_inv, ← Real.rpow_mul h'.sum_pos.le, one_div_mul_cancel hα, Real.rpow_one]

end Phi44Eps.Proofs
