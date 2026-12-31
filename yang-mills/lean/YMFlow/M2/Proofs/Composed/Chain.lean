module

public import YMFlow.M2.Proofs.Composed.Tilt
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor18

/-!
# The chain of transition densities (p.composed, 02:200, 02:215-217)

The densities `p_{k,m}(U,V)` are jointly measurable and lie between two positive constants
(`chain`), and the Chapman–Kolmogorov identity for the laws of the flow: `e^{-H_j(W)} = ∫ p_{k,j}(U,W) dμ_k(U)`
(`energy_chain`), hence `∫ φ dμ_j = ∫ (∫ φ(W) p_{k,j}(U,W) dW) dμ_k(U)` (`integral_law_chain`).
-/

@[expose] public section

noncomputable section

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Chain

variable (F : Flow K)

theorem transStep_eq (j : ℕ) (hm : F.Def (j + 1)) (W : F.Fine j) (V : F.Coarse j) :
    F.transStep j hm W V = Lib.Taylor.cst F j * F.Xi j hm W V := by
  unfold Flow.transStep Lib.Taylor.cst
  rw [div_eq_inv_mul, inv_pow]

theorem transDens_self (j : ℕ) (hm : F.Def (j + 1)) (hk : j < j + 1) (W : F.Fine j) (V : F.Coarse j) :
    F.transDens j (j + 1) hm hk W V = F.transStep j hm W V := by
  unfold Flow.transDens
  rw [dif_pos rfl]

theorem transDens_lt {k j : ℕ} (hkj : k < j) (hm : F.Def (j + 1)) (hk : k < j + 1) (U : F.Fine k)
    (V : F.Coarse j) :
    F.transDens k (j + 1) hm hk U V =
      ∫ W, F.transDens k j hm.prev hkj U W * F.transStep j hm W V ∂(haarField (F.side j)) := by
  rw [Flow.transDens, dif_neg (Nat.ne_of_lt hkj)]

theorem measurable_Xi2 (j : ℕ) (hm : F.Def (j + 1)) :
    Measurable fun x : F.Fine j × F.Coarse j => F.Xi j hm x.1 x.2 := by
  have h1 : Measurable fun y : (F.Fine j × F.Coarse j) × Ω (F.side (j + 1)) =>
      ∑ e, rho (y.1.2 e * Lib.Taylor.Wq F j hm y.1.1 y.2 e) :=
    Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp
      (((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply e).comp ((Lib.Taylor.measurable_Wq2 F j hm).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have h2 : Measurable fun y : (F.Fine j × F.Coarse j) × Ω (F.side (j + 1)) =>
      Real.exp (-(F.βs j * ∑ e, rho (y.1.2 e * Lib.Taylor.Wq F j hm y.1.1 y.2 e))) := by fun_prop
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := omegaLaw (F.side (j + 1)))).measurable

theorem measurable_transStep2 (j : ℕ) (hm : F.Def (j + 1)) :
    Measurable fun x : F.Fine j × F.Coarse j => F.transStep j hm x.1 x.2 := by
  simp only [transStep_eq]
  exact (measurable_Xi2 F j hm).const_mul _

theorem bounds_transStep (j : ℕ) (hm : F.Def (j + 1)) :
    ∃ c A : ℝ, 0 < c ∧ ∀ W V, c ≤ F.transStep j hm W V ∧ F.transStep j hm W V ≤ A := by
  obtain ⟨c, A, hc, hb⟩ := (Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)).bdd
  refine ⟨c, A, hc, fun W V => ?_⟩
  rw [← transDens_self F j hm (Nat.lt_succ_self j)]
  exact hb W V

/-- The densities `p_{k,j}` are jointly measurable and between two positive constants. -/
theorem chain (k : ℕ) : ∀ (j : ℕ) (hm : F.Def j) (hk : k < j),
    Measurable (fun x : F.Fine k × Field (Torus (F.side j)) (SU N) => F.transDens k j hm hk x.1 x.2) ∧
    ∃ c A : ℝ, 0 < c ∧ ∀ U V, c ≤ F.transDens k j hm hk U V ∧ F.transDens k j hm hk U V ≤ A
  | 0, _, hk => absurd hk (Nat.not_lt_zero k)
  | j + 1, hm, hk => by
    haveI := isProbabilityMeasure_haarField N (F.side j)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkj | hkj
    · obtain ⟨hq, c, A, hc, hb⟩ := chain k j hm.prev hkj
      obtain ⟨c', A', hc', hb'⟩ := bounds_transStep F j hm
      simp only [transDens_lt F hkj hm hk]
      have h1 : Measurable fun y : (F.Fine k × F.Coarse j) × F.Fine j =>
          F.transDens k j hm.prev hkj y.1.1 y.2 :=
        hq.comp (f := fun y : (F.Fine k × F.Coarse j) × F.Fine j => (y.1.1, y.2)) (by fun_prop)
      have h2 : Measurable fun y : (F.Fine k × F.Coarse j) × F.Fine j =>
          F.transStep j hm y.2 y.1.2 :=
        (measurable_transStep2 F j hm).comp
          (f := fun y : (F.Fine k × F.Coarse j) × F.Fine j => (y.2, y.1.2)) (by fun_prop)
      have hf : Measurable fun y : (F.Fine k × F.Coarse j) × F.Fine j =>
          F.transDens k j hm.prev hkj y.1.1 y.2 * F.transStep j hm y.2 y.1.2 := h1.mul h2
      refine ⟨(hf.stronglyMeasurable.integral_prod_right'
        (ν := haarField (F.side j))).measurable, c * c', A * A', mul_pos hc hc', fun U V => ?_⟩
      have hb2 : ∀ W, c * c' ≤ F.transDens k j hm.prev hkj U W * F.transStep j hm W V ∧
          F.transDens k j hm.prev hkj U W * F.transStep j hm W V ≤ A * A' := fun W =>
        ⟨mul_le_mul (hb U W).1 (hb' W V).1 hc'.le ((hc.trans_le (hb U W).1).le),
          mul_le_mul (hb U W).2 (hb' W V).2 ((hc'.trans_le (hb' W V).1).le)
            (((hc.trans_le (hb U W).1).le).trans (hb U W).2)⟩
      have hi : Integrable (fun W => F.transDens k j hm.prev hkj U W * F.transStep j hm W V)
          (haarField (F.side j)) :=
        Lib.Misc.integrable_of_bdd ((hq.comp (f := fun W => (U, W)) (by fun_prop)).mul
          ((measurable_transStep2 F j hm).comp (f := fun W => (W, V)) (by fun_prop))) (B := A * A')
          fun W => by
            rw [abs_of_pos (lt_of_lt_of_le (mul_pos hc hc') (hb2 W).1)]
            exact (hb2 W).2
      constructor
      · have := integral_mono (integrable_const (c * c')) hi fun W => (hb2 W).1
        simpa using this
      · have := integral_mono hi (integrable_const (A * A')) fun W => (hb2 W).2
        simpa using this
    · subst hkj
      obtain ⟨c, A, hc, hb⟩ := bounds_transStep F k hm
      simp only [transDens_self]
      exact ⟨measurable_transStep2 F k hm, c, A, hc, hb⟩

/-- Chapman–Kolmogorov: `e^{-H_j(W)} = ∫ p_{k,j}(U,W) dμ_k(U)`. -/
theorem energy_chain (k : ℕ) : ∀ (j : ℕ) (hm : F.Def j) (hk : k < j) (W : Field (Torus (F.side j)) (SU N)),
    Real.exp (-F.energyAt j hm W) = ∫ U, F.transDens k j hm hk U W ∂(F.law k (F.def_of_le hm hk.le))
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero k)
  | j + 1, hm, hk, V => by
    haveI := isProbabilityMeasure_haarField N (F.side j)
    haveI := Lib.Misc.isProbabilityMeasure_law F j hm.prev
    haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkj | hkj
    · obtain ⟨hq, c, A, hc, hb⟩ := chain F k j hm.prev hkj
      obtain ⟨c', A', hc', hb'⟩ := bounds_transStep F j hm
      have hE := Lib.Misc.isEnergy_energyAt F j hm.prev
      rw [Lib.Taylor.energy_ZZ F j hm (Nat.lt_succ_self j) V]
      unfold Lib.Taylor.ZZ
      simp only [transDens_self]
      rw [hE.2, Lib.Taylor.integral_tilt_aux (g := fun W => Real.exp (-F.energyAt j hm.prev W))
        (Real.measurable_exp.comp hE.1.measurable.neg) fun W => (Real.exp_pos _).le]
      simp_rw [energy_chain k j hm.prev hkj, ← integral_const_mul]
      simp only [transDens_lt F hkj hm hk]
      have h1 : Measurable fun y : F.Fine j × F.Fine k => F.transStep j hm y.1 V :=
        (measurable_transStep2 F j hm).comp
          (f := fun y : F.Fine j × F.Fine k => (y.1, V)) (by fun_prop)
      have h2 : Measurable fun y : F.Fine j × F.Fine k => F.transDens k j hm.prev hkj y.2 y.1 :=
        hq.comp (f := fun y : F.Fine j × F.Fine k => (y.2, y.1)) (by fun_prop)
      have key : ∫ W, ∫ U, F.transStep j hm W V * F.transDens k j hm.prev hkj U W
          ∂(F.law k (F.def_of_le hm hk.le)) ∂(haarField (F.side j)) =
          ∫ U, ∫ W, F.transStep j hm W V * F.transDens k j hm.prev hkj U W
          ∂(haarField (F.side j)) ∂(F.law k (F.def_of_le hm hk.le)) := by
        refine integral_integral_swap (Lib.Misc.integrable_of_bdd (h1.mul h2) (B := A' * A) fun y => ?_)
        have e1 := hb y.2 y.1
        have e2 := hb' y.1 V
        show |F.transStep j hm y.1 V * F.transDens k j hm.prev hkj y.2 y.1| ≤ A' * A
        rw [abs_of_nonneg (mul_nonneg (hc'.le.trans e2.1) (hc.le.trans e1.1))]
        exact mul_le_mul e2.2 e1.2 (hc.le.trans e1.1) ((hc'.le.trans e2.1).trans e2.2)
      rw [key]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      exact integral_congr_ae (Eventually.of_forall fun W => mul_comm _ _)
    · subst hkj
      rw [Lib.Taylor.energy_ZZ F k hm hk V]
      rfl

/-- Chapman–Kolmogorov for integrals: `∫ φ dμ_j = ∫ (∫ φ(W) p_{k,j}(U,W) dW) dμ_k(U)`. -/
theorem integral_law_chain {k j : ℕ} (hm : F.Def j) (hk : k < j)
    {φ : Field (Torus (F.side j)) (SU N) → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ W, |φ W| ≤ C) :
    ∫ W, φ W ∂(F.law j hm) = ∫ U, ∫ W, φ W * F.transDens k j hm hk U W ∂(haarField (F.side j))
      ∂(F.law k (F.def_of_le hm hk.le)) := by
  haveI := isProbabilityMeasure_haarField N (F.side j)
  haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
  obtain ⟨hq, c, A, hc, hb⟩ := chain F k j hm hk
  have hE := Lib.Misc.isEnergy_energyAt F j hm
  rw [hE.2, Lib.Taylor.integral_tilt_aux (g := fun W => Real.exp (-F.energyAt j hm W))
    (Real.measurable_exp.comp hE.1.measurable.neg) fun W => (Real.exp_pos _).le]
  simp_rw [energy_chain F k j hm hk, ← integral_const_mul]
  have hf : Measurable fun y : F.Fine k × Field (Torus (F.side j)) (SU N) =>
      φ y.2 * F.transDens k j hm hk y.1 y.2 := (hφ.comp measurable_snd).mul hq
  rw [integral_integral_swap (Lib.Misc.integrable_of_bdd (μ := (F.law k _).prod (haarField (F.side j)))
    hf (B := C * A) fun y => ?_)]
  have h1 := hb y.1 y.2
  show |φ y.2 * F.transDens k j hm hk y.1 y.2| ≤ C * A
  rw [abs_mul, abs_of_nonneg (hc.le.trans h1.1)]
  exact mul_le_mul (hC _) h1.2 (hc.le.trans h1.1) ((abs_nonneg _).trans (hC y.2))

end Chain

end YMFlow.M2.Proofs.Composed
