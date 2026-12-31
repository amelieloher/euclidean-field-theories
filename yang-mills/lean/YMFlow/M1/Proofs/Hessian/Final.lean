module

public import YMFlow.M1.Proofs.Hessian.AvgCut
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep04

/-!
# Hessian, helper: the pointwise bound for `∂_1∂_2 h - (⟨L_{12}⟩ - ⟨L_1L_2⟩ + ⟨L_1⟩⟨L_2⟩)`
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

theorem final_alg {y w x0 x1 y' w' x0' x1' M1 M2 β : ℝ} (hM1 : 0 ≤ M1) (hβ : 0 ≤ β)
    (h1 : |y - y'| ≤ M2 * β) (h2 : |w - w'| ≤ M1 * M1 * β) (h3 : |x0 - x0'| ≤ M1 * β)
    (h4 : |x1 - x1'| ≤ M1 * β) (h5 : |x1| ≤ M1) (h6 : |x0'| ≤ M1) :
    |(y - w + x0 * x1) - (y' - w' + x0' * x1')| ≤ (M2 + 3 * M1 ^ 2) * β := by
  have e : (y - w + x0 * x1) - (y' - w' + x0' * x1') =
      (y - y') - (w - w') + ((x0 - x0') * x1 + x0' * (x1 - x1')) := by ring
  rw [e]
  have h7 : |(x0 - x0') * x1| ≤ M1 * β * M1 := by
    rw [abs_mul]; exact mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
  have h8 : |x0' * (x1 - x1')| ≤ M1 * (M1 * β) := by
    rw [abs_mul]; exact mul_le_mul h6 h4 (abs_nonneg _) hM1
  calc |(y - y') - (w - w') + ((x0 - x0') * x1 + x0' * (x1 - x1'))|
      ≤ |y - y'| + |w - w'| + (|(x0 - x0') * x1| + |x0' * (x1 - x1')|) := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        · exact abs_sub _ _
        · exact abs_add_le _ _
    _ ≤ M2 * β + M1 * M1 * β + (M1 * β * M1 + M1 * (M1 * β)) := by gcongr
    _ = (M2 + 3 * M1 ^ 2) * β := by ring

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The constants `M₁ = α N (√N s)` and `M₂ = α N (√N s)²`. -/
def M1c (S : EventSetting F m hm1 c₁ χ₀ D) : ℝ := F.βs m * (N * (Real.sqrt N * S.s))

def M2c (S : EventSetting F m hm1 c₁ χ₀ D) : ℝ := F.βs m * (N * (Real.sqrt N * S.s) ^ 2)

theorem pointwise_bound (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hcont : Continuous χ₀)
    (hA : YMFlow.CondLaw.PartA N ε K) (hC : YMFlow.CondLaw.PartC N ε K)
    (hSU : YMFlow.Facts.SU.Stmt N) (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) (H : HaarChart N)
    (hα : 0 < F.βs m) (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    {Z : ℕ} (hR : Z + K.R₀ + 1 ≤ S.RY)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N)
    (hZ1 : pdist e₁.1 S.o ≤ Z) (hZ2 : pdist e₂.1 S.o ≤ Z) (hX1 : ‖X₁‖ ≤ 1) (hX2 : ‖X₂‖ ≤ 1)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰) :
    |dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![X₁, X₂] -
        (S.avg (_root_.YMFlow.Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X₁ X₂) V -
          S.avg (fun A B => _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁ A B *
            _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₂ X₂ A B) V +
          S.avg (_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁) V *
            S.avg (_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₂ X₂) V)| ≤
      (M2c S + 3 * M1c S ^ 2) *
        (F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V).toReal := by
  have hZ : ∀ i, pdist (![e₁, e₂] i).1 S.o ≤ Z := by
    intro i; fin_cases i
    · exact hZ1
    · exact hZ2
  have hX : ∀ i, ‖(![X₁, X₂] : Fin 2 → Lie N) i‖ ≤ 1 := by
    intro i; fin_cases i
    · exact hX1
    · exact hX2
  have hcube : ∀ i, LinkOfCubeT S.o S.RY (![e₁, e₂] i) := fun i =>
    Lib.LatticeSym.linkOfCube_of_pdist (by have := hZ i; omega)
  obtain ⟨-, hform⟩ := hess_bridge S V ![e₁, e₂] ![X₁, X₂] hA hE hα hX hcube
  have hdir : dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![X₁, X₂] =
      fderiv ℝ (fderiv ℝ (fun t => S.hOf (sliceB S V ![e₁, e₂] ![X₁, X₂] t) V)) 0
        (Pi.single 0 1) (Pi.single 1 1) := by
    unfold dirDeriv
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hdir, hform]
  have hsq : S.s⁻¹ ^ 2 = F.βs m := sinv_sq S hα
  have hsT := tBounds_of hE hs
  have hb1 : ∀ (a : Fin 2) q, |Phi1 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] a q| ≤ M1c S :=
    fun a q => abs_Phi1_le hsT hα.le (S.Bfld V) ![e₁, e₂] ![X₁, X₂] hX a q
  have hb2 : ∀ q, |Phi2 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] 0 1 q| ≤ M2c S :=
    fun q => abs_Phi2_le hsT hα.le (S.Bfld V) ![e₁, e₂] ![X₁, X₂] hX 0 1 q
  have hM1 : 0 ≤ M1c S := (abs_nonneg _).trans (hb1 0 (fun _ => 1))
  have hf1 : ∀ (a : Fin 2) (A : Field (Torus (F.side m)) (Lie N))
      (q : Field (Torus (F.side (m + 1))) (SU N)),
      (∀ i, q (![e₁, e₂] i) = F.Qf m hm1 (expField (S.s • A)) (![e₁, e₂] i)) →
      Phi1 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] a q =
        _root_.YMFlow.Hessian.scoreL F m hm1 H S.s (![e₁, e₂] a) (![X₁, X₂] a) A (S.Bfld V) := by
    intro a A q hq
    rw [scoreL_eq H hsT A (S.Bfld V) _ _ ![e₁, e₂] ![X₁, X₂] a rfl rfl, hsq]
    exact Phi1_congr _ _ _ _ _ _ hq
  have hf2 : ∀ (A : Field (Torus (F.side m)) (Lie N))
      (q : Field (Torus (F.side (m + 1))) (SU N)),
      (∀ i, q (![e₁, e₂] i) = F.Qf m hm1 (expField (S.s • A)) (![e₁, e₂] i)) →
      Phi2 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] 0 1 q =
        _root_.YMFlow.Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X₁ X₂ A (S.Bfld V) := by
    intro A q hq
    rw [scoreL2_eq H hsT A (S.Bfld V) e₁ e₂ X₁ X₂, hsq]
    exact Phi2_congr _ _ _ _ _ _ _ hq
  have hmeas1 : ∀ a, Measurable (Phi1 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] a) :=
    fun a => (continuous_Phi1 hsT _ _ _ _ a).measurable
  have hmeas2 : Measurable (Phi2 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] 0 1) :=
    (continuous_Phi2 hsT _ _ _ _ 0 1).measurable
  have k := fun {φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ} (hφm : Measurable φ) {M : ℝ}
    (hφb : ∀ q, |φ q| ≤ M) (f : Field (Torus (F.side m)) (Lie N) →
      Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : ∀ (A : Field (Torus (F.side m)) (Lie N)) (q : Field (Torus (F.side (m + 1))) (SU N)),
      (∀ i, q (![e₁, e₂] i) = F.Qf m hm1 (expField (S.s • A)) (![e₁, e₂] i)) →
        φ q = f A (S.Bfld V)) =>
    avg_cut S hc hχ hcont hA hC hSU hα hL hs hbig hδ ![e₁, e₂] hZ hR V hV φ hφm hφb f hf
  have t2 := k hmeas2 hb2 _ hf2
  have t12 := k ((hmeas1 0).mul (hmeas1 1)) (M := M1c S * M1c S)
    (fun q => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hb1 0 q) (hb1 1 q) (abs_nonneg _) hM1)
    (fun A B => _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁ A B *
      _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₂ X₂ A B)
    (fun A q hq => by
      show Phi1 _ _ _ _ _ 0 q * Phi1 _ _ _ _ _ 1 q = _
      rw [hf1 0 A q hq, hf1 1 A q hq]; rfl)
  have t1 := k (hmeas1 0) (hb1 0) _ (fun A q hq => hf1 0 A q hq)
  have t1' := k (hmeas1 1) (hb1 1) _ (fun A q hq => hf1 1 A q hq)
  haveI := ((hA F m hm1).2.1 (S.Vof (S.Bfld V) V)).1
  haveI := ((hA F m hm1).2.1 V).1
  have hsc : ∀ (a : Fin 2) A B, |_root_.YMFlow.Hessian.scoreL F m hm1 H S.s
      (![e₁, e₂] a) (![X₁, X₂] a) A B| ≤ M1c S := by
    intro a A B
    rw [scoreL_eq H hsT A B _ _ ![e₁, e₂] ![X₁, X₂] a rfl rfl, hsq]
    exact abs_Phi1_le hsT hα.le B ![e₁, e₂] ![X₁, X₂] hX a _
  have h5 : |Ec S V (fun p => Phi1 (F.βs m) S.s (S.Bfld V) ![e₁, e₂] ![X₁, X₂] 1 (Qp F hm1 p))| ≤
      M1c S := Lib.Misc.integral_bound _ _ fun p => hb1 1 _
  have h6 : |S.avg (_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁) V| ≤ M1c S := by
    unfold EventSetting.avg
    refine Lib.Misc.integral_bound _ _ fun p => ?_
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (Lib.OneStep.chi_nonneg S hχ _ _)]
    calc S.chi p.1 V * |_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁ (S.Afld p.1 V) (S.Bfld V)|
        ≤ 1 * M1c S := mul_le_mul (Lib.OneStep.chi_le_one S hχ _ _) (hsc 0 _ _) (abs_nonneg _) zero_le_one
      _ = M1c S := one_mul _
  exact final_alg hM1 ENNReal.toReal_nonneg t2 t12 t1 t1' h5 h6

end YMFlow.M1.Hessian
