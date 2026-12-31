module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Critical.Critical07

/-!
# YMFlow.Lib.SUChart.RJ1

Library subject `SUChart`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Output.Conj`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open MeasureTheory Filter Topology Finset
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem rho_conj (V g : SU N) : rho (g * V * g⁻¹) = rho V := by
  have : (YMFlow.Lib.SUChart.mat (g * V * g⁻¹)).trace = (YMFlow.Lib.SUChart.mat V).trace := by
    rw [YMFlow.Lib.Resolvent.mat_mul, YMFlow.Lib.Resolvent.mat_mul, YMFlow.Lib.Resolvent.mat_inv, Matrix.trace_mul_cycle, YMFlow.Lib.SUChart.star_mul_self g, Matrix.one_mul]
  simp only [rho, this]

/-- The constant gauge transformation preserves Haar measure. -/
theorem integral_conj (L : ℕ+) (g : SU N) (F : Field (Torus L) (SU N) → ℝ) :
    ∫ U, F (gaugeAct (fun _ => g) U) ∂haarField L = ∫ U, F U ∂haarField L := by
  let e : Field (Torus L) (SU N) ≃ᵐ Field (Torus L) (SU N) :=
    { toFun := fun U f => g * U f * g⁻¹
      invFun := fun U f => g⁻¹ * U f * g
      left_inv := fun U => by funext f; group
      right_inv := fun U => by funext f; group
      measurable_toFun := measurable_pi_lambda _ fun f => by
        have : Measurable fun v : SU N => g * v * g⁻¹ := by fun_prop
        exact this.comp (measurable_pi_apply f)
      measurable_invFun := measurable_pi_lambda _ fun f => by
        have : Measurable fun v : SU N => g⁻¹ * v * g := by fun_prop
        exact this.comp (measurable_pi_apply f) }
  have hmp : MeasurePreserving e (haarField L) (haarField L) :=
    ⟨e.measurable, YMFlow.Lib.Haar.haarField_map_lr YMFlow.Lib.Haar.Tree.map_mul_left_haar (YMFlow.Lib.Haar.map_mul_right_haar _)
      (fun _ => g) (fun _ => g⁻¹)⟩
  exact hmp.integral_comp' F

theorem treeOne_conj (b : ℕ) {L : ℕ+} (g : SU N) (U : Field (Torus L) (SU N)) :
    treeOne b (gaugeAct (fun _ => g) U) = gaugeAct (fun _ => g) (treeOne b U) := by
  funext e
  by_cases h : inTreeT b e <;> simp [treeOne, gaugeAct, h]

theorem qLocal_conj (K : Construction N ε) (Lc : ℕ+) {c' : ℝ} (hδ : 4 * c' ≤ K.δ₀) (g : SU N)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : ∀ e, absSU (U e) ≤ c') (e : Link (Torus Lc)) :
    K.qLocal (gaugeAct (fun _ => g) U) e = g * K.qLocal U e * g⁻¹ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have hT : ∀ p, absSU (hol U p) ≤ K.δ₀ := fun p => (YMFlow.Lib.Resolvent.absSU_hol_le hN _ hU p).trans hδ
  have hG : ∀ p, absSU (hol (gaugeAct (fun _ => g) U) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj]; exact hT p
  have fU : ∀ ω, K.Q h U ω e = K.qLocal U e := fun ω => K.Q_flat h _ ω e fun p _ => hT p
  have fG : ∀ ω, K.Q h (gaugeAct (fun _ => g) U) ω e = K.qLocal (gaugeAct (fun _ => g) U) e :=
    fun ω => K.Q_flat h _ ω e fun p _ => hG p
  have key := YMFlow.Lib.Misc.Q_gauge_pointwise K h (fun _ => g) U e (fun ω ω' => by rw [fU, fU])
    (fun ω ω' => by rw [fG, fG]) (fun _ => 0)
  rwa [fG, fU] at key

theorem expField_conj {L : ℕ+} (g : SU N) (s : ℝ) (B : Field (Torus L) (Lie N)) (f : Link (Torus L)) :
    expField (s • fun f => adSU g (B f)) f = g * expField (s • B) f * g⁻¹ := by
  simp only [expField, Pi.smul_apply, ← adSU_smul, expSU_adSU]

/-- **The Laplace integral is invariant under constant conjugation.** -/
theorem laplaceInt_conj (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (g : SU N) {c' : ℝ} (hc0 : 0 ≤ c') (hc' : c' ≤ K.δ₀ / 4) (β : ℝ) (B : Field (Torus Lc) (Lie N)) :
    laplaceInt K W Lc c' β (fun f => adSU g (B f)) = laplaceInt K W Lc c' β B := by
  have hN : 1 ≤ N := by have := K.two_le_N; omega
  unfold laplaceInt
  rw [← integral_conj (K.fineSide Lc) g]
  congr 1
  funext U
  have hc : ∀ e, absSU (gaugeAct (fun _ => g) U e) = absSU (U e) := fun e => YMFlow.Lib.Resolvent.absSU_conj _ _
  simp only [hc]
  split_ifs with hP
  · have hsmall : ∀ e, absSU (treeOne K.b U e) ≤ c' := by
      intro e
      by_cases he : inTreeT K.b e
      · simp only [treeOne, he, if_true, YMFlow.Lib.Critical.absSU_one hN]
        exact hc0
      · simp only [treeOne, he, if_false]
        exact hP e he
    rw [treeOne_conj]
    set T := treeOne K.b U
    have h1 : ∀ h : Fin (q + 1), (W h).onTorus (gaugeAct (fun _ => g) T) = (W h).onTorus T :=
      fun h => YMFlow.Lib.Critical.onTorus_gaugeAct _ _ _
    have h2 : ∀ e, rho (expField ((β ^ (-(1 : ℝ) / 2)) • fun f => adSU g (B f)) e *
        (K.qLocal (gaugeAct (fun _ => g) T) e)⁻¹) =
        rho (expField ((β ^ (-(1 : ℝ) / 2)) • B) e * (K.qLocal T e)⁻¹) := by
      intro e
      rw [qLocal_conj K Lc (by linarith) g T hsmall, expField_conj,
        ← rho_conj (expField ((β ^ (-(1 : ℝ) / 2)) • B) e * (K.qLocal T e)⁻¹) g]
      congr 1
      group
    simp only [h1, h2]
  · rfl

end YMFlow.Lib.SUChart
