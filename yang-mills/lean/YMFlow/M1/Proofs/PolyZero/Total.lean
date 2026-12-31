module

public import YMFlow.M1.Proofs.PolyZero.Quant
import YMFlow.Lib.Misc.XU3

/-!
# PolyZero, helper: the explicit bound of the three totals
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The explicit bound: near rows + far rows + the normalisation. -/
theorem quant_total (hI : Interpolation.Stmt N ε K) (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hA : CondLaw.PartA N ε K) (S : EventSetting F m hm1 c₁ χ₀ D) (hβ : 3 ≤ F.βs m)
    (hb : 2 * (K.b : ℝ) ≤ Real.log (F.βs m))
    (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (hadm : AdmissibleCentres S.o S.RY (F.βs m) 𝒴)
    (C : ℝ) (d : ℕ) (ν : ℝ) (hν : 0 < ν) {f : MvPolynomial (LocalVar K.b (F.side (m + 1))
      (F.side m) N) ℝ}
    (h : RowGood F m hm1 D (localEval f) (feBound F m hm1 𝒴 C d D ν))
    {B' : ℝ} (hB' : 0 ≤ B')
    (hbyp : ∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
      (pdist e.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5 →
      ∀ (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
        (Fb : ℝ), _root_.YMFlow.Byparts.FunHyp S g Fb →
        S.norm1U (_root_.YMFlow.Byparts.lhs S g e) ≤ ENNReal.ofReal (Fb * B'))
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hΓ : ∀ e : Link (Torus (F.side m)),
      ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| ≤ C₁)
    (hJ : ∀ e : Link (Torus (F.side m)), ∑ f : Link (Torus (F.side (m + 1))),
      |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f| ≤ C₁)
    {Cg : ℝ} (hZ : ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (r : ℝ), 0 ≤ r →
      (∀ f', ‖B f'‖ ≤ r) → |F.ZExp m hm1 (localEval f) B| ≤ Cg * (1 + r) ^ d)
    (hOne : S.norm1U (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤
      ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))) :
    S.norm1U (fun V => S.avg (localEval f) V - F.ZExp m hm1 (localEval f) (S.Bfld V)) ≤
      ENNReal.ofReal (
        (Fintype.card (LieIdx N) : ℝ) *
          (max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) * (3 * cs ν) * B') +
        (Fintype.card (LieIdx N) : ℝ) *
          ((2 * Real.log (F.βs m) ^ (2 * D + 7) + C₁ * Real.log (F.βs m) ^ D + C₁) *
            (max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
              Real.exp (-(ν / 4) * Real.log (F.βs m) ^ 5) * (3 * cs (ν / 2)))) +
        (max Cg 0 * (1 + Real.log (F.βs m) ^ D) ^ d) *
          Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))) := by
  classical
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  set x := Real.log (F.βs m) with hx
  have hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V) := fun V => ((hA F m hm1).2.1 V).1
  set W := 2 * x ^ (2 * D + 7) + C₁ * x ^ D + C₁ with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ x ^ (2 * D + 7) := Real.rpow_nonneg hlog.le _
    have : 0 ≤ x ^ D := Real.rpow_nonneg hlog.le _
    positivity
  have hfb : ∀ e : FreeT K.b (F.side m), 0 ≤ feBound F m hm1 𝒴 C d D ν e.1 :=
    fun e => h.fb_nonneg e.2 hlog
  have hρ : ∀ y ∈ 𝒴, (pdist y S.o : ℝ) ≤ x ^ 4 := fun y hy => (hadm.2.2 y hy).2
  let Near : FreeT K.b (F.side m) → Prop := fun e =>
    (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ x ^ 5
  have hZc : 0 ≤ max Cg 0 * (1 + x ^ D) ^ d := by
    have : 0 ≤ x ^ D := Real.rpow_nonneg hlog.le _
    positivity
  have hO : 0 ≤ Real.exp (x ^ D - x ^ (D + 1)) := (Real.exp_pos _).le
  have hn := norm1U_total S hI hL hχ hβ hA h Near
    (fun e => feBound F m hm1 𝒴 C d D ν e.1 * B') (fun e => feBound F m hm1 𝒴 C d D ν e.1 * W)
    (fun e => mul_nonneg (hfb e) hB') (fun e => mul_nonneg (hfb e) hW0)
    (fun e he a => near_row S hL hχ hβ hP h e.2 a (hbyp e.1 e.2 he))
    (fun e _ a V => by
      have := far_row S hL hχ hβ V (hP V) h e.2 a (hΓ e.1) (hJ e.1)
      calc _ ≤ _ := this
        _ = _ := by rw [hW]; ring)
    (max Cg 0 * (1 + x ^ D) ^ d) (Real.exp (x ^ D - x ^ (D + 1))) hZc hO
    (fun V => by
      have := hZ (S.Bfld V) (x ^ D) (Real.rpow_nonneg hlog.le _) (norm_Bfld_le S hβ V)
      refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    hOne
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hnb : ∑ e ∈ Finset.univ.filter Near, feBound F m hm1 𝒴 C d D ν e.1 * B' ≤
      max C 0 * x ^ ((2 * D + 8) * d) * (3 * cs ν) * B' := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_feBound_le 𝒴 hadm.1 hadm.2.1 C d D ν hν hlog _) hB'
  have hfbd : ∑ e ∈ Finset.univ.filter (fun e => ¬ Near e),
      feBound F m hm1 𝒴 C d D ν e.1 * W ≤ W * (max C 0 * x ^ ((2 * D + 8) * d) *
        Real.exp (-(ν / 4) * x ^ 5) * (3 * cs (ν / 2))) := by
    rw [← Finset.sum_mul, mul_comm W]
    refine mul_le_mul_of_nonneg_right (far_sum 𝒴 hadm.1 hadm.2.1 S.o C d D ν hν hlog hρ hb _
      fun e he => ?_) hW0
    have : ¬ Near e := (Finset.mem_filter.1 he).2
    exact not_le.1 this
  have hnA : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hnb hnA
  have := mul_le_mul_of_nonneg_left hfbd hnA
  linarith

end YMFlow.M1.PolyZero
