module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Proofs.HSEquation.Final
public import YMFlow.M2.Proofs.HSEquation.Thresh
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.PC1
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor29
import YMFlow.Lib.Taylor.Taylor38

/-!
# l.hsequation (Lemma 9.4)

With `h_{e,a} = G⟨t_a, f_{[e]}⟩` and `w_e = Σ_a ⟨t_a, (A-JB)_e h_{e,a} - Σ_{e'}Γ(e,e')(∂_{e'}h_{e,a} - h_{e,a}∂_{e'}P)⟩`,
(e.interpolation) and the symmetry `𝓜_G f = Σ Γ f_{[e]}·∂G` give `G(f - E) - 𝓜_G f + G𝓜_P f = Σ_{e ∉ 𝒯} w_e` at the
fields which vanish on `𝒯` (`sum_wfun`). The near links are l.byparts for `h_{e,a}` with `2G₀F_e` and `ε/2`; the far
links are bounded pointwise on the support of `χ` by `dim · G₀F_e K(log β)` with `K` a power of `log β`, which needs the
a-priori bound `|∂_{e'}P| ≤ M_P` on the ball, i.e. `|∂_{e'}𝓡| ≲ β^{-u+1/2}` (x.remainder, `Periodisation`).

The bound of `∂𝓡` is the one use of `Remainder.Stmt`; `PolyBridge.Stmt` is not used.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open YMFlow Filter MeasureTheory
open scoped ENNReal

/-- The arithmetic of the final bound. -/
theorem final_arith {β G₀ dim SN SA Kf cf cfar x y E v : ℝ} (hβ : 0 < β) (hG₀ : 0 ≤ G₀) (hdim : 0 ≤ dim)
    (hSN : SN ≤ SA) (hSA : SA ≤ cf * β ^ y) (hcfar : 0 ≤ cfar) (hKf : Kf ≤ β)
    (hxy : x + y = E) (hv : 1 + -v = E) :
    dim * (2 * G₀ * β ^ x) * SN + dim * G₀ * Kf * (cfar * β ^ (-v)) ≤
      (2 * dim * cf + dim * cfar) * G₀ * β ^ E := by
  have h1 : dim * (2 * G₀ * β ^ x) * SN ≤ 2 * dim * cf * G₀ * β ^ E := by
    have hb : 0 ≤ dim * (2 * G₀ * β ^ x) := by positivity
    calc dim * (2 * G₀ * β ^ x) * SN ≤ dim * (2 * G₀ * β ^ x) * (cf * β ^ y) :=
          mul_le_mul_of_nonneg_left (hSN.trans hSA) hb
      _ = 2 * dim * cf * G₀ * (β ^ x * β ^ y) := by ring
      _ = 2 * dim * cf * G₀ * β ^ E := by rw [← Real.rpow_add hβ, hxy]
  have h2 : dim * G₀ * Kf * (cfar * β ^ (-v)) ≤ dim * cfar * G₀ * β ^ E := by
    have hb : 0 ≤ dim * G₀ * (cfar * β ^ (-v)) := by positivity
    calc dim * G₀ * Kf * (cfar * β ^ (-v)) = dim * G₀ * (cfar * β ^ (-v)) * Kf := by ring
      _ ≤ dim * G₀ * (cfar * β ^ (-v)) * β := mul_le_mul_of_nonneg_left hKf hb
      _ = dim * cfar * G₀ * (β ^ (1 : ℝ) * β ^ (-v)) := by rw [Real.rpow_one]; ring
      _ = dim * cfar * G₀ * β ^ E := by rw [← Real.rpow_add hβ, hv]
  calc _ ≤ 2 * dim * cf * G₀ * β ^ E + dim * cfar * G₀ * β ^ E := add_le_add h1 h2
    _ = _ := by ring

theorem max_mul_le {a t : ℝ} (ht : 0 ≤ t) : max (a * t) 0 ≤ max a 0 * t :=
  max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) (by positivity)

/-- **Lemma 9.4** from l.byparts, x.gaussequation, x.remainder (only its part `Periodisation`) and
l.fluctuation; the listed statement `PolyBridge` is not used. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.BypartsP.Stmt N ε K) → (_root_.YMFlow.M2.GaussEquation.Stmt N ε K) →
    (_root_.YMFlow.M2.PolyBridge.Stmt N) → (_root_.YMFlow.M2.Remainder.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.HSEquation.Stmt N ε K := by
  intro N ε K hByp hGE _ hRem hFl c Cj q u CW CR H c₁ hc χ₀ hχ D hD n w hw p hp ε₁ hε₁ Cf Cfar
  by_cases hcp : 0 < c
  swap
  · exact ⟨0, 0, fun W _ F m hm1 _ _ => absurd (W F m hm1.prev 0).c_pos hcp⟩
  have hN : 0 < N := by have := K.two_le_N; omega
  have hPer := hRem.2.2.2.2.2.2.2
  obtain ⟨hPSD, hInt, -, -⟩ := hGE
  obtain ⟨ηc, hηc, hηc1, hcl⟩ := Lib.Resolvent.exists_class (N := N) hcp Cj CW
  obtain ⟨cF, CF, hcF, hBody⟩ := hFl ηc (c / 2) hηc hηc1 (half_pos hcp)
  obtain ⟨CY, hCY0, hLY⟩ := Lib.Taylor.ly_bound (q := q) (Cj := Cj) K H hcp n
  obtain ⟨A₁, hA₁⟩ := hByp c Cj q u CW CR H c₁ hc χ₀ hχ D hD n p hp (ε₁ / 2) (half_pos hε₁)
  set CΓ := |CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4) with hCΓ
  set CJ := 4 * |CF| * Lib.Graphs.B1 (cF / 4) ^ 4 with hCJ
  set dim := (Fintype.card (LieIdx N) : ℝ) with hdim
  set MR := dim * max (CR (2 * D + 8) (1 / 2)) 0 with hMR
  set Kc := 2 * (1 + CJ) + CΓ * (2 + n * CY * 3 ^ (n + 2) + MR) with hKc
  set v := w + ((n : ℝ) + 1) / 2 - ε₁ + 1 with hv
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.1 ((Real.tendsto_log_atTop.eventually_ge_atTop 2).and
    (Lib.Misc.ev_logpow_le Kc ((2 * D + 7) * (n + 2))))
  refine ⟨max A₁ A₂, 2 * dim * max (Cf (ε₁ / 2)) 0 + dim * max (Cfar v) 0,
    fun W hW F m hm1 S hβ => ?_⟩
  intro Γ J Y R ρ f hfm hfI hCf hCfar G G₀ hG g₁ g₃ Φ
  obtain ⟨hL2, hKβ⟩ := hA₂ (F.βs m) ((le_max_right _ _).trans hβ)
  have hβ3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ0 : 0 < F.βs m := by linarith
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith
  have hW' := hW
  obtain ⟨hu, -, hSD, hDat⟩ := hW'
  obtain ⟨-, -, -, -, -, -, -, -, hΓd, hJd, -⟩ := (hBody (W F m hm1.prev 0).kernel
    (hcl (W F m hm1.prev 0).toLocalTerms (hSD F m hm1.prev))).2.2.2.2.2 (F.side (m + 1)) (F.side m)
    (F.side_succ hm1)
  have hcov := (hPSD c Cj (W F m hm1.prev 0) CW (hSD F m hm1.prev) F m hm1).2
  have hI := hInt c Cj (W F m hm1.prev 0) CW (hSD F m hm1.prev) F m hm1 f hfm hfI
  have hRs : ContDiff ℝ 1 R :=
    (Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hs0 : 0 < S.s := Real.rpow_pos_of_pos hβ0 _
  have hs1 : S.s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  have hLpos : (0 : ℝ) ≤ Real.log (F.βs m) := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hρD : ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, ‖A e‖ ≤ ρ) →
      ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ (2 * D + 8) := fun A hA e => by
    refine (hA e).trans ?_
    have h1 : Real.log (F.βs m) ^ (2 * D + 8) = Real.log (F.βs m) ^ (2 * D + 7) * Real.log (F.βs m) := by
      rw [show 2 * D + 8 = (2 * D + 7) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hL2 (by positivity) |>.trans_eq' (by ring)
  have hMR0 : 0 ≤ MR := by positivity
  have hCΓ0 : 0 ≤ CΓ := by have := Lib.Graphs.B1_nonneg (cF / 4); positivity
  have hCJ0 : 0 ≤ CJ := by have := Lib.Graphs.B1_nonneg (cF / 4); positivity
  obtain ⟨hfin, hsum⟩ := sum_toReal_le Finset.univ _ (hCf (ε₁ / 2) (half_pos hε₁))
  set Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ := fun B => gaussExpT Γ (fun Z => f (applyJT J B + Z) B)
  set P : FF N (F.side m) (F.side (m + 1)) ℝ := fun A B => Pfun K (W F m hm1.prev) H n S.s R A B
  have hHyp : Hyp S Γ J f G P Ef G₀ CΓ CJ (n * (CY * (1 + ρ) ^ (n + 2)) + MR) :=
    { tree := fun e e' he => by simp only [Γ, torusGamma, gammaT]; exact dif_neg fun h => h.1 he
      tree' := fun e e' he => by simp only [Γ, torusGamma, gammaT]; exact dif_neg fun h => h.2 he
      fmeas := hfm
      fbm := fun e => (hI.1 e).1
      fbc := fun e B => ((hI.1 e).2 B).1
      Em := measurable_gaussE hfm
      ident := fun A B hA => (hI.2 A B hA).2.2.2.2.2.2.2.2.2
      fin := fun e => hfin e (Finset.mem_univ _)
      Γs := fun e => rowsumΓ_le hcF Γ hΓd e.1
      Js := fun e => rowsumJ_le (F.side_succ hm1) hcF J hJd e
      funG := hG
      Pm := fun e' => measurable_coordGrad_Pfun H hcp (W F m hm1.prev) (F.side_succ hm1) n S.s hRs e'.1
      MP0 := by positivity
      Pb := fun A B hb e' => norm_coordGrad_Pfun_le H hcp (W F m hm1.prev) (F.side_succ hm1) n hs0.le hs1 hRs
        hCY0 (hLY (W F m hm1.prev) _ _ (F.side_succ hm1)) hMR0 hρ0 hb.2.1 hb.2.2 e'.1 fun Z =>
          (Lib.Taylor.dR_bound hPer W hDat (D' := 2 * D + 8) (by linarith) (ε₁ := 1 / 2) (by norm_num) F m hm1.prev A
            (hρD A hb.2.1) e'.1 Z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_right (le_max_right _ _)
                (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith)))) (by positivity)) (norm_nonneg _)) }
  have hpos : 0 < (F.law (m + 1) hm1 S.𝒰).toReal := (Real.exp_pos _).trans_le S.prob
  have hU0 : F.law (m + 1) hm1 S.𝒰 ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  have hU1 : F.law (m + 1) hm1 S.𝒰 ≠ ⊤ := fun h0 => by rw [h0] at hpos; simp at hpos
  classical
  set qn : FreeT K.b (F.side m) → Prop :=
    fun e => ¬ (Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ)) with hqn
  set Kf := kfar (2 * D + 7) CJ CΓ CY MR n (Real.log (F.βs m)) with hKf
  have hKfβ : Kf ≤ F.βs m := (kfar_le (by linarith) hCJ0 hCΓ0 hCY0 hMR0 n hL1).trans hKβ
  have hG₀ := hHyp.G₀_nonneg
  obtain ⟨-, hfarsum⟩ := sum_toReal_le (Finset.univ.filter fun e : FreeT K.b (F.side m) =>
    Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ))
    (fun e => FeSup K.b Γ J f ρ e.1) (hCfar v)
  have hfilt : Finset.univ.filter (fun e => ¬ qn e) = Finset.univ.filter (fun e : FreeT K.b (F.side m) =>
      Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ)) :=
    Finset.filter_congr fun e _ => not_not
  have hfar : ∑ e ∈ Finset.univ.filter (fun e => ¬ qn e), dim * (G₀ * hHyp.Fe e.1 *
      (ρ * (1 + CJ) + CΓ * (2 + (n * (CY * (1 + ρ) ^ (n + 2)) + MR)))) ≤
      dim * G₀ * Kf * (max (Cfar v) 0 * F.βs m ^ (-v)) := by
    rw [hfilt]
    have e1 : ∀ e : FreeT K.b (F.side m), dim * (G₀ * hHyp.Fe e.1 *
        (ρ * (1 + CJ) + CΓ * (2 + (n * (CY * (1 + ρ) ^ (n + 2)) + MR)))) = dim * G₀ * Kf * hHyp.Fe e.1 :=
      fun e => by simp only [hKf, kfar, ρ]; ring
    rw [Finset.sum_congr rfl fun e _ => e1 e, ← Finset.mul_sum]
    have hKf0 : 0 ≤ Kf := by simp only [hKf, kfar]; positivity
    exact mul_le_mul_of_nonneg_left (hfarsum.trans (max_mul_le (by positivity))) (by positivity)
  have hB := hA₁ W hW F m hm1 S ((le_max_left _ _).trans hβ)
  have hnb : ∀ e : FreeT K.b (F.side m), qn e → ∀ a,
      ((∀ V ∈ S.𝒰, M2.AvgIntegrable S (g1p Γ J f G e.1 a) V ∧
        ∀ e', M2.AvgIntegrable S (g2p Γ J f G P e.1 a e') V) ∧
      AEMeasurable (fun V => ‖lhsV S Γ J f G P e a V‖) ((F.law (m + 1) hm1).restrict S.𝒰)) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ‖lhsV S Γ J f G P e a V‖) ≤
        ENNReal.ofReal (2 * G₀ * hHyp.Fe e.1 * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁ / 2)) := fun e he a => by
    have := hB e.1 e.2 (not_lt.1 he) (hfun K.b Γ J f G e.1 a) _ (hHyp.funHyp_hfun e a)
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hmain := hHyp.normPU_Phi_le hN hc hχ hL1 qn hfar hp hU0 hU1 (fun e he a => (hnb e he a).1)
    (fun e => 2 * G₀ * hHyp.Fe e.1 * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁ / 2))
    (fun e => by have := hHyp.Fe_nonneg e.1; positivity) (fun e he a => (hnb e he a).2)
  refine ⟨⟨hcov, fun B => ?_⟩, fun V _ => ⟨hHyp.avgInt1 hN hc hχ hL1 V, hHyp.avgInt2 hN hc hχ hL1 V,
    hHyp.avgInt3 hN hc hχ hL1 V⟩, (hHyp.measurable_Phi hN hc hχ.1.continuous).aemeasurable,
    hmain.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h0 := ((hI.2 0 B (fun _ _ => rfl)).1 0 ⟨le_rfl, zero_le_one⟩).1
    refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [thetaArg, zero_smul, zero_add, sub_zero, one_smul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_one]
    rfl
  have e2 : ∑ e ∈ Finset.univ.filter qn, dim * (2 * G₀ * hHyp.Fe e.1 *
      F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁ / 2)) = dim * (2 * G₀ * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁ / 2)) *
        ∑ e ∈ Finset.univ.filter qn, hHyp.Fe e.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [e2]
  exact final_arith hβ0 hG₀ (by positivity) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun e _ _ => hHyp.Fe_nonneg e.1) (hsum.trans (max_mul_le (by positivity))) (le_max_right _ _) hKfβ
    (by ring) (by rw [hv]; ring)

end YMFlow.M2.Proofs.HSEquation
