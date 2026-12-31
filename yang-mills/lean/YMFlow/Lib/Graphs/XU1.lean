module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Event
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06

/-!
# YMFlow.Lib.Graphs.XU1

Library subject `Graphs`: the weight on the slice of one link in the exponential chart, the steps which do not depend on the action.
Text shared by the M1 proof `YMFlow.M1.Proofs.Byparts` and the M2 proof `YMFlow.M2.Proofs.BypartsP` (`Weight.lean`: the proof of `hXi` in
`weight_factor`; `WeightHyp.lean`: the four hypotheses proved in `weight_hyp`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The factor `Ξ` on the slice `U_X`: if the coarse links in `Near` see `Q(U_X, ω)_f = Q_f(exp(sA_X))` and `g(V)V_f = exp(sB_f)`, and the others do
not see the link `e'`, then `Ξ(U_X, g(V)V) = e^{-β Σ_{f ∈ Near} ρ(exp(sB_f) Q_f(exp(sA_X))⁻¹)} K₁`, with a constant `K₁ ≥ 0` (the far links). -/
theorem Xi_UX_eq (V : F.Coarse m) (U₀ : F.Fine m) (A₀ : Field (Torus (F.side m)) (Lie N))
    (e' : FreeT K.b (F.side m)) (Bc : Field (Torus (F.side (m + 1))) (Lie N)) {O : Set (Lie N)}
    (Near : Finset (Link (Torus (F.side (m + 1)))))
    (hB : ∀ f ∈ Near, gaugeAct (S.g V) V f = expSU (S.s • Bc f))
    (hQN : ∀ X ∈ O, ∀ ω, ∀ f ∈ Near, K.Q (F.side_succ hm1) (UX U₀ e'.1 X) ω f =
      F.Qf m hm1 (expField (S.s • AX (F := F) S.s A₀ e'.1 X)) f)
    (hQF : ∀ X ∈ O, ∀ ω, ∀ f ∉ Near, K.Q (F.side_succ hm1) (UX U₀ e'.1 X) ω f =
      K.Q (F.side_succ hm1) U₀ ω f) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ X ∈ O, F.Xi m hm1 (UX U₀ e'.1 X) (gaugeAct (S.g V) V) =
      Real.exp (-(F.βs m * ∑ f ∈ Near,
        rho (expSU (S.s • Bc f) * (F.Qf m hm1 (expField (S.s • AX (F := F) S.s A₀ e'.1 X)) f)⁻¹))) * K₁ := by
  classical
  set β := F.βs m
  set s := S.s
  set Vg := gaugeAct (S.g V) V
  -- the far part of `Ξ`
  set g : Ω (F.side (m + 1)) → ℝ := fun ω => Real.exp (-(β * ∑ f ∈ Finset.univ.filter (· ∉ Near),
    rho (Vg f * (K.Q (F.side_succ hm1) U₀ ω f)⁻¹)))
  set K₁ : ℝ := ∫ ω, g ω ∂(omegaLaw (F.side (m + 1)))
  have hK₁ : 0 ≤ K₁ := integral_nonneg fun _ => (Real.exp_pos _).le
  set ρN : Lie N → ℝ := fun X => ∑ f ∈ Near,
    rho (expSU (s • Bc f) * (F.Qf m hm1 (expField (s • AX (F := F) s A₀ e'.1 X)) f)⁻¹)
  refine ⟨K₁, hK₁, fun X hX => ?_⟩
  change F.Xi m hm1 (UX U₀ e'.1 X) Vg = Real.exp (-(β * ρN X)) * K₁
  unfold Flow.Xi
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [g]
  rw [← Real.exp_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Near)]
  have h1 : ∑ f ∈ Finset.univ.filter (· ∈ Near),
      rho (Vg f * (K.Q (F.side_succ hm1) (Lib.Graphs.UX U₀ e'.1 X) ω f)⁻¹) = ρN X := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hB f hf, hQN X hX ω f hf]
  have h2 : ∑ f ∈ Finset.univ.filter (· ∉ Near),
      rho (Vg f * (K.Q (F.side_succ hm1) (Lib.Graphs.UX U₀ e'.1 X) ω f)⁻¹) =
      ∑ f ∈ Finset.univ.filter (· ∉ Near), rho (Vg f * (K.Q (F.side_succ hm1) U₀ ω f)⁻¹) := by
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hQF X hX ω f (Finset.mem_filter.1 hf).2]
  rw [h1, h2]
  ring

/-- The hypotheses of the weight formula on the slice of a link `e'` of `bY`, `|X| < 3 s L⁷`, with the near coarse links `|e' - bf| ≤ R₀ b`. -/
theorem slice_near_far (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹)
    (hδ : 4 * (3 * (S.s * Lib.Misc.L7 S)) ≤ K.δ₀)
    (V : F.Coarse m) (hV : V ∈ S.𝒰) (U : F.Fine m) (e' : FreeT K.b (F.side m)) {Rf : ℕ}
    (he' : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf) (hR : 2 * K.R₀ + Rf + 1 ≤ S.RY)
    (hK : K0 S U e'.1 ≠ 0) :
    (∀ f ∈ Lib.OneStep.NearSet (hm1 := hm1) e'.1, gaugeAct (S.g V) V f = expSU (S.s • S.Bfld V f)) ∧
    (∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)), ∀ ω, ∀ f ∈ Lib.OneStep.NearSet (hm1 := hm1) e'.1,
      K.Q (F.side_succ hm1) (UX U e'.1 X) ω f = F.Qf m hm1 (expField (S.s • AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X)) f) ∧
    (∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)), ∀ ω, ∀ f ∉ Lib.OneStep.NearSet (hm1 := hm1) e'.1,
      K.Q (F.side_succ hm1) (UX U e'.1 X) ω f = K.Q (F.side_succ hm1) U ω f) ∧
    (∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)), ∀ f ∉ Lib.OneStep.NearSet (hm1 := hm1) e'.1,
      F.Qf m hm1 (expField (S.s • AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X)) f =
        F.Qf m hm1 (expField (S.s • Lib.Misc.Ahat S U)) f) := by
  have hs := s_pos S
  have hb := K.three_le_b
  refine ⟨fun f hf => ?_, fun X hX ω f hf => ?_, fun X hX ω f hf => ?_, fun X hX f hf => ?_⟩
  · -- `g(V)V_f = exp(sB_f)` on the near links
    have hcube : LinkOfCubeT S.o S.RY f :=
      Lib.LatticeSym.linkOfCube_of_near (F.side_succ hm1) (by omega) S.o e'.1 he' f (Finset.mem_filter.1 hf).2
        (by omega)
    have hev := (S.event V hV f hcube).1
    simp only [EventSetting.Bfld, hV, hcube, and_self, if_true, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
    exact ((hc.2.2.1 _ hev).2.1).symm
  · -- `Q_f(U_X, ω) = Q_f(exp(sA_X))` on the near links
    have h1 : K.Q (F.side_succ hm1) (Lib.Graphs.UX U e'.1 X) ω f =
        K.Q (F.side_succ hm1) (expField (S.s • Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X)) ω f :=
      K.Q_local (F.side_succ hm1) f _ _ ω ω (fun g hg =>
        (Lib.Graphs.exp_AX_eq S hc hχ hL hbig U e'.1 hK (Lib.OneStep.cells_of_near S he' hR hf hg) X).symm)
        (fun _ _ => rfl)
    rw [h1]
    refine K.Q_flat (F.side_succ hm1) _ ω f fun p _ => ?_
    refine (Lib.OneStep.hol_le hmul hinv habs _ (t := 3 * (S.s * Lib.Misc.L7 S)) (fun g => ?_) p).trans hδ
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hX' : ‖X‖ < 3 * (S.s * Lib.Misc.L7 S) := by simpa using hX
    by_cases hg : g = e'.1
    · subst hg
      simp only [Lib.Graphs.AX, Function.update_self, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      linarith [hX'.le]
    · simp only [Lib.Graphs.AX, Function.update_of_ne hg]
      have := Lib.Graphs.norm_Ahat_lt_of_K0 S hχ hL hK g hg
      nlinarith [Lib.Graphs.L7_pos S hL]
  · -- far links do not see `e'`
    refine K.Q_local (F.side_succ hm1) f _ _ ω ω (fun g hg => ?_) (fun _ _ => rfl)
    have hne : g ≠ e'.1 := by
      rintro rfl
      exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
    simp [Lib.Graphs.UX, Function.update_of_ne hne]
  · unfold Flow.Qf
    refine K.q_local f.2 _ _ fun g hg => ?_
    simp only [translate, periodic, expField, Pi.smul_apply]
    have hne : projLink (F.side m) (g.1 + coarseZ K.b (liftPt f.1), g.2) ≠ e'.1 := by
      intro heq
      refine hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have h1 : e'.1.1 = proj (F.side m) g.1 + coarsePt (F.side_succ hm1) f.1 := by
        rw [← heq, ← Lib.OneStep.proj_coarseZ (F.side_succ hm1)]
        exact Lib.Misc.proj_add _ _
      have h2 := Lib.OneStep.pdist_proj_add_le (L := F.side m) g.1 (coarsePt (F.side_succ hm1) f.1)
      rw [← h1] at h2
      exact h2.trans hg
    simp [Lib.Graphs.AX, Function.update_of_ne hne]

end YMFlow.Lib.Graphs
