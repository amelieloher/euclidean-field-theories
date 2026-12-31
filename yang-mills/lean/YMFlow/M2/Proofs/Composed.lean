module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.Composed.Total
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor15
import YMFlow.Lib.Taylor.Taylor18

/-!
# p.composed (Proposition 2.4, 02:204-229): several steps

The regularity of `τ_{k,m}` and `Flow.TransRegular k m` are in the helper `Regular` (from `Chain`, the
Chapman–Kolmogorov identities of the flow); the law of total variance is in `Total`. Here they are combined
with Lemma l.hs at the laws `μ^{(k)}_V` and `μ^{(m-1)}_V` (`coupledMin = -var`) and with p.exactstep for
the step from `U_{m-1}`.
-/

public section

noncomputable section

open scoped Topology ContDiff
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- (e.cgm) with `coupledMin = -var` (Lemma l.hs): `cgmFrom k m = E[Hess τ_{k,m}] - var[∂_Bτ_{k,m}]`. -/
private theorem cgmFrom_eq (hB : M2.HSBound.Stmt N) (F : Flow K) {k m : ℕ} (hm : F.Def m)
    (hk : k < m) (V : Field (Torus (F.side m)) (SU N)) (B : Field (Torus (F.side m)) (Lie N)) :
    F.cgmFrom k m hm hk V B =
      ∫ U, HS.vHess (F.tauKM k m hm hk U) V B
          ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V) -
        ∫ U, (HS.vDeriv (F.tauKM k m hm hk U) V B - ∫ U', HS.vDeriv (F.tauKM k m hm hk U') V B
            ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V)) ^ 2
          ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V) := by
  have h := trans_all F hm hk
  haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
  haveI := (YMFlow.M2.Proofs.Composed.Trans.isProb h (ν := F.law k (F.def_of_le hm hk.le))) V
  obtain ⟨Xf, -, -, -, -, -, -, -, -, hmin, -⟩ :=
    hB (Link (Torus (F.side k))) (Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V)
      ((transRegular F hm hk).2.2.1 V) _ (h.memLp_score V B)
  unfold Flow.cgmFrom
  rw [lawGiven_eq]
  unfold hsCoupledMin
  have e : (HS.coupledMin (Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V)
      fun U => vDeriv (fun V' => F.tauKM k m hm hk U V') V B) = _ := hmin
  rw [e, sub_eq_add_neg]
  rfl

/-- `IsHSLaw μ_m`: the density `e^{-H_m}` lies between two positive constants. -/
private theorem isHSLaw_law (F : Flow K) (m : ℕ) (hm : F.Def m) : IsHSLaw (F.law m hm) := by
  have hE := Lib.Misc.isEnergy_energyAt F m hm
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hE.1.continuousOn
  refine ⟨Lib.Misc.isProbabilityMeasure_law F m hm, fun U => Real.exp (-F.energyAt m hm U), Real.exp (-M), Real.exp M,
    Real.exp_pos _, Real.measurable_exp.comp hE.1.measurable.neg, fun U => ?_, hE.2⟩
  have h1 := abs_le.1 (hM U (Set.mem_univ _))
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- The clauses for one pair `k < m`. -/
private theorem several (hES : M2.ExactStep.Stmt N ε K) (hB : M2.HSBound.Stmt N) (F : Flow K)
    (k m : ℕ) (hm : F.Def m) (hk : k < m) :
    F.TransRegular k m hm hk ∧
    (∀ U : F.Fine k, IsSmoothT (fun V' => F.tauKM k m hm hk U V')) ∧
    (∀ (V : Field (Torus (F.side m)) (SU N)) (B : Field (Torus (F.side m)) (Lie N)),
      vHess (F.energyAt m hm) V B = F.cgmFrom k m hm hk V B ∧
      F.cgmFrom k m hm hk V B = F.cgmFrom (m - 1) m hm (Nat.sub_one_lt_of_lt hk) V B) := by
  refine ⟨transRegular F hm hk, fun U => Lib.Taylor.isCk_of_contDiff ((trans_all F hm hk).regτ.smooth U),
    fun V B => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨-, -, -, -, -, -, hH, -⟩ := hES F j hm
  have e : F.cgmFrom (j + 1 - 1) (j + 1) hm (Nat.sub_one_lt_of_lt hk) V B =
      F.cgmFrom j (j + 1) hm (Nat.lt_succ_self j) V B := rfl
  rw [e]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkj | rfl
  · have hc : F.cgmFrom k (j + 1) hm hk V B = F.cgmFrom j (j + 1) hm (Nat.lt_succ_self j) V B := by
      rw [cgmFrom_eq hB F hm hk V B, cgmFrom_eq hB F hm (Nat.lt_succ_self j) V B]
      exact total_variance F hkj hm hk V B
    exact ⟨(hH V B).trans hc.symm, hc⟩
  · exact ⟨hH V B, rfl⟩

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.ExactStep.Stmt N ε K) → (_root_.YMFlow.M2.HSBound.Stmt N) →
      _root_.YMFlow.M2.Composed.Stmt N ε K := by
  intro N ε K hES hB
  refine ⟨fun F k m hm hk => several hES hB F k m hm hk, fun F m hm V B => ?_,
    fun F M hdef m hM => ⟨isHSLaw_law F m (hdef m hM), fun h => transRegular F (hdef m hM) h⟩⟩
  rcases m with _ | m
  · unfold Flow.cgm
    rw [dif_neg (lt_irrefl 0)]
    rfl
  · unfold Flow.cgm
    rw [dif_pos (Nat.succ_pos m)]
    exact ((several hES hB F 0 (m + 1) hm (Nat.succ_pos m)).2.2 V B).1.symm

end YMFlow.M2.Proofs.Composed
