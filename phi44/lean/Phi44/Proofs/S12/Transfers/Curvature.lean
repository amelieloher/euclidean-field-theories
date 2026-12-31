module

public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S12.Metric.Smallness
import Phi44.Proofs.S12.Metric.TunedMassFloor
import Phi44.Proofs.S12.OneLink.Conditional
import Phi44.Proofs.S12.OneLink.Level

/-!
# Curvature bounds on the observed fields of a tuned torus

The uses of (S1) and the tuning bounds at paper lines 4064 and 4096.
-/

open Filter MeasureTheory Matrix
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Transfers

private theorem floor_form {N : ℕ} [NeZero N] (H : TorusField N → ℝ)
    (φ : TorusField N) {c t A : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
      A • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ)) :
    FormLE ((-A) • 1) (hessian H φ) := by
  intro v
  have he := coercive_laplacian_nonneg v
  have hn : 0 ≤ v ⬝ᵥ v := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg v
  have hv := h v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul] at hv ⊢
  change 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v) at he
  linarith only [hv, mul_nonneg hc (add_nonneg he (mul_nonneg ht hn))]

/-- Uniform Hessian bounds and comparison of the couplings at the levels
of the torus. The lower bound for each conditional potential is retained
on the native side of its step. -/
public theorem tuned_curvature (hBounds : BoundsAtEveryField.Stmt) (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g ∧ g ≤ 1 ∧
        ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
          let Ch := depthChain D.b D.Q M (T.lam M) g
          63 ≤ 64 + T.lam M ∧
          (∀ j ≤ M,
            ContDiff ℝ ∞ (Ch.H j) ∧ 0 < T.coup M j ∧ T.coup M j ≤ 1 ∧
              ∀ φ : TorusField (Ch.side j),
                FormLE ((-(B * T.coup M j)) • 1) (hessian (Ch.H j) φ) ∧
                FormLE (hessian (Ch.H j) φ) (B • 1)) ∧
          (∀ j ≤ M, ∀ e ≤ j + 1,
            0 < extCoupling g (T.coup M) e ∧ T.coup M j ≤ B * extCoupling g (T.coup M) e) ∧
          (∀ j (hj : j < M) (z : TorusField (Ch.side (j + 1))),
            ContDiff ℝ 2 (conditionalPotential D.b (Ch.stepEnergy j hj) z) ∧
            HessianGE a (conditionalPotential D.b (Ch.stepEnergy j hj) z)) := by
  obtain ⟨c, hc, hBounds⟩ := hBounds
  obtain ⟨ϱ, hBounds, hTune⟩ := (hBounds.and hTune).exists
  unfold TunedSetup.Eventually
  filter_upwards [hBounds, hTune] with κ hBounds hTune
  obtain ⟨δ, hBounds, hTune⟩ := (hBounds.and hTune).exists
  obtain ⟨Λ, hBounds, hTune⟩ := (hBounds.and hTune).exists
  obtain ⟨ϱ', hBounds, hTune⟩ := (hBounds.and hTune).exists
  obtain ⟨C₀, hC₀, hBounds⟩ := hBounds
  filter_upwards [hTune, eventually_ge_atTop (3 : ℕ)] with b hTune hb
  intro hb0 hodd
  let : NeZero b := ⟨hb0.ne'⟩
  filter_upwards [hBounds b hb hodd, hTune hodd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with θ hBounds hTune hθ
  intro Q hQ hratio
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨Λ', hBounds, hTune⟩ := (hBounds.and hTune).exists
  obtain ⟨ς, hBounds, hTune⟩ := (hBounds.and hTune).exists
  obtain ⟨_, _, hBounds, hStep⟩ := hBounds
  obtain ⟨K, hTune⟩ := (hTune Q hratio).exists
  obtain ⟨ct, hct, Ct, hCt, hTune⟩ := hTune
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with K' hTune
  let B := max (max C₀ (C₀ * Ct)) (max Ct (Ct / ct))
  let a := c * ((b : ℝ) ^ 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := hC₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B, hB, a, ha, ?_⟩
  have hgPos : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  filter_upwards [hTune, hgPos, metric_eventually_linear_small 2 1 zero_lt_one,
    metric_eventually_linear_small (2 * (C₀ * Ct)) a ha,
    metric_eventually_linear_small Cbar 1 zero_lt_one] with g hTune hg hgSmall hFloor hMass
  refine ⟨hg, by linarith only [hgSmall], ?_⟩
  intro T M hM
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb0, hQ⟩
  let Ch := depthChain b Q M (T.lam M) g
  let s := Stop.last b θ M hM hb hodd hθ.1
  obtain ⟨α, β, hα, hβ, hU, hInfo⟩ := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hU.exists_isFlowCoords
  have hEq := metric_tuned_coordinates D T M hM s rfl rfl hα hβ hU ν rem gm hCoords
  have hData := hInfo ν rem gm hCoords
  have hwindow (j : ℕ) (hj : j ≤ M) := (hData.1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hAt (j : ℕ) (hj : j ≤ M) := hData.2.2.2.2 j hj
  have hEven (j : ℕ) : Even (Ch.side j) := hratio.2.2.1.mul_right _
  have hCouplings : ∀ j ≤ M, ct / (g⁻¹ + (j : ℝ)) ≤ T.coup M j ∧ T.coup M j ≤ Ct / (g⁻¹ + (j : ℝ)) := by
    intro j hj
    have hh := hAt j hj
    rw [(hEq j hj).2] at hh
    exact ⟨hh.2.2.2.1, hh.2.2.2.2.1⟩
  have hMass' := metric_tuned_mass_floor D T M hM hθ.1 (hθ.2.trans (by norm_num))
  refine ⟨by linarith only [hMass, hMass'], ?_, ?_, ?_⟩
  · intro j hj
    have hW := hwindow j hj
    have hA := hW.2.1
    have hPos := hW.2.2.2.2.1
    have hSmall := hW.2.2.2.2.2.1
    refine ⟨hA.2.1.1, (hEq j hj).2 ▸ hPos, (hEq j hj).2 ▸ hSmall.trans hgSmall, ?_⟩
    intro φ
    obtain ⟨hf, hu, _⟩ := hBounds (Ch.side j) (hEven j) j _ _ hA _
      (hAt j hj).1.1 _ (hAt j hj).1.2.1 _
      (mul_nonneg hCt.le hPos.le) (hAt j hj).2.1 φ
    have hlow := floor_form _ φ hc.le (hAt j hj).1.2.1.1.le hf
    rw [(hEq j hj).2] at hlow
    have hgt : 0 ≤ T.coup M j := ((hEq j hj).2 ▸ hPos).le
    have hleB : C₀ * Ct ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    have hleB' : C₀ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    constructor
    · intro v
      refine le_trans ?_ (hlow v)
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc]
      have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_nonneg v
      exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hleB hgt)) hv
    · intro v
      refine (hu v).trans ?_
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_nonneg v
      exact mul_le_mul_of_nonneg_right hleB' hv
  · intro j hj e he
    obtain ⟨hp, hle⟩ := metric_tuned_coupling_comparison hg hct hCt M _ hCouplings e j he hj
    exact ⟨hp, hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)⟩
  · intro j hj z
    let N := Ch.side (j + 1)
    let V := Ch.stepEnergy j hj
    let E := K * Real.sqrt (gm j (T.lam M))
    let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
    have hA : IsAdmissible cst b j (Ch.side j) E (Ch.H j) := (hwindow j hj.le).2.1
    have hSide := Ch.side_step j hj
    have hf : transportEnergy hSide (Ch.H j) = V :=
      ((oneLink_chain_step b Q M (T.lam M) g j hj).trans
        (stepEnergy_eq b Q M (T.lam M) g j hj)).symm
    have hA' : IsAdmissible cst b j (b * N) E V := by
      rw [← hf]
      exact (transportEnergy_iff hSide (fun k H => ∀ [NeZero k], IsAdmissible cst b j k E H) _).1 hA
    have hP := (hAt j hj.le).2.1
    have hP' : ∀ x y, |hessian V 0 x y - (refCov b j (b * N) (ν j (T.lam M)) (s.sched j))⁻¹ x y| ≤
        Ct * gm j (T.lam M) * env ϱ' 1 ![x, y] := by
      rw [← hf]
      exact (transportEnergy_iff hSide (fun k H => ∀ [NeZero k], ∀ x y,
        |hessian H 0 x y - (refCov b j k (ν j (T.lam M)) (s.sched j))⁻¹ x y| ≤
          Ct * gm j (T.lam M) * env ϱ' 1 ![x,y]) _).1 hP
    have hPos := (hwindow j hj.le).2.2.2.2.1
    have hSmall := (hwindow j hj.le).2.2.2.2.2.1
    have hThreshold : C₀ * (Ct * gm j (T.lam M)) ≤ a := by
      calc
        _ = (C₀ * Ct) * gm j (T.lam M) := by ring
        _ ≤ (C₀ * Ct) * (2 * g) := mul_le_mul_of_nonneg_left hSmall (mul_nonneg hC₀.le hCt.le)
        _ = (2 * (C₀ * Ct)) * g := by ring
        _ ≤ a := hFloor
    have hCo := hStep N (hEven (j + 1)) j E V hA' _
      (hAt j hj.le).1.1 _ (hAt j hj.le).1.2.1 _
      (mul_nonneg hCt.le hPos.le) hP' hThreshold
    have hSmooth : ContDiff ℝ ∞ V := hA'.2.1.1
    refine ⟨((oneLinkPot_contDiff hSmooth (blockAvg b N)).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp), ?_⟩
    apply oneLink_hessianGE_cond hSmooth c le_rfl hc.le _ z
    intro φ f
    let L : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ :=
      -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • 1
    have hh := hCo φ f
    change f ⬝ᵥ ((c • L) *ᵥ f) ≤ _ at hh
    change c * (f ⬝ᵥ (L *ᵥ f)) ≤ _
    have he : f ⬝ᵥ ((c • L) *ᵥ f) = c * (f ⬝ᵥ (L *ᵥ f)) := by
      calc
        _ = f ⬝ᵥ (c • (L *ᵥ f)) :=
          congrArg (fun w : TorusField (b * N) => f ⬝ᵥ w) (Matrix.smul_mulVec c L f)
        _ = _ := dotProduct_smul _ _ _
    rw [he] at hh
    exact hh

end Phi44.Proofs.Transfers
