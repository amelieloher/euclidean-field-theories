module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Module.Normalize

/-! The uniform scaled chart bound `SpinJetChartBound` for L1826–1869. -/

public section

open Filter

namespace SigmaModel.Bg

open ChartEstimates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def tangentProjection (q : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (innerSL ℝ q).smulRight q

private theorem normTangentProjection {q : V} (hq : ‖q‖ = 1) :
    ‖tangentProjection q‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)
  simp only [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hq]
  linarith

private theorem normScalarReciprocalDerivative (j : ℕ) {a b K : ℝ}
    (ha : 1 / 2 ≤ a) (hK : 1 ≤ K) (hb : |b| ≤ K) :
    ‖iteratedFDeriv ℝ j (fun t : ℝ => (b * t + a)⁻¹) 0‖ ≤
      j.factorial * 2 ^ (j + 1) * K ^ j := by
  have hap : 0 < a := by linarith
  have hainv : a⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hap).2 (by linarith)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
  simp only [mul_zero, zero_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ j.factorial by positivity)]
  rw [show (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow, abs_pow, abs_of_pos (inv_pos.mpr hap)]
  calc
    _ ≤ (j.factorial : ℝ) * K ^ j * 2 ^ (j + 1) := by gcongr
    _ = _ := by ring

private noncomputable def transition (q : V) (a b c : ℝ) (v : V) : V :=
  c • ((b * inner ℝ q v + a)⁻¹ • tangentProjection q v)

private theorem transitionSmooth (j : ℕ) {q : V} {a b c : ℝ} (ha : 1 / 2 ≤ a) :
    ContDiffAt ℝ j (transition q a b c) 0 := by
  have hL : ContDiffAt ℝ j (fun v => b * inner ℝ q v + a) 0 :=
    (contDiffAt_const.mul (innerSL ℝ q).contDiff.contDiffAt).add contDiffAt_const
  exact ((hL.inv (by simp; linarith)).smul
    (tangentProjection q).contDiff.contDiffAt).const_smul c

private theorem normReciprocalAlongInner (r i : ℕ) (hi : i ≤ r) {q : V} (hq : ‖q‖ = 1)
    {a b K : ℝ} (ha : 1 / 2 ≤ a) (hK : 1 ≤ K) (hb : |b| ≤ K) :
    ‖iteratedFDeriv ℝ i (fun v => (b * inner ℝ q v + a)⁻¹) 0‖ ≤
      r.factorial * 2 ^ (r + 1) * K ^ r := by
  let L := innerSL ℝ q
  have hF : ContDiffAt ℝ i (fun t : ℝ => (b * t + a)⁻¹) (L 0) := by
    apply ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).inv
    simp [L]
    linarith
  have h := normLinearCompAt L hF
  rw [map_zero, show ‖L‖ = 1 from (innerSL_apply_norm ℝ q).trans hq, one_pow, mul_one] at h
  exact h.trans ((normScalarReciprocalDerivative i ha hK hb).trans (by
    gcongr; first | exact hi | omega | norm_num))

private noncomputable def transitionConstant (r : ℕ) : ℝ :=
  2 * (r.factorial * 2 ^ (r + 1)) * 2 ^ r

private theorem normTransition (r j : ℕ) (hj : j ≤ r) {q : V} (hq : ‖q‖ = 1)
    {a b c K M : ℝ} (ha : 1 / 2 ≤ a) (hK : 1 ≤ K) (hb : |b| ≤ K)
    (hM : 0 ≤ M) (hc : |c| ≤ M) :
    ‖iteratedFDeriv ℝ j (transition q a b c) 0‖ ≤ transitionConstant r * (M * K ^ r) := by
  let F := fun v : V => (b * inner ℝ q v + a)⁻¹
  let P := tangentProjection q
  have hF : ContDiffAt ℝ j F 0 :=
    ((contDiffAt_const.mul (innerSL ℝ q).contDiff.contDiffAt).add contDiffAt_const).inv
      (by simp; linarith)
  have hP : ∀ i : ℕ, ‖iteratedFDeriv ℝ i P 0‖ ≤ 2 := by
    intro i
    cases i with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ i => exact (normLinearHigher P 0 _ (by omega)).trans (normTangentProjection hq)
  have hFP : ContDiffAt ℝ j (fun v => F v • P v) 0 :=
    hF.smul P.contDiff.contDiffAt
  rw [show transition q a b c = fun v => c • (F v • P v) from rfl,
    iteratedFDeriv_const_smul_apply' hFP, norm_smul]
  let B : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have h := normBilinearAt B hF P.contDiff.contDiffAt
  calc
    _ ≤ M * (1 * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (r.factorial * 2 ^ (r + 1) * K ^ r) * 2) := by
      rw [Real.norm_eq_abs]
      refine mul_le_mul hc (h.trans ?_) (norm_nonneg _) hM
      gcongr with i hi
      · exact normReciprocalAlongInner r i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
          hq ha hK hb
      · exact hP _
    _ = M * ((2 : ℝ) ^ j * (r.factorial * 2 ^ (r + 1) * K ^ r) * 2) := by
      rw [one_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ M * ((2 : ℝ) ^ r * (r.factorial * 2 ^ (r + 1) * K ^ r) * 2) := by gcongr; norm_num
    _ = _ := by unfold transitionConstant; ring

private theorem transitionTransfer {q d : V} {a b w : ℝ} (hw : 0 < w)
    (h : 0 < b * inner ℝ q d + a) :
    normalizeVector (q + w • transition q a b (b / w) d) =
      normalizeVector (a • q + b • d) := by
  let t := b * inner ℝ q d + a
  have he : q + w • transition q a b (b / w) d = t⁻¹ • (a • q + b • d) := by
    change q + w • ((b / w) • (t⁻¹ • (d - inner ℝ q d • q))) = _
    rw [smul_smul w, show w * (b / w) = b by field_simp,
      smul_comm b t⁻¹]
    calc
      _ = t⁻¹ • (t • q + b • (d - inner ℝ q d • q)) := by
        rw [smul_add, inv_smul_smul₀ h.ne']
      _ = _ := by
        congr 1
        dsimp only [t]
        module
  rw [he]
  exact NormedSpace.normalize_smul_of_pos (inv_pos.mpr h) _

private theorem chartBase {ι : Type*} {n : ℕ} (p : ι → Sph n) (b : ι → ℝ)
    (z₀ : ι → Amb n) (i : ι) (h : ‖b i • z₀ i‖ ≤ 1 / 2) :
    let z := (p i : Amb n) + b i • z₀ i
    1 / 2 ≤ ‖z‖ ∧ ‖z‖ • normalizeVector z = z := by
  intro z
  have hp : ‖(p i : Amb n)‖ = 1 := by
    simp
  have hz : 1 / 2 ≤ ‖z‖ := by
    have ht := norm_sub_le z (b i • z₀ i)
    rw [show z - b i • z₀ i = (p i : Amb n) by simp [z], hp] at ht
    linarith
  exact ⟨hz, smul_inv_smul₀ (by linarith : ‖z‖ ≠ 0) z⟩

private theorem normTransitionField {ι : Type*} [Fintype ι] (r j : ℕ) (hj : j ≤ r)
    (q : ι → V) (a b c : ι → ℝ) (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hq : ∀ i, ‖q i‖ = 1) (ha : ∀ i, 1 / 2 ≤ a i)
    (hb : ∀ i, |b i| ≤ K) (hc : ∀ i, |c i| ≤ M) :
    let T := fun (v : ι → V) i => transition (q i) (a i) (b i) (c i) (v i)
    ContDiffAt ℝ j T 0 ∧ ‖iteratedFDeriv ℝ j T 0‖ ≤ transitionConstant r * (M * K ^ r) := by
  intro T
  have hd : ContDiffAt ℝ j T 0 := contDiffAt_pi.2 fun i => by
    let L : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
    change ContDiffAt ℝ j (transition (q i) (a i) (b i) (c i) ∘ L) 0
    have hLs : ContDiffAt ℝ j (transition (q i) (a i) (b i) (c i)) (L 0) := by
      rw [map_zero]
      exact transitionSmooth j (ha i)
    exact hLs.comp 0 L.contDiff.contDiffAt
  refine ⟨hd, ContinuousMultilinearMap.opNorm_le_bound (by
    unfold transitionConstant
    positivity) fun v => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by unfold transitionConstant; positivity)).2 fun i => ?_
  let L : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    change ‖v i‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using norm_le_pi_norm v i
  have h := L.iteratedFDeriv_comp_left hd (i := j) le_rfl
  have he : (L ∘ T) = transition (q i) (a i) (b i) (c i) ∘ L := rfl
  rw [he] at h
  have hcomp := normLinearCompAt L (show ContDiffAt ℝ j
      (transition (q i) (a i) (b i) (c i)) (L 0) by
    rw [map_zero]
    exact transitionSmooth j (ha i))
  rw [map_zero] at hcomp
  have hi := (ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ j (transition (q i) (a i) (b i) (c i) ∘ L) 0) v)
  change ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ j T 0)) v‖ ≤ _
  rw [← h]
  exact hi.trans (mul_le_mul_of_nonneg_right
    (hcomp.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hL)).trans
        (normTransition r j hj (hq i) (ha i) hK (hb i) hM (hc i)))) (by positivity))

theorem SpinJetChartBound.proof : SpinJetChartBound.Stmt := by
  intro r
  obtain ⟨C, hC, hcomp⟩ := JetNormComp.proof r
  let B : ℝ := (r + 1) * transitionConstant r
  have hB : 0 ≤ B := by unfold B transitionConstant; positivity
  refine ⟨C * (1 + B) ^ r, by positivity, ?_⟩
  intro ι W _ _ _ n p q w b z₀ f M K hM hK hweights hq hf
  let a := fun i => ‖(p i : Amb n) + b i • z₀ i‖
  let c := fun i => b i / w i
  let T₀ := fun (v : ι → Amb n) i => transition (q i : Amb n) (a i) (b i) (c i) (v i)
  let T := fun v => T₀ (v - z₀)
  have hbase i := chartBase p b z₀ i (hweights i).2.2.2
  have ha : ∀ i, 1 / 2 ≤ a i := fun i => (hbase i).1
  have hz i : (p i : Amb n) + b i • z₀ i = a i • (q i : Amb n) := by
    rw [hq i]
    exact (hbase i).2.symm
  have hnorm i : ‖(q i : Amb n)‖ = 1 := by
    simp
  have hc i : |c i| ≤ M := by
    dsimp only [c]
    rw [abs_div, abs_of_pos (hweights i).1]
    exact (div_le_iff₀ (hweights i).1).2 (hweights i).2.1
  have hT₀ j (hj : j ≤ r) := normTransitionField r j hj
    (fun i => (q i : Amb n)) a b c K M hK hM hnorm ha (fun i => (hweights i).2.2.1) hc
  have hTz : T z₀ = 0 := by
    ext i : 1
    simp [T, T₀, transition]
  have hTd : ContDiffAt ℝ r T z₀ := by
    have hs : ContDiffAt ℝ r (fun v : ι → Amb n => v - z₀) z₀ :=
      contDiffAt_id.sub contDiffAt_const
    have hTz₀ : ContDiffAt ℝ r T₀ ((fun v => v - z₀) z₀) := by
      simpa only [sub_self] using (hT₀ r le_rfl).1
    exact ContDiffAt.comp (f := fun v => v - z₀) (g := T₀) z₀ hTz₀ hs
  have hev : ∀ᶠ v in nhds z₀, ∀ i, 0 < b i * inner ℝ (q i : Amb n) ((v - z₀) i) + a i := by
    refine eventually_all.2 fun i => ?_
    have hs : Continuous (fun v : ι → Amb n =>
        b i * inner ℝ (q i : Amb n) ((v - z₀) i) + a i) := by fun_prop
    apply hs.continuousAt.eventually
    simp only [sub_self, Pi.zero_apply, inner_zero_right, mul_zero, zero_add]
    exact lt_mem_nhds (by linarith [ha i])
  have he : (f ∘ moveSpins b p) =ᶠ[nhds z₀] (f ∘ moveSpins w q) ∘ T := by
    filter_upwards [hev] with v hv
    apply congrArg f
    funext i
    have eqz : (p i : Amb n) + b i • v i =
        a i • (q i : Amb n) + b i • ((v - z₀) i) := by
      rw [← hz i]
      change _ = _ + b i • (v i - z₀ i)
      module
    exact (congrArg normalizeVector eqz).trans
      (transitionTransfer (hweights i).1 (hv i)).symm
  have hf' : ContDiffAt ℝ r (f ∘ moveSpins w q) (T z₀) := by rwa [hTz]
  refine ⟨(hf'.comp z₀ hTd).congr_of_eventuallyEq he, ?_⟩
  have hjT : jetNorm r T z₀ ≤ B * (M * K ^ r) := by
    refine (jetLeOfDerivatives (C := transitionConstant r * (M * K ^ r))
      (by unfold transitionConstant; positivity) fun j hj => ?_).trans_eq
      (by unfold B; ring)
    have heq : iteratedFDeriv ℝ j T z₀ = iteratedFDeriv ℝ j T₀ 0 := by
      exact (iteratedFDeriv_comp_sub j z₀ z₀).trans (by rw [sub_self])
    rw [heq]
    exact (hT₀ j hj).2
  have hjet : jetNorm r (f ∘ moveSpins b p) z₀ =
      jetNorm r ((f ∘ moveSpins w q) ∘ T) z₀ := by
    change jetNormOver ℝ _ _ _ = jetNormOver ℝ _ _ _
    unfold jetNormOver
    exact Finset.sum_congr rfl fun j _ => by rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  rw [hjet]
  have hcomp' := hcomp T (f ∘ moveSpins w q) z₀ hTd hf'
  rw [hTz] at hcomp'
  simp only [sub_zero] at hcomp'
  change _ ≤ C * spinJetNorm r w q f * (1 + jetNorm r T z₀) ^ r at hcomp'
  have hfn : 0 ≤ spinJetNorm r w q f := JetNormNonneg.proof _ _ _
  have hTc : 1 + jetNorm r T z₀ ≤ (1 + B) * (1 + M * K ^ r) := by
    nlinarith [hjT, mul_nonneg hM (pow_nonneg (le_trans zero_le_one hK) r)]
  refine hcomp'.trans ?_
  have hTJ : 0 ≤ jetNorm r T z₀ := JetNormNonneg.proof _ _ _
  calc
    _ ≤ C * spinJetNorm r w q f * ((1 + B) * (1 + M * K ^ r)) ^ r := by gcongr
    _ = _ := by rw [mul_pow]; ring

end SigmaModel.Bg
