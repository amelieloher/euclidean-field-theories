module

public import SigmaModel.Proofs.Lift.Moments.History
public import SigmaModel.Proofs.Lift.Moments.Gradient
public import SigmaModel.Proofs.Lift.Moments.MomentBound
public import SigmaModel.Proofs.Lift.MomentDerivative.Proof

/-! LiftMoments, L4076–L4080 and L4111–L4133.
Estimate the normalized coefficients in a single plane, and sum the planes. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.LiftMomentProof

open Bg Tools LiftTwisted
open Classical
noncomputable section

private theorem normalized_plane (n p : ℕ) (hn : 3 ≤ n) (hp : 2 ≤ p) (he : Even p) :
    ∃ C : ℝ, 0 < C ∧ ∀
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n),
    X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
    LiftSmoothKernel U → LiftOffsetCancels X g b β i U →
    ∀ (ε : ℝ) (τ : RotPlane n), 0 ≤ ε → ε ≤ 1 →
    (∀ h, 1 ≤ h → h < p → X.liftOffsetNorm g b β i U τ h (2 * p) ≤ ENNReal.ofReal ε) →
    ∀ (c : X.LocHistory J n → X.Grp (i.val + 1) → ℝ),
    X.IsLocFuture (i.val + 1) c → (∀ q x, |c q x| ≤ 1) →
    let μ := X.locHistoryLaw (n := n) g b β J
    let dc := liftSpatialGrad (X.per (i.val + 1)).step (fun x q => c q x)
    (∀ e, MemLp (dc e) (ENNReal.ofReal (4 * p)) μ) →
    MixedNorm.squareNorm μ (4 * p) dc ≤ 1 →
    let z := fun q => X.liftError g b β i U
      (fun γ => if γ.2 = τ then c q γ.1 else 0) (q i.castSucc) (q i.succ)
    MemLp z (ENNReal.ofReal (p : ℝ)) μ ∧
      lpNorm z (ENNReal.ofReal (p : ℝ)) μ ≤ C * ε ^ (1 / (p : ℝ)) := by
  let I := {h : Fin p // 1 ≤ h.val}
  have hh (h : I) := LiftMomentDerivative.proof n h.val.val hn h.property
  choose C hC hder using hh
  let K := 1 + ∑ h : I, C h
  have hK : 1 ≤ K := by
    dsimp [K]
    have := Finset.sum_nonneg (s := Finset.univ) (f := C) fun h _ => (hC h).le
    linarith
  have hCK (h : I) : C h ≤ K := by
    have hh := Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ h)
    dsimp [K]
    linarith
  obtain ⟨terms, hw, hex⟩ := TwistedMoments.proof.2 p
  let L := (terms.map fun t => |(t.1 : ℝ)|).sum
  have hL : 0 ≤ L := List.sum_nonneg (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  refine ⟨(1 + L) * K ^ p, by positivity, ?_⟩
  intro g A b β J X i U hc hr hU hcancel ε τ hε hε1 hoff c hcf hcb μ dc hdm hdb z
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let cτ := fun q (γ : LiftLabel (X.Grp (i.val+1)) n) =>
    if γ.2 = τ then c q γ.1 else 0
  have hcτ : X.IsLocFuture (i.val+1) cτ := by
    refine ⟨Measurable.of_eval fun γ => ?_, ?_⟩
    · by_cases h : γ.2 = τ
      · simp only [cτ, ite_eq_left h]
        exact (measurable_pi_apply γ.1).comp hcf.1
      · simp only [cτ, ite_eq_right h]; exact measurable_const
    · intro q v hqv
      funext γ
      simp only [cτ, hcf.2 hqv]
  have hcτb (q γ) : |cτ q γ| ≤ 1 := by
    by_cases h : γ.2 = τ <;> simp [cτ, h, hcb]
  let D := X.liftReverseAction (n := n) g b β i
  have hD : Smooth D := reverse_smooth (by omega) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  let F := fun h q => (liftAlong U (cτ q))^[h] (X.liftError g b β i U (cτ q))
    (q i.castSucc) (q i.succ)
  have hFm (h : ℕ) : MemLp (F h) (ENNReal.ofReal (p : ℝ)) μ :=
    score_iterate_memLp μ _ hU hD hcτ.1 (measurable_pi_apply _) (measurable_pi_apply _)
      1 hcτb h
  have hsmall (h : ℕ) (hpos : 0 < h) (hlt : h < p) :
      lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ ≤ K * ε := by
    let j : I := ⟨⟨h, hlt⟩, hpos⟩
    have hb := (hder j g A b β J X i U (p : ℝ) hc hr (by exact_mod_cast (show 1 ≤ p by omega))
      hU hcancel ε τ c hε (hoff h hpos hlt) hcf hcb hdm).2
    have hb' : lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ ≤
        C j * ε * MixedNorm.squareNorm μ (4 * p) dc ^ 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (hC j).le hε)
        (sq_nonneg _)), ofReal_lpNorm (hFm h)]
      exact hb
    calc
      _ ≤ C j * ε * MixedNorm.squareNorm μ (4 * p) dc ^ 2 := hb'
      _ ≤ C j * ε * 1 := mul_le_mul_of_nonneg_left
        (by
          have hnn : 0 ≤ MixedNorm.squareNorm μ (4 * p) dc := Real.sqrt_nonneg _
          exact (pow_le_pow_left₀ hnn hdb 2).trans_eq (one_pow 2))
        (mul_nonneg (hC j).le hε)
      _ ≤ K * ε := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hCK j) hε
  have hid := history_expansion_identity hn X g A b β hc hr i U hU cτ hcτ 1 hcτb
    p (by omega) he terms hex
  have hb := twisted_moment_bound μ p hp he terms hw K ε hK hε hε1 F
    (fun h _ => hFm h) hsmall hid
  exact ⟨hFm 0, hb⟩

end
end SigmaModel.LiftMomentProof

namespace SigmaModel

open Bg LiftTwisted LiftMomentProof
open Classical
noncomputable section

theorem LiftMoments.proof : LiftMoments.Stmt := by
  intro n p hn hp he
  obtain ⟨C, hC, hplane⟩ := normalized_plane n p hn hp he
  let N := (Fintype.card (RotPlane n) : ℝ)
  refine ⟨(N+1) * C, by positivity, ?_⟩
  intro g A b β J X i U hc hr hU hcancel μ ε T a hε hε1 hT hoff ha hb da z
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let r := T + MixedNorm.squareNorm μ (4 * p) da
  have hda (e) : MemLp (da e) (ENNReal.ofReal (4 * p)) μ :=
    grad_memLp μ _ (X.per (i.val+1)).step a ha.1 T hb e
  have hr0 : 0 ≤ r := add_nonneg hT (Real.sqrt_nonneg _)
  have hD := reverse_smooth (n := n) (by omega : 2 ≤ n) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  have hzm : MemLp z (ENNReal.ofReal (p : ℝ)) μ :=
    jointDiv_memLp μ _ hU hD (measurable_pi_apply _) (measurable_pi_apply _)
      ha.1 T (fun q γ => (coordinate_le (a q) γ.1 γ.2).trans (hb q γ.1))
  refine ⟨hzm, hda, ?_⟩
  by_cases hrpos : 0 < r
  · let f := fun τ (q : X.LocHistory J n) =>
      X.liftError g b β i U (fun γ => if γ.2 = τ then a q γ else 0)
        (q i.castSucc) (q i.succ)
    have hf (τ : RotPlane n) : MemLp (f τ) (ENNReal.ofReal (p : ℝ)) μ ∧
        lpNorm (f τ) (ENNReal.ofReal (p : ℝ)) μ ≤ C * ε ^ (1 / (p : ℝ)) * r := by
      let c := fun (q : X.LocHistory J n) x => r⁻¹ * a q (x,τ)
      have hcf : X.IsLocFuture (i.val+1) c := by
        refine ⟨Measurable.of_eval fun x =>
          measurable_const.mul ((measurable_pi_apply (x,τ)).comp ha.1), ?_⟩
        intro q v hqv
        funext x
        simp only [c, ha.2 hqv]
      have hcb (q x) : |c q x| ≤ 1 := by
        rw [show c q x = r⁻¹ * a q (x,τ) from rfl, abs_mul, abs_of_pos (inv_pos.mpr hrpos)]
        calc
          _ ≤ r⁻¹ * T := mul_le_mul_of_nonneg_left ((coordinate_le _ x τ).trans (hb q x))
            (inv_nonneg.mpr hrpos.le)
          _ ≤ 1 := by
            rw [inv_mul_eq_div, div_le_iff₀ hrpos, one_mul]
            exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      obtain ⟨hdm, hdb⟩ := grad_coordinate μ (4 * p) (X.per (i.val+1)).step
        a ha.1 r hrpos τ hda
      have hdb' : MixedNorm.squareNorm μ (4 * p)
          (liftSpatialGrad (X.per (i.val+1)).step (fun x q => c q x)) ≤ 1 := by
        refine hdb.trans ?_
        rw [inv_mul_eq_div, div_le_iff₀ hrpos, one_mul]
        exact le_add_of_nonneg_left hT
      obtain ⟨hm, hnorm⟩ := hplane g A b β J X i U hc hr hU hcancel ε τ hε hε1
        (fun h hh hlt => hoff h hh hlt τ) c hcf hcb hdm hdb'
      let cτ := fun q (γ : LiftLabel (X.Grp (i.val+1)) n) =>
        if γ.2 = τ then c q γ.1 else 0
      let z₀ := fun q => X.liftError g b β i U (cτ q) (q i.castSucc) (q i.succ)
      have hscale : f τ = r • z₀ := by
        funext q
        have hc' : (fun γ : LiftLabel (X.Grp (i.val+1)) n =>
            if γ.2 = τ then a q γ else 0) = fun γ => r * cτ q γ := by
          funext γ
          by_cases h : γ.2 = τ
          · simp only [cτ, c, ite_eq_left h, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
            congr 1
            exact Prod.ext rfl h
          · simp [cτ, h]
        change X.liftError g b β i U _ _ _ = r * X.liftError g b β i U (cτ q) _ _
        rw [hc']
        exact jointDiv_mul hU _ _ _ _ _
      rw [hscale]
      refine ⟨hm.const_smul r, ?_⟩
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hrpos.le, mul_comm r]
      exact mul_le_mul_of_nonneg_right hnorm hrpos.le
    have hsum : z = ∑ τ, f τ := by
      funext q
      simp only [Finset.sum_apply, f, z, TorusChain.liftError]
      exact jointDiv_planes hU _ _ _ _
    rw [← ofReal_lpNorm hzm]
    apply ENNReal.ofReal_le_ofReal
    rw [hsum]
    calc
      _ ≤ ∑ τ, lpNorm (f τ) (ENNReal.ofReal (p : ℝ)) μ :=
        lpNorm_sum_le (fun τ _ => (hf τ).1)
          (by exact_mod_cast (show 1 ≤ p by omega))
      _ ≤ ∑ _ : RotPlane n, C * ε ^ (1 / (p : ℝ)) * r :=
        Finset.sum_le_sum fun τ _ => (hf τ).2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change N * (C * ε ^ (1 / (p : ℝ)) * r) ≤ (N + 1) * C * ε ^ (1 / (p : ℝ)) * r
        have hnon : 0 ≤ C * ε ^ (1 / (p : ℝ)) * r := by positivity
        nlinarith only [hnon]
  · have hrz : r = 0 := le_antisymm (le_of_not_gt hrpos) hr0
    have hTz : T = 0 := by
      have hd : 0 ≤ MixedNorm.squareNorm μ (4 * p) da := Real.sqrt_nonneg _
      dsimp [r] at hrz
      linarith
    have hz : z = 0 := by
      funext q
      change liftJointDiv (X.liftReverseAction g b β i) U (a q)
        (q i.castSucc) (q i.succ) = 0
      rw [jointDiv_eq_sum hU]
      apply Finset.sum_eq_zero
      intro γ _
      have h := (coordinate_le (a q) γ.1 γ.2).trans (hb q γ.1)
      rw [hTz] at h
      have hzero : a q γ = 0 := abs_nonpos_iff.mp h
      rw [hzero, zero_mul]
    rw [hz, eLpNorm_zero]
    exact zero_le

end
end SigmaModel

