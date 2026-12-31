module

public import YMFlow.M1.Proofs.Fluctuation.TorJ
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus11

/-!
# The torus step: the square identity and the decay of `Γ^Λ`, `J^Λ` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {p : BlockParams} {Lc Lf : ℕ+} {K : Kern}

/-- The square identity (e.square) on the torus. -/
theorem square_id (hM : (stepMatT p Lc Lf K).PosDef) (x : FreeT p.b Lf → ℝ)
    (B : Link (Torus Lc) → ℝ) :
    x ⬝ᵥ (KMat p Lf K *ᵥ x) + (B - TbMat p Lc Lf *ᵥ x) ⬝ᵥ (B - TbMat p Lc Lf *ᵥ x) =
      (x - jFieldT p Lc Lf K B) ⬝ᵥ (stepMatT p Lc Lf K *ᵥ (x - jFieldT p Lc Lf K B)) +
        B ⬝ᵥ (Matrix.of (primeT p Lc Lf K) *ᵥ B) := by
  have hP := prime_act (p := p) (Lc := Lc) (Lf := Lf) (K := K) B
  have hx0' := jFieldT_eq p Lc Lf K B
  set M := stepMatT p Lc Lf K with hMdef
  set T := TbMat p Lc Lf
  set Kf := KMat p Lf K
  set x0 := jFieldT p Lc Lf K B
  have hTt : ∀ v w, v ⬝ᵥ (Tᵀ *ᵥ w) = (T *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsymm : ∀ u v, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    intro u v
    have hH : Mᵀ = M := by
      have := hM.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  have hnorm : M *ᵥ x0 = Tᵀ *ᵥ B := by
    rw [hx0', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hMv : ∀ y, M *ᵥ y = Kf *ᵥ y + Tᵀ *ᵥ (T *ᵥ y) := fun y => by
    rw [hMdef, stepMatT, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have a1 : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (Kf *ᵥ x) + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    rw [hMv, dotProduct_add, hTt]
  have a2 : x ⬝ᵥ (M *ᵥ x0) = (T *ᵥ x) ⬝ᵥ B := by rw [hnorm, hTt]
  have a3 : x0 ⬝ᵥ (M *ᵥ x) = (T *ᵥ x) ⬝ᵥ B := by rw [hsymm, a2]
  have a4 : x0 ⬝ᵥ (M *ᵥ x0) = (T *ᵥ x0) ⬝ᵥ B := by rw [hnorm, hTt]
  have a5 : (x - x0) ⬝ᵥ (M *ᵥ (x - x0)) =
      x ⬝ᵥ (M *ᵥ x) - x ⬝ᵥ (M *ᵥ x0) - x0 ⬝ᵥ (M *ᵥ x) + x0 ⬝ᵥ (M *ᵥ x0) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
  have a6 : (B - T *ᵥ x) ⬝ᵥ (B - T *ᵥ x) =
      B ⬝ᵥ B - 2 * ((T *ᵥ x) ⬝ᵥ B) + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    simp only [dotProduct_sub, sub_dotProduct]; rw [dotProduct_comm B (T *ᵥ x)]; ring
  have a7 : B ⬝ᵥ (Matrix.of (primeT p Lc Lf K) *ᵥ B) = B ⬝ᵥ B - (T *ᵥ x0) ⬝ᵥ B := by
    rw [hP, dotProduct_sub, dotProduct_comm B (T *ᵥ x0)]
  rw [a5, a6, a7]
  linarith

/-- Sums of exponentially decaying terms over the translates by a period. -/
theorem tsum_decay_le {F : Pt ℤ → ℝ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (x y : Pt ℤ) (L : ℕ+)
    (d : ℕ) (hF : ∀ v, |F v| ≤ A * Real.exp (-(a * pdist x (y + (L : ℤ) • v))))
    (hd : ∀ v, d ≤ pdist x (y + (L : ℤ) • v)) :
    |∑' v, F v| ≤ A * Lib.SUChart.expSum (a / 2) * Real.exp (-(a / 2 * d)) := by
  set φ : Pt ℤ → Pt ℤ := fun v => x - (y + (L : ℤ) • v)
  have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast (PNat.ne_zero L)
  have hinj : Function.Injective φ := fun v w hvw =>
    smul_right_injective (Pt ℤ) hL0 (add_left_cancel (sub_right_inj.1 hvw))
  have hg : Summable fun z : Pt ℤ => Real.exp (-(a / 2) * (pdist z 0 : ℝ)) :=
    Lib.Series.summable_decay (a / 2) (by positivity)
  have hsum : Summable fun v => Real.exp (-(a / 2) * (pdist (φ v) 0 : ℝ)) :=
    hg.comp_injective hinj
  have hle : ∑' v, Real.exp (-(a / 2) * (pdist (φ v) 0 : ℝ)) ≤ Lib.SUChart.expSum (a / 2) :=
    hsum.tsum_le_tsum_of_inj φ hinj (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) hg
  have hpt : ∀ v, |F v| ≤ A * Real.exp (-(a / 2 * d)) * Real.exp (-(a / 2) * (pdist (φ v) 0 : ℝ)) :=
    fun v => by
      have hpd : pdist (φ v) 0 = pdist x (y + (L : ℤ) • v) := Lib.LatticeSym.pdist_sub_zero _ _
      rw [hpd]
      refine (hF v).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (d : ℝ) ≤ pdist x (y + (L : ℤ) • v) := by exact_mod_cast hd v
      nlinarith
  have hs : Summable fun v => |F v| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hsum.mul_left _)
  refine (Lib.Series.abs_tsum_le hs).trans ((Summable.tsum_le_tsum hpt hs (hsum.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  have h0 : 0 ≤ A * Real.exp (-(a / 2 * d)) := mul_nonneg hA (Real.exp_pos _).le
  calc A * Real.exp (-(a / 2 * d)) * ∑' v, Real.exp (-(a / 2) * (pdist (φ v) 0 : ℝ))
      ≤ A * Real.exp (-(a / 2 * d)) * Lib.SUChart.expSum (a / 2) := mul_le_mul_of_nonneg_left hle h0
    _ = A * Lib.SUChart.expSum (a / 2) * Real.exp (-(a / 2 * d)) := by ring

theorem proj_coarse (h : (Lf : ℕ) = p.b * Lc) (y : Pt (Torus Lc)) :
    proj Lf (coarseZ p.b (liftPt y)) = coarsePt h y := by
  funext i
  simp [proj, coarseZ, coarsePt, liftPt]

variable (h : (Lf : ℕ) = p.b * Lc) (D : Setup p K) (hK : K.TransInv)

include h D hK in
theorem gammaT_decay (e e' : Link (Torus Lf)) :
    |gammaT p Lc Lf K e e'| ≤ 2 * D.c⁻¹ * Lib.SUChart.expSum (D.a / 2) * Real.exp (-(D.a / 2 * ldist e e')) := by
  rw [gammaT_eq h D hK, D.gamma_eq, perKern_eq_tsum_translates]
  have hC : 0 ≤ 2 * D.c⁻¹ := by have := D.hc; positivity
  refine tsum_decay_le hC D.ha (liftPt e.1) (liftPt e'.1) Lf _ (fun v => D.Γdecay _ _) fun v => ?_
  have := Lib.LatticeSym.pdist_proj_le Lf (liftPt e.1) (liftPt e'.1 + (Lf : ℤ) • v)
  rwa [Lib.Taylor.proj_add_smul, Lib.Torus.proj_liftPt, Lib.Torus.proj_liftPt] at this

include h D hK in
theorem jmapT_decay (e : Link (Torus Lf)) (f : Link (Torus Lc)) :
    |jmapT p Lc Lf K e f| ≤
      D.CJ * Lib.SUChart.expSum (D.a / 2) * Real.exp (-(D.a / 2 * pdist e.1 (coarsePt h f.1))) := by
  rw [jmapT_eq h D hK, perKern_eq_tsum_translates]
  refine tsum_decay_le D.CJ_nonneg D.ha (liftPt e.1) (coarseZ p.b (liftPt f.1)) Lf _
    (fun v => ?_) fun v => ?_
  · have := D.jmap_decay (liftLink e) (liftPt f.1 + (Lc : ℤ) • v, f.2)
    dsimp only at this
    rwa [Lib.Misc.coarseZ_add, coarse_smul h] at this
  · have := Lib.LatticeSym.pdist_proj_le Lf (liftPt e.1) (coarseZ p.b (liftPt f.1) + (Lf : ℤ) • v)
    rwa [Lib.Taylor.proj_add_smul, Lib.Torus.proj_liftPt, proj_coarse h] at this

end YMFlow.M1.Fluctuation
