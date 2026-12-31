module

public import YMFlow.M2.Proofs.CritField.Lat.Hess
public import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Uniqueness of the inverse kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {η CG cM r ρB : ℝ} {M Γ : L.Fr → L.Fr → ℝ}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem Hker_le (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) (p p' : L.FL N) :
    |P.Hker z p p'| ≤ Lib.Critical.decM K W D.KJ D.CQ 2 * Real.exp (-(c / 2 * L.d p.1.1 p'.1.1)) := by
  have hT := Lib.Critical.latFam_good K W D L
  have hD := Lib.Critical.latFam_decay K W D L
  have hz' : z ∈ Metric.ball 0 D.ρ := by rw [mem_ball_zero_iff]; exact hz.trans_lt P.hr.lt
  refine (Lib.Critical.abs_kmat_le _ _ _ _).trans ((hT.norm_hk_le hD hz' _ _).trans ?_)
  obtain ⟨s1, s2⟩ := hD.summable_beta hT 2 (L.fl p').1
  have h1 := (s1.le_tsum (L.fl p).1 fun e _ => mul_nonneg
    ((ContinuousLinearMap.opNorm_nonneg _).trans (hT.norm_hk_le hD hz' _ _)) (Real.exp_pos _).le).trans s2
  rw [L.pdF.symm] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h1

/-- **The inverse is unique** among the kernels with summable rows. -/
theorem inv_unique (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB)
    {C' : L.FL N → L.FL N → ℝ} (h1 : ∀ p, Summable fun p' => |C' p p'|)
    (h2 : ∀ p p'', ∑' p', C' p p' * P.Hker z p' p'' = if p = p'' then 1 else 0) (p q : L.FL N) :
    C' p q = P.Cker z p q := by
  classical
  have hG : 0 ≤ CG * Sd η := mul_nonneg P.hCG (P.hS η P.hη).1
  have hM := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  have hd : ∀ a b : L.FL N, 0 ≤ L.d a.1.1 b.1.1 := fun a b => L.pd.nonneg _ _
  have hl := (Lib.Critical.lRate_spec K W D hG).1
  have h3 := Lib.Critical.tsum_assoc (a := C' p) (C := fun j => P.Cker z j q) (H := P.Hker z)
    (w := fun p p' => Lib.Critical.decM K W D.KJ D.CQ 2 * Real.exp (-(c / 2 * L.d p.1.1 p'.1.1)))
    (S := Lib.Critical.decM K W D.KJ D.CQ 2 * (Fintype.card (Lib.Critical.BIdx (Lie N)) * Sd (c / 2))) (G := 4 * (CG * Sd η)) (h1 p)
    (P.Hker_le hz) (fun i => by
      obtain ⟨t1, t2⟩ := Lib.Critical.FL_rows L P.hS (half_pos W.c_pos) i
      refine ⟨t1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left t2 hM) (fun j => (P.Cker_le hz j q).trans
        (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (hd _ _))))))
  simp only [(P.inv_ker hz _ _).1.2, h2] at h3
  simpa using h3

end Pack

end YMFlow.M2.Proofs.CritField
