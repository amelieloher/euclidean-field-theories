module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Statements.Pred.Lift
import SigmaModel.Proofs.Pred.Forms.Comparison
import SigmaModel.Proofs.Pred.Forms.BlockEnergy
import SigmaModel.Proofs.Pred.Forms.RowMoments
import SigmaModel.Proofs.Pred.Forms.FiniteEnergy
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.Covariance.Coercivity
import SigmaModel.Proofs.Pred.ReferenceForm.Fold
import SigmaModel.Proofs.Pred.Poincare.BlockPoincare
import SigmaModel.Proofs.Pred.Poincare.StripSparsity
import SigmaModel.Proofs.Pred.Poincare.StripQuadratic
import SigmaModel.Proofs.Pred.ShortestLift.Moment
import SigmaModel.Proofs.Pred.ShortestLift.Geometry

/-! CutForms, P2:L2384–2408. Assemble the finite and plane form bounds
with constants chosen before the strip rates and amplitudes. -/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Pred.Forms
open scoped Matrix

private theorem cutoff {c rate A D ε Cq Cs S : ℝ}
    (hc : 0 < c) (hr : 0 < rate) (hA : 0 < A) (hε : 0 < ε)
    (hs : 0 < Cs) (pL : ℕ) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ pL ≤ L₀ ∧ 80 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      A*(1+D)/L ≤ 1 ∧ Cq*(A*(1+D)/L) ≤ min (c/2) 1 ∧
      S*(A*(1+D)/L) ≤ 1 ∧
      1 / (L : ℝ) ≤ rate/2 ∧ Cs*A^2*(L+D^2)/(L : ℝ)^2 ≤ ε^2 := by
  let T := max (A*(1+D)) (max (Cq*A*(1+D)/min (c/2) 1)
    (max (S*A*(1+D)) (max (2/rate) (Cs*A^2*(1+D^2)/ε^2))))
  obtain ⟨N, hN⟩ := exists_nat_ge T
  let L₀ := max (max pL 80) N
  have h₈ : 80 ≤ L₀ := by dsimp [L₀]; omega
  refine ⟨L₀, by omega, by dsimp [L₀]; omega, h₈, ?_⟩
  intro L hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl : (0 : ℝ) < L := by linarith
  have hn : (N : ℝ) ≤ L := by exact_mod_cast (show N ≤ L by
    exact (le_max_right _ _).trans hL)
  have hT : T ≤ L := hN.trans hn
  have hmin : 0 < min (c/2) 1 := lt_min (by positivity) zero_lt_one
  have h₁ : A*(1+D) ≤ L := (show A*(1+D) ≤ T by simp [T, le_max_iff]).trans hT
  have h₂ : Cq*A*(1+D)/min (c/2) 1 ≤ L :=
    (show Cq*A*(1+D)/min (c/2) 1 ≤ T by simp [T, le_max_iff]).trans hT
  have h₃ : S*A*(1+D) ≤ L := (show S*A*(1+D) ≤ T by simp [T, le_max_iff]).trans hT
  have h₄ : 2/rate ≤ L := (show 2/rate ≤ T by simp [T, le_max_iff]).trans hT
  have h₅ : Cs*A^2*(1+D^2)/ε^2 ≤ L :=
    (show Cs*A^2*(1+D^2)/ε^2 ≤ T by simp [T, le_max_iff]).trans hT
  refine ⟨by rwa [div_le_iff₀ hl, one_mul], ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hl]
    rw [div_le_iff₀ hmin] at h₂
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hl, one_mul]
    linarith
  · rw [div_le_iff₀ hl]
    rw [div_le_iff₀ hr] at h₄
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < (L : ℝ)^2)]
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at h₅
    have haux : (L : ℝ) + D^2 ≤ L * (1+D^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hLr) (sq_nonneg D)]
    calc
      _ ≤ Cs*A^2*(L*(1+D^2)) := mul_le_mul_of_nonneg_left haux (by positivity)
      _ = (Cs*A^2*(1+D^2))*L := by ring
      _ ≤ (L*ε^2)*L := mul_le_mul_of_nonneg_right h₅ hl.le
      _ = _ := by ring

private theorem cutForms_of
    (hFold : CutReferenceFold.Stmt) (hQuad : CutStripQuadratic.Stmt)
    (hPoincare : CutBlockPoincare.Stmt) (hSparse : CutStripSparsity.Stmt)
    (hLift : CutShortestLift.Stmt) (hMoment : CutShortestLiftMoment.Stmt) : CutForms.Stmt := by
  intro φ hφ c B h hc hB hh
  obtain ⟨Cf, hCf, hfold⟩ := hFold (h/2) (by positivity)
  obtain ⟨P, hP, pL, _, hpoin⟩ := hPoincare φ hφ
  obtain ⟨M, hM, hQ⟩ := CompactGridFacts.Q_uniform hφ
  obtain ⟨S, hS, hrows⟩ := exponential_rowBounds (r := h/2) (by positivity)
  let δ := min (c/4) (min (c/2) 1 / (1+P))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos
    (lt_min (by positivity) zero_lt_one) (by positivity))
  have hδc : δ ≤ c/4 := min_le_left _ _
  have hδP : δ * (1+P) ≤ min (c/2) 1 :=
    (le_div_iff₀ (by positivity : 0 < 1+P)).mp (min_le_right _ _)
  let B' := max (Cf*B+1) (max (B+1) (max (B*S+1+M)
    (max (B*S+1+16*Real.exp 4*M) (8*(B+1)+1))))
  have hBf : Cf*B+1 ≤ B' := by simp [B', le_max_iff]
  have hBp : B+1 ≤ B' := by simp [B', le_max_iff]
  have hBr : B*S+1+M ≤ B' := by simp [B', le_max_iff]
  have hBm : B*S+1+16*Real.exp 4*M ≤ B' := by simp [B', le_max_iff]
  have hBu : 8*(B+1)+1 ≤ B' := by simp [B', le_max_iff]
  refine ⟨δ, B', hδ, (by linarith : 0 < B'), ?_⟩
  intro rate csp α A D ε hcsp hrsp hrh hα hαr hA hD hε
  have hr : 0 < rate := by linarith
  obtain ⟨Cq, hCq, hquad⟩ := hQuad rate hr
  obtain ⟨Cs, hCs, hsparse⟩ := hSparse α hα
  obtain ⟨Sd, hSd, hdrows⟩ := exponential_rowBounds hr
  obtain ⟨_, _, hmoment⟩ := hMoment (rate/2) rate (by positivity) (by linarith)
  obtain ⟨L₀, hL₀, hpL, h80, hsmall⟩ := cutoff (Cq := Cq) (S := Sd) (D := D) hc hr hA hε hCs pL
  refine ⟨L₀, hL₀, ?_⟩
  intro g hg hLg κ K hκ hsym hsum hstrip
  have hL : 10 ≤ g.L := hL₀.trans hLg
  have hLpos : 0 < g.L := by omega
  have hR : 3 ≤ g.fine := by
    have h := hg.2.2.1
    have h' := hg.1
    nlinarith
  let J := planeFold g.fine (convKer κ)
  let E := K-J
  let u := A*(1+D)/g.L
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨hu1, hqu, hdu, hra, hsu⟩ := hsmall g.L hLg
  obtain ⟨hJsym, hJsum, hJentry, hJform⟩ := hfold c B hc hB κ hκ g.fine hR
  have hEsym : E.transpose = E := by
    dsimp [E, J]
    rw [Matrix.transpose_sub, hsym, hJsym]
  have hEsum (x : g.X) : ∑ y, E x y = 0 := by
    simp [E, J, Matrix.sub_apply, Finset.sum_sub_distrib, hsum, hJsum]
  have hEstrip : StripBound g.L α A D rate E 0 := by
    intro x y
    simpa only [E, J, Matrix.sub_apply, Matrix.zero_apply, sub_zero] using hstrip x y
  have hEentry := strip_entries hα hA.le hD K J hstrip
  obtain ⟨hEf, hEp⟩ := hquad α A D hα hA.le hD g hg E hEsym hEsum hEstrip
  obtain ⟨hF, hFp⟩ := compare_forms (g := g) (κ := κ) (K := K) (J := J)
    ((min_le_left _ _).trans' (show Cq*u ≤ min (c/2) 1 from hqu))
    ((min_le_right _ _).trans' (show Cq*u ≤ min (c/2) 1 from hqu))
    hJform hκ.2.2.2 (by simpa only [E, u, mul_div_assoc, mul_assoc] using hEf)
    (by simpa only [E, u, mul_div_assoc, mul_assoc] using hEp)
  let Kp := liftedK g.fine κ K
  obtain ⟨hpsym, hpsum, hpper, hpfold⟩ :=
    lifted_algebra hLift hR κ K hκ.1 hκ.2.1 hsym hsum hJsym hJsum
  have hEpentry := (hmoment g.fine hR u E hu hEentry).1
  let a := min (h/2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have haL : a / g.L ≤ rate/2 := (div_le_div_of_nonneg_right (min_le_right _ _)
    (Nat.cast_nonneg _)).trans hra
  have haL' : a / g.L ≤ (h/2)/2 := by linarith
  obtain ⟨hkr, hkm⟩ := hrows (convKer κ) B (a/g.L) hB.le (by positivity) haL' hκ.2.2.1
  obtain ⟨her, hem⟩ := hdrows (shortestLift g.fine E) u (a/g.L) hu (by positivity) haL hEpentry
  have hpr : ∀ x, Summable (fun y => |Kp x y|) ∧ (∑' y, |Kp x y|) ≤ B*S+1 := by
    intro x
    have h := absolute_rows_add _ _ _ _ hkr her x
    exact ⟨h.1, h.2.trans (by linarith [show u*Sd ≤ 1 by rwa [mul_comm]])⟩
  have hpm : momentBound Kp (a/g.L) (B*S+1) := by
    intro x
    have h := momentBound_add hkm hem x
    exact ⟨h.1, h.2.trans (by linarith [show u*Sd ≤ 1 by rwa [mul_comm]])⟩
  obtain ⟨hblockr, hblockm⟩ := blockGram_bounds hg hL hφ hM.le
    (hQ g hg (h80.trans hLg)) (a := a) (min_le_right _ _)
  obtain ⟨hpf, hpp⟩ := hpoin g hg (hpL.trans hLg)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpper, hpfold, ?_, ?_, hJsym, hJsum⟩
  · refine ⟨hsym, hsum, ?_, ?_⟩
    · intro f
      have hd : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (by linarith : 2*δ ≤ c/2) hd).trans (hF f).1
    · intro x y
      have he := entry_add_bound (mul_nonneg hCf.le hB.le) hu
        (show 2*csp ≤ h/2 by linarith) (show 2*csp ≤ rate by linarith)
        (siteDist x y) (J x y) (E x y) (hJentry x y) (hEentry x y)
      have heq : J x y + E x y = K x y := by simp [E, Matrix.sub_apply]
      rw [heq] at he
      refine he.trans ?_
      rw [show -(2*csp) * (siteDist x y : ℝ) = -2*csp*siteDist x y by ring]
      exact mul_le_mul_of_nonneg_right (by linarith : Cf*B+u ≤ B') (Real.exp_nonneg _)
  · intro f
    exact (hF f).2.trans (mul_le_mul_of_nonneg_right hBp (Finset.sum_nonneg
      fun _ _ => sq_nonneg _))
  · intro x l hl hside
    exact (hsparse g hg A D csp rate hA.le hD hcsp (by linarith) K J hstrip x l hl hside).trans
      (by convert mul_le_mul_of_nonneg_right hsu (Nat.cast_nonneg l) using 1; ring)
  · refine ⟨hpsym, hpsum, ?_, ?_⟩
    · intro x y
      have he := entry_add_bound hB.le hu (show 2*csp ≤ h/2 by linarith)
        (show 2*csp ≤ rate by linarith) (stepNorm (x-y))
        (convKer κ x y) (shortestLift g.fine E x y) (hκ.2.2.1 x y) (hEpentry x y)
      exact he.trans (mul_le_mul_of_nonneg_right (by linarith : B+u ≤ B') (Real.exp_nonneg _))
    · intro f hf
      have hd : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 2*δ ≤ c/2) hd).trans
        (hFp f hf).1, (hFp f hf).2.trans (mul_le_mul_of_nonneg_right hBp hd)⟩
  · rw [liftA_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [Pi.add_apply, hpsym x y, blockGram_symm g φ x y]
    · intro x
      obtain ⟨hs, hb⟩ := absolute_rows_add _ _ _ _ hpr hblockr x
      exact ⟨hs, hb.trans hBr⟩
    · intro x
      obtain ⟨hs, hb⟩ := momentBound_add hpm hblockm x
      exact ⟨hs, hb.trans hBm⟩
    · intro f hf
      rw [planeQuadratic_add _ _ _ hf, planeQuadratic_blockGram _ _ _ hf]
      exact (augmented_coercivity hLpos hδ.le (tsum_nonneg fun _ => sq_nonneg _)
        (tsum_nonneg fun _ => sq_nonneg _) (hδP.trans (min_le_left _ _))
        (hδP.trans (min_le_right _ _)) (hpp f hf)).trans
        (add_le_add (hFp f hf).1 le_rfl)
  · refine ⟨hκ.1, hκ.2.1, ?_, ?_⟩
    · intro x y
      have he : Real.exp (-(h/2)*stepNorm (x-y)) ≤ Real.exp (-a*stepNorm (x-y)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by dsimp [a]; linarith [min_le_left (h/2) (1 : ℝ)]) (Nat.cast_nonneg _))
      exact (hκ.2.2.1 x y).trans (mul_le_mul (by linarith) he (Real.exp_nonneg _) (by positivity))
    · intro f hf
      obtain ⟨hl, hu⟩ := hκ.2.2.2 f hf
      have hd : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith : δ ≤ c) hd).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd)⟩
  · intro f
    rw [CompactCovarianceAux.quadratic_A]
    exact (augmented_coercivity hLpos hδ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hδP.trans (min_le_left _ _))
      (hδP.trans (min_le_right _ _)) (hpf f)).trans (add_le_add (hF f).1 le_rfl)
  · intro f
    rw [CompactCovarianceAux.quadratic_A]
    calc
      _ ≤ (B+1)*dirichlet f + ∑ x, f x^2 := add_le_add (hF f).2 (mean_upper g hg hL hφ f)
      _ ≤ (B+1)*(8*∑ x, f x^2) + ∑ x, f x^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (dirichlet_upper f) (by positivity)) le_rfl
      _ = (8*(B+1)+1)*∑ x, f x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBu (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [liftA_eq]
    intro x y z
    simp only [Pi.add_apply, hpper x y z, blockGram_periodic hg hL hφ x y z]
  · intro x
    exact ⟨(hpr x).1, (hpr x).2.trans (by linarith)⟩

theorem CutForms.proof : CutForms.Stmt :=
  cutForms_of CutReferenceFold.proof CutStripQuadratic.proof CutBlockPoincare.proof
    CutStripSparsity.proof CutShortestLift.proof CutShortestLiftMoment.proof

end SigmaModel
