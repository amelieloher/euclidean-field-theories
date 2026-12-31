module

public import SigmaModel.Proofs.Del.DiskChange.Level
public import SigmaModel.Proofs.Del.DiskChange.Regular
public import SigmaModel.Statements.Del.Recurrences
public import SigmaModel.Statements.Compact.Laws
public import SigmaModel.Statements.Del.Tests

/-!
# Assembly of p.del.disk
p.del.disk for the levels i ≥ k, with all constants. P2:L4380-4395, L4517-4533.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The strengths over k consecutive levels differ by a bounded amount. -/
theorem strength_step {L : ℕ} (r : Rules 3 L) (hr : r.Valid) :
    ∃ G : ℝ, 0 < G ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid),
      ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
      ∀ k i : ℕ, i ≤ (r.schedule H β R).J → D.b (i-k : ℕ) ≤ D.b i+k*G := by
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.1
  have hc : 0 < r.cρ := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := hr; exact h
  have hρ : 0 < r.ρ ∧ r.ρ < 1 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h1,h2,-⟩ := hr; exact ⟨h1,h2⟩
  refine ⟨|stiffGamma 3 L|+|stiffGamma 3 L|+3*r.CL+1,by positivity,?_⟩
  intro H β R hs D hD k i hi
  have hH1 : 1 ≤ H := hs.2.2.2.2.1
  obtain ⟨-,-,hbH,hstep,-,-⟩ := hD.2.2.2.1
  have one : ∀ m : ℕ, m < (r.schedule H β R).J →
      D.b (m : ℕ) ≤ D.b (m+1 : ℕ)+(|stiffGamma 3 L|+|stiffGamma 3 L|+3*r.CL+1) := by
    intro m hm
    have h := hstep ⟨m,hm⟩
    have hb : 1 ≤ D.b (m : ℕ) := hH1.trans (hbH m hm.le)
    have h1 : r.ρ^m ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
    have h2 : D.b (m:ℕ)^(-(3/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    have h3 : Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0:ℝ) ≤ (r.schedule H β R).sideAt true (m+1) := Nat.cast_nonneg _
      nlinarith
    have h4 : |stiffGamma 3 L/(2*Real.pi*D.b (m:ℕ))| ≤ |stiffGamma 3 L| := by
      rw [abs_div]
      refine div_le_self (abs_nonneg _) ?_
      rw [abs_of_pos (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h5 := (abs_le.1 h).1
    have h6 := (abs_le.1 h4).2
    have h7 := le_abs_self (stiffGamma 3 L)
    have h8 : r.CL*(r.ρ^m+D.b (m:ℕ)^(-(3/2:ℝ))+
        Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1))) ≤ r.CL*3 :=
      mul_le_mul_of_nonneg_left (by linarith) hCL.le
    change -(r.CL*(r.ρ^m+D.b (m:ℕ)^(-(3/2:ℝ))+
        Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1)))) ≤
      D.b (m+1:ℕ)-D.b (m:ℕ)+stiffGamma 3 L+stiffGamma 3 L/(2*Real.pi*D.b (m:ℕ)) at h5
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k i with h | h
    · have h1 := one (i-(k+1)) (by omega)
      rw [show i-(k+1)+1 = i-k by omega] at h1
      push_cast at *
      linarith
    · rw [show i-(k+1) = i-k by omega]
      have : (0:ℝ) < |stiffGamma 3 L|+|stiffGamma 3 L|+3*r.CL+1 := by positivity
      push_cast at *
      linarith

/-- P2:L3723-3725. The gradient term of the product balls is at most the cost. -/
theorem gradient_term (hA : GradAllOmissionGradients.Stmt) {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {t : Tests} (hg : CutoffGuards (R := R) (n := 3) t) {b Kv B : ℝ} (hB : 0 < B)
    {U : Spins R 3 → ℝ} (hZ : 0 < compactZ t b U) {W : Matrix (Site R R) (Site R R) ℝ}
    (hW : ∀ q : Spins R 3, q ∈ chart t.τ → ∀ v, Tangent q v →
      countSq v/2 ≤ metric Kv W q v ∧ metric Kv W q v ≤ B*countSq v)
    {f : Spins R 3 → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)))
    (hi : costIntegrable t b Kv U W f) :
    (∫⁻ q, ∑ x, ENNReal.ofReal (complexSiteSq f q x) ∂compactLaw t b U) ≤
      ENNReal.ofReal ((B+1)*gradientCost t b Kv U W f) := by
  have h := hA R 3 hR t b Kv B hB hg U hZ W hW f hf hi
  rw [← omitted_empty hg b U]
  rw [lintegral_finsetSum' _ fun x _ => (hi.2 x ∅).aemeasurable.ennreal_ofReal]
  calc ∑ x, ∫⁻ q, ENNReal.ofReal (complexSiteSq f q x) ∂omittedLaw t b U ∅
      = ∑ x, ENNReal.ofReal (∫ q, complexSiteSq f q x ∂omittedLaw t b U ∅) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hi.2 x ∅)
          (Filter.Eventually.of_forall fun q => siteSq_nonneg f q x)]
    _ = ENNReal.ofReal (∑ x, ∫ q, complexSiteSq f q x ∂omittedLaw t b U ∅) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        exact fun x _ => integral_nonneg fun q => siteSq_nonneg f q x
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_trans (Finset.sum_le_sum fun x _ => ?_) h)
        exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)

theorem self_testSquare {R : ℕ} [NeZero R] {D s : ℝ} (h : 1 ≤ D*s) (p : Site R R) :
    p ∈ testSquare D s p := by
  unfold testSquare
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _,fun i => ?_⟩
  have h1 : |faceOffset p p i| ≤ 1 := by
    unfold faceOffset faceSite
    fin_cases i <;> simp <;> norm_num [abs_of_pos]
  have h2 : (1:ℝ) ≤ (Nat.ceil (20*D*s) : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _); nlinarith
  linarith

end SigmaModel.DelDiskChange
