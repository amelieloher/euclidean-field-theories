module

public import SigmaModel.Proofs.Lift.GaussianCompare.AngleJets
public import SigmaModel.Proofs.Bg.Gauss.Charts.Difference

/-!
# Comparison before the Gaussian average

LiftGaussianCompare and LiftGaussianVectorCompare, L3958–L3967 and L4478. The segment
between the two sets of angle parameters stays in the bounded covariance domain. The
composition difference uses one additional derivative of the test function.
-/

public section

open Set

namespace SigmaModel.LiftGaussianCompareAnalysis
open Bg.ChartEstimates

private theorem norm_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} {x y : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖a • x + b • y‖ ≤ M := by
  calc
    _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by rw [← add_mul, hab, one_mul]

private theorem segmentAngleBounds {I Y : Type} [Fintype I] [Fintype Y]
    {c C T : ℝ} {p : ChartParams I Y} {x y z : AngleParams I Y}
    (hx : x.2 = p) (hy : y.2 = p)
    (hA : ‖x.1.1‖ ≤ C ∧ ‖y.1.1‖ ≤ C)
    (hshift : ‖1 - C⁻¹ • x.1.1‖ ≤ 1 - c / C ∧ ‖1 - C⁻¹ • y.1.1‖ ≤ 1 - c / C)
    (hm : ‖x.1.2‖ ≤ T ∧ ‖y.1.2‖ ≤ T) (hz : z ∈ segment ℝ x y) :
    z.2 = p ∧ ‖z.1.1‖ ≤ C ∧ ‖1 - C⁻¹ • z.1.1‖ ≤ 1 - c / C ∧ ‖z.1.2‖ ≤ T := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨?_, norm_combo ha hb hab hA.1 hA.2, ?_, norm_combo ha hb hab hm.1 hm.2⟩
  · change a • x.2 + b • y.2 = p
    rw [hx, hy, ← add_smul, hab, one_smul]
  · change ‖1 - C⁻¹ • (a • x.1.1 + b • y.1.1)‖ ≤ _
    have he : (1 - C⁻¹ • (a • x.1.1 + b • y.1.1)) =
        a • (1 - C⁻¹ • x.1.1) + b • (1 - C⁻¹ • y.1.1) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, smul_add]
      simp only [smul_smul]
      congr 3 <;> ring
    exact he ▸ norm_combo ha hb hab hshift.1 hshift.2

theorem angleDifferenceJets {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (r d : ℕ) :
    ∃ K : ℝ, ∃ e q : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty I]
      (f : ChartParams I Y → ℝ) (i : I) (θ : ℝ) (ξ : GaussianSpace I)
      (p : ChartParams I Y) (T η : ℝ),
      1 ≤ T → ‖p‖ ≤ T → 0 ≤ η →
      ∀ (g h : ChartParams I Y → AngleParams I Y),
      (g p).2 = p → (h p).2 = p →
      (‖(g p).1.1‖ ≤ C ∧ ‖(h p).1.1‖ ≤ C) →
      (‖1 - C⁻¹ • (g p).1.1‖ ≤ 1 - c / C ∧ ‖1 - C⁻¹ • (h p).1.1‖ ≤ 1 - c / C) →
      JetAt r g p T → JetAt r h p T → JetAt r (fun x => g x - h x) p (η * T) →
      (∀ z : I → ℝ, JetAt (r + 1) f (p.1, z) (T * (1 + ‖z‖) ^ d)) →
      JetAt r (fun x => angleTest C f i θ ξ (g x) - angleTest C f i θ ξ (h x)) p
        (K * η * T ^ e * (1 + ‖ξ‖) ^ q) := by
  obtain ⟨L, q, hL, hangle⟩ := angleTestJets hc hcC (r + 1) d
  obtain ⟨B, hB, hdiff⟩ := Bg.JetNormCompDifference.proof r
  let K : ℝ := r.factorial * B * ((r + 2) * L) * (1 + 4 * (r + 1)) ^ r * (r + 1)
  refine ⟨K, q + r + 1, q, by dsimp [K]; positivity, ?_⟩
  intro I Y _ _ _ _ f i θ ξ p T η hT hp hη g h hgp hhp hA hshift hg hh hgh hf
  let M := L * T ^ q * (1 + ‖ξ‖) ^ q
  let F := angleTest C f i θ ξ
  have hgval : ‖g p‖ ≤ T := by simpa using hg.2 0 r.zero_le
  have hhval : ‖h p‖ ≤ T := by simpa using hh.2 0 r.zero_le
  have hseg (x) (hx : x ∈ segment ℝ (g p) (h p)) : JetAt (r + 1) F x M := by
    have hm₁ : ‖(g p).1.2‖ ≤ T := (norm_snd_le (g p).1).trans
      ((norm_fst_le (g p)).trans hgval)
    have hm₂ : ‖(h p).1.2‖ ≤ T := (norm_snd_le (h p).1).trans
      ((norm_fst_le (h p)).trans hhval)
    obtain ⟨hx', hxA, hxs, hxm⟩ := segmentAngleBounds hgp hhp hA hshift ⟨hm₁, hm₂⟩ hx
    exact hangle f i θ ξ x T hT hxA hxs hxm (hx' ▸ hp) (fun z => hx'.symm ▸ hf z)
  have hfgh := hdiff F g h p ((r + 1 + 1 : ℕ) * M) hg.1 hh.1 (fun z hz =>
    ⟨(hseg z hz).1, by exact_mod_cast (hseg z hz).bound⟩)
  have hgs := ((hg.subConst (g p)).mono (add_le_add_right hgval T)).bound
  have hhs := ((hh.subConst (h p)).mono (add_le_add_right hhval T)).bound
  have ha : 1 + Bg.jetNorm r (fun x => g x - g p) p + Bg.jetNorm r (fun x => h x - h p) p
      ≤ (1 + 4 * (r + 1)) * T := by
    calc
      _ ≤ 1 + (r + 1) * (T + T) + (r + 1) * (T + T) := by
        exact add_le_add (add_le_add_right hgs 1) hhs
      _ ≤ (1 + 4 * (r + 1)) * T := by nlinarith only [hT]
  have ha0 : 0 ≤ 1 + Bg.jetNorm r (fun x => g x - g p) p +
      Bg.jetNorm r (fun x => h x - h p) p := by
    have := Bg.JetNormNonneg.proof r (fun x => g x - g p) p
    have := Bg.JetNormNonneg.proof r (fun x => h x - h p) p
    positivity
  have hgF : ContDiffAt ℝ r F (g p) :=
    (hseg _ (left_mem_segment ℝ _ _)).1.of_le (by exact_mod_cast Nat.le_succ r)
  have hhF : ContDiffAt ℝ r F (h p) :=
    (hseg _ (right_mem_segment ℝ _ _)).1.of_le (by exact_mod_cast Nat.le_succ r)
  refine ⟨(hgF.comp p hg.1).sub (hhF.comp p hh.1), fun j hj => ?_⟩
  refine (derivativeLeJet hj _ p).trans (mul_le_mul_of_nonneg_left hfgh (by positivity) |>.trans ?_)
  calc
    _ ≤ r.factorial * (B * ((r + 2) * M) * (((1 + 4 * (r + 1)) * T) ^ r) *
        ((r + 1) * (η * T))) := by
      have hT0 := zero_le_one.trans hT
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hgh0 := Bg.JetNormNonneg.proof r (fun x => g x - h x) p
      have hb := hgh.bound
      have hbound : (↑(r + 1 + 1) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
      rw [hbound]
      gcongr
    _ = _ := by
      dsimp [M, K]
      simp only [mul_pow, pow_add, pow_one]
      ring

end SigmaModel.LiftGaussianCompareAnalysis


