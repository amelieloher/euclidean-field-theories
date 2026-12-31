module

public import YMFlow.M1.Proofs.Covariance.Approx
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Torus.Torus02

/-!
# Covariance: `Y H` is a test field, for every finitely supported `H`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow
open scoped Matrix

theorem finsupp_bdd (g : Link ℤ →₀ ℝ) : ∃ H : ℝ, ∀ e, |g e| ≤ H := by
  refine ⟨∑ e ∈ g.support, |g e|, fun e => ?_⟩
  by_cases he : e ∈ g.support
  · exact Finset.single_le_sum (f := fun e => |g e|) (fun _ _ => abs_nonneg _) he
  · rw [Finsupp.notMem_support_iff.1 he, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem finsupp_decay (f : Link ℤ →₀ ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ e : Link ℤ, |f e| ≤ C * Real.exp (-c * (ldist e (0, e.2) : ℝ)) := by
  have hS : 0 ≤ ∑ e ∈ f.support, |f e| * Real.exp (ldist e (0, e.2) : ℝ) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨1, 1 + ∑ e ∈ f.support, |f e| * Real.exp (ldist e (0, e.2) : ℝ), one_pos, by linarith,
    fun e => ?_⟩
  by_cases he : e ∈ f.support
  · have h1 : |f e| * Real.exp (ldist e (0, e.2) : ℝ) ≤
        ∑ e ∈ f.support, |f e| * Real.exp (ldist e (0, e.2) : ℝ) :=
      Finset.single_le_sum (f := fun e => |f e| * Real.exp (ldist e (0, e.2) : ℝ))
        (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) he
    have h2 : Real.exp (ldist e (0, e.2) : ℝ) * Real.exp (-1 * (ldist e (0, e.2) : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc |f e| = |f e| * Real.exp (ldist e (0, e.2) : ℝ) * Real.exp (-1 * (ldist e (0, e.2) : ℝ)) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ (1 + ∑ e ∈ f.support, |f e| * Real.exp (ldist e (0, e.2) : ℝ)) *
            Real.exp (-1 * (ldist e (0, e.2) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [Finsupp.notMem_support_iff.1 he, abs_zero]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le

theorem single_neg_apply (a u : Pt ℤ) (r : ℝ) :
    Finsupp.single a r (-u) = Finsupp.single (-a) r u := by
  simp only [Finsupp.single_apply]
  by_cases h : a = -u
  · have : -a = u := by rw [h, neg_neg]
    simp [h]
  · have : ¬ (-a = u) := fun h' => h (by rw [← h', neg_neg])
    simp [h, this]

theorem lapc_neg (u : Pt ℤ) : lapc (-u) = lapc u := by
  simp only [lapc, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.add_apply, single_neg_apply, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun l _ => add_comm _ _

theorem yc_neg (i i' : Dir) (u : Pt ℤ) : ycK i' i (-u) = ycK i i' u := by
  by_cases h : i = i'
  · subst h
    simp only [ycK, if_true, Finsupp.coe_sub, Pi.sub_apply, Finsupp.add_apply, single_neg_apply,
      neg_neg, neg_sub, neg_zero, lapc_neg]
    ring
  · have h' : ¬ i' = i := fun h' => h h'.symm
    simp only [ycK, if_neg h, if_neg h', Finsupp.coe_sub, Pi.sub_apply, Finsupp.add_apply,
      single_neg_apply, neg_neg, neg_sub, neg_zero, Finsupp.coe_zero, Pi.zero_apply]
    ring

theorem FR_yc_symm (e f : Link ℤ) : FR ycK e f = FR ycK f e := by
  unfold FR
  have := yc_neg e.2 f.2 (f.1 - e.1)
  rw [neg_sub] at this
  exact this.symm

/-! ## The transform of a gradient and the orthogonality -/

/-- The transform of a finitely supported function on the points. -/
def fs (φ : Pt ℤ →₀ ℝ) (k : Dir → ℝ) : ℂ := ∑ x ∈ φ.support, (φ x : ℂ) * star (ewave k x)

theorem gradFin_apply (φ : Pt ℤ →₀ ℝ) (x : Pt ℤ) (i : Dir) :
    (gradFin φ) (x, i) = φ (x + unit i) - φ x := by
  simp only [gradFin, Finsupp.onFinset_apply, grad, Link.tgt]

theorem fs_summable (φ : Pt ℤ →₀ ℝ) (k : Dir → ℝ) :
    Summable fun x : Pt ℤ => (φ x : ℂ) * star (ewave k x) :=
  summable_of_ne_finset_zero (s := φ.support) fun x hx => by
    simp [Finsupp.notMem_support_iff.1 hx]

theorem fs_tsum (φ : Pt ℤ →₀ ℝ) (k : Dir → ℝ) :
    ∑' x : Pt ℤ, (φ x : ℂ) * star (ewave k x) = fs φ k :=
  tsum_eq_sum fun x hx => by simp [Finsupp.notMem_support_iff.1 hx]

theorem star_ewave_shift (k : Dir → ℝ) (x : Pt ℤ) (i : Dir) :
    star (ewave k x) = star (ewave k (x + unit i)) * ewave k (unit i) := by
  rw [Lib.Misc.ewave_add', star_mul', mul_assoc, mul_comm (star (ewave k (unit i))), Lib.Torus.ewave_mul_star,
    mul_one]

theorem fourier_grad (φ : Pt ℤ →₀ ℝ) (k : Dir → ℝ) (i : Dir) :
    fourierField ⇑(gradFin φ) k i = hvec k i * fs φ k := by
  have hs0 := fs_summable φ k
  have hb := fs_tsum φ k
  have hFs : Summable fun y : Pt ℤ => (φ y : ℂ) * star (ewave k y) * ewave k (unit i) :=
    hs0.mul_right _
  have hs1 : Summable fun x : Pt ℤ => (φ (x + unit i) : ℂ) * star (ewave k (x + unit i)) *
      ewave k (unit i) := hFs.comp_injective (add_left_injective (unit i))
  have ht : ∑' x : Pt ℤ, (φ (x + unit i) : ℂ) * star (ewave k (x + unit i)) * ewave k (unit i) =
      ∑' y : Pt ℤ, (φ y : ℂ) * star (ewave k y) * ewave k (unit i) :=
    (Equiv.addRight (unit i)).tsum_eq (fun y : Pt ℤ => (φ y : ℂ) * star (ewave k y) * ewave k (unit i))
  have e1 : ∀ x : Pt ℤ, ((gradFin φ (x, i) : ℝ) : ℂ) * star (ewave k x) =
      (φ (x + unit i) : ℂ) * star (ewave k (x + unit i)) * ewave k (unit i) -
        (φ x : ℂ) * star (ewave k x) := fun x => by
    rw [gradFin_apply, star_ewave_shift k x i]
    push_cast
    ring
  simp only [fourierField]
  rw [tsum_congr e1, hs1.tsum_sub hs0, ht, hb, tsum_mul_right, hb, Lib.Misc.hvec_eq]
  ring

theorem eq_zero_of_fourier (hL : Facts.Fourier.L1Stmt) (A : Link ℤ →₀ ℝ)
    (h : ∀ k, fourierField ⇑A k = 0) : A = 0 := by
  ext e
  have := (hL ⇑A (summable_finsupp A)).2.1 e
  simp [h] at this
  simpa using this

theorem actF_yc_grad (hL : Facts.Fourier.L1Stmt) (φ : Pt ℤ →₀ ℝ) : actF ycK (gradFin φ) = 0 := by
  refine eq_zero_of_fourier hL _ fun k => ?_
  rw [fourier_actF hL, csymb_yc, symbolK0_mulVec]
  have : fourierField ⇑(gradFin φ) k = fs φ k • hvec k := by
    funext i
    rw [fourier_grad]
    simp [mul_comm]
  rw [this]
  simp [dotProduct_smul, Lib.Misc.hsq_dot, smul_smul, mul_comm]

theorem isTestField_actY (hL : Facts.Fourier.L1Stmt) (H : Link ℤ →₀ ℝ) :
    IsTestField ⇑(actF ycK H) := by
  refine ⟨finsupp_decay _, fun φ => ?_⟩
  obtain ⟨B, hB⟩ := finsupp_bdd H
  have h1 := l2inner_act (J := FR ycK) (R := coefSum ycK) (FR_rowB ycK) (f := ⇑(gradFin φ))
    (B := ⇑H) (summable_finsupp _) hB
  have hT : (FR ycK).transpose = FR ycK := funext fun e => funext fun f => FR_yc_symm f e
  rw [hT] at h1
  have h0 : (FR ycK).act ⇑(gradFin φ) = 0 := by
    have := actF_yc_grad hL φ
    have h2 : ⇑(actF ycK (gradFin φ)) = (FR ycK).act ⇑(gradFin φ) := funext (actF_apply ycK _)
    rw [← h2, this]
    rfl
  rw [h0] at h1
  have h3 : l2inner ⇑(actF ycK H) ⇑(gradFin φ) = l2inner ⇑(gradFin φ) ((FR ycK).act ⇑H) := by
    unfold l2inner
    exact tsum_congr fun e => by rw [actF_apply, mul_comm]
  rw [h3, h1]
  simp [l2inner]

end YMFlow.M1.Covariance
