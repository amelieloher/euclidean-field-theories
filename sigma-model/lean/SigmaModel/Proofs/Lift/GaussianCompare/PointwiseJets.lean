module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products

/-!
# Pointwise jet estimates for the Gaussian comparisons

LiftGaussianCompare and LiftGaussianVectorCompare, L3958–L3967. These estimates keep the
constants in the product and chain rules independent of both parameter and covariance dimension.
-/

public section

namespace SigmaModel.LiftGaussianCompareAnalysis

open Bg.ChartEstimates

variable {U V W Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : ℕ} {x : U} {f g : U → V} {M N : ℝ}

/-- The bound includes the value, and uses the ordinary (unscaled) operator norms. -/
@[expose] def JetAt (r : ℕ) (f : U → V) (x : U) (M : ℝ) : Prop :=
  ContDiffAt ℝ r f x ∧ ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ M

namespace JetAt

theorem nonneg (h : JetAt r f x M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.2 0 (Nat.zero_le _))

theorem mono (h : JetAt r f x M) (hM : M ≤ N) : JetAt r f x N :=
  ⟨h.1, fun j hj => (h.2 j hj).trans hM⟩

theorem bound (h : JetAt r f x M) : Bg.jetNorm r f x ≤ (r + 1) * M :=
  jetLeOfDerivatives h.nonneg h.2

theorem subConst (h : JetAt r f x M) (a : V) : JetAt r (fun y => f y - a) x (M + ‖a‖) := by
  refine ⟨h.1.sub contDiffAt_const, fun j hj => ?_⟩
  by_cases hz : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero]
    apply (norm_sub_le _ _).trans
    have hh := h.2 0 hj
    rw [norm_iteratedFDeriv_zero] at hh
    exact add_le_add_left hh _
  rw [derivativeSubConstant hz (h.1.of_le (by exact_mod_cast hj)) a]
  exact (h.2 j hj).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem sub (hf : JetAt r f x M) (hg : JetAt r g x N) :
    JetAt r (fun y => f y - g y) x (M + N) := by
  refine ⟨hf.1.sub hg.1, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [show (fun y => f y - g y) = f - g from rfl,
    iteratedFDeriv_sub_apply (hf.1.of_le hj') (hg.1.of_le hj')]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

theorem add (hf : JetAt r f x M) (hg : JetAt r g x N) :
    JetAt r (fun y => f y + g y) x (M + N) := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [show (fun y => f y + g y) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le hj') (hg.1.of_le hj')]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

theorem smul (hf : JetAt r f x M) (a : ℝ) :
    JetAt r (fun y => a • f y) x (‖a‖ * M) := by
  refine ⟨hf.1.const_smul a, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (a • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.1.of_le (by exact_mod_cast hj)), norm_smul]
  gcongr
  exact hf.2 j hj

theorem prodMk {g : U → W} (hf : JetAt r f x M) (hg : JetAt r g x N) :
    JetAt r (fun y => (f y, g y)) x (max M N) := by
  refine ⟨hf.1.prodMk hg.1, fun j hj => ?_⟩
  rw [iteratedFDeriv_prodMk hf.1 hg.1 (by exact_mod_cast hj)]
  refine ContinuousMultilinearMap.opNorm_le_bound (hf.nonneg.trans (le_max_left _ _)) fun v => ?_
  change max ‖iteratedFDeriv ℝ j f x v‖ ‖iteratedFDeriv ℝ j g x v‖ ≤ _
  refine max_le ?_ ?_
  · exact ((iteratedFDeriv ℝ j f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hf.2 j hj).trans (le_max_left _ _)) (by positivity))
  · exact ((iteratedFDeriv ℝ j g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hg.2 j hj).trans (le_max_right _ _)) (by positivity))

theorem linear (L : U →L[ℝ] V) (h₁ : ‖L‖ ≤ M) (h₂ : ‖L x‖ ≤ M) :
    JetAt r L x M := by
  refine ⟨L.contDiff.contDiffAt, fun j _ => ?_⟩
  cases j with
  | zero => simpa using h₂
  | succ j => exact (normLinearHigher L x (j + 1) (Nat.succ_pos _)).trans h₁

theorem const (a : V) : JetAt r (fun _ : U => a) x ‖a‖ := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => simp
  | succ j => simp [iteratedFDeriv_succ_const]

theorem linearLeft (L : V →L[ℝ] W) (h : JetAt r f x M) :
    JetAt r (L ∘ f) x (‖L‖ * M) := by
  refine ⟨L.contDiff.contDiffAt.comp x h.1, fun j hj => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left h.1 (by exact_mod_cast hj)).trans
    (mul_le_mul_of_nonneg_left (h.2 j hj) (norm_nonneg _))

theorem linearRight (L : Z →L[ℝ] U) {z : Z} (hL : ‖L‖ ≤ 1)
    (h : JetAt r f (L z) M) : JetAt r (f ∘ L) z M := by
  refine ⟨h.1.comp z L.contDiff.contDiffAt, fun j hj => ?_⟩
  refine (normLinearCompAt L (h.1.of_le (by exact_mod_cast hj))).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg L) hL)).trans (h.2 j hj)

theorem comp {g : V → W} (hf : JetAt r f x M) (hg : JetAt r g (f x) N) :
    JetAt r (g ∘ f) x (r.factorial * N * (max 1 M) ^ r) := by
  refine ⟨hg.1.comp x hf.1, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  refine (normCompAt (hf.1.of_le hj') (hg.1.of_le hj')
    (fun k hk => hg.2 k (hk.trans hj)) (D := max 1 M) ?_).trans ?_
  · intro k hk₁ hk₂
    exact (hf.2 k (hk₂.trans hj)).trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) (by omega)))
  · have hjf : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
    have hp := pow_le_pow_right₀ (le_max_left (1 : ℝ) M) hj
    exact mul_le_mul (mul_le_mul_of_nonneg_right hjf hg.nonneg) hp
      (by positivity) (mul_nonneg (by positivity) hg.nonneg)

theorem bilinear {g : U → W} (L : V →L[ℝ] W →L[ℝ] Z)
    (hf : JetAt r f x M) (hg : JetAt r g x N) :
    JetAt r (fun y => L (f y) (g y)) x (r.factorial * ‖L‖ * ((r + 1) * M * ((r + 1) * N))) := by
  refine ⟨(L.contDiff.contDiffAt.comp x hf.1).clm_apply hg.1, fun j hj => ?_⟩
  refine (derivativeLeJet hj _ x).trans ?_
  have hh := (Bg.JetNormBilinear.proof L r f g x hf.1 hg.1).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hf.bound hg.bound (Bg.JetNormNonneg.proof _ _ _)
        (mul_nonneg (by positivity) hf.nonneg)) (norm_nonneg L))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh
    (show (0 : ℝ) ≤ r.factorial by positivity)

end JetAt

end SigmaModel.LiftGaussianCompareAnalysis
