module

public import YMFlow.M3.Proofs.Insert.Cl
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# l.insert, helper: scaled families of functions

`Sc a f`: the functions `f R` (`R ≥ 2`) on `ℝ⁴` are smooth and `‖D^m f R‖ ≤ B_m R^{a-m}`, with `B_m` independent of
`R`. Closed under sums, constant multiples, products, translations, `z ↦ -z`, the Taylor remainders `Rem L (·) v`
(which lower `a` by `L`) and the multiplication by `R^b`. The base cases are `ψ(|z|²/R²)P(z)`, `ψ` smooth and zero on
`[S,∞)`, `P` smooth and homogeneous of degree `d`: this is `R^dΨ(z/R)` with `Ψ` compactly supported.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow

/-- **Scaled families**: `f R` smooth for `R ≥ 2`, `‖D^m f R‖ ≤ B_m R^{a-m}`. -/
def Sc (a : ℝ) (f : ℝ → (Dir → ℝ) → ℝ) : Prop :=
  (∀ R, 2 ≤ R → ContDiff ℝ ∞ (f R)) ∧
    ∀ m : ℕ, ∃ B : ℝ, ∀ R, 2 ≤ R → ∀ z, ‖iteratedFDeriv ℝ m (f R) z‖ ≤ B * R ^ (a - m)

lemma le_inf_nat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma rpow_pos2 {R : ℝ} (hR : 2 ≤ R) (s : ℝ) : 0 < R ^ s := Real.rpow_pos_of_pos (by linarith) s

theorem Sc.zero (a : ℝ) : Sc a fun _ _ => 0 := by
  refine ⟨fun _ _ => contDiff_const, fun m => ⟨0, fun R _ z => ?_⟩⟩
  simp only [zero_mul]
  rw [iteratedFDeriv_fun_zero]
  simp

theorem Sc.add {a : ℝ} {f g : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (hg : Sc a g) :
    Sc a fun R z => f R z + g R z := by
  refine ⟨fun R hR => (hf.1 R hR).add (hg.1 R hR), fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  obtain ⟨B', hB'⟩ := hg.2 m
  refine ⟨B + B', fun R hR z => ?_⟩
  show ‖iteratedFDeriv ℝ m (fun z => f R z + g R z) z‖ ≤ _
  rw [show (fun z => f R z + g R z) = f R + g R from rfl, iteratedFDeriv_add_apply ((hf.1 R hR).contDiffAt.of_le (le_inf_nat m))
    ((hg.1 R hR).contDiffAt.of_le (le_inf_nat m)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hB R hR z) (hB' R hR z))

theorem Sc.const_mul {a : ℝ} {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (c : ℝ) : Sc a fun R z => c * f R z := by
  refine ⟨fun R hR => contDiff_const.mul (hf.1 R hR), fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  refine ⟨|c| * B, fun R hR z => ?_⟩
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (i := m) (x := z)
    ((hf.1 R hR).contDiffAt.of_le (le_inf_nat m))
  have h' : iteratedFDeriv ℝ m (fun z => c * f R z) z = c • iteratedFDeriv ℝ m (f R) z := h
  show ‖iteratedFDeriv ℝ m (fun z => c * f R z) z‖ ≤ _
  rw [h', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB R hR z) (abs_nonneg c)

theorem Sc.neg {a : ℝ} {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) : Sc a fun R z => -f R z := by
  have h := hf.const_mul (-1)
  simp only [neg_one_mul] at h
  exact h

theorem Sc.sub {a : ℝ} {f g : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (hg : Sc a g) :
    Sc a fun R z => f R z - g R z := by
  have h := hf.add hg.neg
  simp only [← sub_eq_add_neg] at h
  exact h

theorem Sc.congr {a : ℝ} {f g : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (h : ∀ R, 2 ≤ R → f R = g R) : Sc a g := by
  refine ⟨fun R hR => h R hR ▸ hf.1 R hR, fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  exact ⟨B, fun R hR z => h R hR ▸ hB R hR z⟩

theorem Sc.mono {a b : ℝ} (hab : a ≤ b) {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) : Sc b f := by
  refine ⟨hf.1, fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  refine ⟨|B|, fun R hR z => (hB R hR z).trans ?_⟩
  have h1 : R ^ (a - m) ≤ R ^ (b - m) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc B * R ^ (a - m) ≤ |B| * R ^ (a - m) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (rpow_pos2 hR _).le
    _ ≤ |B| * R ^ (b - m) := mul_le_mul_of_nonneg_left h1 (abs_nonneg B)

theorem Sc.rpow_mul {a : ℝ} {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (b : ℝ) :
    Sc (a + b) fun R z => R ^ b * f R z := by
  refine ⟨fun R hR => contDiff_const.mul (hf.1 R hR), fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  refine ⟨B, fun R hR z => ?_⟩
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := R ^ b) (i := m) (x := z)
    ((hf.1 R hR).contDiffAt.of_le (le_inf_nat m))
  have h' : iteratedFDeriv ℝ m (fun z => R ^ b * f R z) z = R ^ b • iteratedFDeriv ℝ m (f R) z := h
  show ‖iteratedFDeriv ℝ m (fun z => R ^ b * f R z) z‖ ≤ _
  have hp := rpow_pos2 hR b
  rw [h', norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  calc R ^ b * ‖iteratedFDeriv ℝ m (f R) z‖ ≤ R ^ b * (B * R ^ (a - m)) :=
        mul_le_mul_of_nonneg_left (hB R hR z) hp.le
    _ = B * R ^ (a + b - m) := by
        rw [show a + b - m = b + (a - m) by ring, Real.rpow_add (by linarith)]; ring

theorem Sc.mul {a b : ℝ} {f g : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (hg : Sc b g) :
    Sc (a + b) fun R z => f R z * g R z := by
  refine ⟨fun R hR => (hf.1 R hR).mul (hg.1 R hR), fun n => ?_⟩
  choose B hB using hf.2
  choose B' hB' using hg.2
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (B k * B' (n - k)), fun R hR z => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf.1 R hR) (hg.1 R hR) z (le_inf_nat n)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : R ^ (a + b - n) = R ^ (a - k) * R ^ (b - ((n - k : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    rw [Nat.cast_sub hkn]; ring
  have h1 := hB k R hR z
  have h2 := hB' (n - k) R hR z
  have h20 : 0 ≤ B' (n - k) * R ^ (b - ((n - k : ℕ) : ℝ)) := (norm_nonneg _).trans h2
  have h10 : 0 ≤ B k * R ^ (a - k) := (norm_nonneg _).trans h1
  rw [e]
  calc (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k (f R) z‖ * ‖iteratedFDeriv ℝ (n - k) (g R) z‖ ≤
        (n.choose k : ℝ) * (B k * R ^ (a - k)) * (B' (n - k) * R ^ (b - ((n - k : ℕ) : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem Sc.negArg {a : ℝ} {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) : Sc a fun R z => f R (-z) := by
  refine ⟨fun R hR => (hf.1 R hR).comp contDiff_neg, fun m => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 m
  refine ⟨B, fun R hR z => ?_⟩
  have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (LinearIsometryEquiv.neg ℝ (E := Dir → ℝ))
    (f R) z m
  rw [show (f R ∘ LinearIsometryEquiv.neg ℝ) = fun z => f R (-z) from rfl] at h
  rw [h]
  exact hB R hR _

theorem Sc.rem {a : ℝ} {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) (L : ℕ) (v : Dir → ℝ) :
    Sc (a - L) fun R => Rem L (f R) v := by
  refine ⟨fun R hR => contDiff_rem L (hf.1 R hR) v, fun q => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 (q + L)
  refine ⟨|B| * ‖v‖ ^ L, fun R hR z => ?_⟩
  have hb : ∀ y, ‖iteratedFDeriv ℝ (q + L) (f R) y‖ ≤ |B| * R ^ (a - ((q + L : ℕ) : ℝ)) := fun y =>
    (hB R hR y).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (rpow_pos2 hR _).le)
  refine (rem_iter_bound L q (hf.1 R hR) hb v z).trans (le_of_eq ?_)
  push_cast
  rw [show a - (q + L : ℝ) = a - L - q by ring]
  ring

/-! ## Rescaled functions -/

/-- The rescaling `z ↦ R⁻¹z` as a continuous linear map. -/
def scl (R : ℝ) : (Dir → ℝ) →L[ℝ] (Dir → ℝ) := R⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)

theorem norm_scl_le {R : ℝ} (hR : 0 < R) : ‖scl R‖ ≤ R⁻¹ := by
  unfold scl
  refine (norm_smul_le (R⁻¹) (ContinuousLinearMap.id ℝ (Dir → ℝ))).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  exact mul_le_of_le_one_right (inv_pos.2 hR).le ContinuousLinearMap.norm_id_le

/-- `Ψ(z/R)` for `Ψ` smooth with compact support. -/
theorem sc_scaled {Ψ : (Dir → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ) :
    Sc 0 fun R z => Ψ (R⁻¹ • z) := by
  refine ⟨fun R _ => hΨ.comp ((scl R).contDiff), fun m => ?_⟩
  obtain ⟨C, hC⟩ := (hΨ.continuous_iteratedFDeriv (le_inf_nat m)).bounded_above_of_compact_support
    (hc.iteratedFDeriv m)
  refine ⟨|C|, fun R hR z => ?_⟩
  have hR0 : 0 < R := by linarith
  have e := (scl R).iteratedFDeriv_comp_right hΨ z (le_inf_nat m)
  rw [show (Ψ ∘ scl R) = fun z => Ψ (R⁻¹ • z) from rfl] at e
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖scl R‖ ^ m ≤ R⁻¹ ^ m := pow_le_pow_left₀ (norm_nonneg _) (norm_scl_le hR0) m
  have h2 : R⁻¹ ^ m = R ^ ((0 : ℝ) - m) := by
    rw [zero_sub, Real.rpow_neg hR0.le, Real.rpow_natCast, inv_pow]
  rw [← h2]
  exact mul_le_mul ((hC _).trans (le_abs_self C)) h1 (by positivity) (abs_nonneg C)

/-- **The base case**: `ψ(|z|²/R²)P(z)`, `ψ` smooth and zero on `[S,∞)`, `P` homogeneous of degree `d`. -/
theorem sc_cut {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {S : ℝ} (hS : ∀ s, S ≤ s → ψ s = 0)
    {P : (Dir → ℝ) → ℝ} (hP : ContDiff ℝ ∞ P) (d : ℕ) (hom : ∀ (r : ℝ) z, P (r • z) = r ^ d * P z) :
    Sc d fun R z => ψ (esq z / R ^ 2) * P z := by
  have hesq : ContDiff ℝ ∞ esq := by unfold esq; fun_prop
  set Ψ : (Dir → ℝ) → ℝ := fun w => ψ (esq w) * P w
  have hΨ : ContDiff ℝ ∞ Ψ := (hψ.comp hesq).mul hP
  have hc : HasCompactSupport Ψ := by
    refine HasCompactSupport.intro (K := Metric.closedBall 0 (Real.sqrt |S| + 1))
      (isCompact_closedBall _ _) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    obtain ⟨k, hk⟩ : ∃ k, ‖w‖ = |w k| := by
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => ‖w k‖₊
      refine ⟨k, ?_⟩
      have : ‖w‖₊ = ‖w k‖₊ := by rw [Pi.nnnorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hk]
      rw [← Real.norm_eq_abs, ← coe_nnnorm, this, coe_nnnorm]
    have h1 : w k ^ 2 ≤ esq w := by
      unfold esq
      exact Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 : |S| < w k ^ 2 := by
      have hs := Real.sqrt_nonneg |S|
      have : Real.sqrt |S| < |w k| := by linarith
      have h3 := Real.lt_sq_of_sqrt_lt this
      rwa [sq_abs] at h3
    simp only [Ψ, hS (esq w) (by linarith [le_abs_self S]), zero_mul]
  have h := (sc_scaled hΨ hc).rpow_mul d
  rw [zero_add] at h
  refine h.congr fun R hR => funext fun z => ?_
  have hR0 : R ≠ 0 := by linarith
  simp only [Ψ, Real.rpow_natCast]
  have e1 : esq (R⁻¹ • z) = esq z / R ^ 2 := by
    unfold esq
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    field_simp
  have e2 : P z = R ^ d * P (R⁻¹ • z) := by
    rw [← hom, smul_smul, mul_inv_cancel₀ hR0, one_smul]
  rw [e1, e2]
  ring

/-- Finitely many scaled families have common constants. -/
theorem sc_uniform {ι : Type*} [Fintype ι] {a : ℝ} {f : ι → ℝ → (Dir → ℝ) → ℝ} (hf : ∀ k, Sc a (f k)) (m : ℕ) :
    ∃ B : ℝ, ∀ k R, 2 ≤ R → ∀ z, ‖iteratedFDeriv ℝ m (f k R) z‖ ≤ B * R ^ (a - m) := by
  choose B hB using fun k => (hf k).2 m
  refine ⟨∑ k, |B k|, fun k R hR z => (hB k R hR z).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (rpow_pos2 hR _).le
  exact Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

end YMFlow.M3.Proofs.Insert
