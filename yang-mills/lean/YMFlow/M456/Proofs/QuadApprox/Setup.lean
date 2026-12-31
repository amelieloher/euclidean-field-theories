module

public import YMFlow.M456.Proofs.QuadApprox.Trunc
public import YMFlow.M456.Statements.Local
public import YMFlow.Lib.Torus.PH1

/-!
# l.quadapprox, helper: the scalar matrices `ψ_j(𝒦)(g ⊗ g)`, `χ_j(𝒦)(g ⊗ g)`

`𝔣 = flatHess (plaqJ 0) = lift (g ⊗ g)`, `g = curl*1_{p₀}`, is a local matrix in the sense of x.filters
(`isLocalMat_flatHess`). The claims of x.filters on the lift `ψ_j(𝒦)𝔣 = lift s` are read off at one basis
index `α₀`: `𝒦s = g ⊗ g - χ_j(𝒦)(g ⊗ g)`, `s` symmetric, `Σ|s|(1+|f|)(1+|f'|) < ∞` (the exponential
weight), the tail outside `Y_R × Y_R` (the polynomial weight), and the Hilbert–Schmidt norm of the restriction.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ}

/-- `g = curl*1_{p₀}`, `p₀ = plaqJ 0`. -/
def g0 : Link ℤ → ℝ := curlTest (plaqJ 0)

/-- `g ⊗ g`. -/
def fS : Link ℤ → Link ℤ → ℝ := tens g0 g0

theorem flatHess_eq_fS : flatHess (N := N) (plaqJ 0) = liftM fS := flatHess_eq _

theorem pdist_of_g0 {e : Link ℤ} (h : g0 e ≠ 0) : pdist e.1 0 ≤ 1 := by
  by_contra hc
  have hm : e ∈ Finset.univ.image (plaqJ 0).links := by
    by_contra hn
    exact h (Lib.Torus.curlTest_support _ _ hn)
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hm
  refine hc ((Lib.LatticeSym.pdist_le_iff _ _ 1).2 fun k => ?_)
  fin_cases s <;> fin_cases k <;> simp [Plaq.links, plaqJ, plane12, unit]

theorem summable_g0 : Summable fun e => |g0 e| := by
  refine summable_of_hasFiniteSupport ((Finset.univ.image (plaqJ 0).links).finite_toSet.subset fun e he => ?_)
  simp only [Function.mem_support, ne_eq, abs_eq_zero] at he
  by_contra hn
  exact he (Lib.Torus.curlTest_support _ _ hn)

theorem summable_fS : Summable fun ff : Link ℤ × Link ℤ => |fS ff.1 ff.2| := by
  have h : (fun ff : Link ℤ × Link ℤ => |fS ff.1 ff.2|) = fun ff => |g0 ff.1| * |g0 ff.2| :=
    funext fun ff => by simp only [fS, tens, abs_mul]
  rw [h]
  exact Summable.mul_of_nonneg (f := fun e => |g0 e|) (g := fun e => |g0 e|) summable_g0 summable_g0
    (fun _ => abs_nonneg _) fun _ => abs_nonneg _

theorem isLocalMat_flatHess : M456.Filters.IsLocalMat (N := N) 16 0 (flatHess (plaqJ 0)) := by
  intro x y
  unfold flatHess
  split_ifs
  · refine ⟨?_, fun h => ?_⟩
    · rw [abs_mul]
      have h1 := Lib.Torus.abs_curlTest_le (plaqJ 0) x.1
      have h2 := Lib.Torus.abs_curlTest_le (plaqJ 0) y.1
      nlinarith [abs_nonneg (curlTest (plaqJ 0) x.1), abs_nonneg (curlTest (plaqJ 0) y.1)]
    · have h1 : (pdist x.1.1 0 : ℝ) ≤ 1 := by exact_mod_cast pdist_of_g0 (left_ne_zero_of_mul h)
      have h2 : (pdist y.1.1 0 : ℝ) ≤ 1 := by exact_mod_cast pdist_of_g0 (right_ne_zero_of_mul h)
      constructor <;> linarith
  · exact ⟨by norm_num, fun h => absurd rfl h⟩

/-! ## Reading lifts at one basis index -/

theorem liftM_diag (s : Link ℤ → Link ℤ → ℝ) (α₀ : LieIdx N) (e e' : Link ℤ) :
    liftM (N := N) s (e, α₀) (e', α₀) = s e e' := by
  simp [liftM]

theorem tsum_diag_le (α₀ : LieIdx N) (F : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) → ℝ≥0∞) :
    ∑' ee : Link ℤ × Link ℤ, F ((ee.1, α₀), (ee.2, α₀)) ≤ ∑' xy, F xy :=
  ENNReal.tsum_comp_le_tsum_of_injective (f := fun ee : Link ℤ × Link ℤ => ((ee.1, α₀), (ee.2, α₀)))
    (fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 h.2.1) F

theorem symm_of_lift (α₀ : LieIdx N) {s : Link ℤ → Link ℤ → ℝ} (h : (liftM (N := N) s).IsSymm)
    (e e' : Link ℤ) : s e e' = s e' e := by
  have := h (e, α₀) (e', α₀)
  rwa [liftM_diag, liftM_diag] at this

theorem eq_of_lift (α₀ : LieIdx N) {s t : Link ℤ → Link ℤ → ℝ} (h : liftM (N := N) s = liftM t) : s = t := by
  funext e e'
  have := congrFun (congrFun h (e, α₀)) (e', α₀)
  rwa [liftM_diag, liftM_diag] at this

theorem liftM_sub (s t : Link ℤ → Link ℤ → ℝ) : liftM (N := N) (s - t) = liftM s - liftM t := by
  funext x y
  simp only [liftM, Pi.sub_apply]
  split_ifs <;> simp

variable {K : Kern}

/-- x.filters' identity `𝒦ψ_j(𝒦)𝔣 = 𝔣 - χ_j(𝒦)𝔣`, on scalar matrices. -/
theorem sK_psi (α₀ : LieIdx N) {P Q : ℝ[X]}
    (hid : calK K (polyCalK K P (flatHess (N := N) (plaqJ 0))) =
      flatHess (plaqJ 0) - polyCalK K Q (flatHess (plaqJ 0))) :
    sK K (polyApply P (sK K) fS) = fS - polyApply Q (sK K) fS := by
  rw [flatHess_eq_fS, polyCalK_liftM, calK_liftM, polyCalK_liftM, ← liftM_sub] at hid
  exact eq_of_lift α₀ hid

theorem symm_poly (α₀ : LieIdx N) (hKs : K.IsSymm) (P : ℝ[X]) (e e' : Link ℤ) :
    polyApply P (sK K) fS e e' = polyApply P (sK K) fS e' e := by
  refine symm_of_lift α₀ ?_ e e'
  rw [← polyCalK_liftM, ← flatHess_eq_fS]
  exact isSymm_polyCalK hKs (Lib.Gaussian.flat_symm _) P

theorem summable_wt_of (α₀ : LieIdx N) {ν : ℝ} (hν : 0 < ν) {s : Link ℤ → Link ℤ → ℝ} {B : ℝ}
    (hl1 : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal
        (Real.exp (ν * max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0)) * |liftM s xy.1 xy.2|) ≤ ENNReal.ofReal B) :
    Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * wt ff := by
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top
    (b := ENNReal.ofReal (1 + 8 / ν + 32 / ν ^ 2) * ENNReal.ofReal B) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ?_)).congr fun ff => ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (wt_nonneg ff))
  have hpt : ∀ ff : Link ℤ × Link ℤ, ENNReal.ofReal (|s ff.1 ff.2| * wt ff) ≤
      ENNReal.ofReal (1 + 8 / ν + 32 / ν ^ 2) * ENNReal.ofReal
        (Real.exp (ν * max (pdist ((ff.1, α₀), (ff.2, α₀)).1.1.1 0) (pdist ((ff.1, α₀), (ff.2, α₀)).2.1.1 0)) *
          |liftM (N := N) s ((ff.1, α₀), (ff.2, α₀)).1 ((ff.1, α₀), (ff.2, α₀)).2|) := fun ff => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [liftM_diag]
    have := wt_le_exp hν ff
    have h0 := abs_nonneg (s ff.1 ff.2)
    unfold pmax at this
    calc |s ff.1 ff.2| * wt ff ≤ |s ff.1 ff.2| * ((1 + 8 / ν + 32 / ν ^ 2) *
          Real.exp (ν * max (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0 : ℝ))) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by push_cast; ring
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact (tsum_diag_le α₀ _).trans hl1

theorem tail_of (α₀ : LieIdx N) {R : ℕ} {s : Link ℤ → Link ℤ → ℝ} {B : ℝ}
    (htail : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        (if (R : ℝ) / 2 ≤ max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) then ENNReal.ofReal
          ((1 + (max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) : ℝ)) ^ 12 * |liftM s xy.1 xy.2|) else 0) ≤
        ENNReal.ofReal B) :
    ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal (|s ff.1 ff.2 - restrS R s ff.1 ff.2| * wt ff) ≤
      16 * ENNReal.ofReal B := by
  have hpt : ∀ ff : Link ℤ × Link ℤ, ENNReal.ofReal (|s ff.1 ff.2 - restrS R s ff.1 ff.2| * wt ff) ≤
      16 * (if (R : ℝ) / 2 ≤ max (pdist ((ff.1, α₀), (ff.2, α₀)).1.1.1 0) (pdist ((ff.1, α₀), (ff.2, α₀)).2.1.1 0)
        then ENNReal.ofReal ((1 + (max (pdist ((ff.1, α₀), (ff.2, α₀)).1.1.1 0)
          (pdist ((ff.1, α₀), (ff.2, α₀)).2.1.1 0) : ℝ)) ^ 12 *
          |liftM (N := N) s ((ff.1, α₀), (ff.2, α₀)).1 ((ff.1, α₀), (ff.2, α₀)).2|) else 0) := fun ff => by
    by_cases h0 : s ff.1 ff.2 - restrS R s ff.1 ff.2 = 0
    · rw [h0, abs_zero, zero_mul, ENNReal.ofReal_zero]; exact zero_le
    have hR := restrS_apply_of_not h0
    have hpm : (R : ℝ) / 2 ≤ max (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0 : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) R
      unfold pmax at hR; linarith
    simp only [liftM_diag]
    rw [if_pos (by exact_mod_cast hpm), ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := wt_le_pow ff
    have h2 : |s ff.1 ff.2 - restrS R s ff.1 ff.2| ≤ |s ff.1 ff.2| := by
      unfold restrS; split_ifs <;> simp
    have h3 := wt_nonneg ff
    unfold pmax at h1
    calc |s ff.1 ff.2 - restrS R s ff.1 ff.2| * wt ff ≤ |s ff.1 ff.2| *
          (16 * (1 + max (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0 : ℝ)) ^ 12) :=
          mul_le_mul h2 h1 h3 (abs_nonneg _)
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact (tsum_diag_le α₀ _).trans htail

theorem hsNorm_restrS_le (R : ℕ) (s : Link ℤ → Link ℤ → ℝ) :
    (liftM (N := N) (restrS R s)).hsNorm ≤ (liftM (N := N) s).hsNorm := by
  unfold LMat.hsNorm
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun xy => ?_) (by norm_num)
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simp only [liftM]
  split_ifs
  · rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_restrS_le R s _ _
  · exact le_rfl

end YMFlow.M456.Proofs.QuadApprox
