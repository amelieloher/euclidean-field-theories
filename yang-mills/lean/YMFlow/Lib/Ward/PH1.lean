module

public import Mathlib.Data.Matrix.Basis
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Ward.Ward07

/-!
# The families of a fundamental solution determine the unit vector `X` (from l.reduction)

From the proof of l.reduction (M3, `YMFlow.M3.Proofs.Reduction`, files `Core.lean`, `Aff.lean`, `Uniq.lean`),
for l.annulus: by (ii) of `IsFundSol` the coefficients of `𝒢_R` are affine in `log R`
(`mk_aff`), `[t¹]` of `𝒢̇` at the links `(0,0)`, `(0,1)` is `(4π²)⁻¹ad_X` (`gdot_one`), and `su(N)` has trivial
centre (`eq_of_adMat`), so `IsFundSol W0 X G S → IsFundSol W0 X' G S → X = X'` (`adMat_eq_of_fund`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

instance : SMulCommClass ℝ T3 T3 :=
  ⟨fun r a b => T3.ext3 (by show r * (a 0 * b 0) = a 0 * (r * b 0); ring)
    (by show r * (a 0 * b 1 + a 1 * b 0) = a 0 * (r * b 1) + a 1 * (r * b 0); ring)
    (by show r * (a 0 * b 2 + a 1 * b 1 + a 2 * b 0) = a 0 * (r * b 2) + a 1 * (r * b 1) + a 2 * (r * b 0); ring)⟩

end YMFlow.Lib.Ward

section

open Set

namespace YMFlow.Lib.Ward

open YMFlow
open YMFlow.Lib.SUChart (Upsilon_eq ex)
open YMFlow.Lib.Misc (Upsilon_mul_symm kU)
open YMFlow.Lib.Taylor (contDiff_ex_entry)

variable {N : ℕ}

/-- A function with the constant derivative `c` within `[log 2, ∞)` at every point `log R`, `R ≥ 2`, is affine. -/
theorem aff_of_deriv {f : ℝ → ℝ} {c : ℝ}
    (hd : ∀ R : ℝ, 2 ≤ R → HasDerivWithinAt f c (Ici (Real.log 2)) (Real.log R)) {R : ℝ} (hR : 2 ≤ R) :
    f (Real.log R) = f (Real.log 2) + c * Real.log (R / 2) := by
  have hd' : ∀ r, Real.log 2 ≤ r → HasDerivWithinAt (fun r => f r - c * r) 0 (Ici (Real.log 2)) r := by
    intro r hr
    have h2 : 2 ≤ Real.exp r := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 hr
    have hh := hd _ h2
    rw [Real.log_exp] at hh
    have := hh.sub ((hasDerivAt_id r).const_mul c).hasDerivWithinAt
    rw [show c - c * 1 = 0 by ring] at this
    exact this
  have hlR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hc := constant_of_has_deriv_right_zero (f := fun r => f r - c * r) (a := Real.log 2) (b := Real.log R)
    (fun r hr => (hd' r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hd' r hr.1).mono (Ici_subset_Ici.mpr hr.1)) (Real.log R) ⟨hlR, le_rfl⟩
  rw [Real.log_div (by linarith) (by norm_num)]
  linarith

theorem contDiff_Ups (X : Lie N) (x y : Dir → ℝ) (α γ : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => Upsilon X t x y α γ) := by
  have e : (fun t => Upsilon X t x y α γ) = fun t => ex (adMat X) (kU x y * t) α γ := funext fun t => by
    rw [Upsilon_eq]
  rw [e]
  exact contDiff_ex_entry _ _ _ _

theorem contDiff_frame {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S)
    (s' : S') (γ β : LieIdx N) {n : WithTop ℕ∞} : ContDiff ℝ n (fun t => F.frame X dS dS' t s s' γ β) := by
  have e : (fun t => F.frame X dS dS' t s s' γ β) =
      fun t => ∑ δ, Upsilon X t (dS'.pos s') (dS.pos s) γ δ * F.eval t s s' δ β := funext fun t => Matrix.mul_apply
  rw [e]
  exact ContDiff.sum fun δ _ => (contDiff_Ups X _ _ γ δ).mul (contDiff_eval F s s' δ β)

/-- The coefficients of a kernel from its values in transport frames. -/
theorem mk_eq_frame {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S)
    (s' : S') (α β : LieIdx N) :
    T3.mk (fun n => F n s s' α β) = ∑ γ, tT (fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) *
      tT (fun t => F.frame X dS dS' t s s' γ β) := by
  rw [← tT_eval]
  have e : (fun t => F.eval t s s' α β) =
      fun t => ∑ γ, Upsilon X t (dS.pos s) (dS'.pos s') α γ * F.frame X dS dS' t s s' γ β := by
    funext t
    rw [← Matrix.mul_apply, TKer.frame, ← Matrix.mul_assoc, Upsilon_mul_symm, Matrix.one_mul]
  rw [e, tT_sum _ _ fun γ => ((contDiff_Ups X _ _ α γ).mul (contDiff_frame X dS dS' F s s' γ β)).contDiffAt]
  exact Finset.sum_congr rfl fun γ _ =>
    tT_mul (contDiff_Ups X _ _ α γ).contDiffAt (contDiff_frame X dS dS' F s s' γ β).contDiffAt

/-- The coefficients of a kernel given by its values in transport frames. -/
theorem mk_ofFrame {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Fr : ℝ → S → S' → LieEnd N)
    (hFr : ∀ s s' γ β, ContDiffAt ℝ 2 (fun t => Fr t s s' γ β) 0) (s : S) (s' : S') (α β : LieIdx N) :
    T3.mk (fun n => TKer.ofFrame X dS dS' Fr n s s' α β) = ∑ γ, tT (fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) *
      tT (fun t => Fr t s s' γ β) := by
  have e : T3.mk (fun n => TKer.ofFrame X dS dS' Fr n s s' α β) =
      tT (fun t => ∑ γ, Upsilon X t (dS.pos s) (dS'.pos s') α γ * Fr t s s' γ β) := by
    refine T3.ext fun n => ?_
    rw [T3.mk_apply, tT_apply]
    simp only [TKer.ofFrame, Matrix.mul_apply]
  rw [e, tT_sum _ _ fun γ => ((contDiff_Ups X _ _ α γ).contDiffAt.mul (hFr s s' γ β))]
  exact Finset.sum_congr rfl fun γ _ => tT_mul (contDiff_Ups X _ _ α γ).contDiffAt (hFr s s' γ β)

/-- **Affine in `log R`, entry by entry.** If the coefficients in transport frames of a family have the constant
derivatives `Fr` in `log R`, the coefficients are those at `R = 2` plus `log(R/2)` times those of `ofFrame Fr`. -/
theorem mk_aff {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : ℝ → TKer N S S')
    (Fr : ℝ → S → S' → LieEnd N) (hFr : ∀ s s' γ β, ContDiffAt ℝ 2 (fun t => Fr t s s' γ β) 0)
    (hd : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, HasDerivWithinAt (fun r => taylorCoeff j fun t =>
        (F (Real.exp r)).frame X dS dS' t s s' α β) (taylorCoeff j fun t => Fr t s s' α β) (Ici (Real.log 2))
      (Real.log R))
    {R : ℝ} (hR : 2 ≤ R) (s : S) (s' : S') (α β : LieIdx N) :
    T3.mk (fun n => F R n s s' α β) = T3.mk (fun n => F 2 n s s' α β) +
      Real.log (R / 2) • T3.mk (fun n => TKer.ofFrame X dS dS' Fr n s s' α β) := by
  have hf : ∀ γ, tT (fun t => (F R).frame X dS dS' t s s' γ β) =
      tT (fun t => (F 2).frame X dS dS' t s s' γ β) + Real.log (R / 2) • tT (fun t => Fr t s s' γ β) := fun γ => by
    refine T3.ext fun j => ?_
    have h := aff_of_deriv (fun R' hR' => hd R' hR' j s s' γ β) hR
    rw [Real.exp_log (by linarith), Real.exp_log (by norm_num)] at h
    show tT _ j = tT _ j + Real.log (R / 2) * tT _ j
    rw [tT_apply, tT_apply, tT_apply, h]
    ring
  rw [mk_eq_frame X dS dS' (F R), mk_eq_frame X dS dS' (F 2), mk_ofFrame X dS dS' Fr hFr, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hf γ, mul_add, mul_smul_comm]

end YMFlow.Lib.Ward

end

namespace YMFlow.Lib.Ward

open YMFlow Matrix
open YMFlow.M3 (GdotKer)
open YMFlow.Lib.SUChart (br comm_mem lie_ext matAct_adMat skewL_of_mem)
open YMFlow.Lib.Misc (taylorCoeff_mul)
open YMFlow.Lib.Taylor (taylorCoeff_pow_mul taylorCoeff_sum_Output)
open YMFlow.Lib.Torus (taylorCoeff_fun_add)

variable {N : ℕ}

theorem comm_of_adMat {X X' : Lie N} (h : adMat X = adMat X') (Z : Lie N) :
    (X.mat - X'.mat) * Z.mat = Z.mat * (X.mat - X'.mat) := by
  have e := congrArg Lie.mat (show br X Z = br X' Z by rw [← matAct_adMat, ← matAct_adMat, h])
  simp only [br, skewL_of_mem (comm_mem _ _)] at e
  rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact e

theorem single_mem_A {i j : Fin N} (hij : i ≠ j) :
    single i j (1 : ℂ) - single j i 1 ∈ lieSub N := by
  refine ⟨?_, ?_⟩
  · rw [star_sub, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, conjTranspose_single,
      conjTranspose_single, star_one, neg_sub]
  · rw [trace_sub, trace_single_eq_of_ne _ _ _ hij, trace_single_eq_of_ne _ _ _ hij.symm, sub_zero]

theorem single_mem_B {i j : Fin N} (hij : i ≠ j) :
    Complex.I • (single i j (1 : ℂ) + single j i 1) ∈ lieSub N := by
  refine ⟨?_, ?_⟩
  · rw [star_smul, star_add, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, conjTranspose_single,
      conjTranspose_single, star_one, Complex.star_def, Complex.conj_I, neg_smul, add_comm]
  · rw [trace_smul, trace_add, trace_single_eq_of_ne _ _ _ hij, trace_single_eq_of_ne _ _ _ hij.symm, add_zero,
      smul_zero]

/-- **`su(N)` has trivial centre**: `ad_X` determines `X`. -/
theorem eq_of_adMat {X X' : Lie N} (h : adMat X = adMat X') : X = X' := by
  set W := X.mat - X'.mat with hW
  have hc : ∀ Z : Lie N, W * Z.mat = Z.mat * W := comm_of_adMat h
  have hs : Pairwise fun i j => Commute (single i j (1 : ℂ)) W := fun i j hij => by
    have hA := hc ⟨_, single_mem_A hij⟩
    have hB := hc ⟨_, single_mem_B hij⟩
    change W * (single i j 1 - single j i 1) = (single i j 1 - single j i 1) * W at hA
    change W * (Complex.I • (single i j 1 + single j i 1)) = (Complex.I • (single i j 1 + single j i 1)) * W at hB
    have hQ : W * (single i j 1 + single j i 1) = (single i j 1 + single j i 1) * W := by
      rw [mul_smul_comm, smul_mul_assoc] at hB
      exact smul_right_injective _ Complex.I_ne_zero hB
    have e : single i j (1 : ℂ) = (1 / 2 : ℂ) • ((single i j 1 - single j i 1) + (single i j 1 + single j i 1)) := by
      rw [sub_add_add_cancel, ← two_smul ℂ, smul_smul]
      norm_num
    show single i j 1 * W = W * single i j 1
    rw [e, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ← hA, ← hQ]
  obtain ⟨c, hcW⟩ := mem_range_scalar_of_commute_single hs
  have t1 : X.mat.trace = 0 := X.2.2
  have t2 : X'.mat.trace = 0 := X'.2.2
  have ht : W.trace = 0 := by rw [hW, trace_sub, t1, t2, sub_zero]
  rw [← hcW] at ht
  simp only [Matrix.trace, Matrix.scalar_apply, Matrix.diag_diagonal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  have hW0 : W = 0 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact Subsingleton.elim _ _
    · have : c = 0 := by
        rcases mul_eq_zero.mp ht with h0 | h0
        · exact absurd (by exact_mod_cast h0) hN.ne'
        · exact h0
      rw [← hcW, this, map_zero]
  exact lie_ext (sub_eq_zero.mp hW0)

/-- The entries of `𝒢̇` are polynomials of degree two in `t` without constant term. -/
theorem gdot_entry (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) (γ β : LieIdx N) :
    Gdot X t i j x γ β = t ^ 1 * ((1 / (4 * Real.pi ^ 2)) * (OmegaM i j * adMat X γ β)) +
      t ^ 2 * ((1 / (4 * Real.pi ^ 2)) * (((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j) *
        (adMat X * adMat X) γ β)) := by
  simp only [Gdot, zfrak, smul_mul_smul, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem contDiff_gdot (X : Lie N) (i j : Dir) (x : Dir → ℝ) (γ β : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => Gdot X t i j x γ β) := by
  simp only [gdot_entry]
  fun_prop

theorem tc0 (f : ℝ → ℝ) : taylorCoeff 0 f = f 0 := by simp [taylorCoeff]

/-- `𝒢_R = 𝒢_2 + log(R/2)𝒢̇` at `R = 4`. -/
theorem gdot_aff {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) (e e' : Link ℤ) (α β : LieIdx N) :
    T3.mk (fun n => G 4 n e e' α β) = T3.mk (fun n => G 2 n e e' α β) +
      Real.log 2 • T3.mk (fun n => GdotKer X n e e' α β) := by
  have := mk_aff X linkSites linkSites G (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e'))
    (fun _ _ _ _ => (contDiff_gdot _ _ _ _ _ _).contDiffAt) (fun R hR j s s' α β => (h.2.2 R hR j).1 s s' α β)
    (by norm_num : (2 : ℝ) ≤ 4) e e' α β
  rw [show (4 : ℝ) / 2 = 2 by norm_num] at this
  exact this

/-- `[t¹]𝒢̇` at the links `(0,0)`, `(0,1)` is `(4π²)⁻¹ad_X`. -/
theorem gdot_one (X : Lie N) (α β : LieIdx N) :
    GdotKer X 1 ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (1 : Dir)) α β = 1 / (4 * Real.pi ^ 2) * adMat X α β := by
  have u0 : ∀ x y : Dir → ℝ, Upsilon X 0 x y = 1 := fun x y => by
    simp [Upsilon, zfrak]
  have g0 : ∀ (x : Dir → ℝ) γ, Gdot X 0 0 1 x γ β = 0 := fun x γ => by rw [gdot_entry]; simp
  have e1 : ∀ (x : Dir → ℝ) γ, taylorCoeff 1 (fun t => Gdot X t 0 1 x γ β) = 1 / (4 * Real.pi ^ 2) * adMat X γ β :=
    fun x γ => by
      simp only [gdot_entry]
      rw [taylorCoeff_fun_add (by fun_prop) (by fun_prop), taylorCoeff_pow_mul, taylorCoeff_pow_mul]
      simp [OmegaM]
  simp only [GdotKer, TKer.ofFrame, Matrix.mul_apply]
  rw [show ((1 : Fin 3) : ℕ) = 1 from rfl]
  rw [taylorCoeff_sum_Output Finset.univ (fun γ t => Upsilon X t (linkSites.pos ((0 : Pt ℤ), (0 : Dir)))
    (linkSites.pos ((0 : Pt ℤ), (1 : Dir))) α γ * Gdot X t 0 1 (midpt ((0 : Pt ℤ), (0 : Dir)) -
    midpt ((0 : Pt ℤ), (1 : Dir))) γ β) _ (fun γ _ => ((contDiff_Ups X _ _ α γ).mul (contDiff_gdot X _ _ _ γ β)).contDiffAt)]
  simp only [taylorCoeff_mul (contDiff_Ups X _ _ α _).contDiffAt (contDiff_gdot X _ _ _ _ β).contDiffAt,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, tc0, u0, g0, e1, mul_zero, add_zero]
  simp [Matrix.one_apply]

/-- **The families determine `ad_X`.** -/
theorem adMat_eq_of_fund {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X X' : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S)
    (h' : IsFundSol W0 X' G S) : X = X' := by
  refine eq_of_adMat (Matrix.ext fun α β => ?_)
  have e := (gdot_aff h ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (1 : Dir)) α β).symm.trans
    (gdot_aff h' ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (1 : Dir)) α β)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e1 := congrArg (fun x : T3 => x 1) (smul_right_injective T3 l2 (add_left_cancel e))
  simp only [T3.mk_apply, gdot_one] at e1
  have hp : (1 / (4 * Real.pi ^ 2) : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hp e1

end YMFlow.Lib.Ward
