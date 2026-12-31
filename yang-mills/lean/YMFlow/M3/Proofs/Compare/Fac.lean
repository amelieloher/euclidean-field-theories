module

public import YMFlow.M3.Proofs.Compare.Comm

/-!
# l.compare: the gradient of the cutoff as a factor of the line (Step 4)

`∂_iχ_R` has the size `R⁻¹` (`gI_*`); `kap thL` is the sum over `i` of the composed lines with the weight `(e - x)_i` and the line
`∂_iχ_R ℳ_c` (`kap_thL`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent
open scoped ContDiff

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ}

/-- The derivative `∂_iχ_R`. -/
@[expose] def gI (χ : ℝ → ℝ) (i : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ := dchi χ R x (Pi.single i 1)

theorem gI_contDiff (hχ : IsCutoff χ) (i : Dir) (R : ℝ) : ContDiff ℝ ∞ (gI χ i R) :=
  ((contDiff_chiR hχ R).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem gI_bdd (hχ : IsCutoff χ) : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ i R, 2 ≤ R → ∀ x, |gI χ i R x| ≤ B₀ * R⁻¹ := by
  obtain ⟨L, hL, h⟩ := dchi_bdd hχ
  refine ⟨L, hL, fun i R hR x => ?_⟩
  have h1 := (dchi χ R x).le_opNorm (Pi.single i 1)
  rw [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] at h1
  exact h1.trans (h R (by linarith) x)

theorem gI_bd (hχ : IsCutoff χ) (i : Dir) : ∃ B : ℕ → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ R : ℝ, 2 ≤ R → ∀ q x, enorm4 x ≤ 4 * R →
    ‖iteratedFDeriv ℝ q (gI χ i R) x‖ ≤ B q * R⁻¹ * R ^ (-(q : ℝ)) := by
  choose M hM0 hM using fun q => gs_scaled_bd (gI_contDiff hχ i 1) q
  refine ⟨M, hM0, fun R hR q x hx => ?_⟩
  have hR0 : 0 < R := by linarith
  have e : gI χ i R = R⁻¹ • fun x => gI χ i 1 (R⁻¹ • x) := funext fun y => by
    show dchi χ R y _ = R⁻¹ * dchi χ 1 (R⁻¹ • y) _
    rw [dchi_scale hχ]; rfl
  have hc : ContDiffAt ℝ q (fun x => gI χ i 1 (R⁻¹ • x)) x :=
    (((gI_contDiff hχ i 1).comp (contDiff_const_smul R⁻¹)).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e, iteratedFDeriv_const_smul_apply hc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
  calc _ ≤ R⁻¹ * (M q * R ^ (-(q : ℝ))) := mul_le_mul_of_nonneg_left (hM q R hR0 x hx) (inv_pos.2 hR0).le
    _ = _ := by ring

theorem gI_supp (hχ : IsCutoff χ) {i : Dir} {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (h : gI χ i R x ≠ 0) : R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  constructor
  · by_contra q
    exact h (by unfold gI; rw [dchi_inner hχ hR (not_le.1 q)]; rfl)
  · by_contra q
    exact h (by unfold gI; rw [dchi_outer hχ hR (not_le.1 q)]; rfl)

section Line

variable {X : Lie N} {Mc : ℝ → TKer N (Pt ℤ) JLink} {Fn : FnT N}

/-- The factor of the line. -/
theorem mcL_fac (g : ℝ → (Dir → ℝ) → ℝ) (R : ℝ) (p q : JSlot N) : lin (mcL b X Mc Fn g R) ![p, q] =
    g R ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1) • lin (mcL b X Mc Fn (fun _ _ => 1) R) ![p, q] := by
  set x := (jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1
  have h0 : ∀ o j τ α β, mcF b X Mc Fn g o R j τ α β x = g R x * mcF b X Mc Fn (fun _ _ => 1) o R j τ α β x := fun o j τ α β => by
    rcases o with _ | o
    · rcases τ with τ | τ
      · show g R x * _ = g R x * (1 * _)
        rw [one_mul]
      · exact (mul_zero _).symm
    · exact (mul_zero _).symm
  have e1 : ∀ t : ℝ, mcFr b X Mc Fn g R t p.1 q.1 x = g R x • mcFr b X Mc Fn (fun _ _ => 1) R t p.1 q.1 x := fun t => by
    unfold mcFr
    rw [smul_comm (g R x) (sLen b p.1), Finset.smul_sum (r := g R x)]
    refine congrArg (fun A : LieEnd N => sLen b p.1 • A) (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_comm (g R x)]
    exact congrArg (fun A : LieEnd N => t ^ (j : ℕ) • A) (funext fun α => funext fun β => h0 _ j _ α β)
  refine T3.ext fun n => ?_
  show taylorCoeff n (fun t => (Upsilon X t ((jointSiteSites b).pos p.1) ((jointSiteSites b).pos q.1) * mcFr b X Mc Fn g R t p.1 q.1 x) p.2 q.2) =
    g R x * taylorCoeff n (fun t => (Upsilon X t ((jointSiteSites b).pos p.1) ((jointSiteSites b).pos q.1) *
      mcFr b X Mc Fn (fun _ _ => 1) R t p.1 q.1 x) p.2 q.2)
  rw [← YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  rw [e1, Matrix.mul_smul]; rfl

/-- The weight `(e - x)_i`. -/
@[expose] def thC (b : ℕ) (i : Dir) (e x _y _z : JSite) : ℝ := (jointSiteSites b).pos e i - (jointSiteSites b).pos x i

theorem thC_bdd (i : Dir) (e x y z : JSite) : |thC b i e x y z| ≤ 1 * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)) := by
  have := YMFlow.Lib.Misc.abs_le_enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x) i
  unfold thC
  rw [Pi.sub_apply] at this
  linarith

theorem thL_eq (R : ℝ) (e x y z : JSite) : thL b χ R e x y z =
    ∑ i, thC b i e x y z * gI χ i R ((jointSiteSites b).pos y - (jointSiteSites b).pos z) := by
  unfold thL thC gI
  set v := (jointSiteSites b).pos e - (jointSiteSites b).pos x
  have hv : v = ∑ i, v i • (Pi.single i 1 : Dir → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-- **The linear part of the weight as a factor of the line.** -/
theorem kap_thL (hb : 0 < b) {J₁ J₂ : (Fin 2 → JSlot N) → T3} (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂) {R : ℝ}
    (hk : ∀ i, KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => mcL b X Mc Fn (gI χ i) R) (e z : JSlot N) :
    kap (thL b χ R) J₁ J₂ (mcL b X Mc Fn (fun _ _ => 1) R) e z = ∑ i, kap (thC b i) J₁ J₂ (mcL b X Mc Fn (gI χ i) R) e z := by
  unfold kap
  rw [← Summable.tsum_finsetSum fun i _ => (sm_kap hb h₁ h₂ (hk i) (thC_bdd i) e z).summable]
  refine tsum_congr fun q => ?_
  rw [thL_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mcL_fac (gI χ i) R q.2 z, mul_smul, smul_T3, smul_T3, smul_T3, smul_T3]
  ring

end Line

end YMFlow.M3.Proofs.Compare
