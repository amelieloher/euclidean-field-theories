module

public import YMFlow.M2.Proofs.FormalZ.WMom
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series03

/-!
# x.formalz, helper (`PartWick`): the mean `J_{m'}B` and the guard `GaussPolyAbsConv`

For `B` of polynomial growth the sums `J B(e) = Σ_f J(e,f) B_f` converge absolutely and `‖JB(e)‖ ≤ C(1+|e|)^q`
(`J` decays exponentially). With the moment bound of `WMom` and `‖P‖_ν < ∞` the integrals of the absolute values of
the terms of `E[P(JB + Z)]` are summable over the links.

`pow_mul_exp_le`, `exp_poly_le`, `summable_wnorm`, `tupleRadius_ge` are copied from the proof of M1 ManySteps
(`YMFlow.M1.ManySteps`, files `Sums`, `Expect`; not imported).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The pointwise bound of `|J(e,f)| ‖B_f‖`. -/
theorem jb_le {b : ℕ} (hb : b ≠ 0) {J : Kern} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hJ : ∀ e f, |J e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ b f.1)))) {B : Field ℤ (Lie N)} {CB : ℝ}
    {q : ℕ} (hCB : 0 ≤ CB) (hB : ∀ e, ‖B e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) (e f : Link ℤ) :
    |J e f| * ‖B f‖ ≤ C * CB * (q.factorial / (c / 2) ^ q * Real.exp (c / 2)) * (1 + (pdist e.1 0 : ℝ)) ^ q *
      Real.exp (-(c / 2 * pdist e.1 (coarseZ b f.1))) := by
  set r : ℝ := (pdist e.1 (coarseZ b f.1) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hf : (pdist f.1 0 : ℝ) ≤ pdist e.1 0 + r := by
    have h1 := Lib.Majorant.pdist_coarseZ_ge hb f.1
    have h2 := Lib.LatticeSym.pdist_triangle (coarseZ b f.1) e.1 0
    rw [Lib.LatticeSym.pdist_comm' (coarseZ b f.1) e.1] at h2
    have : pdist f.1 0 ≤ pdist e.1 0 + pdist e.1 (coarseZ b f.1) := by omega
    show (pdist f.1 0 : ℝ) ≤ pdist e.1 0 + (pdist e.1 (coarseZ b f.1) : ℝ)
    exact_mod_cast this
  have hBf : ‖B f‖ ≤ CB * ((1 + (pdist e.1 0 : ℝ)) ^ q * (1 + r) ^ q) := by
    refine (hB f).trans (mul_le_mul_of_nonneg_left ?_ hCB)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (pdist e.1 0)) hr]) q
  have hexp := Lib.Series.pow_mul_exp_le q (c / 2) (by positivity) r hr
  have hsplit : Real.exp (-(c * r)) = Real.exp (-(c / 2 * r)) * Real.exp (-(c / 2 * r)) := by
    rw [← Real.exp_add]; ring_nf
  calc |J e f| * ‖B f‖ ≤ (C * Real.exp (-(c * r))) * (CB * ((1 + (pdist e.1 0 : ℝ)) ^ q * (1 + r) ^ q)) :=
        mul_le_mul (hJ e f) hBf (norm_nonneg _) (by positivity)
    _ = C * CB * ((1 + r) ^ q * Real.exp (-(c / 2 * r))) * (1 + (pdist e.1 0 : ℝ)) ^ q *
          Real.exp (-(c / 2 * r)) := by rw [hsplit]; ring
    _ ≤ _ := by gcongr

/-- **The mean `J B`**: absolute convergence and polynomial growth. -/
theorem jb_bound {b : ℕ} (hb : b ≠ 0) {J : Kern} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hJ : ∀ e f, |J e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ b f.1)))) {B : Field ℤ (Lie N)} {CB : ℝ}
    {q : ℕ} (hCB : 0 ≤ CB) (hB : ∀ e, ‖B e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ e, Summable (fun f => |J e f| * ‖B f‖) ∧
      ∑' f, |J e f| * ‖B f‖ ≤ Cμ * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  set K := C * CB * (q.factorial / (c / 2) ^ q * Real.exp (c / 2))
  have hK : 0 ≤ K := by positivity
  have hS0 : 0 ≤ Lib.Misc.Sp (c / 2) := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * (4 * Lib.Misc.Sp (c / 2)), by positivity, fun e => ?_⟩
  have hinj : Injective fun f : Link ℤ => ((coarseZ b f.1, f.2) : Link ℤ) := by
    intro f f' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Lib.Misc.coarseZ_injective hb h.1) h.2
  have hE : ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(c / 2 * pdist e.1 (coarseZ b f.1)))) ≤
      4 * ENNReal.ofReal (Lib.Misc.Sp (c / 2)) :=
    (ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun e' : Link ℤ => ENNReal.ofReal (Real.exp (-(c / 2 * pdist e.1 e'.1))))).trans
      (le_of_eq (Lib.Series.tsum_ofReal_exp_link (by linarith) e.1))
  obtain ⟨A, hAeq⟩ : ∃ A : ℝ, A = K * (1 + (pdist e.1 0 : ℝ)) ^ q := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAeq]; positivity
  have hU : ∀ f, ‖|J e f| * ‖B f‖‖ₑ ≤ ENNReal.ofReal A *
      ENNReal.ofReal (Real.exp (-(c / 2 * pdist e.1 (coarseZ b f.1)))) := by
    intro f
    rw [← ENNReal.ofReal_mul hA, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((jb_le hb hc hC hJ hCB hB e f).trans (le_of_eq (by rw [hAeq])))
  have hT : ∑' f : Link ℤ, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c / 2 * pdist e.1 (coarseZ b f.1)))) ≤
      ENNReal.ofReal (A * (4 * Lib.Misc.Sp (c / 2))) := by
    rw [ENNReal.tsum_mul_left]
    calc _ ≤ ENNReal.ofReal A * (4 * ENNReal.ofReal (Lib.Misc.Sp (c / 2))) := mul_le_mul_right hE _
      _ = _ := by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hsum := Lib.Majorant.summable_abs_of_enorm _ _ hU (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT)
  have hsum' : Summable fun f => |J e f| * ‖B f‖ := hsum.congr fun f => abs_of_nonneg (by positivity)
  refine ⟨hsum', ?_⟩
  have h1 : ENNReal.ofReal (∑' f, |J e f| * ‖B f‖) ≤ ENNReal.ofReal (A * (4 * Lib.Misc.Sp (c / 2))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun f => by positivity) hsum']
    refine le_trans (ENNReal.tsum_le_tsum fun f => ?_) hT
    have := hU f
    rwa [← ofReal_norm, Real.norm_of_nonneg (by positivity)] at this
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  exact h2.trans (le_of_eq (by rw [hAeq]; ring))

theorem act_summable {J : Kern} {B : Field ℤ (Lie N)} {e : Link ℤ} (h : Summable fun f => |J e f| * ‖B f‖) :
    Summable fun f => J e f • B f :=
  Summable.of_norm_bounded h fun f => by rw [norm_smul, Real.norm_eq_abs]

theorem norm_act_le {J : Kern} {B : Field ℤ (Lie N)} {e : Link ℤ} (h : Summable fun f => |J e f| * ‖B f‖) :
    ‖J.act B e‖ ≤ ∑' f, |J e f| * ‖B f‖ := by
  unfold Kern.act
  refine (norm_tsum_le_tsum_norm (act_summable h).norm).trans (le_of_eq ?_)
  exact tsum_congr fun f => by rw [norm_smul, Real.norm_eq_abs]

end YMFlow.M2.Proofs.FormalZ

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem momC_nonneg (N l : ℕ) {σ : ℝ} : 0 ≤ momC N l σ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem poly_rad_le {Cμ ν : ℝ} (hCμ : 0 ≤ Cμ) (hν : 0 < ν) (q l : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + Cμ * (1 + r) ^ q) ^ l ≤
      (1 + Cμ) ^ l * ((q * l).factorial / ν ^ (q * l) * Real.exp ν) * Real.exp (ν * r) := by
  have h1 : 1 ≤ (1 + r) ^ q := one_le_pow₀ (by linarith)
  have h2 : 1 + Cμ * (1 + r) ^ q ≤ (1 + Cμ) * (1 + r) ^ q := by nlinarith
  calc (1 + Cμ * (1 + r) ^ q) ^ l ≤ ((1 + Cμ) * (1 + r) ^ q) ^ l := pow_le_pow_left₀ (by positivity) h2 l
    _ = (1 + Cμ) ^ l * (1 + r) ^ (q * l) := by rw [mul_pow, ← pow_mul]
    _ ≤ (1 + Cμ) ^ l * (((q * l).factorial / ν ^ (q * l) * Real.exp ν) * Real.exp (ν * r)) :=
        mul_le_mul_of_nonneg_left (Lib.Series.exp_poly_le hν r hr) (by positivity)
    _ = _ := by ring

/-- **The guard `GaussPolyAbsConv`** for a mean of polynomial growth and a covariance with bounded diagonal. -/
theorem absConv (Γ : Kern) (hPSD : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMatGen (N := N) (scalarCov Γ) es).PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ e, Γ e e ≤ σ) (μ : Field ℤ (Lie N)) {Cμ : ℝ} {q : ℕ} (hCμ : 0 ≤ Cμ)
    (hμ : ∀ e, ‖μ e‖ ≤ Cμ * (1 + (pdist e.1 0 : ℝ)) ^ q) {d : ℕ} (P : Poly N d) {ν : ℝ} (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) : GaussPolyAbsConv P μ (scalarCov Γ) := by
  intro l _
  have hR : ∀ (es : Fin l → Link ℤ) i, ‖μ (es i)‖ ≤ Cμ * (1 + (tupleRadius es : ℝ)) ^ q := fun es i =>
    (hμ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by gcongr; exact_mod_cast Lib.Laplace.tupleRadius_ge es i) q) hCμ)
  have hB := fun es : Fin l → Link ℤ => gterm_bound Γ es (hPSD l es) hσ0 hσ μ (by positivity) (hR es) (P.coef l es)
  refine ⟨fun es => ⟨hPSD l es, (hB es).1⟩, ?_⟩
  refine Summable.of_nonneg_of_le (fun es => integral_nonneg fun _ => abs_nonneg _) (fun es => (hB es).2.trans ?_)
    ((Lib.Series.summable_wnorm hP l).mul_left (momC N l σ * ((1 + Cμ) ^ l * ((q * l).factorial / ν ^ (q * l) * Real.exp ν))))
  have h := poly_rad_le hCμ hν q l (r := (tupleRadius es : ℝ)) (Nat.cast_nonneg _)
  have hm := momC_nonneg N l (σ := σ)
  calc ‖P.coef l es‖ * (1 + Cμ * (1 + (tupleRadius es : ℝ)) ^ q) ^ l * momC N l σ
      ≤ ‖P.coef l es‖ * ((1 + Cμ) ^ l * ((q * l).factorial / ν ^ (q * l) * Real.exp ν) *
          Real.exp (ν * tupleRadius es)) * momC N l σ := by gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.FormalZ
