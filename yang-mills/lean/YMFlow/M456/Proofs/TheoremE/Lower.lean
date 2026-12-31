module

public import YMFlow.M456.Proofs.TheoremE.Grad
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor29
import YMFlow.Lib.Misc.Misc14

/-!
# Theorem E: a pointwise lower bound for the gradient of the plaquette variable (13:447-451)

`½ρ(U(p)) ≤ ‖∂ρ(U(p))‖² + Kρ(U(p))³`, with `K` depending only on `N`: near `U(p) = 1` write `U(p) = e^X` and
differentiate along `t ↦ e^{tX}U(p)` at the first link of `p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar YMFlow.Lib.SUChart YMFlow.Lib.Taylor

variable {N : ℕ}

/-- `D(ρ∘exp)(X)[X] ≥ ½|X|²` for small `X`. -/
theorem eventually_fderiv_phiE :
    ∀ᶠ X : Lie N in 𝓝 0, 1 / 2 * ‖X‖ ^ 2 ≤ fderiv ℝ (phiE : Lie N → ℝ) X X := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (phiE : Lie N → ℝ)) :=
    (contDiff_phiE (k := 2)).fderiv_right (by norm_num)
  have hd := ((h1.differentiable (by norm_num)) 0).hasFDerivAt
  have hb := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd)) (c := 1 / 2) (by norm_num)
  filter_upwards [hb] with X hX
  rw [zero_add, fderiv_phiE_zero, sub_zero] at hX
  have h2 : fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) 0 X X = ‖X‖ ^ 2 := by
    have h := iteratedFDeriv_two_apply (𝕜 := ℝ) (phiE : Lie N → ℝ) 0 ![X, X]
    rw [iteratedFDeriv_phiE_two, real_inner_self_eq_norm_sq] at h
    exact h.symm
  have h3 := (fderiv ℝ (phiE : Lie N → ℝ) X - fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) 0 X).le_opNorm X
  have h4 : ‖fderiv ℝ (phiE : Lie N → ℝ) X - fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) 0 X‖ * ‖X‖ ≤
      1 / 2 * ‖X‖ * ‖X‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  rw [show (fderiv ℝ (phiE : Lie N → ℝ) X - fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) 0 X) X =
    fderiv ℝ (phiE : Lie N → ℝ) X X - fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) 0 X X from rfl, h2,
    Real.norm_eq_abs] at h3
  have h5 := (abs_le.1 (h3.trans h4)).1
  nlinarith

/-- Near `1` every `V ∈ SU(N)` is `e^X` with `D(ρ∘exp)(X)[X] ≥ ½|X|²`. -/
theorem exists_log_of_rho_le (hN : 0 < N) : ∃ r : ℝ, 0 < r ∧ ∀ V : SU N, YMFlow.rho V < r →
    ∃ X : Lie N, expSU X = V ∧ 1 / 2 * ‖X‖ ^ 2 ≤ fderiv ℝ (phiE : Lie N → ℝ) X X := by
  have hc : Tendsto (lg N) (𝓝 1) (𝓝 0) := by
    have := (contDiffAt_lg (N := N)).continuousAt.tendsto
    rwa [lg_one] at this
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    ((eventually_expSU_lg (N := N)).and (hc.eventually eventually_fderiv_phiE))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨δ ^ 2 / (2 * N), by positivity, fun V hV => ?_⟩
  have hd : dist (V.1 : Mat N) 1 < δ := by
    rw [dist_eq_norm, show ‖(V.1 : Mat N) - 1‖ = Real.sqrt N * absSU V from
      YMFlow.Lib.SUChart.norm_sub_one_eq hN V]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    have h0 := (YMFlow.rho_mem_Icc V).1
    rw [mul_pow, Real.sq_sqrt hN'.le, absSU, Real.sq_sqrt (by linarith)]
    rw [lt_div_iff₀ (by positivity)] at hV
    linarith
  exact ⟨lg N V.1, (h hd).1 V.2, (h hd).2⟩

/-- The first link of a plaquette differs from its other links. -/
theorem links_ne {L : ℕ+} (hL : 2 ≤ (L : ℕ)) (p : Plaq (Torus L)) (k : Fin 4) (hk : k ≠ 0) :
    p.links k ≠ p.links 0 := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hij' : i ≠ j := ne_of_lt hij
  have hu : ∀ i : Dir, (unit i : Pt (Torus L)) ≠ 0 := fun i h => by
    haveI : Fact (1 < (L : ℕ)) := ⟨by omega⟩
    have := congrFun h i
    simp [unit] at this
  fin_cases k
  · exact absurd rfl hk
  · intro h; exact hij' (congrArg Prod.snd h).symm
  · intro h
    have := congrArg Prod.fst h
    exact hu j (by simpa [Plaq.links] using this)
  · intro h; exact hij' (congrArg Prod.snd h).symm

/-- Left multiplication of the first link by `e^{tX}` multiplies the holonomy by `e^{tX}`. -/
theorem hol_expMul_first {L : ℕ+} (hL : 2 ≤ (L : ℕ)) (p : Plaq (Torus L)) (U : Field (Torus L) (SU N))
    (X : Lie N) (t : ℝ) :
    hol (HS.expMul (t • (Pi.single (p.links 0) X : Link (Torus L) → Lie N)) U) p =
      expSU (t • X) * hol U p := by
  have h0 : HS.expMul (t • (Pi.single (p.links 0) X : Link (Torus L) → Lie N)) U (p.links 0) =
      expSU (t • X) * U (p.links 0) := by simp [HS.expMul]
  have hk : ∀ k : Fin 4, k ≠ 0 →
      HS.expMul (t • (Pi.single (p.links 0) X : Link (Torus L) → Lie N)) U (p.links k) = U (p.links k) :=
    fun k hk => by
      simp [HS.expMul, Pi.single_eq_of_ne (links_ne hL p k hk), YMFlow.Lib.SUChart.expSU_zero']
  have e : ∀ V : Field (Torus L) (SU N), hol V p =
      V (p.links 0) * V (p.links 1) * (V (p.links 2))⁻¹ * (V (p.links 3))⁻¹ := fun V => rfl
  rw [e, e, h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]
  simp only [mul_assoc]

/-- **The lower bound of the gradient**: `½ρ ≤ ‖∂ρ‖² + Kρ³`. -/
theorem exists_grad_lower (hN : 0 < N) : ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ+), 2 ≤ (L : ℕ) →
    ∀ (p : Plaq (Torus L)) (U : Field (Torus L) (SU N)),
      1 / 2 * rhoP p U ≤ HS.vNormSq (HS.grad (rhoP p) U) + K * rhoP p U ^ 3 := by
  obtain ⟨r, hr, h⟩ := exists_log_of_rho_le hN
  refine ⟨1 / (2 * r ^ 2), by positivity, fun L hL p U => ?_⟩
  have h0 : 0 ≤ rhoP p U := (YMFlow.rho_mem_Icc (hol U p)).1
  have hg0 := Lib.Misc.vNormSq_nonneg (HS.grad (rhoP p) U)
  rcases lt_or_ge (rhoP p U) r with hlt | hge
  · obtain ⟨X, hX, hXd⟩ := h (hol U p) hlt
    set B : Link (Torus L) → Lie N := Pi.single (p.links 0) X with hB
    have hs : HS.IsSmooth (rhoP (N := N) p) := isSmooth_rho_hol p
    have hder : HS.vDeriv (rhoP p) U B = fderiv ℝ (phiE : Lie N → ℝ) X X := by
      have e : (fun t : ℝ => rhoP p (HS.expMul (t • B) U)) = fun t : ℝ => phiE (X + t • X) := by
        funext t
        rw [rhoP, hB, hol_expMul_first hL, ← hX, phiE]
        have := expSU_mul_smul X t 1
        rw [one_smul] at this
        rw [this, add_smul, one_smul, add_comm]
      rw [HS.vDeriv, e]
      have h1 : HasDerivAt (fun t : ℝ => X + t • X) X 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add X
      have h2 : HasFDerivAt (phiE : Lie N → ℝ) (fderiv ℝ (phiE : Lie N → ℝ) X) (X + (0 : ℝ) • X) := by
        rw [zero_smul, add_zero]
        exact ((contDiff_phiE (k := 1)).differentiable (by norm_num) X).hasFDerivAt
      exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
    have hBn : HS.vNormSq B = ‖X‖ ^ 2 := by
      rw [HS.vNormSq, Finset.sum_eq_single (p.links 0)]
      · simp [hB]
      · intro e _ he; simp [hB, Pi.single_eq_of_ne he]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hcs : HS.vDeriv (rhoP p) U B ^ 2 ≤ HS.vNormSq (HS.grad (rhoP p) U) * HS.vNormSq B := by
      rw [vDeriv_eq_sum hs, vNormSq_eq, vNormSq_eq]
      have : ∀ c, cmp (HS.grad (rhoP p) U) c = vD (rhoP p) c U := fun c => cmp_grad hs U c
      simp only [this]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq (mul_comm _ _))
    have hrho : rhoP p U ≤ 1 / 2 * ‖X‖ ^ 2 := by
      have h1 := absSU_expSU_le hN X
      rw [hX, absSU] at h1
      have h2 := Real.sqrt_le_iff.1 h1
      unfold rhoP; linarith [h2.2]
    rw [hBn, hder] at hcs
    have h5 : 1 / 4 * ‖X‖ ^ 2 ≤ HS.vNormSq (HS.grad (rhoP p) U) := by
      rcases (sq_nonneg ‖X‖).eq_or_lt with h6 | h6
      · rw [← h6]; simpa using hg0
      · have h7 : (1 / 2 * ‖X‖ ^ 2) ^ 2 ≤ HS.vNormSq (HS.grad (rhoP p) U) * ‖X‖ ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hXd 2).trans hcs
        refine le_of_mul_le_mul_right ?_ h6
        linarith [h7]
    have h8 : 0 ≤ 1 / (2 * r ^ 2) * rhoP p U ^ 3 := by positivity
    linarith
  · have h1 : r ^ 2 ≤ rhoP p U ^ 2 := pow_le_pow_left₀ hr.le hge 2
    have h2 : 1 / 2 * rhoP p U ≤ 1 / (2 * r ^ 2) * rhoP p U ^ 3 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    linarith

end YMFlow.M456.Proofs.TheoremE
