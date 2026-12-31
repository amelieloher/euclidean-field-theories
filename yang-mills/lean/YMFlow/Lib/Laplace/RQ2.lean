module

public import YMFlow.Lib.Laplace.RQ1
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Bounds
public import YMFlow.Lib.Laplace.Laplace02

/-!
# The rescaled Laplace integral `M(B, s)`

For a phase `φ(y, B)` with critical points `c(B)`, a cutoff `χ` supported in the ball of radius `ρ` and an
amplitude `A(y, B, s)`, the integrand `χ(sz) A(c(B) + sz, B, s) e^{-Ψ(B,s,z)}` (with `Ψ = hadQ φ c`) has all
its derivatives in `(B, s)` dominated by `C (1+|z|)^m e^{-λ|z|²/2}`, where `λ` bounds `D²φ` from below on the
balls `|y - c(B)| ≤ ρ`. Hence `M(B, s) = ∫ χ(sz) A(c(B)+sz, B, s) e^{-Ψ} dz` is `C^∞` in `(B, s)`.

Taken from `YMFlow.M3.Proofs.Reproduction.LapM`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.Lib.Laplace

open YMFlow.Lib.Taylor (ParamHyp contDiffOn_integral)

section Generic

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_iteratedFDeriv_expNeg (i : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ i (fun u : ℝ => Real.exp (-1 * u)) u‖ = Real.exp (-u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  simp [Real.abs_exp]

/-- The derivatives of `e^{-ψ}`. -/
theorem norm_iteratedFDeriv_expNeg_comp_le {ψ : X → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (x : X) {k : ℕ} {D : ℝ} (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i ψ x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun x => Real.exp (-ψ x)) x‖ ≤ k.factorial * Real.exp (-ψ x) * D ^ k := by
  have h : (fun x => Real.exp (-ψ x)) = (fun u : ℝ => Real.exp (-1 * u)) ∘ ψ := by
    funext x; simp only [Function.comp, neg_one_mul]
  rw [h]
  exact norm_iteratedFDeriv_comp_le ((contDiff_const.mul contDiff_id).exp) hψ
    (by exact_mod_cast le_top) x (fun i _ => (norm_iteratedFDeriv_expNeg i (ψ x)).le) hD

/-- The derivatives of `G(j(x) + L(x))` with `L` linear. -/
theorem norm_iteratedFDeriv_comp_affine_le {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Y → Z} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) {j : X → Y}
    (hj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) j) (L : X →L[ℝ] Y) (x : X) {k : ℕ} {CG Cj : ℝ}
    (hCG : ∀ i ≤ k, ‖iteratedFDeriv ℝ i G (j x + L x)‖ ≤ CG)
    (hCj : ∀ i ≤ k, ‖iteratedFDeriv ℝ i j x‖ ≤ Cj) :
    ‖iteratedFDeriv ℝ k (fun x => G (j x + L x)) x‖ ≤ k.factorial * CG * (max 1 Cj + ‖L‖) ^ k := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => j x + L x) := hj.add L.contDiff
  refine norm_iteratedFDeriv_comp_le hG hf (by exact_mod_cast le_top) x hCG fun i hi hik => ?_
  have hjL : ContDiffAt ℝ i j x := hj.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [fun_iteratedFDeriv_add_apply hjL (L.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))]
  calc _ ≤ ‖iteratedFDeriv ℝ i j x‖ + ‖iteratedFDeriv ℝ i L x‖ := norm_add_le _ _
    _ ≤ max 1 Cj + ‖L‖ :=
        add_le_add ((hCj i hik).trans (le_max_right _ _)) (norm_iteratedFDeriv_clm_le L hi x)
    _ ≤ (max 1 Cj + ‖L‖) ^ i :=
        le_self_pow₀ (by linarith [le_max_left 1 Cj, norm_nonneg L]) (by omega)

/-- Constants for all orders up to `k` from constants for each order. -/
theorem exists_const_upto {Q : ℕ → ℝ → Prop} (hmono : ∀ i C C', C ≤ C' → Q i C → Q i C')
    (h : ∀ i, ∃ C, 0 ≤ C ∧ Q i C) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i ≤ k, Q i C := by
  choose Cf hCf0 hCf using h
  refine ⟨∑ i ∈ Finset.range (k + 1), Cf i, Finset.sum_nonneg fun i _ => hCf0 i, fun i hi => ?_⟩
  exact hmono i _ _ (Finset.single_le_sum (fun j _ => hCf0 j) (Finset.mem_range.2 (by omega))) (hCf i)

theorem one_le_max_mul_pow {M t : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t) {i k : ℕ} (hik : i ≤ k) :
    (M + t) ^ i ≤ M ^ k * (1 + t) ^ k := by
  have h1 : M + t ≤ M * (1 + t) := by nlinarith
  have h2 : 1 ≤ M * (1 + t) := by nlinarith
  calc (M + t) ^ i ≤ (M * (1 + t)) ^ i := pow_le_pow_left₀ (by linarith) h1 i
    _ ≤ (M * (1 + t)) ^ k := pow_le_pow_right₀ h2 hik
    _ = M ^ k * (1 + t) ^ k := mul_pow _ _ _

end Generic

/-! ## The integrand -/

section Integrand

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The amplitude `χ(sz) A(c(B) + sz, B, s)`. -/
def lapAmp (c : P → E) (χ : E → ℝ) (A : E × P × ℝ → ℝ) (z : E) (q : P × ℝ) : ℝ :=
  χ (q.2 • z) * A (c q.1 + q.2 • z, q)

/-- The Gaussian factor `e^{-Ψ(B,s,z)}`. -/
def lapGau (φ : E × P → ℝ) (c : P → E) (z : E) (q : P × ℝ) : ℝ :=
  Real.exp (-hadQ φ c (q.1, q.2, z))

/-- The integrand of `M`. -/
def lapF (φ : E × P → ℝ) (c : P → E) (χ : E → ℝ) (A : E × P × ℝ → ℝ) (z : E) (q : P × ℝ) : ℝ :=
  lapAmp c χ A z q * lapGau φ c z q

/-- The linear part `(B, s) ↦ (sz, sz, 0)` of the inner map of the amplitude. -/
def ampClm (z : E) : P × ℝ →L[ℝ] E × E × P × ℝ :=
  ((ContinuousLinearMap.snd ℝ P ℝ).smulRight z).prod
    (((ContinuousLinearMap.snd ℝ P ℝ).smulRight z).prod 0)

theorem norm_ampClm_le (z : E) : ‖(ampClm z : P × ℝ →L[ℝ] E × E × P × ℝ)‖ ≤ ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
  have h1 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  have h2 : ‖p.2 • z‖ ≤ ‖z‖ * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]; gcongr
  simp only [ampClm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_apply, Prod.norm_mk, norm_zero]
  exact max_le h2 (max_le h2 (by positivity))

theorem lapAmp_eq (c : P → E) (χ : E → ℝ) (A : E × P × ℝ → ℝ) (z : E) :
    lapAmp c χ A z = fun q => (fun w : E × E × P × ℝ => χ w.1 * A w.2)
      ((fun q : P × ℝ => ((0 : E), c q.1, q)) q + ampClm z q) := by
  funext q
  simp only [lapAmp, ampClm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_apply, Prod.mk_add_mk, zero_add, add_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
  {φ : E × P → ℝ} {c : P → E} {χ : E → ℝ} {A : E × P × ℝ → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
theorem exists_norm_c_le (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) {KB : Set P} (hKB : IsCompact KB) :
    ∃ R, 0 ≤ R ∧ ∀ B ∈ KB, ‖c B‖ ≤ R := by
  obtain ⟨R, hR⟩ := hKB.exists_bound_of_continuousOn hc.continuous.continuousOn
  exact ⟨max R 0, le_max_right _ _, fun B hB => (hR B hB).trans (le_max_left _ _)⟩

omit [FiniteDimensional ℝ P] in
/-- Derivative bounds of the amplitude. -/
theorem lapAmp_bound (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    {KB : Set P} (hKB : IsCompact KB) (ρ : ℝ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ k, ∀ B ∈ KB, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : E, ‖s • z‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (lapAmp c χ A z) (B, s)‖ ≤ C * (1 + ‖z‖) ^ k := by
  obtain ⟨R, -, hR⟩ := exists_norm_c_le hc hKB
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : E × E × P × ℝ => χ w.1 * A w.2) :=
    (hχ.comp contDiff_fst).mul (hA.comp contDiff_snd)
  have hj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : P × ℝ => ((0 : E), c q.1, q)) :=
    contDiff_const.prodMk ((hc.comp contDiff_fst).prodMk contDiff_id)
  have hS : IsCompact (Metric.closedBall (0 : E) ρ ×ˢ (Metric.closedBall (0 : E) (R + ρ) ×ˢ
      (KB ×ˢ Icc (-1 : ℝ) 1))) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (hKB.prod isCompact_Icc))
  obtain ⟨CG, hCG0, hCG⟩ := bound_upto hG hS k
  obtain ⟨Cj, -, hCj⟩ := bound_upto hj (hKB.prod isCompact_Icc) k
  have hM : 1 ≤ max 1 Cj := le_max_left _ _
  refine ⟨k.factorial * CG * max 1 Cj ^ k, by positivity, fun i hik B hB s hs z hsz => ?_⟩
  have hmem : (fun q : P × ℝ => ((0 : E), c q.1, q)) (B, s) + ampClm z (B, s) ∈
      Metric.closedBall (0 : E) ρ ×ˢ (Metric.closedBall (0 : E) (R + ρ) ×ˢ (KB ×ˢ Icc (-1 : ℝ) 1)) := by
    simp only [ampClm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', zero_apply, Prod.mk_add_mk, zero_add, add_zero, mem_prod,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨hsz, (norm_add_le _ _).trans (add_le_add (hR B hB) hsz), hB, hs⟩
  rw [lapAmp_eq]
  have h := norm_iteratedFDeriv_comp_affine_le hG hj (ampClm z) (B, s) (k := i)
    (fun i' hi' => hCG i' (hi'.trans hik) _ hmem)
    (fun i' hi' => hCj i' (hi'.trans hik) _ (mk_mem_prod hB hs))
  refine h.trans ?_
  have h1 : (max 1 Cj + ‖(ampClm z : P × ℝ →L[ℝ] E × E × P × ℝ)‖) ^ i ≤ max 1 Cj ^ k * (1 + ‖z‖) ^ k :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_ampClm_le z) _) i).trans
      (one_le_max_mul_pow hM (norm_nonneg z) hik)
  have h2 : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hik
  calc (i.factorial : ℝ) * CG * (max 1 Cj + ‖(ampClm z : P × ℝ →L[ℝ] E × E × P × ℝ)‖) ^ i
      ≤ k.factorial * CG * (max 1 Cj ^ k * (1 + ‖z‖) ^ k) := by gcongr
    _ = k.factorial * CG * max 1 Cj ^ k * (1 + ‖z‖) ^ k := by ring

/-- Derivative bounds of the Gaussian factor. -/
theorem lapGau_bound (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) {KB : Set P} (hKB : IsCompact KB) {ρ lam : ℝ}
    (hconv : ∀ B ∈ KB, ∀ y, ‖y - c B‖ ≤ ρ → ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ k, ∀ B ∈ KB, ∀ (s : ℝ) (z : E), ‖s • z‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (lapGau φ c z) (B, s)‖ ≤
        C * ((1 + ‖z‖) ^ (3 * k) * Real.exp (-(lam / 2) * ‖z‖ ^ 2)) := by
  obtain ⟨R, -, hR⟩ := exists_norm_c_le hc hKB
  obtain ⟨CΨ, -, hCΨ⟩ := exists_const_upto (k := k)
    (Q := fun i C => ∀ B ∈ KB, ∀ (s : ℝ) (z : E), ‖c B‖ + ‖s • z‖ ≤ R + ρ →
      ‖iteratedFDeriv ℝ i (fun p : P × ℝ => hadQ φ c (p.1, p.2, z)) (B, s)‖ ≤ C * (1 + ‖z‖) ^ (i + 2))
    (fun i C C' hCC' hQ B hB s z hsz => (hQ B hB s z hsz).trans (by gcongr))
    (fun i => hadQ_deriv_bound hφ hc hKB (R + ρ) i)
  set M := max 1 CΨ with hMdef
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨k.factorial * M ^ k, by positivity, fun i hik B hB s z hsz => ?_⟩
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : P × ℝ => hadQ φ c (p.1, p.2, z)) :=
    (contDiff_hadQ hφ hc).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hD : ∀ i', 1 ≤ i' → i' ≤ i → ‖iteratedFDeriv ℝ i' (fun p : P × ℝ => hadQ φ c (p.1, p.2, z)) (B, s)‖ ≤
      (M * (1 + ‖z‖) ^ 3) ^ i' := by
    intro i' hi1 hi'
    refine (hCΨ i' (hi'.trans hik) B hB s z (add_le_add (hR B hB) hsz)).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul ((le_max_right 1 CΨ).trans (le_self_pow₀ hM (by omega)))
      (pow_le_pow_right₀ hz1 (by omega)) (by positivity) (by positivity)
  have hge : lam / 2 * ‖z‖ ^ 2 ≤ hadQ φ c (B, s, z) := by
    refine hadQ_ge B s z (fun t ht => hconv B hB _ ?_ z) hφ
    rw [add_sub_cancel_left, mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖s • z‖ ≤ 1 * ρ := mul_le_mul ht.2 hsz (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have h := norm_iteratedFDeriv_expNeg_comp_le hψ (B, s) hD
  have he : Real.exp (-hadQ φ c (B, s, z)) ≤ Real.exp (-(lam / 2) * ‖z‖ ^ 2) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hik
  have h3 : (M * (1 + ‖z‖) ^ 3) ^ i ≤ M ^ k * (1 + ‖z‖) ^ (3 * k) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ hM hik) (pow_le_pow_right₀ hz1 (by omega))
      (by positivity) (by positivity)
  calc ‖iteratedFDeriv ℝ i (lapGau φ c z) (B, s)‖
      ≤ i.factorial * Real.exp (-hadQ φ c (B, s, z)) * (M * (1 + ‖z‖) ^ 3) ^ i := h
    _ ≤ k.factorial * Real.exp (-(lam / 2) * ‖z‖ ^ 2) * (M ^ k * (1 + ‖z‖) ^ (3 * k)) := by
        gcongr
    _ = k.factorial * M ^ k * ((1 + ‖z‖) ^ (3 * k) * Real.exp (-(lam / 2) * ‖z‖ ^ 2)) := by ring

theorem contDiff_lapF_joint (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (P × ℝ) × E => lapF φ c χ A x.2 x.1) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (P × ℝ) × E => x.1.2 • x.2) :=
    contDiff_fst.snd.smul contDiff_snd
  have h2 := (contDiff_hadQ hφ hc).comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  exact ((hχ.comp h1).mul (hA.comp (((hc.comp contDiff_fst.fst).add h1).prodMk contDiff_fst))).mul
    h2.neg.exp

/-- Derivative bounds of the integrand where `|sz| ≤ ρ`. -/
theorem lapF_bound (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) {KB : Set P} (hKB : IsCompact KB) {ρ lam : ℝ}
    (hconv : ∀ B ∈ KB, ∀ y, ‖y - c B‖ ≤ ρ → ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ B ∈ KB, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : E, ‖s • z‖ ≤ ρ →
      ‖iteratedFDeriv ℝ k (lapF φ c χ A z) (B, s)‖ ≤
        C * ((1 + ‖z‖) ^ (4 * k) * Real.exp (-(lam / 2) * ‖z‖ ^ 2)) := by
  obtain ⟨Ca, hCa0, hCa⟩ := lapAmp_bound hc hχ hA hKB ρ k
  obtain ⟨Cg, hCg0, hCg⟩ := lapGau_bound hφ hc hKB hconv k
  refine ⟨(k + 1) * 2 ^ k * (Ca * Cg), by positivity, fun B hB s hs z hsz => ?_⟩
  have hamp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lapAmp c χ A z) :=
    (hχ.comp (contDiff_snd.smul contDiff_const)).mul
      (hA.comp ((((hc.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))).prodMk contDiff_id))
  have hgau : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lapGau φ c z) :=
    ((contDiff_hadQ hφ hc).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).neg.exp
  have h := norm_iteratedFDeriv_mul_le hamp hgau (B, s) (n := k) (by exact_mod_cast le_top)
  set e := (1 + ‖z‖) ^ (3 * k) * Real.exp (-(lam / 2) * ‖z‖ ^ 2) with he
  have he0 : 0 ≤ e := by positivity
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (lapAmp c χ A z) (B, s)‖ *
      ‖iteratedFDeriv ℝ (k - i) (lapGau φ c z) (B, s)‖ ≤ 2 ^ k * (Ca * (1 + ‖z‖) ^ k) * (Cg * e) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (k.choose i : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k i
    exact mul_le_mul (mul_le_mul hch (hCa i hik B hB s hs z hsz) (norm_nonneg _) (by positivity))
      (hCg (k - i) (Nat.sub_le k i) B hB s z hsz) (norm_nonneg _) (by positivity)
  refine h.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, he]
  have : (1 + ‖z‖) ^ k * (1 + ‖z‖) ^ (3 * k) = (1 + ‖z‖) ^ (4 * k) := by
    rw [← pow_add]; congr 1; ring
  push_cast
  refine le_of_eq ?_
  calc ((k : ℝ) + 1) * (2 ^ k * (Ca * (1 + ‖z‖) ^ k) * (Cg * ((1 + ‖z‖) ^ (3 * k) *
        Real.exp (-(lam / 2) * ‖z‖ ^ 2))))
      = ((k : ℝ) + 1) * 2 ^ k * (Ca * Cg) * (((1 + ‖z‖) ^ k * (1 + ‖z‖) ^ (3 * k)) *
        Real.exp (-(lam / 2) * ‖z‖ ^ 2)) := by ring
    _ = _ := by rw [this]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The derivatives of the integrand vanish where `|sz| > ρ` (outside the support of the cutoff). -/
theorem lapF_deriv_zero {ρ : ℝ} (hsupp : ∀ x : E, ρ < ‖x‖ → χ x = 0) (z : E) (q : P × ℝ)
    (hq : ρ < ‖q.2 • z‖) (k : ℕ) : iteratedFDeriv ℝ k (lapF φ c χ A z) q = 0 := by
  have hev : lapF φ c χ A z =ᶠ[nhds q] fun _ => 0 := by
    have hopen : IsOpen {q' : P × ℝ | ρ < ‖q'.2 • z‖} :=
      isOpen_lt continuous_const (continuous_snd.smul continuous_const).norm
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    simp only [lapF, lapAmp, hsupp _ hq', zero_mul]
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

end Integrand

/-! ## `M` is smooth, even, and positive at `s = 0` -/

section Smooth

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι} {χ : EuclideanSpace ℝ ι → ℝ}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ}

/-- The rescaled Laplace integral `M(B, s) = ∫ χ(sz) A(c(B)+sz, B, s) e^{-Ψ(B,s,z)} dz`. -/
def lapM (φ : EuclideanSpace ℝ ι × P → ℝ) (c : P → EuclideanSpace ℝ ι) (χ : EuclideanSpace ℝ ι → ℝ)
    (A : EuclideanSpace ℝ ι × P × ℝ → ℝ) (q : P × ℝ) : ℝ :=
  ∫ z, lapF φ c χ A z q

theorem paramHyp_lapF (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) {KB UB : Set P} (hKB : IsCompact KB) (hUB : UB ⊆ KB)
    {ρ lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ B ∈ KB, ∀ y, ‖y - c B‖ ≤ ρ → ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v)
    (hsupp : ∀ x, ρ < ‖x‖ → χ x = 0) :
    ParamHyp volume (UB ×ˢ Ioo (-1 : ℝ) 1) (fun q z => lapF φ c χ A z q) := by
  refine ⟨(contDiff_lapF_joint hφ hc hχ hA).contDiffOn, fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := lapF_bound hφ hc hχ hA hKB hconv k
  refine ⟨fun z => C * ((1 + ‖z‖) ^ (4 * k) * Real.exp (-(lam / 2) * ‖z‖ ^ 2)),
    (YMFlow.Lib.Laplace.integrable_poly_gauss (half_pos hlam) (4 * k)).const_mul C,
    Filter.Eventually.of_forall fun z p hp => ?_⟩
  by_cases hρz : ρ < ‖p.2 • z‖
  · rw [lapF_deriv_zero hsupp z p hρz k, norm_zero]; positivity
  · exact hC p.1 (hUB hp.1) p.2 (Ioo_subset_Icc_self hp.2) z (not_lt.1 hρz)

/-- **`M` is `C^∞`** in `(B, s)` on `U_B × (-1, 1)`. -/
theorem contDiffOn_lapM (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) {KB UB : Set P} (hKB : IsCompact KB) (hUB : UB ⊆ KB)
    (hUBo : IsOpen UB) {ρ lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ B ∈ KB, ∀ y, ‖y - c B‖ ≤ ρ → ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v)
    (hsupp : ∀ x, ρ < ‖x‖ → χ x = 0) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lapM φ c χ A) (UB ×ˢ Ioo (-1 : ℝ) 1) :=
  contDiffOn_integral (hUBo.prod isOpen_Ioo) (paramHyp_lapF hφ hc hχ hA hKB hUB hlam hconv hsupp)

omit [FiniteDimensional ℝ P] in
theorem lapF_neg (hAe : ∀ y B s, A (y, B, -s) = A (y, B, s)) (z : EuclideanSpace ℝ ι) (B : P) (s : ℝ) :
    lapF φ c χ A z (B, -s) = lapF φ c χ A (-z) (B, s) := by
  have h := hadQ_neg (φ := φ) (c := c) B s (-z)
  rw [neg_neg] at h
  simp only [lapF, lapAmp, lapGau, neg_smul, smul_neg, hAe, h]

omit [FiniteDimensional ℝ P] in
/-- **`M` is even in `s`.** -/
theorem lapM_neg (hAe : ∀ y B s, A (y, B, -s) = A (y, B, s)) (B : P) (s : ℝ) :
    lapM φ c χ A (B, -s) = lapM φ c χ A (B, s) := by
  simp only [lapM, lapF_neg hAe]
  have h := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun z => lapF φ c χ A z (B, s)) (-1)
  simp only [neg_one_smul] at h
  rw [h]
  simp

omit [FiniteDimensional ℝ P] in
theorem lapF_zero (z : EuclideanSpace ℝ ι) (B : P) :
    lapF φ c χ A z (B, 0) = χ 0 * A (c B, B, 0) * Real.exp (-hadQ φ c (B, 0, z)) := by
  simp [lapF, lapAmp, lapGau]

/-- **`M(B, 0) > 0`** when `χ(0) > 0` and `A(c(B), B, 0) > 0`. -/
theorem lapM_zero_pos (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) {B : P} {lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (c B, B) v v) (hχ0 : 0 < χ 0) (hA0 : 0 < A (c B, B, 0)) :
    0 < lapM φ c χ A (B, 0) := by
  simp only [lapM, lapF_zero]
  rw [integral_const_mul]
  refine mul_pos (mul_pos hχ0 hA0) (integral_exp_pos ?_)
  have hcont : Continuous fun z : EuclideanSpace ℝ ι => Real.exp (-hadQ φ c (B, 0, z)) :=
    ((contDiff_hadQ hφ hc).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).neg.rexp
  refine (YMFlow.Lib.Laplace.integrable_exp_neg_mul_sq_norm (ι := ι) (half_pos hlam)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hge : lam / 2 * ‖z‖ ^ 2 ≤ hadQ φ c (B, 0, z) :=
    hadQ_ge B 0 z (fun t _ => by simpa using hconv z) hφ
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (by linarith)

omit [FiniteDimensional ℝ P] in
/-- **The scaling identity** `y = c(B) + sz` at a critical point `c(B)`. -/
theorem integral_scale (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B : P) {s : ℝ} (hs : 0 < s)
    (hcrit : pd1 φ (c B, B) = 0) :
    ∫ y, χ (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) =
      s ^ Fintype.card ι * Real.exp (-(φ (c B, B) / s ^ 2)) * lapM φ c χ A (B, s) := by
  set f : EuclideanSpace ℝ ι → ℝ := fun y => χ (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))
    with hf
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have hpt : ∀ z, lapF φ c χ A z (B, s) = Real.exp (φ (c B, B) / s ^ 2) * f (c B + s • z) := by
    intro z
    have h := hadQ_spec (c := c) hφ B s z
    rw [hcrit, zero_apply, mul_zero, sub_zero] at h
    have he : Real.exp (-hadQ φ c (B, s, z)) =
        Real.exp (φ (c B, B) / s ^ 2) * Real.exp (-(φ (c B + s • z, B) / s ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      have : hadQ φ c (B, s, z) = (φ (c B + s • z, B) - φ (c B, B)) / s ^ 2 := by
        rw [← h]; field_simp
      rw [this]; field_simp; ring
    simp only [lapF, lapAmp, lapGau, hf, add_sub_cancel_left, he]
    ring
  have hint : ∫ z, f (c B + s • z) = (s ^ Fintype.card ι)⁻¹ * ∫ y, f y := by
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι))) (fun y => f (c B + y)) s
    rw [integral_add_left_eq_self, finrank_euclideanSpace, abs_of_pos (by positivity), smul_eq_mul] at h1
    exact h1
  simp only [lapM, hpt, integral_const_mul, hint]
  rw [Real.exp_neg]
  field_simp

end Smooth

end YMFlow.Lib.Laplace
