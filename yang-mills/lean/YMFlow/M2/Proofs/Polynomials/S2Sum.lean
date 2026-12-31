module

public import YMFlow.M2.Proofs.Polynomials.S2Far
public import YMFlow.M2.Proofs.Polynomials.S2Fe
public import YMFlow.M2.Proofs.Polynomials.FePoly

/-!
# Polynomials, helper (Step 2): the sums of `F_e(𝓜_𝓡 f)` over the links

With the two bounds of `F_e` (`S2Fe`): `T` for all the sizes of the derivatives of `𝓡` (near `o'`), and the decay
`C_β e^{-κ|e₂-e|}` for those with the links `e₂, e` (far from `o'`):
* far (`|e - o'| > L⁵`, so `|e - 𝒴| ≥ L⁵/2`): the bounds of `S2Far`;
* near: at most `(1+L⁵)⁸ 4B₂⁴` links, each with the bound `τ_p τ (d+2) R_Γ K_b`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial
open scoped ENNReal

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem feX_ofReal (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) {τp τ : ℝ} (hτp : 0 ≤ τp) (hτ : 0 ≤ τ)
    (e : Link (Torus Lf)) {δ : Link (Torus Lf) → ℝ} (hδ : ∀ x, 0 ≤ δ x) :
    feX Γ J P d τp e (ENNReal.ofReal τ) (fun x => ENNReal.ofReal (δ x)) =
      ENNReal.ofReal (∑ k : TIdx Lf N, |gT Γ k| * (τp * (∑ a, cs (Q1 Γ J P k e a) d) * τ +
        τp * cs (Q0 Γ J P k) d * δ k.2.1)) := by
  have h1 : ∀ k : TIdx Lf N, 0 ≤ ∑ a, cs (Q1 Γ J P k e a) d := fun k => Finset.sum_nonneg fun _ _ => cs_nonneg _ _
  unfold feX
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (abs_nonneg _)
    (add_nonneg (mul_nonneg (mul_nonneg hτp (h1 k)) hτ) (mul_nonneg (mul_nonneg hτp (cs_nonneg _ _)) (hδ _)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg hτp (h1 k)) hτ) (mul_nonneg (mul_nonneg hτp (cs_nonneg _ _)) (hδ _)),
    ENNReal.ofReal_mul (mul_nonneg hτp (h1 k)), ENNReal.ofReal_mul (mul_nonneg hτp (cs_nonneg _ _))]

/-- The number of links near a point. -/
theorem card_near_le {L : ℕ+} (x : Pt (Torus L)) {R : ℝ} (hR : 0 ≤ R) (s : Finset (Link (Torus L)))
    (hs : ∀ e ∈ s, (pdist e.1 x : ℝ) ≤ R) : (s.card : ℝ) ≤ (1 + R) ^ 8 * (4 * B2 ^ 4) := by
  have h1 : ∀ e ∈ s, (1 : ℝ) ≤ (1 + R) ^ 8 * ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ := fun e he => by
    have hc : pdist x e.1 = pdist e.1 x := YMFlow.Lib.LatticeSym.pdist_comm x e.1
    have hp : (pdist x e.1 : ℝ) ≤ R := by rw [hc]; exact hs e he
    have hp0 : (0 : ℝ) ≤ (pdist x e.1 : ℝ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) < (1 + (pdist x e.1 : ℝ)) ^ 8 := pow_pos (by linarith) 8
    rw [le_mul_inv_iff₀ hq, one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 8
  have h2 : (s.card : ℝ) = ∑ _e ∈ s, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ e ∈ s, (1 + R) ^ 8 * ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ ≤
      ∑ e : Link (Torus L), (1 + R) ^ 8 * ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
      mul_nonneg (pow_nonneg (by linarith) 8) (inv_nonneg.2 (pow_nonneg (by positivity) 8))
  have h4 : ∑ e : Link (Torus L), (1 + R) ^ 8 * ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ ≤ (1 + R) ^ 8 * (4 * B2 ^ 4) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_link_poly_le L x) (pow_nonneg (by linarith) 8)
  rw [h2]
  exact ((Finset.sum_le_sum h1).trans h3).trans h4

section Sum

variable {Yset : Finset (Pt (Torus Lf))} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {J : Link (Torus Lf) → Link (Torus Lc) → ℝ} {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}
  (hP : P.DegLE d) {r : ℝ} (hr : 0 ≤ r) {Kb : ℝ}
  (hKb : ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
    YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d ≤ Kb)
  {RΓ : ℝ} (hRΓ0 : 0 ≤ RΓ) (hRΓ : ∀ e, ∑ e', |Γ e e'| ≤ RΓ)

include hr hKb hRΓ0 hRΓ in
theorem sum_gT_c0_le : ∑ k : TIdx Lf N, |gT Γ k| * cs (Q0 Γ J P k) d ≤ RΓ * Kb := by
  refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (sum_gT_tot_le hKb hRΓ0 hRΓ)
  refine (cs_le_tot (b := b) (Yset := Yset) hr (posDistTo Yset k.1.1) _ d).trans ?_
  refine mul_le_of_le_one_left (YMFlow.Lib.Poly.tot_nonneg _ _ _ _) (Real.exp_le_one_iff.2 ?_)
  have : (0 : ℝ) ≤ posDistTo Yset k.1.1 := Nat.cast_nonneg _
  nlinarith

include hP hr hKb hRΓ0 hRΓ in
theorem sum_gT_c1_le :
    ∑ e : Link (Torus Lf), ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d ≤ (d + 1) * (RΓ * Kb) := by
  rw [Finset.sum_comm]
  calc ∑ k : TIdx Lf N, ∑ e : Link (Torus Lf), |gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d
      = ∑ k : TIdx Lf N, |gT Γ k| * ∑ e : Link (Torus Lf), ∑ a, cs (MFam.dfine (Q0 Γ J P k) e a) d := by
        simp only [Finset.mul_sum]; rfl
    _ ≤ ∑ k : TIdx Lf N, |gT Γ k| * ((d + 1) * cs (Q0 Γ J P k) d) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast sum_cs_dfine_le (Q0_degLE hP k)) (abs_nonneg _)
    _ = (d + 1) * ∑ k : TIdx Lf N, |gT Γ k| * cs (Q0 Γ J P k) d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (d + 1) * (RΓ * Kb) := mul_le_mul_of_nonneg_left (sum_gT_c0_le hr hKb hRΓ0 hRΓ) (by positivity)

include hP hr hKb hRΓ0 hRΓ in
/-- **The near links.** -/
theorem sum_near_le {τp τ : ℝ} (hτp : 0 ≤ τp) (hτ : 0 ≤ τ) (o' : Pt (Torus Lf)) {R : ℝ} (hR : 0 ≤ R)
    (s : Finset (Link (Torus Lf))) (hs : ∀ e ∈ s, (pdist e.1 o' : ℝ) ≤ R) :
    ∑ e ∈ s, ∑ k : TIdx Lf N, |gT Γ k| * (τp * (∑ a, cs (Q1 Γ J P k e a) d) * τ + τp * cs (Q0 Γ J P k) d * τ) ≤
      τp * τ * ((d + 1 + (1 + R) ^ 8 * (4 * B2 ^ 4)) * (RΓ * Kb)) := by
  have hc1 := sum_gT_c1_le hP hr hKb hRΓ0 hRΓ
  have hc0 := sum_gT_c0_le hr hKb hRΓ0 hRΓ
  have hcard := card_near_le o' hR s hs
  have hK0 : 0 ≤ RΓ * Kb := le_trans (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (cs_nonneg _ _)) hc0
  calc ∑ e ∈ s, ∑ k : TIdx Lf N, |gT Γ k| * (τp * (∑ a, cs (Q1 Γ J P k e a) d) * τ + τp * cs (Q0 Γ J P k) d * τ)
      = τp * τ * (∑ e ∈ s, ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d +
          s.card * ∑ k : TIdx Lf N, |gT Γ k| * cs (Q0 Γ J P k) d) := by
        have e1 : ∀ e k, |gT Γ k| * (τp * (∑ a, cs (Q1 Γ J P k e a) d) * τ + τp * cs (Q0 Γ J P k) d * τ) =
            τp * τ * (|gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d) + τp * τ * (|gT Γ k| * cs (Q0 Γ J P k) d) :=
          fun e k => by ring
        simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ τp * τ * ((d + 1) * (RΓ * Kb) + (1 + R) ^ 8 * (4 * B2 ^ 4) * (RΓ * Kb)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hτp hτ)
        · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
            Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ => cs_nonneg _ _)) hc1
        · exact mul_le_mul hcard hc0 (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (cs_nonneg _ _))
            (by positivity)
    _ = _ := by ring

end Sum

end YMFlow.M2.Proofs.Polynomials
