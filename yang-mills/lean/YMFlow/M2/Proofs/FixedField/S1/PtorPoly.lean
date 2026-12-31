module

public import YMFlow.M2.Proofs.FixedField.S1.Compare
public import YMFlow.M2.Proofs.FixedField.S1.Hc2
public import YMFlow.M2.Proofs.FixedField.S1.Poly
public import YMFlow.Lib.Taylor.Taylor23

/-!
# l.fixedfield: the coefficients of the block average on one torus are polynomials in `B`

`P₀(B) = ½ D²𝒢(0)[B,B]`, `P₁(B) = ⅙ D³𝒢(0)[B³] + D𝓗(0)[B]`, `P₂(B) = (1/24) D⁴𝒢(0)[B⁴] + ½ D²𝓗(0)[B²]`, and
their derivatives at `0` of the top degree (and `D²P₂(0)`) are the symmetrised derivatives of `𝒢`, `𝓗`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

theorem iterDeriv_ev {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) : iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, (h.iteratedFDeriv ℝ k).eq_of_nhds]

/-- The expansion of the block average at radius `r` with `J = 2`, for every `B`. -/
def BlockExp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (r : ℝ)
    (P : ℕ → Field (Torus Lc) (Lie N) → ℝ) : Prop :=
  ∀ B : Field (Torus Lc) (Lie N), ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    0 < laplaceInt K W Lc r β B ∧ 0 < laplaceInt K W Lc r β 0 ∧
    |(-Real.log (laplaceInt K W Lc r β B) + Real.log (laplaceInt K W Lc r β 0)) -
      ∑ j ∈ Finset.range (2 + 1), β ^ (-(j : ℝ) / 2) * P j B| ≤ C * β ^ (-((2 : ℕ) + 1 : ℝ) / 2)

theorem ptor_poly (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ)
    {P : ℕ → Field (Torus Lc) (Lie N) → ℝ} (hP : BlockExp K W Lc r P) :
    P 0 = (fun B => 1 / 2 * iteratedFDeriv ℝ 2 (Gc K W Ustar) 0 (fun _ => B) +
      0 * iteratedFDeriv ℝ 0 (Gc K W Ustar) 0 (fun _ => B)) ∧
    P 1 = (fun B => 1 / 6 * iteratedFDeriv ℝ 3 (Gc K W Ustar) 0 (fun _ => B) +
      1 * iteratedFDeriv ℝ 1 (Hc K W Ustar) 0 (fun _ => B)) ∧
    P 2 = (fun B => 1 / 24 * iteratedFDeriv ℝ 4 (Gc K W Ustar) 0 (fun _ => B) +
      1 / 2 * iteratedFDeriv ℝ 2 (Hc K W Ustar) 0 (fun _ => B)) := by
  have hrδ : 3 * C * r ≤ δ := by
    have := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  have hG := contDiffAt_Gc hN hR hT hrδ hr'
  have hH := contDiffAt_Hc hN hR hT hrδ hr hr' (Mm_zero_det_pos hN hR hT hcH hr hr' hrδ2)
  have hg : ∀ B k, k ≤ 6 → iteratedDeriv k (gfun K W Ustar B) 0 = iteratedFDeriv ℝ k (Gc K W Ustar) 0 (fun _ => B) :=
    fun B k hk => by
      have h := YMFlow.Lib.Taylor.iteratedDeriv_line (hG.of_le (by exact_mod_cast hk)) B 0 (le_refl k)
      simp only [sub_zero] at h
      exact h
  have hh : ∀ B k, k ≤ 3 → iteratedDeriv k (hfun K W Ustar B) 0 =
      iteratedFDeriv ℝ k (Hc K W Ustar) 0 (fun _ => B) := fun B k hk => by
    rw [iterDeriv_ev (hfun_eventually hN hR hT hrδ hr hr' B) k]
    have h := YMFlow.Lib.Taylor.iteratedDeriv_line (hH.of_le (by exact_mod_cast hk)) B 0 (le_refl k)
    simp only [sub_zero] at h
    exact h
  refine ⟨funext fun B => ?_, funext fun B => ?_, funext fun B => ?_⟩ <;>
    obtain ⟨-, h0, h1, h2⟩ := ptor_coeffs (Ustar := Ustar) hN hR hT hcH hr hr' hrδ2 B (hP B)
  · rw [h0, hg B 2 (by norm_num)]; ring
  · rw [h1, hg B 3 (by norm_num), ← iteratedDeriv_one, hh B 1 (by norm_num)]; ring
  · rw [h2, hg B 4 (by norm_num), hh B 2 (by norm_num)]; ring

end YMFlow.M2.Proofs.FixedField.S1

namespace YMFlow.M2.Proofs.FixedField.S1

open Equiv

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

theorem iter_poly_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n₁ n₂ : ℕ} (h : n₁ ≠ n₂)
    (M₁ : ContinuousMultilinearMap ℝ (fun _ : Fin n₁ => E) ℝ)
    (M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin n₂ => E) ℝ) (c₁ c₂ : ℝ) (v : Fin n₁ → E) :
    iteratedFDeriv ℝ n₁ (fun B => c₁ * M₁ (fun _ => B) + c₂ * M₂ (fun _ => B)) 0 v =
      c₁ * ∑ σ : Perm (Fin n₁), M₁ (fun i => v (σ i)) := by
  rw [iter_poly2, iter_diag_ne M₂ h, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  simp

/-- **The derivatives at `0` of the coefficients on one torus.** -/
theorem ptor_derivs (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ)
    {P : ℕ → Field (Torus Lc) (Lie N) → ℝ} (hP : BlockExp K W Lc r P) :
    (∀ v : Fin 2 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 2 (P 0) 0 v =
      1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 (Gc K W Ustar) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 3 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 3 (P 1) 0 v =
      1 / 6 * ∑ σ : Perm (Fin 3), iteratedFDeriv ℝ 3 (Gc K W Ustar) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 4 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 4 (P 2) 0 v =
      1 / 24 * ∑ σ : Perm (Fin 4), iteratedFDeriv ℝ 4 (Gc K W Ustar) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 2 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 2 (P 2) 0 v =
      1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 (Hc K W Ustar) 0 (fun i => v (σ i))) := by
  obtain ⟨h0, h1, h2⟩ := ptor_poly (Ustar := Ustar) hN hR hT hcH hr hr' hrδ2 hP
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [h0]; exact iter_poly_top (by norm_num) _ _ _ _ v
  · rw [h1]; exact iter_poly_top (by norm_num) _ _ _ _ v
  · rw [h2]; exact iter_poly_top (by norm_num) _ _ _ _ v
  · rw [h2]
    have e : (fun B => 1 / 2 * iteratedFDeriv ℝ 2 (Hc K W Ustar) 0 (fun _ => B) +
        1 / 24 * iteratedFDeriv ℝ 4 (Gc K W Ustar) 0 (fun _ => B)) =
        (fun B => 1 / 24 * iteratedFDeriv ℝ 4 (Gc K W Ustar) 0 (fun _ => B) +
          1 / 2 * iteratedFDeriv ℝ 2 (Hc K W Ustar) 0 (fun _ => B)) := by
      funext B; ring
    rw [← e]
    exact iter_poly_top (by norm_num) _ _ _ _ v

end YMFlow.M2.Proofs.FixedField.S1
