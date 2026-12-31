module

public import Phi44Eps.Proofs.S9.Transfer.ResponseKernel
import Phi44Eps.Proofs.S9.BackwardPath.System

/-!
# The derivatives of the path decay faster than every power

If `|q(x)| ≤ S⟨x⟩^{-n}`, then `𝒥_r q` and the response `Q_r ∂²W̄_r(h_r) 𝒥_r q` are bounded by `C⟨x⟩^{-n}`, with a constant that does not depend on the path (`exists_decay`): the equation of `𝒥_r q` has a solution in the space with the weight `⟨x⟩^{-n}`, and the solution
of linear growth is unique.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

theorem decayWeight_le_one (B : BackwardSystem X) (n : ℕ) (x : X) : decayWeight B n x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_posWeight B x))

private theorem le_growth {n : ℕ} {f : ℝ} {A : ℝ} {x : X} (h : |f| ≤ A * decayWeight B n x) : |f| ≤ |A| * posWeight B x := by
  have h1 := decayWeight_pos B n x
  refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) h1.le).trans (mul_le_mul_of_nonneg_left ((decayWeight_le_one B n x).trans (one_le_posWeight B x)) (abs_nonneg A)))

theorem grows_of_decay {n : ℕ} {f : X → ℝ} (hf : Grows (decayWeight B n) f) : Grows (posWeight B) f := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨|A|, fun x => le_growth (hA x)⟩

theorem regular_of_decay {n : ℕ} {V : ℝ → X → ℝ} (hV : Regular (decayWeight B n) a b V) : Regular (posWeight B) a b V := by
  obtain ⟨A, hA⟩ := hV.growth
  exact ⟨⟨|A|, fun r hr x => le_growth (hA r hr x)⟩, hV.continuousOn⟩

theorem IsLawSystem.response_div (H : IsLawSystem B a b D) (u : ℝ) (h v : X → ℝ) (x : X) : B.response u h v x / u = sumResponse D.ρ D.κ (fun u x j => D.q u x j / u) D.cov u h v x := by
  rw [H.response, sumResponse, sumResponse, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_div_const]
  exact tsum_congr fun p => by ring

theorem IsLawSystem.drift_div (H : IsLawSystem B a b D) (u : ℝ) (h : X → ℝ) (x : X) : B.drift u h x / u = sumDrift D.ρ D.κ (fun u x j => D.q u x j / u) D.mean u h x := by
  rw [H.drift, sumDrift, sumDrift, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_div_const]
  exact tsum_congr fun p => by ring

/-- The equation of the derivative in the space with the weight `⟨x⟩^{-n}`. -/
private theorem isLipschitz_decay (H : IsLawSystem B a b D) {K t : I → ℝ} {n : ℕ} {S : ℝ} (hL : IsMajorant (decayWeight B n) D.ρ (respKernel B D K t) S)
    (hk : ∀ u ∈ Set.Icc a b, ∀ h, Grows (posWeight B) h → ∀ (v : X → ℝ) (x : X) (i : I), ∑' p : Site × Site, ENNReal.ofReal |D.q u x (i, p.1) / u * (D.κ i * D.cov i u (PathPosed.lawSource D.ρ D.κ i h) p.1 p.2 * PathPosed.lawSource D.ρ D.κ i v p.2)| ≤
      ∑' y, respKernel B D K t x (i, y) * ENNReal.ofReal |v (D.ρ (i, y))|) {U : ℝ → X → ℝ} (hU : Regular (posWeight B) a b U) :
    IsLipschitz (decayWeight B n) D.ρ (respKernel B D K t) a b fun u v x => B.response u (U u) v x / u := by
  have h0 := H.data.isLipschitz_response D.κ hU
  have hfin {u : ℝ} (hu : u ∈ Set.Icc a b) {v : X → ℝ} (hv : Grows (decayWeight B n) v) (x : X) (i : I) :
      Summable fun p : Site × Site => D.q u x (i, p.1) / u * (D.κ i * D.cov i u (PathPosed.lawSource D.ρ D.κ i (U u)) p.1 p.2 * PathPosed.lawSource D.ρ D.κ i v p.2) := by
    obtain ⟨A, hA⟩ := hv
    have h1 := hL.tsum_le (abs_nonneg A) (e := fun x => ENNReal.ofReal |v x|) (fun x => ENNReal.ofReal_le_ofReal ((hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le))) x
    rw [ENNReal.tsum_prod', tsum_fintype] at h1
    refine BackPath.summable_of_ofReal (ne_top_of_le_ne_top (b := ENNReal.ofReal (|A| * S * decayWeight B n x)) ENNReal.ofReal_ne_top ((hk u hu _ (hU.grows hu) v x i).trans ?_))
    exact (Finset.single_le_sum (f := fun i => ∑' y, respKernel B D K t x (i, y) * ENNReal.ofReal |v (D.ρ (i, y))|) (fun _ _ => zero_le) (Finset.mem_univ i)).trans h1
  refine ⟨fun u hu x => ?_, fun u hu f f' hf hf' x => ?_, fun V hV x => ?_⟩
  · simp only [H.response_div]
    exact h0.zero u hu x
  · simp only [H.response_div, sumResponse]
    rw [← Finset.sum_sub_distrib, ENNReal.tsum_prod', tsum_fintype]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← (hfin hu hf x i).tsum_sub (hfin hu hf' x i)]
    refine (BackPath.ofReal_abs_tsum_le _).trans (le_trans (le_of_eq (tsum_congr fun p => ?_)) (hk u hu _ (hU.grows hu) (fun x => f x - f' x) x i))
    congr 2
    simp only [PathPosed.lawSource]
    ring
  · simp only [H.response_div]
    exact h0.meas V (regular_of_decay hV) x

/-- **The decay of the derivatives of the path.** -/
theorem IsLawSystem.exists_decay (H : IsLawSystem B a b D) (n : ℕ) {S : ℝ} (hS : 0 ≤ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ U, Regular (posWeight B) a b U → ∀ q : X → ℝ, (∀ x, |q x| ≤ S * decayWeight B n x) → ∀ V, B.IsTangent a b U q V →
    ∀ r ∈ Set.Icc a b, ∀ x, |V r x| ≤ C * decayWeight B n x ∧ |B.response r (U r) (V r) x| ≤ C * decayWeight B n x := by
  obtain ⟨K, t, hK, ht, hk⟩ := H.exists_kernel
  obtain ⟨S', hL⟩ := H.respKernel_isMajorant hK ht n
  obtain ⟨S₀, hL₀⟩ := H.data.exists_isMajorant D.κ
  have hS' := hL.const
  have hab := H.le
  have hb0 := H.pos_start.le.trans hab
  let C₁ := 2 * S * Real.exp (2 * S' * (b - a))
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + b * (C₁ * S'), by positivity, fun U hU q hq V hV r hr x => ?_⟩
  have hD := isLipschitz_decay H hL hk hU
  have hqr : Regular (decayWeight B n) a b fun _ => q := Regular.const ⟨S, hq⟩ a b
  obtain ⟨V', hV', eV'⟩ := exists_solution hL hD hab hqr
  have hVr : Regular (posWeight B) a b V := ⟨hV.growth, hV.continuousOn⟩
  have hD₀ := H.data.isLipschitz_response D.κ hU
  have hVV : ∀ u ∈ Set.Icc a b, V u = V' u := by
    refine eq_of_solutions hL₀ hD₀ (m := fun _ => q) hVr (regular_of_decay hV') (fun r hr x => ?_) fun r hr x => ?_
    · simp only [← H.response_div]
      exact hV.eq r hr x
    · simp only [← H.response_div]
      exact eV' r hr x
  have h1 (u : ℝ) (hu : u ∈ Set.Icc a b) (x : X) : |V u x| ≤ C₁ * decayWeight B n x := by
    have h2 := abs_sub_le_of_solutions hL hD hV' (Regular.const (grows_zero (w := decayWeight B n)) a b) eV' (m' := fun _ _ => 0) (fun r hr x => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
      · simp
      · rw [Set.uIcc_of_le hr.2] at hu
        exact hD.zero u ⟨hr.1.trans hu.1, hu.2⟩ x) hS (fun r _ x => by simpa using hq x) u hu x
    rw [Pi.zero_apply, sub_zero, ← hVV u hu] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hL.pos x).le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity))) (by positivity)
  have hw := hL.pos x
  have hr0 := H.pos hr
  refine ⟨(h1 r hr x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hw.le), ?_⟩
  have h3 := hD.abs_le hL hr hC₁ (h1 r hr) x
  rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0] at h3
  refine h3.trans ?_
  rw [add_mul]
  have h4 : C₁ * S' * decayWeight B n x * r ≤ C₁ * S' * decayWeight B n x * b := mul_le_mul_of_nonneg_left hr.2 (by positivity)
  have h5 : 0 ≤ C₁ * decayWeight B n x := by positivity
  linarith

end Phi44Eps.Proofs.Transfer
