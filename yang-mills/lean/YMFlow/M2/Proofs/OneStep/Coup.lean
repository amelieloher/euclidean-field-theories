module

public import YMFlow.Lib.Taylor.Taylor05
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# p.onestep, Step 1: the expansion of `(β')^{1-h}`, uniformly in the numbers `a_{m,h}`

`(1 + Σ_{i=1}^q a_i x^i)^{1-h} = Σ_{i<M} a^{(h)}_i x^i + O(x^M)` with the coefficients `coupCoeff` and a constant which
depends only on `q`, `h`, `M` and a bound of the `|a_i|` (`coup_expansion`): the function is compared with the
polynomial `(Σ_{m<M} (-u)^m)^{h-1}`, `u = Σ a_i x^i`, whose coefficients are polynomials in the `a_i`.
The second part is the rearrangement of the sums over the weights (`weight_sum`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 Filter Asymptotics Polynomial
open YMFlow.Lib.Taylor
open scoped Topology

/-- The polynomial with the Taylor coefficients of `(1+u)^{1-h}` below the order `M`. -/
private noncomputable def invPoly {R : Type} [CommRing R] (M h : ℕ) (U : R[X]) : R[X] :=
  if h = 0 then 1 + U else (∑ m ∈ Finset.range M, (-U) ^ m) ^ (h - 1)

private theorem invPoly_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M h : ℕ) (U : R[X]) :
    (invPoly M h U).map φ = invPoly M h (U.map φ) := by
  unfold invPoly
  split_ifs <;> simp [Polynomial.map_sum]

/-- The numerical estimate: `|P^{1-h} - (Σ_{m<M} (-u)^m)^{h-1}| ≤ C |u|^M`, `P = 1 + u`, `|u| ≤ 1/2`. -/
private theorem invPoly_close (M h : ℕ) (U : ℝ[X]) {x : ℝ} (hu : |U.eval x| ≤ 1 / 2) :
    |(1 + U.eval x) ^ ((1 : ℤ) - h) - (invPoly M h U).eval x| ≤ 2 ^ h * (h * 2 ^ h) * |U.eval x| ^ M := by
  unfold invPoly
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [if_neg (by omega), Nat.add_sub_cancel]
  simp only [eval_pow, eval_finsetSum, eval_neg]
  generalize U.eval x = u at *
  have hP : 1 / 2 ≤ 1 + u := by linarith [(abs_le.1 hu).1]
  have hP0 : 0 < 1 + u := by linarith
  have he : ((1 : ℤ) - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by push_cast; ring
  rw [he, zpow_neg, zpow_natCast]
  set S := ∑ m ∈ Finset.range M, (-u) ^ m
  set t := (-u) ^ M with ht
  have hgeo : S * (1 + u) = 1 - t := by
    have := geom_sum_mul (-u) M
    linear_combination -this
  have hkey : ((1 + u) ^ k)⁻¹ - S ^ k = ((1 + u) ^ k)⁻¹ * (1 ^ k - (1 - t) ^ k) := by
    rw [← hgeo, mul_pow, one_pow]
    field_simp
  have ht1 : |t| ≤ 1 := by
    rw [ht, abs_pow, abs_neg]
    exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have h1 := abs_pow_sub_pow_le 1 (1 - t) k
  have h2 : max |(1 : ℝ)| |1 - t| ^ (k - 1) ≤ 2 ^ (k + 1) := by
    have : max |(1 : ℝ)| |1 - t| ≤ 2 := by
      refine max_le (by norm_num) ?_
      rw [abs_le] at ht1 ⊢
      constructor <;> linarith
    exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) this _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3 : ((1 + u) ^ k)⁻¹ ≤ 2 ^ (k + 1) := by
    rw [← inv_pow]
    have : (1 + u)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hP0 (by norm_num)]
      linarith
    exact (pow_le_pow_left₀ (inv_nonneg.2 hP0.le) this _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4 : |1 - (1 - t)| = |u| ^ M := by rw [sub_sub_cancel, ht, abs_pow, abs_neg]
  rw [h4] at h1
  rw [hkey, abs_mul, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hP0.le _))]
  have h5 : |1 ^ k - (1 - t) ^ k| ≤ ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) * |u| ^ M := by
    refine h1.trans ?_
    have h6 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc |u| ^ M * k * max |(1 : ℝ)| |1 - t| ^ (k - 1) ≤ |u| ^ M * ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul h3 h5 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- `u(x) = Σ a_i x^i` as the value of the polynomial with variables. -/
private theorem uVar_eval (q : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    ((uVar q).map (MvPolynomial.eval fun k : Fin q => a ((k : ℕ) + 1))).eval x =
      ∑ i ∈ Finset.Icc 1 q, a i * x ^ i := by
  simp only [uVar, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    MvPolynomial.eval_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_range fun k => a (k + 1) * x ^ (k + 1)]
  refine Finset.sum_nbij' (fun k => k + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_range, Finset.mem_Icc] <;> intros <;> first | omega | trivial

/-- The values of a polynomial with variables are bounded on a box. -/
private theorem exists_coeff_bound (q : ℕ) (A : ℝ) (p : (MvPolynomial (Fin q) ℝ)[X]) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin q → ℝ, (∀ k, |v k| ≤ A) → ∀ i < n,
      |(p.map (MvPolynomial.eval v)).coeff i| ≤ C := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin q => Set.Icc (-A) A) := isCompact_univ_pi fun _ => isCompact_Icc
  have h : ∀ i, ∃ C : ℝ, ∀ v ∈ Set.univ.pi fun _ : Fin q => Set.Icc (-A) A,
      ‖MvPolynomial.eval v (p.coeff i)‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (MvPolynomial.continuous_eval (p.coeff i)).continuousOn
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range n, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v hv i hi => ?_⟩
  rw [coeff_map]
  refine ((hC i v fun k _ => abs_le.1 (hv k)).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi)

/-- **The expansion of `(1 + Σ a_i x^i)^{1-h}` with a uniform remainder.** -/
theorem coup_expansion (q h M : ℕ) (hM : 1 ≤ M) {A : ℝ} (hA : 0 ≤ A) : ∃ C x₀ : ℝ, 0 ≤ C ∧ 0 < x₀ ∧
    ∀ a : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ q → |a i| ≤ A) → (∀ i < M, |coupCoeff q a h i| ≤ C) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
        |(1 + ∑ i ∈ Finset.Icc 1 q, a i * x ^ i) ^ ((1 : ℤ) - h) -
          ∑ i ∈ Finset.range M, coupCoeff q a h i * x ^ i| ≤ C * x ^ M := by
  classical
  set p : (MvPolynomial (Fin q) ℝ)[X] := invPoly M h (uVar q) with hp
  set n := p.natDegree + 1 + M with hn
  obtain ⟨C₂, hC₂, hcoef⟩ := exists_coeff_bound q A p n
  set C₁ : ℝ := 2 ^ h * (h * 2 ^ h) * (q * A) ^ M with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set x₀ : ℝ := min 1 (2 * (q * A + 1))⁻¹ with hx₀
  have hqA : 0 ≤ (q : ℝ) * A := by positivity
  have hx₀0 : 0 < x₀ := lt_min one_pos (by positivity)
  refine ⟨C₁ + n * C₂ + C₂, x₀, by positivity, hx₀0, fun a ha => ?_⟩
  set R : ℝ[X] := p.map (MvPolynomial.eval fun k : Fin q => a ((k : ℕ) + 1)) with hR
  have hcR : ∀ i < n, |R.coeff i| ≤ C₂ := hcoef _ fun k => ha _ (by omega) (by omega)
  -- the size of `u`
  have hu : ∀ x : ℝ, |x| ≤ x₀ → |∑ i ∈ Finset.Icc 1 q, a i * x ^ i| ≤ q * A * |x| := by
    intro x hx
    have hx1 : |x| ≤ 1 := hx.trans (min_le_left _ _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => A * |x|) fun i hi => ?_).trans_eq
      (by simp [mul_assoc]))
    rw [Finset.mem_Icc] at hi
    rw [abs_mul, abs_pow]
    exact mul_le_mul (ha i hi.1 hi.2) (pow_le_of_le_one (abs_nonneg _) hx1 (by omega)) (by positivity) hA
  have hu2 : ∀ x : ℝ, |x| ≤ x₀ → |∑ i ∈ Finset.Icc 1 q, a i * x ^ i| ≤ 1 / 2 := by
    intro x hx
    refine (hu x hx).trans ?_
    have h1 : |x| ≤ (2 * (q * A + 1))⁻¹ := hx.trans (min_le_right _ _)
    calc q * A * |x| ≤ (q * A + 1) * (2 * (q * A + 1))⁻¹ := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hclose : ∀ x : ℝ, |x| ≤ x₀ →
      |(1 + ∑ i ∈ Finset.Icc 1 q, a i * x ^ i) ^ ((1 : ℤ) - h) - R.eval x| ≤ C₁ * |x| ^ M := by
    intro x hx
    have h1 := invPoly_close M h ((uVar q).map (MvPolynomial.eval fun k : Fin q => a ((k : ℕ) + 1))) (x := x)
      (by rw [uVar_eval]; exact hu2 x hx)
    rw [uVar_eval, ← invPoly_map] at h1
    refine h1.trans ?_
    rw [hC₁, mul_assoc _ _ (|x| ^ M), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hu x hx) _) (by positivity)
  -- the coefficients
  have hlit : (fun x : ℝ => (1 + ∑ i ∈ Finset.Icc 1 q, a i * x ^ i) ^ ((1 : ℤ) - h) - R.eval x)
      =o[𝓝 (0 : ℝ)] fun x => x ^ (M - 1) := by
    have h1 : (fun x : ℝ => (1 + ∑ i ∈ Finset.Icc 1 q, a i * x ^ i) ^ ((1 : ℤ) - h) - R.eval x)
        =O[𝓝 (0 : ℝ)] fun x => x ^ M := by
      refine IsBigO.of_bound C₁ ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hx₀0] with x hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
      exact hclose x hx
    exact h1.trans_isLittleO (isLittleO_pow_pow (by omega))
  have hcoup : ∀ i < M, coupCoeff q a h i = R.coeff i := fun i hi =>
    taylorCoeff_eq_of_isLittleO (coup_contDiffAt q a h _) R hlit (by omega)
  refine ⟨fun i hi => ?_, fun x hx0 hx => ?_⟩
  · rw [hcoup i hi]
    refine (hcR i (by omega)).trans ?_
    have : 0 ≤ (n : ℝ) * C₂ := by positivity
    linarith
  have hx1 : x ≤ 1 := hx.trans (min_le_left _ _)
  have hev : R.eval x = ∑ i ∈ Finset.range n, R.coeff i * x ^ i :=
    eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (by omega)) x
  have hsplit : ∑ i ∈ Finset.range n, R.coeff i * x ^ i = ∑ i ∈ Finset.range M, coupCoeff q a h i * x ^ i +
      ∑ i ∈ Finset.Ico M n, R.coeff i * x ^ i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ n)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hcoup i (Finset.mem_range.1 hi)]
  have htail : |∑ i ∈ Finset.Ico M n, R.coeff i * x ^ i| ≤ n * C₂ * x ^ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C₂ * x ^ M) fun i hi => ?_).trans ?_)
    · rw [Finset.mem_Ico] at hi
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      exact mul_le_mul (hcR i hi.2) (pow_le_pow_of_le_one hx0 hx1 hi.1) (pow_nonneg hx0 _) hC₂
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc]
      have : ((n - M : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      gcongr
  have h1 := hclose x (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0, hev, hsplit] at h1
  have h2 := abs_add_le ((1 + ∑ i ∈ Finset.Icc 1 q, a i * x ^ i) ^ ((1 : ℤ) - h) -
    (∑ i ∈ Finset.range M, coupCoeff q a h i * x ^ i + ∑ i ∈ Finset.Ico M n, R.coeff i * x ^ i))
    (∑ i ∈ Finset.Ico M n, R.coeff i * x ^ i)
  rw [show ∀ b c d : ℝ, b - (c + d) + d = b - c from fun b c d => by ring] at h2
  have h3 : 0 ≤ C₂ * x ^ M := by positivity
  linarith

/-- One weight: the sum over the degrees and the indices of `jetComb` is a sum over the triples of that weight. -/
private theorem one_weight (q : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (f0 : ∀ h i, f h i 0 = 0) (fq : ∀ h i d, q < h → f h i d = 0)
    {w : ℕ} (hw : w ≤ 2 * q + 3) :
    ∑ d ∈ (Finset.Icc 1 w).filter (fun d => (w - d) % 2 = 0), ∑ i ∈ Finset.range ((w - d) / 2 + 1),
        f ((w - d) / 2 - i) i d =
      ∑ p ∈ Finset.range (q + 1) ×ˢ Finset.range (q + 2) ×ˢ Finset.range (2 * q + 4),
        if 2 * p.1 + 2 * p.2.1 + p.2.2 = w then f p.1 p.2.1 p.2.2 else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ((w - x.1) / 2 - x.2, x.2, x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨d, i⟩ h hne
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at h
    have h1 : ¬ q < (w - d) / 2 - i := fun h' => hne (fq _ _ _ h')
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨d, i⟩ _ _ ⟨d', i'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · rintro ⟨h, i, d⟩ hp hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 : d ≠ 0 := fun h' => hne (by rw [h']; exact f0 _ _)
    have h2 : (w - d) / 2 - i = h := by omega
    refine ⟨⟨d, i⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      omega
    · simp only [h2]
      exact hne
    · simp only [h2]
  · rintro ⟨d, i⟩ _ _
    rfl

/-- **The rearrangement of Step 1** (09:467-471): the terms of the weights `w = 2h + 2i + d ≤ 2q + 3`. -/
theorem weight_sum (q : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (f0 : ∀ h i, f h i 0 = 0) (f1 : ∀ h i, f h i 1 = 0)
    (fq : ∀ h i d, q < h → f h i d = 0) (s : ℝ) :
    s ^ 2 * f 0 0 2 + ∑ j ∈ Finset.Icc 1 (2 * q + 1), s ^ (j + 2) *
        ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
          ∑ i ∈ Finset.range ((j + 2 - d) / 2 + 1), f ((j + 2 - d) / 2 - i) i d =
      ∑ h ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (q + 2), ∑ d ∈ Finset.range (2 * q + 4),
        if 2 * h + 2 * i + d < 2 * q + 4 then s ^ (2 * h + 2 * i + d) * f h i d else 0 := by
  classical
  simp only [← Finset.sum_product']
  set T := Finset.range (q + 1) ×ˢ Finset.range (q + 2) ×ˢ Finset.range (2 * q + 4) with hT
  have hj : ∀ j ∈ Finset.Icc 1 (2 * q + 1), s ^ (j + 2) *
        ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
          ∑ i ∈ Finset.range ((j + 2 - d) / 2 + 1), f ((j + 2 - d) / 2 - i) i d =
      ∑ p ∈ T, if 2 * p.1 + 2 * p.2.1 + p.2.2 = j + 2 then s ^ (j + 2) * f p.1 p.2.1 p.2.2 else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [one_weight q f f0 fq (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hj, Finset.sum_comm]
  have h2 : s ^ 2 * f 0 0 2 = ∑ p ∈ T, if p = (0, 0, 2) then s ^ 2 * f 0 0 2 else 0 := by
    rw [Finset.sum_ite_eq' T, if_pos (by simp [hT])]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h, i, d⟩ := p
  simp only [hT, Finset.mem_product, Finset.mem_range] at hp
  simp only [Prod.mk.injEq]
  by_cases hd0 : d = 0
  · subst hd0
    simp [f0]
  by_cases hd1 : d = 1
  · subst hd1
    simp [f1]
  by_cases hw : 2 * h + 2 * i + d = 2
  · obtain ⟨rfl, rfl, rfl⟩ : h = 0 ∧ i = 0 ∧ d = 2 := by omega
    rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos (by omega), Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact if_neg (by omega)
  rw [if_neg (by omega), zero_add]
  split_ifs with hlt
  · rw [Finset.sum_eq_single (2 * h + 2 * i + d - 2)]
    · rw [if_pos (by omega), show 2 * h + 2 * i + d - 2 + 2 = 2 * h + 2 * i + d by omega]
    · intro j _ hne
      exact if_neg (by omega)
    · intro hn
      exact absurd (Finset.mem_Icc.2 (by omega)) hn
  · refine Finset.sum_eq_zero fun j hj => if_neg ?_
    rw [Finset.mem_Icc] at hj
    omega

end YMFlow.M2.Proofs.OneStep
