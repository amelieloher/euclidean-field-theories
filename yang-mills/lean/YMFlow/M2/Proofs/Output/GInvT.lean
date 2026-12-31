module

public import YMFlow.M2.Proofs.Output.GaugeC
public import YMFlow.M2.Proofs.Output.Scal
public import YMFlow.M2.Proofs.Output.Poly
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Taylor.Taylor24

/-!
# Gauge invariance of the torus coefficients

On the torus of side `L_c`, `Q_{h,d}(y) = G'^Λ_{h,d}(y, …, y)` (`QT`, the polynomial of the kernel `GprimeT`), and
`P_j = Σ_{d} (1/d!) Q_{(j+2-d)/2, d}` (`torusPj_eq_QT`). With `s² Σ_{j ≤ J} s^j (P_j(s⁻¹y) - P_j(s⁻¹y')) =
Σ_h s^{2h} Σ_{d ≤ J+2-2h} (1/d!) (Q_{h,d}(y) - Q_{h,d}(y'))` (`sum_reindex`), Step 3 (`torus_gauge_bound`) and the
scaling argument (`scal_coeff`) give: for every `n ≥ 1` the coefficients of `t^k`, `k ≤ n`, of
`Σ_{d=1}^n (1/d!) (Q_{h,d}((tB)^{tψ}) - Q_{h,d}(tB))` vanish (`torus_gaugeInv`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `G'^Λ_{h,d}(y, …, y)` on the torus of side `L_c`. -/
@[expose] def QT (K : Construction N ε) (H : HaarChart N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (h d : ℕ) (y : Field (Torus Lc) (Lie N)) : ℝ :=
  Lib.Taylor.formE (GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d) y

theorem QT_zero_one (K : Construction N ε) (H : HaarChart N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (y : Field (Torus Lc) (Lie N)) : QT K H W Lc 0 1 y = 0 := by
  have : GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) 0 1 = 0 := by
    funext s
    simp [GprimeT, primeCoord]
  simp [QT, this, Lib.Taylor.formE]

theorem QT_smul (K : Construction N ε) (H : HaarChart N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (h d : ℕ) (r : ℝ) (y : Field (Torus Lc) (Lie N)) :
    QT K H W Lc h d (r • y) = r ^ d * QT K H W Lc h d y :=
  Lib.Taylor.formE_smul _ _ _

theorem contDiff_QT (K : Construction N ε) (H : HaarChart N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (h d : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (QT K H W Lc h d) :=
  contDiff_polyK _

/-- `P^Λ_j` by the coefficient polynomials. -/
theorem torusPj_eq_QT (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) (j : ℕ)
    (y : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j y =
      ∑ d ∈ degSet j, ((d.factorial : ℝ))⁻¹ * QT K H W Lc ((j + 2 - d) / 2) d y := by
  rcases eq_or_ne j 0 with rfl | hj
  · have hd : degSet 0 = {2} := by decide
    rw [hd, Finset.sum_singleton, torusPj_zero_eq]
    simp only [QT, GprimeT]
    rw [if_neg (by norm_num), if_pos ⟨by norm_num, le_rfl⟩, Lib.Taylor.formE_primeCoord]
    simp [torusKprime]
  · rw [torusPj_eq_sum K hP W H Lc hcl hj]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h1, h2, h3⟩ := mem_degSet.1 hd
    congr 1
    simp only [QT, GprimeT]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2
    omega

theorem abs_polyK_le {Co : Type} [Fintype Co] {d : ℕ} (F : CKern Co N d) (y : Co → Lie N) :
    |Lib.Taylor.formE F y| ≤ (∑ c : Fin d → Co, ∑ α : Fin d → LieIdx N, |F (fun i => (c i, α i))|) * ‖y‖ ^ d := by
  unfold Lib.Taylor.formE
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  calc ∏ i, |inner ℝ (lieBasis N (α i)) (y (c i))| ≤ ∏ _i : Fin d, ‖y‖ :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [(lieBasis N).orthonormal.1 (α i), one_mul]
          exact norm_le_pi_norm y (c i)
    _ = ‖y‖ ^ d := by simp

theorem contDiffAt_QT_sub (hN : 0 < N) (K : Construction N ε) (H : HaarChart N) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (B : Field (Torus Lc) (Lie N))
    (ψ : Pt (Torus Lc) → Lie N) (h d n : ℕ) :
    ContDiffAt ℝ n (fun t => QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B)) 0 := by
  have h1 : ContDiffAt ℝ n (gcurve B ψ) 0 :=
    (contDiffAt_gcurve hN B ψ).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ n (fun t : ℝ => t • B) 0 := (contDiff_id.smul contDiff_const).contDiffAt
  exact ((contDiff_QT K H W Lc h d).contDiffAt.comp 0 h1).sub
    ((contDiff_QT K H W Lc h d).contDiffAt.comp 0 h2)

/-- The terms of degree `d` have no Taylor coefficients below `d`. -/
theorem taylorCoeff_QT_sub (hN : 0 < N) (K : Construction N ε) (H : HaarChart N) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (B : Field (Torus Lc) (Lie N))
    (ψ : Pt (Torus Lc) → Lie N) (h d k : ℕ) (hk : k < d) :
    taylorCoeff k (fun t => QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B)) = 0 := by
  obtain ⟨K', δ, hδ, hK'⟩ := gcurve_bound hN B ψ
  set F := GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d
  set A := ∑ c : Fin d → Link (Torus Lc), ∑ α : Fin d → LieIdx N, |F (fun i => (c i, α i))|
  have hA : 0 ≤ A := by positivity
  refine taylorCoeff_eq_zero_of_le (contDiffAt_QT_sub hN K H W Lc B ψ h d d) (C := A * |K'| ^ d + A * ‖B‖ ^ d)
    hδ (fun t ht htδ => ?_) k hk
  have hγ : ‖gcurve B ψ t‖ ≤ |K'| * t :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f =>
      (hK' t ht htδ f).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le)
  have e1 : |QT K H W Lc h d (gcurve B ψ t)| ≤ A * |K'| ^ d * t ^ d := by
    refine (abs_polyK_le F _).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hγ d) hA
  have e2 : |QT K H W Lc h d (t • B)| ≤ A * ‖B‖ ^ d * t ^ d := by
    refine (abs_polyK_le F _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
    nlinarith [pow_nonneg ht.le d, pow_nonneg (norm_nonneg B) d]
  calc |QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B)|
      ≤ |QT K H W Lc h d (gcurve B ψ t)| + |QT K H W Lc h d (t • B)| := abs_sub _ _
    _ ≤ A * |K'| ^ d * t ^ d + A * ‖B‖ ^ d * t ^ d := add_le_add e1 e2
    _ = (A * |K'| ^ d + A * ‖B‖ ^ d) * t ^ d := by ring

/-- The reindexing `(j, d) ↦ (h, d)`, `j + 2 = d + 2h`. -/
theorem sum_reindex (J : ℕ) (G : ℕ → ℕ → ℝ) (hG : G 0 1 = 0) :
    ∑ j ∈ range (J + 1), ∑ d ∈ degSet j, G ((j + 2 - d) / 2) d =
      ∑ h ∈ range (J + 2), ∑ d ∈ Icc 1 (J + 2 - 2 * h), G h d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨(x.1 + 2 - x.2) / 2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, d⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨a, b, e⟩ := mem_degSet.1 h2
    omega
  · rintro ⟨j, d⟩ hx _ ⟨j', d'⟩ hx' _ hxy
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hx'
    obtain ⟨a, b, e⟩ := mem_degSet.1 hx.2
    obtain ⟨a', b', e'⟩ := mem_degSet.1 hx'.2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
    obtain ⟨h1, rfl⟩ := hxy
    have : j = j' := by omega
    rw [this]
  · rintro ⟨h, d⟩ hy hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
    have hhd : ¬ (h = 0 ∧ d = 1) := by
      rintro ⟨rfl, rfl⟩
      exact hne hG
    refine ⟨⟨d + 2 * h - 2, d⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      refine ⟨by omega, mem_degSet.2 ⟨by omega, by omega, by omega⟩⟩
    · simp only [ne_eq]
      have : (d + 2 * h - 2 + 2 - d) / 2 = h := by omega
      rw [this]
      exact hne
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      omega
  · intro x _ _
    rfl

/-- **The algebraic identity**: `s² Σ_{j ≤ J} s^j (P_j(s⁻¹y) - P_j(s⁻¹y'))` by the coefficient polynomials. -/
theorem alg_identity (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) (J : ℕ) {s : ℝ} (hs : s ≠ 0)
    (y y' : Field (Torus Lc) (Lie N)) :
    s ^ 2 * ∑ j ∈ range (J + 1), s ^ j * (torusPj K W H (K.fineSide Lc) j (s⁻¹ • y) -
        torusPj K W H (K.fineSide Lc) j (s⁻¹ • y')) =
      ∑ h ∈ range (J + 2), s ^ (2 * h) * ∑ d ∈ Icc 1 (J + 2 - 2 * h),
        ((d.factorial : ℝ))⁻¹ * (QT K H W Lc h d y - QT K H W Lc h d y') := by
  set G : ℕ → ℕ → ℝ := fun h d =>
    s ^ (2 * h) * (((d.factorial : ℝ))⁻¹ * (QT K H W Lc h d y - QT K H W Lc h d y')) with hGdef
  have e1 : ∀ j ∈ range (J + 1), s ^ 2 * (s ^ j * (torusPj K W H (K.fineSide Lc) j (s⁻¹ • y) -
      torusPj K W H (K.fineSide Lc) j (s⁻¹ • y'))) = ∑ d ∈ degSet j, G ((j + 2 - d) / 2) d := by
    intro j _
    rw [torusPj_eq_QT K hP W H Lc hcl, torusPj_eq_QT K hP W H Lc hcl, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨a, b, e⟩ := mem_degSet.1 hd
    have hm : 2 + j = 2 * ((j + 2 - d) / 2) + d := by omega
    have hpow : s ^ 2 * s ^ j * (s⁻¹) ^ d = s ^ (2 * ((j + 2 - d) / 2)) := by
      rw [← pow_add, hm, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
    simp only [hGdef, QT_smul]
    rw [← hpow]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl e1, sum_reindex J G (by simp [hGdef, QT_zero_one])]
  exact Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]

theorem contDiffAt_sumQT (hN : 0 < N) (K : Construction N ε) (H : HaarChart N) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (B : Field (Torus Lc) (Lie N))
    (ψ : Pt (Torus Lc) → Lie N) (h : ℕ) (S : Finset ℕ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => ∑ d ∈ S, ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B))) 0 :=
  ContDiffAt.sum fun d _ => contDiffAt_const.mul (contDiffAt_QT_sub hN K H W Lc B ψ h d n)

/-- **Gauge invariance up to order `n` on a torus.** -/
theorem torus_gaugeInv (K : Construction N ε) (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) (B : Field (Torus Lc) (Lie N)) (ψ : Pt (Torus Lc) → Lie N)
    (h n : ℕ) (hn : 1 ≤ n) :
    ∀ k ≤ n, taylorCoeff k (fun t => ∑ d ∈ Icc 1 n, ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B))) = 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hcl := class_of hy.hDN W hW
  have hP := hy.hHG.1
  intro k hk
  by_cases h01 : h = 0 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h01
    have : (fun t : ℝ => ∑ d ∈ Icc 1 1, ((d.factorial : ℝ))⁻¹ *
        (QT K H W Lc 0 d (gcurve B ψ t) - QT K H W Lc 0 d (t • B))) = fun _ => 0 := by
      funext t
      simp [QT_zero_one]
    rw [this]
    simp [taylorCoeff]
  obtain ⟨J, hJ1, hJn, hJh⟩ : ∃ J, 1 ≤ J ∧ n + 2 * h ≤ J + 2 ∧ 2 * h ≤ J + 1 :=
    ⟨max 1 (n + 2 * h - 2), le_max_left _ _, by omega, by omega⟩
  set E : ℕ → ℝ → ℝ := fun h' t => ∑ d ∈ Icc 1 (J + 2 - 2 * h'), ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h' d (gcurve B ψ t) - QT K H W Lc h' d (t • B)) with hEdef
  have hE : ∀ h' ∈ range (J + 1 + 1), ContDiffAt ℝ (↑(J + 2) + 1) (E h') 0 := by
    intro h' _
    have := contDiffAt_sumQT hN K H W Lc B ψ h' (Icc 1 (J + 2 - 2 * h')) (J + 3)
    exact_mod_cast this
  have hb : ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ →
      |∑ h' ∈ range (J + 1 + 1), s ^ (2 * h') * E h' (l * s)| ≤ C * s ^ (J + 2 + 1) := by
    intro l hl _
    obtain ⟨C, s₀, hs₀, hC⟩ := torus_gauge_bound K hy.hL W hW H Lc hJ1 (l • B) (l • ψ)
    refine ⟨C, s₀, hs₀, fun s hs hss => ?_⟩
    have e := alg_identity K hP W H Lc hcl J hs.ne' (gcurve B ψ (l * s)) ((l * s) • B)
    have e2 : s⁻¹ • (l * s) • B = l • B := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [e2] at e
    have hC' := hC s hs hss
    rw [gcurve_smul] at hC'
    have e3 : ∑ h' ∈ range (J + 1 + 1), s ^ (2 * h') * E h' (l * s) =
        s ^ 2 * ∑ j ∈ range (J + 1), s ^ j * (torusPj K W H (K.fineSide Lc) j
          (s⁻¹ • gcurve B ψ (l * s)) - torusPj K W H (K.fineSide Lc) j (l • B)) := by
      rw [e]
    rw [e3, abs_mul, abs_of_nonneg (by positivity)]
    calc s ^ 2 * |∑ j ∈ range (J + 1), s ^ j * (torusPj K W H (K.fineSide Lc) j
          (s⁻¹ • gcurve B ψ (l * s)) - torusPj K W H (K.fineSide Lc) j (l • B))|
        ≤ s ^ 2 * (C * s ^ (J + 1)) := mul_le_mul_of_nonneg_left hC' (by positivity)
      _ = C * s ^ (J + 2 + 1) := by ring
  have key := scal_coeff (J + 1) (J + 2) E hE hb h (by rw [Finset.mem_range]; omega) k (by omega)
  set M := J + 2 - 2 * h
  have hnM : n ≤ M := by omega
  have hIcc : ∀ m : ℕ, Icc 1 m = Ioc 0 m := fun m => by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  set T : ℝ → ℝ := fun t => ∑ d ∈ Ioc n M, ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B))
  have hsplit : (fun t => ∑ d ∈ Icc 1 n, ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h d (gcurve B ψ t) - QT K H W Lc h d (t • B))) = fun t => E h t - T t := by
    funext t
    simp only [hEdef, T]
    rw [hIcc, hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) hnM]
    ring
  have hT : taylorCoeff k T = 0 := by
    rw [Lib.Taylor.taylorCoeff_sum_Output _ _ k fun d _ => contDiffAt_const.mul (contDiffAt_QT_sub hN K H W Lc B ψ h d k)]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    refine (Lib.Taylor.taylorCoeff_const_mul _ (fun t => QT K H W Lc h d (gcurve B ψ t) -
      QT K H W Lc h d (t • B)) k).trans ?_
    rw [taylorCoeff_QT_sub hN K H W Lc B ψ h d k (by omega), mul_zero]
  rw [hsplit, (@Lib.Taylor.taylorCoeff_sub_CriticalField _ _ k (contDiffAt_sumQT hN K H W Lc B ψ h _ k))
    (contDiffAt_sumQT hN K H W Lc B ψ h _ k), key, hT, sub_zero]

end YMFlow.M2.Proofs.Output
