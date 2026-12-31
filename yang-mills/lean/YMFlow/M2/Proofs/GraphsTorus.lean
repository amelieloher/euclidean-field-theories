module

public import YMFlow.M2.Proofs.GraphsTorus.Final
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Series.Series06

/-!
# l.graphs (iv): the coefficients of `G'_{h,l}` on a torus and on `ℤ⁴`

The torus recursion with `Γ^Λ`, `J^Λ` and the seeds `P_L Y` is the periodisation of a recursion on
`ℤ⁴` whose kernels differ from `U_{j,k,d}` by `O(e^{-r L_f/2})` (the trace error, x.heatops `TraceErr`); the
substitution commutes with the periodisation, and at a tuple of diameter at most `L_c/2` the periodic coefficient
differs from that of `ℤ⁴` by the lifts of fine diameter at least `L_f/2`. Constants: `c = r/2`,
`r = min(ν/2, c₁/4)` with `c₁` of l.fluctuation; the helper files `GraphsTorus/*.lean` hold the stages.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

theorem GprimeT_eq {N : ℕ} {ε : ℝ} {K : Construction N ε} {H : HaarChart N} {q : ℕ} {Kq : Kern}
    {G : ℕ → (l : ℕ) → Form N l} {Lc Lf : ℕ+} {h l : ℕ} (hl : 1 ≤ l) (h1 : 1 ≤ l + 2 * h - 2) :
    GprimeT K H q Kq G Lc Lf h l =
      heatOut (gammaTor K Kq Lc Lf) (jTor K Kq Lc Lf) (seedT K H q G Lc Lf) (l + 2 * h - 2) l := by
  unfold GprimeT
  rw [if_neg (by omega), if_neg (by omega)]

/-- **l.graphs (iv)**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Vertices.Stmt N ε K) →
    (_root_.YMFlow.M2.HeatOps.Stmt N) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
      _root_.YMFlow.M2.GraphsTorus.Stmt N ε K := by
  intro N ε K hV hO hF n η ν hη hη1 hν
  obtain ⟨c₁, C₁, hc₁, hFl⟩ := hF η ν hη hη1 hν
  have hr : 0 < min (ν / 2) (c₁ / 4) := lt_min (by linarith) (by linarith)
  set r := min (ν / 2) (c₁ / 4) with hrdef
  have hr2ν : 2 * r ≤ ν := by have := min_le_left (ν / 2) (c₁ / 4); linarith
  have hrc : 2 * r < c₁ := by have := min_le_right (ν / 2) (c₁ / 4); linarith
  obtain ⟨CTE, hCTE⟩ := hO.2.2.2.2.2.2.2 r c₁ C₁ hr (by linarith)
  obtain ⟨M₀, hM₀, hseed⟩ := Lib.OneStep.seed_bound (K := K) hV n hη (by linarith : (0 : ℝ) ≤ 2 * r) hr2ν
  refine ⟨r / 2, Cc N n c₁ C₁ r M₀ CTE, by positivity, ?_⟩
  intro H q Kq G Lc Lf hKq hG hL
  have hFb := hFl Kq hKq
  have hC := Lib.Series.nonneg_C₁ hFb.1
  have hC2 := C2c_nonneg (n := n) (c₁ := c₁) (r := r) (CTE := CTE) hC hM₀
  have hm : ∀ ρ, 0 ≤ Lib.Misc.mc c₁ C₁ ρ := fun ρ => by have := Lib.Misc.Sp_nonneg (c₁ - ρ); unfold Lib.Misc.mc; positivity
  have hmS : 1 ≤ 1 + Lib.Misc.mc c₁ C₁ r := by have := hm r; linarith
  have hB : ∀ k, 0 ≤ B2c n c₁ C₁ r M₀ k := fun k => Lib.Resolvent.bnd_nonneg hC (hm _) hM₀ k
  have he : 0 ≤ eSc n c₁ C₁ r M₀ CTE := eB_nonneg hC (mul_nonneg hC (Lib.Misc.Sp_nonneg _)) (hm r) hB
    (fun k => mul_nonneg (abs_nonneg _) (hB k)) _
  set x := Real.exp (-(r / 2 * (Lf : ℝ)))
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hexp : Real.exp (-(r * (Lf : ℝ) / 2)) = x := by congr 1; ring
  have hp2 : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n → ∀ s : Fin l → Link ℤ × LieIdx N,
      2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ) →
        |GprimeT K H q Kq G Lc Lf h l (fun i => (projLink Lc (s i).1, (s i).2)) -
          heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l s| ≤ C2c n c₁ C₁ r M₀ CTE * x := by
    intro h l hl h1 h2 s hs
    rw [GprimeT_eq hl h1]
    refine (torus_close hO hV hν hc₁ hr hrc hCTE hM₀ hseed hKq hFb hG hL h1 h2 hl s hs).trans ?_
    rw [hexp]
    exact const_le (by omega) hmS (hB _) he hx
  set D : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hD : 1 ≤ (D + 1) ^ (n + 2) := one_le_pow₀ (by linarith)
  have hCC : C2c n c₁ C₁ r M₀ CTE * x ≤ Cc N n c₁ C₁ r M₀ CTE * x :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC2 hD) hx
  refine ⟨domain_of hν.le hG hL, fun h l hl h1 h2 s hs => ?_, fun h l hl h1 h2 es hes => ?_⟩
  · rw [Lib.Misc.GprimeZ_eq hl h1, Lib.Misc.coordZ_toForm]
    exact (hp2 h l hl h1 h2 s hs).trans hCC
  · rw [Lib.Misc.GprimeZ_eq hl h1, Lib.Misc.toForm_sub]
    refine (Lib.Misc.norm_toForm_le _ es).trans ?_
    refine (Finset.sum_le_sum fun α _ => hp2 h l hl h1 h2 (fun i => (es i, α i)) hes).trans ?_
    have hcard : ((Fintype.card (Fin l → LieIdx N) : ℕ) : ℝ) = D ^ l := by
      rw [Fintype.card_fun, Fintype.card_fin l, Nat.cast_pow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hpow : D ^ l ≤ (D + 1) ^ (n + 2) :=
      (pow_le_pow_left₀ hD0 (by linarith) l).trans (pow_le_pow_right₀ (by linarith) (by omega))
    unfold Cc
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hC2 hx)

end YMFlow.M2.Proofs.GraphsTorus
