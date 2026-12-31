module

public import Phi44Eps.Proofs.S1314.Sources.PairFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mean of `⟨h,φ⟩` as a function of the source `h`

Paper `paper/phi44eps.tex`, lines 5404–5418. For the Ising model the derivative of `log Z_R` in `b` contains `h ↦ E_h[⟨h,φ⟩] = ∂_t log Z(th)|_{t=1}`. Through its derivatives this is
`eulerJet W n h q = n ∂ⁿW(h)[q] + ∑_x h(x) ∂ⁿ⁺¹W(h)[q,δ_x]`, `W = log Z`. The sum converges absolutely, with bounds of every power. If the laws move with the rate `K`, then `eulerJet W` solves the linear equation up to the
term `-2 E_h[½⟨φ,Kφ⟩]` (`hasDerivAt_eulerJet`).
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ι : Type*} {s : Set ι} {T : ι → SourceJet} {p n : ℕ} {h : Field}

/-- The derivatives of the function `T` with one more direction `u`. -/
@[expose] def shiftJet (T : SourceJet) (u : Field) : SourceJet := fun n h q => T (n + 1) h (Fin.snoc (α := fun _ => Field) q u)

/-- One term of `∑_x h(x) ∂ⁿ⁺¹T(h)[q,δ_x]`, written as a sum over two sites. -/
@[expose] noncomputable def sourceTerm (T : SourceJet) (y : Site × Site) : SourceJet := fun n h q => if y.1 = y.2 then h y.1 * shiftJet T (Pi.single y.1 1) n h q else 0

/-- The derivatives of `h ↦ ∂_t T(th)|_{t=1}`. -/
@[expose] noncomputable def eulerJet (T : SourceJet) : SourceJet := fun n h q => n * T n h q + ∑' y, sourceTerm T y n h q

theorem tsum_diagonal (G : Site → ℝ) : ∑' y : Site × Site, (if y.1 = y.2 then G y.1 else 0) = ∑' x, G x := by
  have hi : Function.Injective fun x : Site => (x, x) := fun x y hxy => (Prod.ext_iff.1 hxy).1
  rw [← hi.tsum_eq (f := fun y : Site × Site => if y.1 = y.2 then G y.1 else 0) fun y hy => ?_]
  · simp
  · by_contra hne
    refine hy (ite_eq_right fun e => hne ⟨y.1, Prod.ext rfl e⟩)

theorem eulerJet_eq (T : SourceJet) (q : Fin n → Field) : eulerJet T n h q = n * T n h q + ∑' x, h x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) := by
  rw [eulerJet]
  exact congrArg _ (tsum_diagonal fun x => h x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)))

theorem linear_shiftJet {T : SourceJet} (hT : IsLinearAt T (n + 1) h) {u : Field} (hu : u.support.Finite) : LinearDir fun q : Fin n → Field => shiftJet T u n h q := fun q hq i v w a b hv hw => by
  have hup (w : Field) : (Fin.snoc (α := fun _ => Field) (Function.update q i w) u : Fin (n + 1) → Field) = Function.update (Fin.snoc (α := fun _ => Field) q u) i.castSucc w := by rw [Fin.snoc_update]
  simp only [shiftJet, hup]
  exact hT _ (finite_snoc' hq hu) _ _ _ _ _ hv hw

theorem linear_sourceTerm {T : SourceJet} (hT : IsLinearAt T (n + 1) h) (y : Site × Site) : LinearDir fun q : Fin n → Field => sourceTerm T y n h q := by
  by_cases hy : y.1 = y.2
  · simp only [sourceTerm, hy, ite_true]
    exact linearDir_const_mul (linear_shiftJet hT (finite_support_single _)) _
  · simp only [sourceTerm, hy, ite_false]
    exact fun q _ i u v a b _ _ => by simp

/-- **The terms with the source have a common summable majorant.** -/
theorem majorized_sourceTerm (hT : RapidFam s T p) : Majorized s (fun r y => sourceTerm (T r) y) (p + 1) := fun n hn N => by
  obtain ⟨C, hC⟩ := hT (n + 1) (Nat.le_add_left 1 n) (N + 5)
  refine ⟨|C|, abs_nonneg C, fun r hr A hA h hh x i y => ?_⟩
  have h3 := size_nonneg hA (p + 1) N x i
  by_cases hy : y.1 = y.2
  swap
  · simp only [sourceTerm, hy, ite_false, abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg C) h3) (pairDecay_nonneg _ _)
  have hA0 := one_pos.trans_le hA
  let x' : Fin (n + 1) → Site := Fin.snoc (α := fun _ => Site) x y.1
  have hi : x' i.castSucc = x i := Fin.snoc_castSucc (α := fun _ => Site) _ _ _
  have hl : x' (Fin.last n) = y.1 := Fin.snoc_last (α := fun _ => Site) _ _
  have h1 := (hC r hr).bound A hA h hh x' i.castSucc
  rw [hi, deltas_snoc] at h1
  have hw := siteWeight_pos (x i)
  have hd0 : 0 < 1 + siteDiam x' := one_pos.trans_le (one_le_diam x')
  have hd1 : 0 < 1 + siteDiam x := one_pos.trans_le (one_le_diam x)
  have h4 : siteWeight (y.1 - x i) ≤ 1 + siteDiam x' := by simpa only [hi, hl] using weight_sub_le_diam x' (Fin.last n) i.castSucc
  have h5 : ((1 + siteDiam x') ^ 4)⁻¹ ≤ decay4 (y.1 - x i) := by simpa only [hi, hl] using inv_diam_le_decay4 x' (Fin.last n) i.castSucc
  have h6 : ((1 + siteDiam x') ^ N)⁻¹ ≤ ((1 + siteDiam x) ^ N)⁻¹ := inv_anti₀ (pow_pos hd1 N) (pow_le_pow_left₀ hd1.le (add_le_add le_rfl (diam_snoc_le x y.1)) N)
  have h7 : |h y.1| ≤ A * (siteWeight (x i) * (1 + siteDiam x')) := (hh y.1).trans (mul_le_mul_of_nonneg_left ((weight_le_mul_sub _ (x i)).trans (mul_le_mul_of_nonneg_left h4 hw.le)) hA0.le)
  have h8 : decay4 (y.1 - x i) ≤ pairDecay (x i) y := by
    have e : decay4 (y.1 - y.2) = 1 := by simp [hy, decay4, siteWeight, siteNorm_eq]
    unfold pairDecay
    rw [e, mul_one, mul_one]
    have := decay4_nonneg (y.1 - x i)
    have := decay4_nonneg (y.2 - x i)
    nlinarith [mul_nonneg (decay4_nonneg (y.1 - x i)) (decay4_nonneg (y.2 - x i))]
  have hd4 := decay4_nonneg (y.1 - x i)
  simp only [sourceTerm, hy, ite_true, abs_mul]
  rw [← hy]
  calc |h y.1| * |shiftJet (T r) (Pi.single y.1 1) n h (deltas x)|
      ≤ A * (siteWeight (x i) * (1 + siteDiam x')) * (|C| * A ^ p * (siteWeight (x i) ^ p * ((1 + siteDiam x') ^ (N + 5))⁻¹)) := by
        refine mul_le_mul h7 (h1.trans ?_) (abs_nonneg _) (by positivity)
        gcongr
        exact le_abs_self C
    _ = |C| * (A ^ (p + 1) * siteWeight (x i) ^ (p + 1)) * (((1 + siteDiam x') ^ N)⁻¹ * ((1 + siteDiam x') ^ 4)⁻¹) := by field_simp; ring
    _ ≤ |C| * (A ^ (p + 1) * siteWeight (x i) ^ (p + 1)) * (((1 + siteDiam x) ^ N)⁻¹ * pairDecay (x i) y) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h6 (h5.trans h8) (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold size; ring

theorem rapid_degree (hT : RapidFam s T p) : RapidFam s (fun r n h q => (n : ℝ) * T r n h q) p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT.const_mul (c := fun _ => (n : ℝ)) (c₀ := n) (fun _ _ => by simp) n hn N
  exact ⟨C, fun r hr => ⟨(hC r hr).nonneg, (hC r hr).bound⟩⟩

theorem rapid_eulerJet (hT : RapidFam s T p) : RapidFam s (fun r => eulerJet (T r)) (p + 1) :=
  ((rapid_degree hT).mono (Nat.le_succ p)).add (majorized_sourceTerm hT).rapid

theorem rapid_shiftJet (hT : RapidFam s T p) (z : Site) : RapidFam s (fun r => shiftJet (T r) (Pi.single z 1)) p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT (n + 1) (Nat.le_add_left 1 n) N
  refine ⟨C, fun r hr => ⟨(hC r hr).nonneg, fun A hA h hh x i => ?_⟩⟩
  have hA0 := one_pos.trans_le hA
  have h1 := (hC r hr).bound A hA h hh (Fin.snoc (α := fun _ => Site) x z) i.castSucc
  rw [Fin.snoc_castSucc (α := fun _ => Site), deltas_snoc] at h1
  have hd1 : 0 < 1 + siteDiam x := one_pos.trans_le (one_le_diam x)
  have h6 := inv_anti₀ (pow_pos hd1 N) (pow_le_pow_left₀ hd1.le (add_le_add le_rfl (diam_snoc_le x z)) N)
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (pow_nonneg (siteWeight_pos _).le _)) (mul_nonneg (hC r hr).nonneg (pow_nonneg hA0.le _)))

end Phi44Eps.Proofs.SourceFlow
