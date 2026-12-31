module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Phi44Eps.Proofs.Foundations.LeeYang.Rearrangement
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The functions `e^{vz²/2} ∏_j (1 + u_j z²)` and their limits

Paper `paper/phi44eps.tex`, e.ferro.LY (line 837); the analytic part of `Phi44Eps.NewmanProductLimit.Stmt` and `Phi44Eps.NewmanProductSigns.Stmt`.

* `newmanTransform v u z = e^{vz²/2} ∏_j (1 + u_j z²)`.
* `IsNewmanFunction B F`: `F = newmanTransform v u` with `v ≥ 0`, `u_j ≥ 0` and `v + 2 ∑_j u_j ≤ B`.
* `IsNewmanFunction.of_tendsto`: the class with a fixed `B` is closed under pointwise limits.
* `IsNewmanFunction.one`, `.factor`, `.mul`, `.prod`: the class contains `1` and `1 + uz²`, and is closed under finite products.

Proof of the limit. In decreasing order `u_{k,j} ≤ B/(2(j+1))`. With `s_k = v_k + 2∑_j u_{k,j}` the function is `e^{s_k z²/2} ∏_j (1 + u_{k,j}z²) e^{-u_{k,j}z²}`, and
every factor differs from `1` by at most `K/(j+1)²`. So one can pass to the limit in all parameters along an ultrafilter, for every `z` at once; no logarithm and no
locally uniform convergence is needed. The limit of `s_k` is at least `2∑_j u_j`, and the difference is `v`.
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.LeeYang

/-- `e^{vz²/2} ∏_j (1 + u_j z²)` (e.ferro.LY, line 837). -/
@[expose] noncomputable def newmanTransform (v : ℝ) (u : ℕ → ℝ) (z : ℂ) : ℂ := Complex.exp (v * z ^ 2 / 2) * ∏' j, (1 + (u j : ℂ) * z ^ 2)

/-- `F(z) = e^{vz²/2} ∏_j (1 + u_j z²)` with `v ≥ 0`, `u_j ≥ 0` and `v + 2 ∑_j u_j ≤ B`. -/
@[expose] def IsNewmanFunction (B : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ (v : ℝ) (u : ℕ → ℝ), 0 ≤ v ∧ (∀ j, 0 ≤ u j) ∧ Summable u ∧ v + 2 * ∑' j, u j ≤ B ∧ ∀ z, F z = newmanTransform v u z

private theorem summable_norm_mul_sq {u : ℕ → ℝ} (hu : Summable u) (z : ℂ) : Summable fun j => ‖(u j : ℂ) * z ^ 2‖ := by
  simp only [norm_mul, Complex.norm_real]
  exact hu.norm.mul_right _

theorem multipliable_one_add_mul_sq {u : ℕ → ℝ} (hu : Summable u) (z : ℂ) : Multipliable fun j => 1 + (u j : ℂ) * z ^ 2 :=
  multipliable_one_add_of_summable (summable_norm_mul_sq hu z)

/-! ### Infinite products with a summable majorant -/

private theorem tendsto_tprod_one_add {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℕ → ℂ} {g : ℕ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ i j, ‖f i j‖ ≤ b j) (hl : ∀ j, Tendsto (fun i => f i j) l (𝓝 (g j))) :
    Tendsto (fun i => ∏' j, (1 + f i j)) l (𝓝 (∏' j, (1 + g j))) := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    exact (norm_nonneg _).trans (h i j)
  have hg : ∀ j, ‖g j‖ ≤ b j := fun j => le_of_tendsto' (hl j).norm fun i => h i j
  have hs : ∀ {c : ℕ → ℂ}, (∀ j, ‖c j‖ ≤ b j) → Summable (fun s : Finset ℕ => ∏ j ∈ s, c j) := fun hc =>
    summable_finsetProd_of_summable_norm (hb.of_nonneg_of_le (fun _ => norm_nonneg _) hc)
  simp only [fun i => tprod_one_add (hs (h i)), tprod_one_add (hs hg)]
  refine tendsto_tsum_of_dominated_convergence (summable_finsetProd_of_summable_nonneg hb0 hb) (fun s => tendsto_finsetProd s fun j _ => hl j)
    (Eventually.of_forall fun i s => ?_)
  rw [norm_prod]
  exact prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h i j

/-! ### The regularised product -/

/-- `(1 + w) e^{-w} - 1`, which is of the second order in `w`. -/
private noncomputable def regTerm (w : ℂ) : ℂ := (1 + w) * Complex.exp (-w) - 1

private theorem norm_regTerm_le {w : ℂ} {R : ℝ} (hR : ‖w‖ ≤ R) : ‖regTerm w‖ ≤ ‖w‖ ^ 2 * (1 + (1 + R) * Real.exp R) := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-w) 2
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, norm_neg] at h
  set r := Complex.exp (-w) - (1 + -w)
  have e : regTerm w = -w ^ 2 + (1 + w) * r := by simp only [regTerm, r]; ring
  have h1 : ‖1 + w‖ ≤ 1 + R := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hR
  calc ‖regTerm w‖ ≤ ‖w‖ ^ 2 + (1 + R) * (‖w‖ ^ 2 * Real.exp R) := by
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_pow, norm_mul]
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by ring

private theorem newmanTransform_eq (v : ℝ) {u : ℕ → ℝ} (hu : Summable u) (z : ℂ) :
    newmanTransform v u z = Complex.exp ((v + 2 * ∑' j, u j : ℝ) * z ^ 2 / 2) * ∏' j, (1 + regTerm (u j * z ^ 2)) := by
  have h1 := (multipliable_one_add_mul_sq hu z).hasProd
  have h2 : HasProd (fun j => Complex.exp (-(u j * z ^ 2))) (Complex.exp (-((∑' j, u j : ℝ) * z ^ 2))) :=
    (((Complex.hasSum_ofReal.2 hu.hasSum).mul_right (z ^ 2)).neg).cexp
  have h3 := (h1.mul h2).tprod_eq
  have e : ∀ j, 1 + regTerm (u j * z ^ 2) = (1 + (u j : ℂ) * z ^ 2) * Complex.exp (-(u j * z ^ 2)) := fun j => by rw [regTerm]; ring
  simp only [e]
  rw [h3, newmanTransform, mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-! ### Limits -/

private theorem exists_antitone {v B : ℝ} {u : ℕ → ℝ} (h0 : ∀ j, 0 ≤ u j) (hu : Summable u) (hB : v + 2 * ∑' j, u j ≤ B) :
    ∃ w : ℕ → ℝ, Antitone w ∧ (∀ j, 0 ≤ w j) ∧ Summable w ∧ v + 2 * ∑' j, w j ≤ B ∧ ∀ z, newmanTransform v w z = newmanTransform v u z := by
  obtain ⟨σ, hσ, ha, hz⟩ := exists_antitone_rearrangement h0 hu
  refine ⟨u ∘ σ, ha, fun j => h0 _, hu.comp_injective hσ, ?_, fun z => ?_⟩
  · have : ∑' j, (u ∘ σ) j = ∑' j, u j := hσ.tsum_eq fun j hj => by
      by_contra h
      exact hj (hz j h)
    rwa [this]
  · have : ∏' j, (1 + ((u ∘ σ) j : ℂ) * z ^ 2) = ∏' j, (1 + (u j : ℂ) * z ^ 2) :=
      hσ.tprod_eq (f := fun j => 1 + (u j : ℂ) * z ^ 2) fun j hj => by
        by_contra h
        exact hj (by simp [hz j h])
    rw [newmanTransform, this, newmanTransform]

theorem summable_inv_succ_sq (c : ℝ) : Summable fun j : ℕ => c * (1 / ((j : ℝ) + 1)) ^ 2 := by
  have := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left c
  refine this.congr fun j => ?_
  push_cast
  rw [one_div_pow]

/-- **The class is closed under pointwise limits.** -/
theorem IsNewmanFunction.of_tendsto {B : ℝ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ∀ k, IsNewmanFunction B (F k))
    (hG : ∀ z, Tendsto (fun k => F k z) atTop (𝓝 (G z))) : IsNewmanFunction B G := by
  choose v u' hv hu0' hus' huB' hFu' using hF
  choose u ha hu0 hus huB hFu using fun k => exists_antitone (hu0' k) (hus' k) (huB' k)
  have hsum0 : ∀ k, 0 ≤ ∑' j, u k j := fun k => tsum_nonneg (hu0 k)
  have hB0 : 0 ≤ B := by linarith [hv 0, hsum0 0, huB 0]
  have hdiv : ∀ k j, u k j ≤ B / 2 / (j + 1) := fun k j => antitone_le_div (hu0 k) (hus k) (ha k) (by linarith [hv k, huB k]) j
  have hdivB : ∀ j : ℕ, B / 2 / ((j : ℝ) + 1) ≤ B / 2 := fun j => div_le_self (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- limits of all parameters along the ultrafilter
  have hlimu : ∀ j, ∃ a ∈ Set.Icc 0 (B / 2), Tendsto (fun k => u k j) U (𝓝 a) := fun j =>
    isCompact_Icc.ultrafilter_le_nhds (U.map fun k => u k j)
      (le_principal_iff.2 (Eventually.of_forall (f := (U : Filter ℕ)) fun k => ⟨hu0 k j, (hdiv k j).trans (hdivB j)⟩))
  obtain ⟨s, hs, hlims⟩ : ∃ a ∈ Set.Icc 0 B, Tendsto (fun k => v k + 2 * ∑' j, u k j) U (𝓝 a) :=
    isCompact_Icc.ultrafilter_le_nhds (U.map fun k => v k + 2 * ∑' j, u k j)
      (le_principal_iff.2 (Eventually.of_forall (f := (U : Filter ℕ)) fun k => ⟨by linarith [hv k, hsum0 k], huB k⟩))
  choose w hw hlimw using hlimu
  have hw0 : ∀ j, 0 ≤ w j := fun j => (hw j).1
  have hfin : ∀ t : Finset ℕ, ∑ j ∈ t, w j ≤ s / 2 := fun t => by
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum t fun j _ => hlimw j) (hlims.div_const 2) fun k => ?_
    linarith [hv k, (hus k).sum_le_tsum t fun j _ => hu0 k j]
  have hws : Summable w := summable_of_sum_le hw0 hfin
  have hwle : ∑' j, w j ≤ s / 2 := hws.tsum_le_of_sum_le hfin
  refine ⟨s - 2 * ∑' j, w j, w, by linarith, hw0, hws, by linarith [hs.2], fun z => ?_⟩
  refine tendsto_nhds_unique ((hG z).mono_left hU) ?_
  have e : ∀ k, F k z = Complex.exp ((v k + 2 * ∑' j, u k j : ℝ) * z ^ 2 / 2) * ∏' j, (1 + regTerm (u k j * z ^ 2)) := fun k => by
    rw [hFu', ← hFu, newmanTransform_eq _ (hus k)]
  rw [newmanTransform_eq _ hws, sub_add_cancel]
  simp only [e]
  have hexp : Tendsto (fun k => Complex.exp ((v k + 2 * ∑' j, u k j : ℝ) * z ^ 2 / 2)) U (𝓝 (Complex.exp ((s : ℝ) * z ^ 2 / 2))) := by
    have hc : Continuous fun a : ℝ => Complex.exp ((a : ℂ) * z ^ 2 / 2) := by fun_prop
    exact (hc.tendsto s).comp hlims
  refine hexp.mul ?_
  set R : ℝ := B / 2 * ‖z‖ ^ 2
  have hnorm : ∀ k j, ‖(u k j : ℂ) * z ^ 2‖ ≤ R * (1 / ((j : ℝ) + 1)) := fun k j => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 k j), norm_pow]
    calc u k j * ‖z‖ ^ 2 ≤ B / 2 / (j + 1) * ‖z‖ ^ 2 := by gcongr; exact hdiv k j
      _ = _ := by simp only [R]; ring
  have hR0 : 0 ≤ R := by positivity
  have hnormR : ∀ k j, ‖(u k j : ℂ) * z ^ 2‖ ≤ R := fun k j =>
    (hnorm k j).trans (mul_le_of_le_one_right hR0 (div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by positivity)))
  refine tendsto_tprod_one_add (summable_inv_succ_sq (R ^ 2 * (1 + (1 + R) * Real.exp R))) (fun k j => ?_) fun j => ?_
  · calc ‖regTerm (u k j * z ^ 2)‖ ≤ ‖(u k j : ℂ) * z ^ 2‖ ^ 2 * (1 + (1 + R) * Real.exp R) := norm_regTerm_le (hnormR k j)
      _ ≤ (R * (1 / ((j : ℝ) + 1))) ^ 2 * (1 + (1 + R) * Real.exp R) := by gcongr; exact hnorm k j
      _ = _ := by ring
  · have hc : Continuous fun a : ℝ => regTerm ((a : ℂ) * z ^ 2) := by unfold regTerm; fun_prop
    exact (hc.tendsto (w j)).comp (hlimw j)

/-! ### Products -/

theorem IsNewmanFunction.mono {A B : ℝ} {F : ℂ → ℂ} (h : IsNewmanFunction A F) (hAB : A ≤ B) : IsNewmanFunction B F := by
  obtain ⟨v, u, hv, hu0, hus, hB, hF⟩ := h
  exact ⟨v, u, hv, hu0, hus, hB.trans hAB, hF⟩

theorem IsNewmanFunction.factor {a : ℝ} (ha : 0 ≤ a) : IsNewmanFunction (2 * a) fun z => 1 + (a : ℂ) * z ^ 2 := by
  have h0 : ∀ j ≠ 0, (Pi.single 0 a : ℕ → ℝ) j = 0 := fun j hj => Pi.single_eq_of_ne hj _
  refine ⟨0, Pi.single 0 a, le_rfl, fun j => ?_, (hasSum_single 0 h0).summable, ?_, fun z => ?_⟩
  · by_cases hj : j = 0
    · rw [hj, Pi.single_eq_same]; exact ha
    · rw [h0 j hj]
  · rw [tsum_eq_single 0 h0, Pi.single_eq_same, zero_add]
  · rw [newmanTransform, tprod_eq_mulSingle 0 fun j hj => by rw [h0 j hj]; simp]
    simp

theorem IsNewmanFunction.one : IsNewmanFunction 0 fun _ => 1 := by
  simpa using IsNewmanFunction.factor le_rfl

theorem IsNewmanFunction.mul {A B : ℝ} {F G : ℂ → ℂ} (hF : IsNewmanFunction A F) (hG : IsNewmanFunction B G) :
    IsNewmanFunction (A + B) fun z => F z * G z := by
  obtain ⟨v, u, hv, hu0, hus, hA, hF⟩ := hF
  obtain ⟨v', u', hv', hu0', hus', hB, hG⟩ := hG
  let w : ℕ → ℝ := fun n => if Even n then u (n / 2) else u' (n / 2)
  have he : ∀ k, w (2 * k) = u k := fun k => by simp [w]
  have ho : ∀ k, w (2 * k + 1) = u' k := fun k => by
    have : (2 * k + 1) / 2 = k := by omega
    simp [w, this]
  have hsum : HasSum w (∑' j, u j + ∑' j, u' j) :=
    HasSum.even_add_odd (by simpa only [he] using hus.hasSum) (by simpa only [ho] using hus'.hasSum)
  refine ⟨v + v', w, add_nonneg hv hv', fun j => ?_, hsum.summable, by rw [hsum.tsum_eq]; linarith, fun z => ?_⟩
  · simp only [w]
    split_ifs
    exacts [hu0 _, hu0' _]
  · have hp : HasProd (fun j => 1 + (w j : ℂ) * z ^ 2) ((∏' j, (1 + (u j : ℂ) * z ^ 2)) * ∏' j, (1 + (u' j : ℂ) * z ^ 2)) :=
      HasProd.even_mul_odd (by simpa only [he] using (multipliable_one_add_mul_sq hus z).hasProd)
        (by simpa only [ho] using (multipliable_one_add_mul_sq hus' z).hasProd)
    dsimp only
    rw [newmanTransform, hp.tprod_eq, hF, hG, newmanTransform, newmanTransform, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem IsNewmanFunction.prod {ι : Type*} {s : Finset ι} {B : ι → ℝ} {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsNewmanFunction (B i) (F i)) :
    IsNewmanFunction (∑ i ∈ s, B i) fun z => ∏ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsNewmanFunction.one
  | insert a s ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

end Phi44Eps.Proofs.LeeYang
