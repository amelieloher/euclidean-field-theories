module

public import Phi44Eps.Proofs.S9.Transfer.Series
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The values at `δ_x` from the norm

Paper `paper/phi44eps.tex`, line 3104: "The norm bounds single values". On `ℤ³` the function `δ_x` is a constant times `q^r` for a unit test `q` at `x/r`, and every source is `f^r` for a function `f` on `ℝ³` with a comparable amplitude (line 3175).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- `∂ˡT(h)` is linear in each direction with finite support. -/
@[expose] def IsLinearAt (T : SourceJet) (l : ℕ) (h : Field) : Prop :=
  ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ (i : Fin l) (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite →
    T l h (Function.update q i (a • u + b • v)) = a * T l h (Function.update q i u) + b * T l h (Function.update q i v)

/-- `jetSeries_eq` for a family that is linear at one order only. -/
theorem jetSeries_eq_of_linear {T : SourceJet} {l : ℕ} {h : Field} (hT : IsLinearAt T l h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) : Summable (jetTerm T h q) ∧ jetSeries T h q = T l h q := by
  classical
  let s : Fin l → Finset Site := fun i => (hq i).toFinset
  have hexp : ∀ i, q i = ∑ x ∈ s i, q i x • (Pi.single x (1 : ℝ) : Field) := by
    intro i
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hy : q i y = 0 <;> simp [hy]
  have hzero : ∀ x ∉ Fintype.piFinset s, jetTerm T h q x = 0 := by
    intro x hx
    simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have : q i (x i) = 0 := by simpa [s] using hi
    simp only [jetTerm]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [jetSeries, tsum_eq_sum hzero]
  let sub : Submodule ℝ Field :=
    { carrier := {f | f.support.Finite}
      add_mem' := fun {a b} ha hb => (ha.union hb).subset (Function.support_add a b)
      zero_mem' := by simp
      smul_mem' := fun c f hf => hf.subset (Function.support_const_smul_subset c f) }
  have hupd (f : Fin l → sub) (i : Fin l) (z : sub) : (fun j => ((Function.update f i z) j : Field)) = Function.update (fun j => (f j : Field)) i (z : Field) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  let Φ : MultilinearMap ℝ (fun _ : Fin l => sub) ℝ :=
    { toFun := fun f => T l h fun i => (f i : Field)
      map_update_add' := by
        intro inst f i x y
        obtain rfl : inst = instDecidableEqFin l := Subsingleton.elim _ _
        have := hT (fun j => (f j : Field)) (fun j => (f j).2) i x y 1 1 x.2 y.2
        rw [hupd, hupd, hupd]
        simpa using this
      map_update_smul' := by
        intro inst f i c x
        obtain rfl : inst = instDecidableEqFin l := Subsingleton.elim _ _
        have := hT (fun j => (f j : Field)) (fun j => (f j).2) i x 0 c 0 x.2 (by simp)
        rw [hupd, hupd]
        simpa using this }
  have h1 := Φ.map_sum_finset (α := fun _ => Site) (fun i x => q i x • (⟨Pi.single x 1, finite_support_single x⟩ : sub)) s
  have h2 : ∀ x : Fin l → Site, Φ (fun i => q i (x i) • (⟨Pi.single (x i) 1, finite_support_single (x i)⟩ : sub)) = jetTerm T h q x := by
    intro x
    rw [Φ.map_smul_univ]
    rfl
  simp only [h2] at h1
  rw [← h1]
  change T l h _ = _
  congr 1
  funext i
  conv_rhs => rw [hexp i]
  simp

/-- The values at multiples of the functions `δ_x`. -/
theorem jet_smul_deltas {T : SourceJet} {l : ℕ} {h : Field} (hT : IsLinearAt T l h) (c : ℝ) (x : Fin l → Site) : T l h (fun i => c • deltas x i) = c ^ l * T l h (deltas x) := by
  have hq (i : Fin l) : (c • deltas x i).support.Finite := (finite_support_single (x i)).subset (Function.support_const_smul_subset c _)
  rw [← (jetSeries_eq_of_linear hT hq).2, jetSeries, tsum_eq_single x fun y hy => ?_]
  · simp only [jetTerm, deltas, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin]
    rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    rw [jetTerm, prod_eq_zero (mem_univ i) (by rw [deltas, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]), zero_mul]

/-! ### Sources and tests of `ℝ³` on the lattice -/

theorem isSource_unitSource {ε R : ℝ} (hR : 1 ≤ R) {h : Space → ℝ} (hh : IsC2Source h) : IsSource (unitSource ε R h) := by
  have hR0 : 0 < R := by linarith
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, a, ha⟩ := hh
  have h0 (z : Space) : |h z| ≤ a * (1 + ‖z‖) := by
    have := ha 0 (by norm_num) Fin.elim0 z
    rwa [coordDeriv, iteratedFDeriv_zero_apply] at this
  have ha0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (h0 0)
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * a, fun z => ?_⟩
  rw [unitSource, abs_mul, abs_of_pos hν, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ((h0 _).trans (mul_le_mul_of_nonneg_left ?_ ha0)) hν.le
  have h1 : ‖scaledSite R z‖ ≤ siteNorm z := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  linarith

theorem finite_sites (r : ℝ) : {z : Site | siteNorm z ≤ r}.Finite := by
  by_contra hs
  obtain ⟨F, hF, hF2⟩ := Set.Infinite.exists_subset_card_eq hs (⌈27 * (max 1 r) ^ 3⌉₊ + 1)
  have h1 : #F ≤ ⌈27 * (max 1 r) ^ 3⌉₊ := by
    exact_mod_cast (Derivatives.card_le_of_ball (le_max_left _ _) 0 F fun z hz => by rw [sub_zero]; exact (hF hz).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  omega

/-- A function with compact support has finitely many values on the lattice. -/
theorem finite_scaled {f : Space → ℝ} (hf : HasCompactSupport f) {R : ℝ} (hR : 0 < R) : {x : Site | f (scaledSite R x) ≠ 0}.Finite := by
  obtain ⟨r, hr⟩ := hf.isBounded.subset_closedBall (0 : Space)
  refine (finite_sites (r * R)).subset fun z hz => ?_
  have h3 := mem_closedBall_zero_iff.1 (hr (subset_tsupport _ hz))
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR] at h3
  exact h3.trans_eq (mul_comm _ _)

theorem finite_unitSource {ε R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : HasCompactSupport f) : (unitSource ε R f).support.Finite :=
  (finite_scaled hf hR).subset fun x hx => by
    rw [Function.mem_support, unitSource] at hx
    exact right_ne_zero_of_mul hx

theorem unitSource_add_smul (ε R : ℝ) (a b : ℝ) (u v : Space → ℝ) : unitSource ε R (a • u + b • v) = a • unitSource ε R u + b • unitSource ε R v := by
  funext x
  simp only [unitSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem isMultilinear_jetForm {ε R : ℝ} (hR : 1 ≤ R) {T : SourceJet} {l : ℕ} (hT : ∀ h, IsSource h → IsLinearAt T l h) : IsMultilinearForm (jetForm ε R T l) := by
  intro h hh q hq i u v a b hu hu' hv hv'
  have hR0 := one_pos.trans_le hR
  have e (w : Space → ℝ) : (fun j => unitSource ε R (Function.update q i w j)) = Function.update (fun j => unitSource ε R (q j)) i (unitSource ε R w) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [jetForm, e, unitSource_add_smul]
  exact hT _ (isSource_unitSource hR hh) _ (fun j => finite_unitSource hR0 (hq j).2) i _ _ a b (finite_unitSource hR0 hu') (finite_unitSource hR0 hv')

/-- `δ_x` is a constant times a unit test, for all `r ∈ [1,R]`. -/
theorem exists_delta_test {R : ℝ} (hR : 1 ≤ R) : ∃ κ : ℝ, 0 < κ ∧ ∀ r ∈ Set.Icc 1 R, ∀ x : Site, ∃ q : Space → ℝ, IsUnitTest (scaledSite r x) q ∧ ∀ ε, unitSource ε r q = (r ^ (-((3 + alphaExp ε) / 2)) * κ) • (Pi.single x 1 : Field) := by
  have hR0 := one_pos.trans_le hR
  have hRi : 0 < R⁻¹ := by positivity
  let f : ContDiffBump (0 : Space) := ⟨(1 / 2) * R⁻¹, R⁻¹, by positivity, by linarith⟩
  have hs : ContDiff ℝ 2 f := f.contDiff
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
    have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B :=
      (f.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by exact_mod_cast hk))
    choose! b hb using h
    refine ⟨|b 0| + |b 1| + |b 2| + 1, by positivity, fun k hk x => (hb k hk x).trans ?_⟩
    have h0 := abs_nonneg (b 0)
    have h1 := abs_nonneg (b 1)
    have h2 := abs_nonneg (b 2)
    interval_cases k
    · linarith [le_abs_self (b 0)]
    · linarith [le_abs_self (b 1)]
    · linarith [le_abs_self (b 2)]
  refine ⟨B⁻¹, by positivity, fun r hr x => ⟨fun z => B⁻¹ * f (z - scaledSite r x), KernelNorm.unitTest_of_hasJet hB0 (hs.comp (contDiff_id.sub contDiff_const)) (fun z hz => ?_) fun z k hk => ?_, fun ε => ?_⟩⟩
  · refine f.zero_of_le_dist ?_
    rw [dist_zero_right]
    exact (inv_le_one_of_one_le₀ hR).trans hz.le
  · rw [iteratedFDeriv_comp_sub]
    exact hB k hk _
  · have hr0 := one_pos.trans_le hr.1
    funext y
    rw [unitSource, Pi.smul_apply, smul_eq_mul, mul_assoc]
    congr 2
    by_cases hy : y = x
    · subst hy
      rw [sub_self, Pi.single_eq_same]
      exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    · rw [Pi.single_eq_of_ne hy]
      refine f.zero_of_le_dist ?_
      have h1 : 1 ≤ siteNorm (y - x) := DynWeight.one_le_siteNorm (sub_ne_zero.2 hy)
      rw [dist_zero_right, scaledSite, scaledSite, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← siteNorm_sub]
      calc R⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hr.2
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

end Phi44Eps.Proofs.Transfer
