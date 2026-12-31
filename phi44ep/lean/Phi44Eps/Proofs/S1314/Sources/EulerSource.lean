module

public import Phi44Eps.Proofs.S1314.Sources.Euler
import Phi44Eps.Proofs.S1314.Sources.PairSource
import Phi44Eps.Proofs.S9.Transfer.Identities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
# The mean of `⟨h,φ⟩` is a local function of the source

Paper `paper/phi44eps.tex`, lines 5158–5165 and 5404–5418. The series in `eulerJet W` has majorants that are uniform for sources with a common bound. So it can be differentiated in the source term by term (`hasDerivAt_eulerJet_source`), and it
converges if the function `W` converges (`tendsto_eulerJet`).
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ι : Type*} {s : Set ι} {T : ι → SourceJet} {p n : ℕ} {h : Field} {r : ι}

/-- Convergence of `eulerJet T`. -/
theorem tendsto_eulerJet (hT : RapidFam s T p) (hl : ∀ r ∈ s, ∀ h, IsSource h → ∀ m, IsLinearAt (T r) (m + 1) h) {κ : Type*} {F : Filter κ} {ρ : κ → ι} (hρ : ∀ᶠ k in F, ρ k ∈ s) {hs : κ → Field} {A : ℝ} (hA : 1 ≤ A)
    (hh : ∀ᶠ k in F, GrowsBy A (hs k)) (hlim : ∀ x, Tendsto (fun k => hs k x) F (𝓝 (h x))) {U : SourceJet} (hU : ∀ m, 1 ≤ m → ∀ q : Fin m → Field, (∀ i, (q i).support.Finite) → Tendsto (fun k => T (ρ k) m (hs k) q) F (𝓝 (U m h q)))
    (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Tendsto (fun k => eulerJet (T (ρ k)) n (hs k) q) F (𝓝 (eulerJet U n h q)) := by
  obtain ⟨u, hu, hb⟩ := (majorized_sourceTerm hT).exists_bound (n := n) (fun r hr h hh y => linear_sourceTerm (hl r hr h hh n) y) hn hq hA
  refine ((hU n hn q hq).const_mul _).add (tendsto_tsum_of_dominated_convergence hu (fun y => ?_) ?_)
  · by_cases hy : y.1 = y.2
    · simp only [sourceTerm, hy, ite_true]
      exact (hlim _).mul (hU (n + 1) (Nat.le_add_left 1 n) _ (finite_snoc' hq (finite_support_single _)))
    · simp only [sourceTerm, hy, ite_false]
      exact tendsto_const_nhds
  · filter_upwards [hρ, hh] with k h2 h3 y
    exact hb _ h2 _ h3 y

private theorem snoc_swap (q : Fin n → Field) (u v : Field) :
    (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q u) v : Fin (n + 1 + 1) → Field) ∘ Equiv.swap (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) = Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q v) u := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · have h1 : (i.castSucc.castSucc : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
      have h2 : (i.castSucc.castSucc : Fin (n + 1 + 1)) ≠ Fin.castSucc (Fin.last n) := fun e => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ e)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp

/-- The value of a function that is linear in the last direction. -/
private theorem hasSum_mul_snoc {T : SourceJet} (hT : IsSourceJet T) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {q' : Field} (hq' : q'.support.Finite) :
    HasSum (fun y : Site × Site => if y.1 = y.2 then q' y.1 * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) else 0) (T (n + 1) h (Fin.snoc (α := fun _ => Field) q q')) := by
  have h0 (x : Site) (hx : x ∉ hq'.toFinset) : q' x = 0 := by simpa using hx
  have h1 : T (n + 1) h (Fin.snoc (α := fun _ => Field) q q') = ∑ x : hq'.toFinset, q' x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single (x : Site) 1)) := expand_snoc hT hh hq h0
  have h2 : ∑' x, q' x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) = ∑ x : hq'.toFinset, q' x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single (x : Site) 1)) := by
    rw [tsum_eq_sum (s := hq'.toFinset) fun x hx => by rw [h0 x hx, zero_mul], ← sum_coe_sort hq'.toFinset]
  rw [h1, ← h2, ← tsum_diagonal fun x => q' x * T (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))]
  refine (summable_of_hasFiniteSupport ((hq'.toFinset ×ˢ hq'.toFinset).finite_toSet.subset fun y hy => ?_)).hasSum
  by_cases hy' : y.1 = y.2
  · have h3 : y.1 ∈ hq'.toFinset := by
      by_contra hc
      exact hy (by simp only [h0 _ hc, zero_mul, ite_self])
    exact mem_coe.2 (mem_product.2 ⟨h3, hy' ▸ h3⟩)
  · exact absurd (ite_eq_right hy') hy

/-- A bound for fixed directions, uniform for sources with a common bound. -/
private theorem exists_jet_bound (hT : RapidFam s T p) (hj : IsSourceJet (T r)) (hr : r ∈ s) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {A : ℝ} (hA : 1 ≤ A) : ∃ B : ℝ, ∀ h, GrowsBy A h → |T r n h q| ≤ B := by
  obtain ⟨C, hC⟩ := hT n hn 0
  refine ⟨∑ x ∈ Fintype.piFinset fun i => (hq i).toFinset, |∏ i, q i (x i)| * (C * A ^ p * (siteWeight (x ⟨0, hn⟩) ^ p * ((1 + siteDiam x) ^ 0)⁻¹)), fun h hh => ?_⟩
  have hl : LinearDir fun q : Fin n → Field => T r n h q := hj.linear n hn h (isSource_of_growsBy hh)
  have h1 := hl.expand hq
  beta_reduce at h1
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC r hr).bound A hA h hh x ⟨0, hn⟩) (abs_nonneg _)

/-- The derivative along a line of sources. -/
private theorem hasDerivAt_line {T : SourceJet} (hT : IsSourceJet T) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {q' : Field} (hq' : q'.support.Finite) {t : ℝ} (ht : IsSource (h + t • q')) :
    HasDerivAt (fun t : ℝ => T n (h + t • q') q) (T (n + 1) (h + t • q') (Fin.snoc (α := fun _ => Field) q q')) t := by
  have h1 := hT.deriv n hn _ ht q hq q' hq'
  rw [← sub_self t] at h1
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun u => ?_)
  have e : h + t • q' + (u - t) • q' = h + u • q' := by rw [add_assoc, ← add_smul, add_sub_cancel]
  change T n (h + u • q') q = T n (h + t • q' + (u - t) • q') q
  rw [e]

/-- **The derivative of `eulerJet T` in the source.** -/
theorem hasDerivAt_eulerJet_source (hT : RapidFam s T p) (hj : IsSourceJet (T r)) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {q' : Field} (hq' : q'.support.Finite) :
    HasDerivAt (fun t : ℝ => eulerJet (T r) n (h + t • q') q) (eulerJet (T r) (n + 1) h (Fin.snoc (α := fun _ => Field) q q')) 0 := by
  obtain ⟨A, hA, hg⟩ := isSource_add_smul hh hq'
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e0 : h + (0 : ℝ) • q' = h := by simp
  have hs' : ∀ r' ∈ ({r} : Set ι), ∀ k, IsSource k → ∀ y, LinearDir fun v : Fin (n + 1) → Field => sourceTerm (T r') y (n + 1) k v := fun r' hr' k hk y => by
    rw [Set.mem_singleton_iff.1 hr']
    exact linear_sourceTerm (hj.linear _ (Nat.le_add_left 1 _) k hk) y
  obtain ⟨u, hu, hb⟩ := (majorized_sourceTerm (hT.subset (Set.singleton_subset_iff.2 hr))).exists_bound (n := n + 1) hs' (Nat.le_add_left 1 n) (finite_snoc' hq hq') hA
  choose B hB using fun x : Site => exists_jet_bound hT hj hr (Nat.le_add_left 1 n) (finite_snoc' hq (finite_support_single x)) hA
  have hu2 : Summable fun y : Site × Site => if y.1 = y.2 then |q' y.1| * B y.1 else 0 := by
    refine summable_of_hasFiniteSupport ((hq'.toFinset ×ˢ hq'.toFinset).finite_toSet.subset fun y hy => ?_)
    by_cases hy' : y.1 = y.2
    · have h3 : y.1 ∈ hq'.toFinset := by
        by_contra hc
        have hc' : q' y.1 = 0 := by simpa using hc
        exact hy (by simp only [hc', abs_zero, zero_mul, ite_self])
      exact mem_coe.2 (mem_product.2 ⟨h3, hy' ▸ h3⟩)
    · exact absurd (ite_eq_right hy') hy
  have hsw (k : Field) (hk : IsSource k) (x : Site) : T r (n + 1 + 1) k (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) q') =
      T r (n + 1 + 1) k (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q q') (Pi.single x 1)) := by
    rw [← snoc_swap]
    exact (hj.symm _ (Nat.le_add_left 1 _) k hk _ (finite_snoc' (finite_snoc' hq hq') (finite_support_single x)) _)
  have key := hasDerivAt_tsum_of_bound h0 (hu.add hu2) (f := fun t y => sourceTerm (T r) y n (h + t • q') q)
    (f' := fun t y => sourceTerm (T r) y (n + 1) (h + t • q') (Fin.snoc (α := fun _ => Field) q q') + if y.1 = y.2 then q' y.1 * T r (n + 1) (h + t • q') (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) else 0)
    (fun y t ht => by
      have hk := isSource_of_growsBy (hg t ht)
      by_cases hy : y.1 = y.2
      · simp only [sourceTerm, hy, ite_true, shiftJet]
        rw [← hsw _ hk]
        have h1 : HasDerivAt (fun t : ℝ => (h + t • q') y.2) (q' y.2) t := by simpa using ((hasDerivAt_id t).mul_const (q' y.2)).const_add (h y.2)
        exact (h1.mul (hasDerivAt_line hj (Nat.le_add_left 1 n) (finite_snoc' hq (finite_support_single _)) hq' hk)).congr_deriv (add_comm _ _)
      · simp only [sourceTerm, hy, ite_false, add_zero]
        exact hasDerivAt_const _ _)
    (fun y t ht => by
      refine (abs_add_le _ _).trans (add_le_add (hb r rfl _ (hg t ht) y) ?_)
      by_cases hy : y.1 = y.2
      · simp only [hy, ite_true, abs_mul]
        exact mul_le_mul_of_nonneg_left (hB _ _ (hg t ht)) (abs_nonneg _)
      · simp only [hy, ite_false, abs_zero, le_refl])
    ((linear_tsum (fun y => linear_sourceTerm (hj.linear _ (Nat.le_add_left 1 n) _ (isSource_of_growsBy (hg 0 h0))) y) fun x => (majorized_sourceTerm hT).summable hr hn (isSource_of_growsBy (hg 0 h0)) x).1 q hq)
  have h1 := ((hj.deriv n hn h hh q hq q' hq').const_mul (n : ℝ)).add key
  refine h1.congr_deriv ?_
  rw [e0]
  have s1 := (linear_tsum (fun y => linear_sourceTerm (hj.linear _ (Nat.le_add_left 1 (n + 1)) _ hh) y) fun x => (majorized_sourceTerm hT).summable hr (Nat.le_add_left 1 n) hh x).1 _ (finite_snoc' hq hq')
  have s2 := hasSum_mul_snoc hj hh hq hq'
  rw [s1.tsum_add s2.summable, s2.tsum_eq, eulerJet]
  push_cast
  ring

end Phi44Eps.Proofs.SourceFlow
