module

public import Phi44Eps.Proofs.S1314.Sources.PairJet
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mean of a quadratic form is a local function of the source

Paper `paper/phi44eps.tex`, lines 5158–5169. `pairJet P μ` is a family of derivatives in the source (`isSourceJet_pairJet`), it is local (`isLocalJet_pairJet`), and it depends continuously on the law and on the kernel (`tendsto_pairJet`).
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ι : Type*} {s : Set ι} {μ : ι → Field → Measure Field} {P : ι → Site → ℝ} {n : ℕ} {r : ι} {h : Field}

/-- For directions with finite support the terms have a common summable majorant. -/
theorem Majorized.exists_bound {f : ι → Site × Site → SourceJet} {p : ℕ} (hf : Majorized s f p) (hl : ∀ r ∈ s, ∀ h, IsSource h → ∀ y, LinearDir fun q : Fin n → Field => f r y n h q) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {A : ℝ} (hA : 1 ≤ A) :
    ∃ u : Site × Site → ℝ, Summable u ∧ ∀ r ∈ s, ∀ h, GrowsBy A h → ∀ y, |f r y n h q| ≤ u y := by
  obtain ⟨C, hC, H⟩ := hf n hn 0
  refine ⟨fun y => ∑ x ∈ Fintype.piFinset fun i => (hq i).toFinset, |∏ i, q i (x i)| * (C * size A p 0 x ⟨0, hn⟩ * pairDecay (x ⟨0, hn⟩) y),
    summable_sum fun x _ => ((hasSum_pairDecay _).summable.mul_left _).mul_left _, fun r hr h hh y => ?_⟩
  have h1 := (hl r hr h (isSource_of_growsBy hh) y).expand hq
  beta_reduce at h1
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (H r hr A hA h hh x ⟨0, hn⟩ y) (abs_nonneg _)

theorem finite_snoc' {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {u : Field} (hu : u.support.Finite) (i : Fin (n + 1)) : (Fin.snoc (α := fun _ => Field) q u i).support.Finite := finite_snoc hq hu i

/-- Convergence of the function `pairJet P μ`. -/
theorem tendsto_pairJet (hμ : LawFam s μ) (hP : FastFam s P) {κ : Type*} {F : Filter κ} {ρ : κ → ι} (hρ : ∀ᶠ k in F, ρ k ∈ s) {hs : κ → Field} {A : ℝ} (hA : 1 ≤ A) (hh : ∀ᶠ k in F, GrowsBy A (hs k)) {ν : Field → Measure Field} (hν : HasExpMoments (ν h)) {K : Site → ℝ}
    (hK : ∀ y, Tendsto (fun k => P (ρ k) y) F (𝓝 (K y))) (hW : ∀ m, 1 ≤ m → ∀ q : Fin m → Field, (∀ i, (q i).support.Finite) → Tendsto (fun k => logJet (μ (ρ k)) m (hs k) q) F (𝓝 (logJet ν m h q)))
    (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Tendsto (fun k => pairJet (P (ρ k)) (μ (ρ k)) n (hs k) q) F (𝓝 (pairJet K ν n h q)) := by
  obtain ⟨u, hu, hb⟩ := (majorized_pairTerm hμ hP).exists_bound (fun r hr h hh y => linear_pairTerm hμ hr hh _ y) hn hq hA
  refine (tendsto_tsum_of_dominated_convergence hu (fun y => ?_) ?_).const_mul _
  · have h1 : Tendsto (fun k => P (ρ k) (y.1 - y.2) * (logJet (μ (ρ k)) (n + 1 + 1) (hs k) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) (Pi.single y.2 1)) +
        ∑ I : Finset (Fin n), logJet (μ (ρ k)) _ (hs k) (subfamilySnoc q I (Pi.single y.1 1)) * logJet (μ (ρ k)) _ (hs k) (subfamilySnoc q Iᶜ (Pi.single y.2 1)))) F (𝓝 (pairTerm K ν y n h q)) := by
      rw [pairTerm, pairCum_eq hν hq]
      refine (hK _).mul ((hW _ (by omega) _ (finite_snoc' (finite_snoc' hq (finite_support_single _)) (finite_support_single _))).add (tendsto_finsetSum _ fun I _ => ?_))
      exact (hW _ (by omega) _ (finite_subfamilySnoc hq I (finite_support_single _))).mul (hW _ (by omega) _ (finite_subfamilySnoc hq Iᶜ (finite_support_single _)))
    refine h1.congr' ?_
    filter_upwards [hρ, hh] with k h2 h3
    rw [pairTerm, pairCum_eq (hμ.moments _ h2 _ (isSource_of_growsBy h3)) hq]
    rfl
  · filter_upwards [hρ, hh] with k h2 h3 y
    exact hb _ h2 _ h3 y

theorem isSource_add_smul {h q' : Field} (hh : IsSource h) (hq' : q'.support.Finite) : ∃ A, 1 ≤ A ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, GrowsBy A (h + t • q') := by
  obtain ⟨A, hA, h1⟩ := exists_growsBy hh
  refine ⟨A + ∑ x ∈ hq'.toFinset, |q' x|, le_add_of_le_of_nonneg hA (sum_nonneg fun _ _ => abs_nonneg _), fun t ht x => ?_⟩
  have h2 : |q' x| ≤ ∑ x ∈ hq'.toFinset, |q' x| := by
    by_cases hx : q' x = 0
    · rw [hx, abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
    · exact single_le_sum (f := fun x => |q' x|) (fun _ _ => abs_nonneg _) (by simpa using hx)
  have h3 : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
  have h4 := one_le_weight x
  calc |(h + t • q') x| ≤ |h x| + |t| * |q' x| := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul] using abs_add_le (h x) (t * q' x)
    _ ≤ A * siteWeight x + 1 * ∑ x ∈ hq'.toFinset, |q' x| := add_le_add (h1 x) (mul_le_mul h3 h2 (abs_nonneg _) zero_le_one)
    _ ≤ _ := by nlinarith [sum_nonneg (s := hq'.toFinset) fun x _ => abs_nonneg (q' x)]

/-- The derivative of one term in the source. -/
private theorem hasDerivAt_pairCum (hμ : LawFam s μ) (hr : r ∈ s) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {q' : Field} (hq' : q'.support.Finite) (y z : Site) (t : ℝ) (ht : IsSource (h + t • q')) :
    HasDerivAt (fun t => pairCum (μ r (h + t • q')) y z q) (pairCum (μ r (h + t • q')) y z (Fin.snoc (α := fun _ => Field) q q')) t := by
  have hall (u : ℝ) : IsSource (h + u • q') := by
    obtain ⟨A, hA, h1⟩ := exists_growsBy hh
    refine isSource_of_growsBy (A := A + |u| * ∑ x ∈ hq'.toFinset, |q' x|) fun x => ?_
    have h2 : |q' x| ≤ ∑ x ∈ hq'.toFinset, |q' x| := by
      by_cases hx : q' x = 0
      · rw [hx, abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
      · exact single_le_sum (f := fun x => |q' x|) (fun _ _ => abs_nonneg _) (by simpa using hx)
    have h4 := one_le_weight x
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg u)
    have h6 : 0 ≤ |u| * ∑ x ∈ hq'.toFinset, |q' x| := by positivity
    calc |(h + u • q') x| ≤ |h x| + |u| * |q' x| := by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul] using abs_add_le (h x) (u * q' x)
      _ ≤ _ := by nlinarith [h1 x]
  have key (m : ℕ) (v : Fin (m + 1) → Field) (hv : ∀ i, (v i).support.Finite) : HasDerivAt (fun t => logZDeriv (μ r (h + t • q')) v) (logZDeriv (μ r (h + t • q')) (Fin.snoc (α := fun _ => Field) v q')) t := by
    have h1 := (hμ.jet r hr).deriv (m + 1) (Nat.le_add_left 1 m) _ ht v hv q' hq'
    rw [← sub_self t] at h1
    have h2 := h1.comp_sub_const t t
    refine h2.congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp only [logJet, sub_smul]
    congr 2
    abel
  have e : (fun t => pairCum (μ r (h + t • q')) y z q) = fun t => logZDeriv (μ r (h + t • q')) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y 1)) (Pi.single z 1)) +
      ∑ I : Finset (Fin n), logZDeriv (μ r (h + t • q')) (subfamilySnoc q I (Pi.single y 1)) * logZDeriv (μ r (h + t • q')) (subfamilySnoc q Iᶜ (Pi.single z 1)) :=
    funext fun t => pairCum_eq (hμ.moments r hr _ (hall t)) hq y z
  rw [e, pairCum_snoc_eq (hμ.moments r hr _ ht) hq y z hq']
  refine (key _ _ (finite_snoc' (finite_snoc' hq (finite_support_single _)) (finite_support_single _))).add (HasDerivAt.fun_sum fun I _ => ?_)
  exact ((key _ _ (finite_subfamilySnoc hq I (finite_support_single _))).mul (key _ _ (finite_subfamilySnoc hq Iᶜ (finite_support_single _)))).congr_deriv (add_comm _ _)

/-- **`pairJet P μ` is a function of the source.** -/
theorem isSourceJet_pairJet (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) : IsSourceJet (pairJet (P r) (μ r)) := by
  refine ⟨fun l hl h hh q hq σ => ?_, fun l hl h hh q hq i u v a b hu hv => linear_pairJet hμ hP hr hl hh q hq i u v a b hu hv, fun l hl h hh q hq q' hq' => ?_⟩
  · simp only [pairJet, pairTerm, pairCum_perm]
  obtain ⟨A, hA, hg⟩ := isSource_add_smul hh hq'
  obtain ⟨u, hu, hb⟩ := (majorized_pairTerm hμ hP).exists_bound (n := l + 1) (fun r hr h hh y => linear_pairTerm hμ hr hh _ y) (Nat.le_add_left 1 l) (finite_snoc' hq hq') hA
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e0 : h + (0 : ℝ) • q' = h := by simp
  have key := hasDerivAt_tsum_of_bound h0 hu (f := fun t y => pairTerm (P r) (μ r) y l (h + t • q') q) (f' := fun t y => pairTerm (P r) (μ r) y (l + 1) (h + t • q') (Fin.snoc (α := fun _ => Field) q q'))
    (fun y t ht => (hasDerivAt_pairCum hμ hr hh hq hq' y.1 y.2 t (isSource_of_growsBy (hg t ht))).const_mul _) (fun y t ht => hb r hr _ (hg t ht) y) (summable_pairTerm hμ hP hr hl (isSource_of_growsBy (hg 0 h0)) hq)
  have h2 := key.const_mul (1 / 2)
  rw [e0] at h2
  exact h2

theorem growsBy_truncated {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {A : ℝ} (hh : GrowsBy A h) (L : ℝ) : GrowsBy A (truncatedSource ψ L h) := fun x => by
  have h1 := hψ.mem_Icc (scaledSite L x)
  rw [truncatedSource, abs_mul, abs_of_nonneg h1.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans (hh x)

/-- **`pairJet P μ` is local.** -/
theorem isLocalJet_pairJet (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) : IsLocalJet (pairJet (P r) (μ r)) := fun ψ hψ l hl h hh q hq => by
  obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
  exact tendsto_pairJet hμ hP (F := atTop) (ρ := fun _ : ℝ => r) (.of_forall fun _ => hr) hA (.of_forall fun L => growsBy_truncated hψ hh' L) (hμ.moments r hr h hh) (fun _ => tendsto_const_nhds)
    (fun m hm q hq => hμ.isLocal r hr ψ hψ m hm h hh q hq) hl hq

end Phi44Eps.Proofs.SourceFlow
