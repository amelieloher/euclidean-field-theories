module

public import Phi44Eps.Proofs.S1314.Sources.Split
public import Phi44Eps.Proofs.S9.Transfer.DriftControl
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Families of functions of the source with bounds of every power

Paper `paper/phi44eps.tex`, lines 5158–5165: "these sums converge absolutely, also for sources of infinite extent".

`RapidFam s T p`: for the parameters `r ∈ s` the values of `∂ⁿT_r` at the functions `δ_x` decay faster than every power of the diameter, uniformly in `r`, and grow with the source at most like the power `p`. `FastFam s P` is the corresponding property of kernels.
`Majorized s f p`: the terms `f r y`, `y ∈ ℤ³ × ℤ³`, have a common summable majorant. The terms of the trace, of the drift and of the sums over products of two spins have one.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ι : Type*} {s : Set ι}

@[expose] def RapidFam (s : Set ι) (T : ι → SourceJet) (p : ℕ) : Prop := ∀ n, 1 ≤ n → ∀ N, ∃ C, ∀ r ∈ s, JetBound (T r) n N p C

@[expose] def FastFam (s : Set ι) (P : ι → Site → ℝ) : Prop := ∀ M : ℕ, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ r ∈ s, ∀ y, |P r y| ≤ κ * (siteWeight y ^ M)⁻¹

/-- A summable function of two sites, near `x`. -/
@[expose] noncomputable def pairDecay (x : Site) (y : Site × Site) : ℝ := decay4 (y.1 - x) * decay4 (y.2 - x) + (decay4 (y.1 - x) * decay4 (y.1 - y.2) + decay4 (y.2 - x) * decay4 (y.1 - y.2))

theorem pairDecay_nonneg (x : Site) (y : Site × Site) : 0 ≤ pairDecay x y :=
  add_nonneg (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)) (add_nonneg (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)) (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)))

theorem hasSum_pairDecay (x : Site) : HasSum (pairDecay x) (3 * (weightSum * weightSum)) := by
  have h1 := hasSum_pair ((Equiv.subRight x).prodCongr (Equiv.subRight x))
  have h2 := (hasSum_drift x 1)
  have h3 := h1.add h2
  rw [show weightSum * weightSum + 1 * (2 * (weightSum * weightSum)) = 3 * (weightSum * weightSum) by ring] at h3
  refine h3.congr_fun fun y => ?_
  simp [pairDecay]

/-- The bound of a function of the source of order `n` at the functions `δ_x`, `|h| ≤ A (1 + |·|)`, seen from the site `x_i`. -/
@[expose] noncomputable def size {n : ℕ} (A : ℝ) (p N : ℕ) (x : Fin n → Site) (i : Fin n) : ℝ := A ^ p * (siteWeight (x i) ^ p * ((1 + siteDiam x) ^ N)⁻¹)

theorem size_nonneg {n : ℕ} {A : ℝ} (hA : 1 ≤ A) (p N : ℕ) (x : Fin n → Site) (i : Fin n) : 0 ≤ size A p N x i := by
  have h1 := one_pos.trans_le hA
  have h2 := siteWeight_pos (x i)
  have h3 := one_pos.trans_le (one_le_diam x)
  unfold size
  positivity

theorem size_mono {n : ℕ} {A : ℝ} (hA : 1 ≤ A) {p p' : ℕ} (hp : p ≤ p') (N : ℕ) (x : Fin n → Site) (i : Fin n) : size A p N x i ≤ size A p' N x i := by
  have h1 := one_pos.trans_le hA
  have h2 := one_le_weight (x i)
  have h2' := siteWeight_pos (x i)
  have h3 := one_pos.trans_le (one_le_diam x)
  unfold size
  gcongr

/-- The terms have a common summable majorant. -/
@[expose] def Majorized (s : Set ι) (f : ι → Site × Site → SourceJet) (p : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ s, ∀ A, 1 ≤ A → ∀ h, GrowsBy A h → ∀ (x : Fin n → Site) (i : Fin n) (y : Site × Site), |f r y n h (deltas x)| ≤ C * size A p N x i * pairDecay (x i) y

variable {f f' : ι → Site × Site → SourceJet} {T W : ι → SourceJet} {P : ι → Site → ℝ} {p u : ℕ}

theorem Majorized.mono (hf : Majorized s f p) {p' : ℕ} (hp : p ≤ p') : Majorized s f p' := fun n hn N => by
  obtain ⟨C, hC, H⟩ := hf n hn N
  refine ⟨C, hC, fun r hr A hA k hk x i y => (H r hr A hA k hk x i y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size_mono hA hp N x i) hC) (pairDecay_nonneg _ _)

theorem Majorized.summable (hf : Majorized s f p) {r : ι} (hr : r ∈ s) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) (x : Fin n → Site) : Summable fun y => f r y n h (deltas x) := by
  obtain ⟨C, hC, H⟩ := hf n hn 0
  obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
  exact Summable.of_norm_bounded ((hasSum_pairDecay (x ⟨0, hn⟩)).summable.mul_left _) fun y => H r hr A hA h hh' x ⟨0, hn⟩ y

/-- The sum over `y`, and the sum of the absolute values, are families with bounds of every power. -/
theorem Majorized.rapid_abs (hf : Majorized s f p) : RapidFam s (fun r n h q => ∑' y, |f r y n h q|) p := fun n hn N => by
  obtain ⟨C, hC, H⟩ := hf n hn N
  have hw := weightSum_nonneg
  refine ⟨C * (3 * (weightSum * weightSum)), fun r hr => ⟨by positivity, fun A hA h hh x i => ?_⟩⟩
  have h1 := tsum_of_norm_bounded (f := fun y => |f r y n h (deltas x)|) ((hasSum_pairDecay (x i)).mul_left (C * size A p N x i)) fun y => by
    rw [Real.norm_eq_abs, abs_abs]
    exact H r hr A hA h hh x i y
  refine h1.trans_eq ?_
  unfold size
  ring

theorem Majorized.rapid (hf : Majorized s f p) : RapidFam s (fun r n h q => ∑' y, f r y n h q) p := fun n hn N => by
  obtain ⟨C, H⟩ := hf.rapid_abs n hn N
  refine ⟨C, fun r hr => ⟨(H r hr).nonneg, fun A hA h hh x i => ?_⟩⟩
  have h1 : |∑' y, f r y n h (deltas x)| ≤ ∑' y, |f r y n h (deltas x)| := norm_tsum_le_tsum_norm (hf.summable hr hn (isSource_of_growsBy hh) x).norm
  exact (h1.trans (le_abs_self _)).trans ((H r hr).bound A hA h hh x i)

theorem RapidFam.mono (hT : RapidFam s T p) {p' : ℕ} (hp : p ≤ p') : RapidFam s T p' := fun n hn N => by
  obtain ⟨C, hC⟩ := hT n hn N
  exact ⟨C, fun r hr => (hC r hr).mono le_rfl hp le_rfl⟩

theorem RapidFam.subset (hT : RapidFam s T p) {s' : Set ι} (h : s' ⊆ s) : RapidFam s' T p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT n hn N
  exact ⟨C, fun r hr => hC r (h hr)⟩

theorem RapidFam.common (hT : RapidFam s T p) (n N : ℕ) : ∃ C, ∀ m, m ≤ n → ∀ r ∈ s, JetBound (T r) (m + 1) N p C := by
  choose C hC using fun m => hT (m + 1) (Nat.le_add_left 1 m) N
  refine ⟨∑ m ∈ range (n + 1), |C m|, fun m hm r hr => (hC m r hr).mono le_rfl le_rfl ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hm)))

/-- The terms of the trace. -/
theorem majorized_trace (hP : FastFam s P) (hT : RapidFam s T p) :
    Majorized s (fun r y n h q => P r (y.1 - y.2) * T r (n + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) (Pi.single y.2 1))) p := fun n hn N => by
  obtain ⟨κ, hκ, hK⟩ := hP 0
  obtain ⟨C, hC⟩ := hT (n + 1 + 1) (by omega) (N + 8)
  refine ⟨κ * |C|, by positivity, fun r hr A hA h hh x i y => ?_⟩
  have h1 := trace_term_le ((hC r hr).mono le_rfl le_rfl (le_abs_self C)) hA hh (K := fun p => P r (p.1 - p.2)) (κ := κ) (fun p => by simpa using hK r hr (p.1 - p.2)) x i y
  refine h1.trans ?_
  have h2 : decay4 (y.1 - x i) * decay4 (y.2 - x i) ≤ pairDecay (x i) y :=
    le_add_of_nonneg_right (add_nonneg (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)) (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)))
  have h3 := size_nonneg hA p N x i
  calc _ = κ * |C| * size A p N x i * (decay4 (y.1 - x i) * decay4 (y.2 - x i)) := by unfold size; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The absolute values of the terms of the drift. -/
theorem majorized_drift (hP : FastFam s P) (hW : RapidFam s W u) (hT : RapidFam s T p) : Majorized s (fun r y _ h q => ∑ I, |driftTerm (P r) (W r) (T r) I h q y|) (u + p) := fun n hn N => by
  obtain ⟨κ, hκ, hK⟩ := hP (u + p + N + 4)
  obtain ⟨C, hC⟩ := hT.common n (u + N + 4)
  obtain ⟨C', hC'⟩ := hW.common n (p + N + 4)
  refine ⟨Fintype.card (Finset (Fin n)) * (κ * |C'| * |C|), by positivity, fun r hr A hA h hh x i y => ?_⟩
  have h1 (I : Finset (Fin n)) := drift_term_le (fun m hm => (hC' m hm r hr).mono le_rfl le_rfl (le_abs_self C')) (fun m hm => (hC m hm r hr).mono le_rfl le_rfl (le_abs_self C)) le_rfl le_rfl (hK r hr) hA hh I x i y
  have h2 : decay4 (y.1 - x i) * decay4 (y.1 - y.2) + decay4 (y.2 - x i) * decay4 (y.1 - y.2) ≤ pairDecay (x i) y := le_add_of_nonneg_left (mul_nonneg (decay4_nonneg _) (decay4_nonneg _))
  have h3 := size_nonneg hA (u + p) N x i
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  calc _ ≤ ∑ _I : Finset (Fin n), κ * |C'| * |C| * size A (u + p) N x i * pairDecay (x i) y := Finset.sum_le_sum fun I _ => (h1 I).trans (by
        calc _ = κ * |C'| * |C| * size A (u + p) N x i * (decay4 (y.1 - x i) * decay4 (y.1 - y.2) + decay4 (y.2 - x i) * decay4 (y.1 - y.2)) := by unfold size; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- Termwise differentiation. -/
theorem hasDerivAt_tsum_of_bound {f f' : ℝ → Site × Site → ℝ} {a b t : ℝ} (ht : t ∈ Set.Ioo a b) {u : Site × Site → ℝ} (hu : Summable u) (hd : ∀ y, ∀ r ∈ Set.Ioo a b, HasDerivAt (fun r => f r y) (f' r y) r) (hb : ∀ y, ∀ r ∈ Set.Ioo a b, |f' r y| ≤ u y) (hs : Summable (f t)) :
    HasDerivAt (fun r => ∑' y, f r y) (∑' y, f' t y) t :=
  hasDerivAt_tsum_of_isPreconnected (g := fun y r => f r y) (g' := fun y r => f' r y) hu isOpen_Ioo isPreconnected_Ioo hd hb ht hs ht

end Phi44Eps.Proofs.SourceFlow
