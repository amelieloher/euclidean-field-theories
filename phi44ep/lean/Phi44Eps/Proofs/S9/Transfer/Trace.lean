module

public import Phi44Eps.Proofs.S9.Transfer.Control
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The trace of the second derivative

`wTrace K T` has the values `∑_{p₁,p₂} K(p₁,p₂) ∂^{l+2}T(h)[q,δ_{p₁},δ_{p₂}]`; for `K(p) = Q(p₁-p₂)` it is `jetTrace Q T`. For a bounded `K` it is controlled at the order `n`, if `T` is controlled at the order `n+2` with a power of the diameter that is larger by eight.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### Sums over pairs of sites -/

@[expose] noncomputable def decay4 (x : Site) : ℝ := (siteWeight x ^ 4)⁻¹

@[expose] noncomputable def weightSum : ℝ := ∑' x : Site, decay4 x

theorem decay4_nonneg (x : Site) : 0 ≤ decay4 x := inv_nonneg.2 (pow_nonneg (siteWeight_pos x).le _)

theorem weightSum_nonneg : 0 ≤ weightSum := tsum_nonneg decay4_nonneg

theorem hasSum_pair (e : Site × Site ≃ Site × Site) : HasSum (fun p => decay4 (e p).1 * decay4 (e p).2) (weightSum * weightSum) := by
  have h : Summable decay4 := summable_weight
  exact e.hasSum_iff.2 (h.hasSum.mul h.hasSum (h.mul_of_nonneg h decay4_nonneg decay4_nonneg))

theorem deltas_snoc {n : ℕ} (x : Fin n → Site) (y : Site) : deltas (Fin.snoc (α := fun _ => Site) x y) = snoc (deltas x) (Pi.single y 1) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snoc_last, deltas, Fin.snoc_last]
  · rw [snoc_castSucc, deltas, Fin.snoc_castSucc]; rfl

theorem diam_snoc_le {n : ℕ} (x : Fin n → Site) (y : Site) : siteDiam x ≤ siteDiam (Fin.snoc (α := fun _ => Site) x y) := by
  refine Metric.diam_mono ?_ (Set.finite_range _).isBounded
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, by simp only [Fin.snoc_castSucc]⟩

theorem weight_sub_le_diam {n : ℕ} (x : Fin n → Site) (i j : Fin n) : siteWeight (x i - x j) ≤ 1 + siteDiam x := by
  have h := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (x i)) i j
  rw [siteWeight, siteNorm_sub]
  exact add_le_add le_rfl h

theorem inv_diam_le_decay4 {n : ℕ} (x : Fin n → Site) (i j : Fin n) : ((1 + siteDiam x) ^ 4)⁻¹ ≤ decay4 (x i - x j) :=
  inv_anti₀ (pow_pos (siteWeight_pos _) _) (pow_le_pow_left₀ (siteWeight_pos _).le (weight_sub_le_diam x i j) 4)

/-! ### Series of functions that are linear in the directions -/

/-- Linear in each of the directions with finite support. -/
@[expose] def LinearDir {n : ℕ} (F : (Fin n → Field) → ℝ) : Prop :=
  ∀ q : Fin n → Field, (∀ i, (q i).support.Finite) → ∀ (i : Fin n) (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite → F (Function.update q i (a • u + b • v)) = a * F (Function.update q i u) + b * F (Function.update q i v)

/-- The expansion in the functions `δ_x`. -/
theorem LinearDir.expand {n : ℕ} {F : (Fin n → Field) → ℝ} (hF : LinearDir F) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : F q = ∑ x ∈ Fintype.piFinset fun i => (hq i).toFinset, (∏ i, q i (x i)) * F (deltas x) := by
  let L : SourceJet := fun m _ v => if hm : m = n then F fun i => v (Fin.cast hm.symm i) else 0
  have hL (v : Fin n → Field) : L n 0 v = F v := by simp [L]
  have hlin : IsLinearAt L n 0 := fun q hq i u v a b hu hv => by simpa only [hL] using hF q hq i u v a b hu hv
  have h2 := (jetSeries_eq_of_linear hlin hq).2
  rw [hL] at h2
  rw [← h2, jetSeries, tsum_eq_sum (s := Fintype.piFinset fun i => (hq i).toFinset) fun x hx => ?_]
  · exact sum_congr rfl fun x _ => congrArg _ (hL (deltas x))
  · simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [jetTerm, prod_eq_zero (mem_univ i) (by simpa using hi), zero_mul]

theorem finite_update {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (i : Fin n) {w : Field} (hw : w.support.Finite) (j : Fin n) : (Function.update q i w j).support.Finite := by
  by_cases hj : j = i
  · subst hj; simpa using hw
  · simpa [hj] using hq j

/-- A series of functions that are linear in the directions, if it converges at the functions `δ_x`. -/
theorem linear_tsum {ι : Type*} {n : ℕ} {F : ι → (Fin n → Field) → ℝ} (hF : ∀ y, LinearDir (F y)) (hs : ∀ x : Fin n → Site, Summable fun y => F y (deltas x)) :
    (∀ q : Fin n → Field, (∀ i, (q i).support.Finite) → Summable fun y => F y q) ∧ LinearDir fun q => ∑' y, F y q := by
  have h (q : Fin n → Field) (hq : ∀ i, (q i).support.Finite) : Summable fun y => F y q := by
    simp only [fun y => (hF y).expand hq]
    exact summable_sum fun x _ => (hs x).mul_left _
  refine ⟨h, fun q hq i u v a b hu hv => ?_⟩
  have h1 := ((h _ (finite_update hq i hu)).hasSum.mul_left a).add ((h _ (finite_update hq i hv)).hasSum.mul_left b)
  exact Eq.trans (tsum_congr fun y => hF y q hq i u v a b hu hv) h1.tsum_eq

/-! ### The trace -/

@[expose] noncomputable def wTrace (K : Site × Site → ℝ) (T : SourceJet) : SourceJet := fun l h q => ∑' p : Site × Site, K p * T (l + 1 + 1) h (snoc (snoc q (Pi.single p.1 1)) (Pi.single p.2 1))

variable {n N p : ℕ} {C κ A : ℝ}

/-- The terms of the trace at the functions `δ_x`. -/
theorem trace_term_le {T : SourceJet} (hT : JetBound T (n + 1 + 1) (N + 8) p C) (hA : 1 ≤ A) {h : Field} (hh : GrowsBy A h) {K : Site × Site → ℝ} (hK : ∀ p, |K p| ≤ κ) (x : Fin n → Site) (i : Fin n) (y : Site × Site) :
    |K y * T (n + 1 + 1) h (snoc (snoc (deltas x) (Pi.single y.1 1)) (Pi.single y.2 1))| ≤ κ * (C * A ^ p * (siteWeight (x i) ^ p * ((1 + siteDiam x) ^ N)⁻¹)) * (decay4 (y.1 - x i) * decay4 (y.2 - x i)) := by
  let x₁ : Fin (n + 1) → Site := Fin.snoc (α := fun _ => Site) x y.1
  let x₂ : Fin (n + 1 + 1) → Site := Fin.snoc (α := fun _ => Site) x₁ y.2
  have h0 := hT.bound A hA h hh x₂ i.castSucc.castSucc
  have e0 : x₂ i.castSucc.castSucc = x i := by simp only [x₂, x₁, Fin.snoc_castSucc]
  have e1 : x₂ (Fin.last n).castSucc = y.1 := by simp only [x₂, x₁, Fin.snoc_castSucc, Fin.snoc_last]
  have e2 : x₂ (Fin.last (n + 1)) = y.2 := by simp only [x₂, Fin.snoc_last]
  have hD : siteDiam x ≤ siteDiam x₂ := (diam_snoc_le x y.1).trans (diam_snoc_le x₁ y.2)
  have h1 := inv_diam_le_decay4 x₂ (Fin.last n).castSucc i.castSucc.castSucc
  have h2 := inv_diam_le_decay4 x₂ (Fin.last (n + 1)) i.castSucc.castSucc
  rw [e1, e0] at h1
  rw [e2, e0] at h2
  have hd1 := one_pos.trans_le (one_le_diam x)
  have hd2 := one_pos.trans_le (one_le_diam x₂)
  have h3 : ((1 + siteDiam x₂) ^ (N + 8))⁻¹ ≤ ((1 + siteDiam x) ^ N)⁻¹ * (decay4 (y.1 - x i) * decay4 (y.2 - x i)) := by
    rw [show N + 8 = N + (4 + 4) by ring, pow_add, pow_add, mul_inv, mul_inv]
    refine mul_le_mul (inv_anti₀ (pow_pos hd1 _) (pow_le_pow_left₀ hd1.le (by linarith) _)) (mul_le_mul h1 h2 (inv_nonneg.2 (pow_nonneg hd2.le _)) (decay4_nonneg _)) ?_ (inv_nonneg.2 (pow_nonneg hd1.le _))
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hd2.le _)) (inv_nonneg.2 (pow_nonneg hd2.le _))
  have hw := siteWeight_pos (x i)
  have hA0 := one_pos.trans_le hA
  rw [abs_mul, ← deltas_snoc, ← deltas_snoc]
  rw [e0] at h0
  have h4 : |T (n + 1 + 1) h (deltas x₂)| ≤ C * A ^ p * (siteWeight (x i) ^ p * (((1 + siteDiam x) ^ N)⁻¹ * (decay4 (y.1 - x i) * decay4 (y.2 - x i)))) :=
    h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hw.le _)) (mul_nonneg hT.nonneg (pow_nonneg hA0.le _)))
  refine (mul_le_mul (hK y) h4 (abs_nonneg _) ((abs_nonneg _).trans (hK y))).trans_eq ?_
  ring

private theorem hasSum_trace (x : Site) (c : ℝ) : HasSum (fun y : Site × Site => c * (decay4 (y.1 - x) * decay4 (y.2 - x))) (c * (weightSum * weightSum)) :=
  (hasSum_pair ((Equiv.subRight x).prodCongr (Equiv.subRight x))).mul_left c

theorem summable_trace {T : SourceJet} (hT : JetBound T (n + 1 + 1) (N + 8) p C) (hA : 1 ≤ A) {h : Field} (hh : GrowsBy A h) {K : Site × Site → ℝ} (hK : ∀ p, |K p| ≤ κ) (hn : 1 ≤ n) (x : Fin n → Site) :
    Summable fun y : Site × Site => K y * T (n + 1 + 1) h (snoc (snoc (deltas x) (Pi.single y.1 1)) (Pi.single y.2 1)) :=
  Summable.of_norm_bounded (hasSum_trace (x ⟨0, hn⟩) _).summable fun y => trace_term_le hT hA hh hK x ⟨0, hn⟩ y

theorem jetBound_wTrace {T : SourceJet} (hT : JetBound T (n + 1 + 1) (N + 8) p C) {K : Site × Site → ℝ} (hK : ∀ p, |K p| ≤ κ) : JetBound (wTrace K T) n N p (κ * C * (weightSum * weightSum)) := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (hK 0)
  refine ⟨mul_nonneg (mul_nonneg hκ hT.nonneg) (mul_nonneg weightSum_nonneg weightSum_nonneg), fun A hA h hh x i => ?_⟩
  have h1 : ‖wTrace K T n h (deltas x)‖ ≤ _ := tsum_of_norm_bounded (hasSum_trace (x i) _) fun y => trace_term_le hT hA hh hK x i y
  refine h1.trans_eq ?_
  ring

/-- Convergence of the values at `δ_x`, if the kernels and the values of `T` converge. -/
theorem tendsto_wTrace {T : SourceJet} (hT : JetBound T (n + 1 + 1) (N + 8) p C) (hA : 1 ≤ A) {hs : ℕ → Field} {h : Field} (hh : ∀ j, GrowsBy A (hs j)) {Ks : ℕ → Site × Site → ℝ} {K : Site × Site → ℝ} (hK : ∀ j p, |Ks j p| ≤ κ) (hn : 1 ≤ n) (x : Fin n → Site)
    (h1 : ∀ x : Fin (n + 1 + 1) → Site, Tendsto (fun j => T (n + 1 + 1) (hs j) (deltas x)) atTop (𝓝 (T (n + 1 + 1) h (deltas x)))) (h2 : ∀ p, Tendsto (fun j => Ks j p) atTop (𝓝 (K p))) :
    Tendsto (fun j => wTrace (Ks j) T n (hs j) (deltas x)) atTop (𝓝 (wTrace K T n h (deltas x))) := by
  refine tendsto_tsum_of_dominated_convergence (hasSum_trace (x ⟨0, hn⟩) _).summable (fun y => ?_) (.of_forall fun j y => trace_term_le hT hA (hh j) (hK j) x ⟨0, hn⟩ y)
  simp only [← deltas_snoc]
  exact (h2 y).mul (h1 _)

/-- The trace is linear in the directions with finite support. -/
theorem linear_wTrace {T : SourceJet} (hT : JetBound T (n + 1 + 1) (N + 8) p C) {h : Field} (hh : IsSource h) (hl : IsLinearAt T (n + 1 + 1) h) {K : Site × Site → ℝ} (hK : ∀ p, |K p| ≤ κ) (hn : 1 ≤ n) : IsLinearAt (wTrace K T) n h := by
  obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
  refine (linear_tsum (F := fun (y : Site × Site) (q : Fin n → Field) => K y * T (n + 1 + 1) h (snoc (snoc q (Pi.single y.1 1)) (Pi.single y.2 1))) (fun y q hq i u v a b hu hv => ?_) fun x => summable_trace hT hA hh' hK hn x).2
  have hup (w : Field) : snoc (snoc (Function.update q i w) (Pi.single y.1 1)) (Pi.single y.2 1) = Function.update (snoc (snoc q (Pi.single y.1 1)) (Pi.single y.2 1)) i.castSucc.castSucc w := by
    simp only [snoc, Fin.snoc_update]
  simp only [hup]
  rw [hl _ (finite_snoc (finite_snoc hq (finite_support_single _)) (finite_support_single _)) _ u v a b hu hv]
  ring

/-- The trace is controlled. -/
theorem Control.wTrace {ψ : ℕ → Site → ℝ} (hψ : IsCutSeq ψ) {D : Set ℝ} {T : ℝ → SourceJet} (hT : Control ψ D T (n + 1 + 1) (N + 8) p) (hn : 1 ≤ n) {K : ℝ → Site × Site → ℝ} (hK : ∀ r ∈ D, ∀ p, |K r p| ≤ κ) :
    Control ψ D (fun r => wTrace (K r) (T r)) n N p := by
  obtain ⟨C, hC⟩ := hT.bound
  refine ⟨fun r hr h hh => linear_wTrace (hC r hr) hh (hT.linear r hr h hh) (hK r hr) hn, ⟨_, fun r hr => jetBound_wTrace (hC r hr) (hK r hr)⟩, fun r hr Ω _ k hk hk' x => ?_, fun r hr h hh x => ?_⟩
  · refine measurable_tsum' (fun y => ?_) fun ω => ?_
    · simp only [← deltas_snoc]
      exact (hT.meas r hr Ω k hk hk' _).const_mul _
    · obtain ⟨A, hA, hh'⟩ := exists_growsBy (hk' ω)
      exact summable_trace (hC r hr) hA hh' (hK r hr) hn x
  · obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
    exact tendsto_wTrace (hC r hr) hA (fun j => hh'.cut (hψ.mem j)) (fun _ => hK r hr) hn x (hT.tendsto r hr h hh) fun _ => tendsto_const_nhds

end Phi44Eps.Proofs.Transfer
