module

public import Phi44Eps.Proofs.S9.Transfer.Drift
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The derivatives of the drift are controlled
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {n : ℕ}

theorem subfamilySnoc_update_of_mem (q : Fin n → Field) (I : Finset (Fin n)) (u w : Field) (j : Fin I.card) :
    subfamilySnoc (Function.update q (I.orderEmbOfFin rfl j) w) I u = Function.update (subfamilySnoc q I u) j.castSucc w := by
  rw [subfamilySnoc, subfamilySnoc, ← Fin.snoc_update]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne fun h => hk ((I.orderEmbOfFin rfl).injective h)]

theorem subfamilySnoc_update_of_notMem (q : Fin n → Field) {I : Finset (Fin n)} (u w : Field) {i : Fin n} (hi : i ∉ I) : subfamilySnoc (Function.update q i w) I u = subfamilySnoc q I u := by
  rw [subfamilySnoc, subfamilySnoc]
  congr 1
  funext k
  exact Function.update_of_ne (fun h : I.orderEmbOfFin rfl k = i => hi (h ▸ I.orderEmbOfFin_mem rfl k)) _ _

theorem finite_subfamilySnoc {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (I : Finset (Fin n)) {u : Field} (hu : u.support.Finite) (i : Fin (I.card + 1)) : (subfamilySnoc q I u i).support.Finite :=
  finite_snoc (fun _ => hq _) hu i

variable {N M NW u p : ℕ} {C CW κ A : ℝ}

theorem linear_driftTerm (Q : Site → ℝ) {W T : SourceJet} {h : Field} (hW : ∀ m, m ≤ n → IsLinearAt W (m + 1) h) (hT : ∀ m, m ≤ n → IsLinearAt T (m + 1) h) (I : Finset (Fin n)) (y : Site × Site) : LinearDir fun q => driftTerm Q W T I h q y := by
  intro q hq i v v' a b hv hv'
  have hcard (J : Finset (Fin n)) : J.card ≤ n := by simpa using Finset.card_le_univ J
  simp only [driftTerm]
  by_cases hi : i ∈ I
  · obtain ⟨j, rfl⟩ := exists_index hi
    simp only [subfamilySnoc_update_of_mem, subfamilySnoc_update_of_notMem q _ _ (fun h => (Finset.mem_compl.1 h) hi)]
    rw [hW _ (hcard I) _ (finite_subfamilySnoc hq I (finite_support_single _)) _ v v' a b hv hv']
    ring
  · obtain ⟨j, hj⟩ := exists_index (Finset.mem_compl.2 hi)
    subst hj
    simp only [subfamilySnoc_update_of_mem, subfamilySnoc_update_of_notMem q _ _ hi]
    rw [hT _ (hcard Iᶜ) _ (finite_subfamilySnoc hq Iᶜ (finite_support_single _)) _ v v' a b hv hv']
    ring

theorem summable_driftTerm {W T : SourceJet} (hW : ∀ m, m ≤ n → JetBound W (m + 1) NW u CW) (hT : ∀ m, m ≤ n → JetBound T (m + 1) (u + N + 4) p C) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹)
    (hA : 1 ≤ A) {h : Field} (hh : GrowsBy A h) (hn : 1 ≤ n) (I : Finset (Fin n)) (x : Fin n → Site) : Summable (driftTerm Q W T I h (deltas x)) :=
  Summable.of_norm_bounded (hasSum_drift (x ⟨0, hn⟩) _).summable fun y => drift_term_le hW hT hNW hM hQ hA hh I x ⟨0, hn⟩ y

theorem JetBound.common {T : ℝ → SourceJet} {D : Set ℝ} (h : ∀ m, m ≤ n → ∃ C, ∀ r ∈ D, JetBound (T r) (m + 1) N p C) : ∃ C, ∀ m, m ≤ n → ∀ r ∈ D, JetBound (T r) (m + 1) N p C := by
  choose! C hC using h
  refine ⟨∑ m ∈ range (n + 1), |C m|, fun m hm r hr => (hC m hm r hr).mono le_rfl le_rfl ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hm)))

/-- **The derivatives of the drift are controlled.** -/
theorem Control.drift {ψ : ℕ → Site → ℝ} (hψ : IsCutSeq ψ) {D : Set ℝ} {W T : ℝ → SourceJet} (hW : ∀ m, m ≤ n → Control ψ D W (m + 1) NW u) (hT : ∀ m, m ≤ n → Control ψ D T (m + 1) (u + N + 4) p) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M)
    {Q : ℝ → Site → ℝ} (hQ : ∀ r ∈ D, ∀ y, |Q r y| ≤ κ * (siteWeight y ^ M)⁻¹) (hn : 1 ≤ n) : Control ψ D (fun r => jetDrift (Q r) (W r) (T r)) n N (u + p) := by
  obtain ⟨CW, hCW⟩ := JetBound.common fun m hm => (hW m hm).bound
  obtain ⟨C, hC⟩ := JetBound.common fun m hm => (hT m hm).bound
  have hcard (J : Finset (Fin n)) : J.card ≤ n := by simpa using Finset.card_le_univ J
  have hsum (r : ℝ) (hr : r ∈ D) {h : Field} (hh : IsSource h) (I : Finset (Fin n)) (x : Fin n → Site) : Summable (driftTerm (Q r) (W r) (T r) I h (deltas x)) := by
    obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
    exact summable_driftTerm (fun m hm => hCW m hm r hr) (fun m hm => hC m hm r hr) hNW hM (hQ r hr) hA hh' hn I x
  refine ⟨fun r hr h hh => ?_, ⟨∑ _I : Finset (Fin n), κ * CW * C * (2 * (weightSum * weightSum)), fun r hr => ?_⟩, fun r hr Ω _ k hk hk' x => ?_, fun r hr h hh x => ?_⟩
  · have h1 (I : Finset (Fin n)) := (linear_tsum (F := fun y q => driftTerm (Q r) (W r) (T r) I h q y) (fun y => linear_driftTerm (Q r) (fun m hm => (hW m hm).linear r hr h hh) (fun m hm => (hT m hm).linear r hr h hh) I y) (hsum r hr hh I)).2
    intro q hq i v v' a b hv hv'
    simp only [jetDrift_eq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun I _ => h1 I q hq i v v' a b hv hv'
  · have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ r hr 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
    have h1 := (hCW 0 (Nat.zero_le _) r hr).nonneg
    have h2 := (hC 0 (Nat.zero_le _) r hr).nonneg
    have h3 := weightSum_nonneg
    refine ⟨Finset.sum_nonneg fun _ _ => by positivity, fun A hA h hh x i => ?_⟩
    rw [jetDrift_eq, sum_mul, sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    have h4 : ‖∑' y, driftTerm (Q r) (W r) (T r) I h (deltas x) y‖ ≤ _ := tsum_of_norm_bounded (hasSum_drift (x i) _) fun y => drift_term_le (fun m hm => hCW m hm r hr) (fun m hm => hC m hm r hr) hNW hM (hQ r hr) hA hh I x i y
    refine h4.trans_eq ?_
    ring
  · simp only [jetDrift_eq]
    refine Finset.measurable_fun_sum _ fun I _ => measurable_tsum' (fun y => ?_) fun ω => hsum r hr (hk' ω) I x
    simp only [driftTerm, subfamilySnoc_deltas]
    exact (((hW _ (hcard I)).meas r hr Ω k hk hk' _).const_mul _).mul ((hT _ (hcard Iᶜ)).meas r hr Ω k hk hk' _)
  · simp only [jetDrift_eq]
    obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
    refine tendsto_finsetSum _ fun I _ => ?_
    refine tendsto_tsum_of_dominated_convergence (hasSum_drift (x ⟨0, hn⟩) _).summable (fun y => ?_)
      (.of_forall fun j y => drift_term_le (fun m hm => hCW m hm r hr) (fun m hm => hC m hm r hr) hNW hM (hQ r hr) hA (hh'.cut (hψ.mem j)) I x ⟨0, hn⟩ y)
    simp only [driftTerm, subfamilySnoc_deltas]
    exact (tendsto_const_nhds.mul ((hW _ (hcard I)).tendsto r hr h hh _)).mul ((hT _ (hcard Iᶜ)).tendsto r hr h hh _)

end Phi44Eps.Proofs.Transfer
