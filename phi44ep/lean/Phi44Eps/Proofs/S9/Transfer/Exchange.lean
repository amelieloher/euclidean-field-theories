module

public import Phi44Eps.Proofs.S9.Transfer.Rapid
public import Phi44Eps.Proofs.S9.Transfer.Cancel
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The equation of the difference of two laws

For two functions `W₁`, `W₂` of the source with the common kernel `Q` the terms `½⟨∂W_i, Q ∂W_i⟩` differ by `⟨∂W̄, Q ∂(W₁-W₂)⟩`, `W̄ = ½(W₁+W₂)`, since `Q` is symmetric (`paper/phi44eps.tex`, line 3163). `twoLaw_identity` is this fact for the series of the
derivatives of order `n`: after the terms of the drift and of the responses are subtracted there remain the terms with `|I| ≥ 2` and the error from the kernels.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### Fast functions -/

theorem Fast.add {f f' : Site → ℝ} (h : Fast f) (h' : Fast f') : Fast fun x => f x + f' x := fun M => by
  obtain ⟨a, ha, h⟩ := h M
  obtain ⟨a', ha', h'⟩ := h' M
  exact ⟨a + a', add_nonneg ha ha', fun x => (abs_add_le _ _).trans ((add_le_add (h x) (h' x)).trans_eq (add_mul _ _ _).symm)⟩

theorem Fast.div {f : Site → ℝ} (h : Fast f) (c : ℝ) : Fast fun x => f x / c := fun M => by
  obtain ⟨a, ha, h⟩ := h M
  exact ⟨a / |c|, div_nonneg ha (abs_nonneg c), fun x => by rw [abs_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h x) (abs_nonneg c)⟩

theorem Tempered.add {f f' : Site → ℝ} (h : Tempered f) (h' : Tempered f') : Tempered fun x => f x + f' x := by
  obtain ⟨g, a, ha, h⟩ := h
  obtain ⟨g', a', ha', h'⟩ := h'
  refine ⟨max g g', a + a', add_nonneg ha ha', fun x => (abs_add_le _ _).trans ((add_le_add ((h x).trans ?_) ((h' x).trans ?_)).trans_eq (add_mul _ _ _).symm)⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_weight x) (le_max_left _ _)) ha
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_weight x) (le_max_right _ _)) ha'

theorem Tempered.div {f : Site → ℝ} (h : Tempered f) (c : ℝ) : Tempered fun x => f x / c := by
  obtain ⟨g, a, ha, h⟩ := h
  exact ⟨g, a / |c|, div_nonneg ha (abs_nonneg c), fun x => by rw [abs_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h x) (abs_nonneg c)⟩

/-! ### The trace and the drift of one law -/

variable {n : ℕ}

section One

variable {W : SourceJet} {k : Field} {w : Fin n → Field} {Q E : Site → ℝ}

private theorem Rapid.common (hW : Rapid W k w) (N : ℕ) : ∃ C, ∀ m, m ≤ n → JetBound W (m + 1) N 1 C := by
  obtain ⟨C, hC⟩ := JetBound.common (n := n) (T := fun _ => W) (D := {0}) (N := N) (p := 1) fun m _ => (hW.bound (m + 1) (by omega) N).imp fun C hC _ _ => hC
  exact ⟨C, fun m hm => hC m hm 0 rfl⟩

private theorem Rapid.slots (hW : Rapid W k w) (hn : 1 ≤ n) (M : ℕ) : ∃ a : ℝ, Slots w (fun _ => a) 0 M ⟨0, hn⟩ := by
  obtain ⟨a, ha, h⟩ := fast_common hW.fast M
  exact ⟨a, h _, fun j x => (h j x).trans (mul_le_mul_of_nonneg_left (by rw [pow_zero]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))) ha)⟩

theorem Rapid.summable_all (hW : Rapid W k w) (hn : 1 ≤ n) : Summable (jetTerm W k w) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.bound n hn (4 * n)
  obtain ⟨a, ha⟩ := hW.slots hn (1 + 4 * n)
  exact summable_jetTerm hC (g := 0) ⟨by omega, by omega⟩ hA hk ha

theorem Rapid.summable_drift (hW : Rapid W k w) (hn : 1 ≤ n) (hQ : Fast Q) (hQs : ∀ y, Q (-y) = Q y) :
    Summable (jetTerm (jetDrift Q W W) k w) ∧ jetSeries (jetDrift Q W W) k w = ∑ I : Finset (Fin n), jetSeries W k (subfamilySnoc w Iᶜ (jetPush Q W k w I)) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.common (1 + 4 * (n + 1) + 4)
  obtain ⟨κ, -, hκ⟩ := hQ (1 + 1 + 4 * (n + 1) + 4)
  obtain ⟨a, -, ha⟩ := fast_common hW.fast (1 + 1 + 4 * (n + 1) + 4)
  exact driftSeries (N := 4 * (n + 1)) (u := 1) (p := 1) hC hC le_rfl le_rfl hκ hQs hA hk hn le_rfl ha

private theorem Rapid.drift_add (hW : Rapid W k w) (hn : 1 ≤ n) (hE : Fast E) (hQ : Fast Q) (x : Fin n → Site) :
    jetDrift (fun y => E y + Q y) W W n k (deltas x) = jetDrift E W W n k (deltas x) + jetDrift Q W W n k (deltas x) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.common (1 + 4 * (n + 1) + 4)
  have hs {Q : Site → ℝ} (hQ : Fast Q) (I : Finset (Fin n)) : Summable (driftTerm Q W W I k (deltas x)) := by
    obtain ⟨κ, -, hκ⟩ := hQ (1 + 1 + 4 * (n + 1) + 4)
    exact summable_driftTerm (N := 4 * (n + 1)) (u := 1) (p := 1) hC hC le_rfl le_rfl hκ hA hk hn I x
  rw [jetDrift_eq, jetDrift_eq, jetDrift_eq, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [← (hs hE I).tsum_add (hs hQ I)]
  exact tsum_congr fun y => by simp only [driftTerm]; ring

private theorem Fast.bounded (hQ : Fast Q) : ∃ κ : ℝ, ∀ p : Site × Site, |Q (p.1 - p.2)| ≤ κ := by
  obtain ⟨κ, -, h⟩ := hQ 0
  exact ⟨κ, fun p => (h _).trans_eq (by simp)⟩

theorem Rapid.summable_trace (hW : Rapid W k w) (hn : 1 ≤ n) (hQ : Fast Q) : Summable (jetTerm (jetTrace Q W) k w) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.bound (n + 1 + 1) (by omega) (4 * n + 8)
  obtain ⟨κ, hκ⟩ := hQ.bounded
  obtain ⟨a, ha⟩ := hW.slots hn (1 + 4 * n)
  exact summable_jetTerm (jetBound_wTrace (N := 4 * n) hC (K := fun p => Q (p.1 - p.2)) hκ) (g := 0) ⟨by omega, by omega⟩ hA hk ha

private theorem Rapid.trace_add (hW : Rapid W k w) (hn : 1 ≤ n) (hE : Fast E) (hQ : Fast Q) (x : Fin n → Site) :
    jetTrace (fun y => E y + Q y) W n k (deltas x) = jetTrace E W n k (deltas x) + jetTrace Q W n k (deltas x) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.bound (n + 1 + 1) (by omega) (4 * n + 8)
  obtain ⟨κ, hκ⟩ := hE.bounded
  obtain ⟨κ', hκ'⟩ := hQ.bounded
  have h1 := Transfer.summable_trace hC hA hk (K := fun p => E (p.1 - p.2)) hκ hn x
  have h2 := Transfer.summable_trace hC hA hk (K := fun p => Q (p.1 - p.2)) hκ' hn x
  rw [jetTrace, jetTrace, jetTrace]
  refine Eq.trans (tsum_congr fun p => ?_) (h1.tsum_add h2)
  exact add_mul _ _ _

/-- The derivative in the length, with the kernel `E + Q`. -/
theorem Rapid.flow_eq (hW : Rapid W k w) (hn : 1 ≤ n) (hE : Fast E) (hEs : ∀ y, E (-y) = E y) (hQ : Fast Q) (hQs : ∀ y, Q (-y) = Q y) :
    Summable (jetTerm (fun l h q => jetTrace E W l h q + jetDrift E W W l h q) k w) ∧
    jetSeries (fun l h q => jetTrace (fun y => E y + Q y) W l h q / 2 + jetDrift (fun y => E y + Q y) W W l h q / 2) k w =
      jetSeries (fun l h q => jetTrace E W l h q + jetDrift E W W l h q) k w / 2 + jetSeries (jetTrace Q W) k w / 2 + (∑ I : Finset (Fin n), jetSeries W k (subfamilySnoc w Iᶜ (jetPush Q W k w I))) / 2 := by
  have h1 := jetSeries_add (hW.summable_trace hn hE) (hW.summable_drift hn hE hEs).1
  have h2 := hW.summable_trace hn hQ
  have h3 := hW.summable_drift hn hQ hQs
  refine ⟨h1.1, ?_⟩
  rw [← h3.2]
  have hs := ((h1.1.hasSum.div_const 2).add (h2.hasSum.div_const 2)).add (h3.1.hasSum.div_const 2)
  refine Eq.trans (tsum_congr fun x => ?_) hs.tsum_eq
  have e1 := hW.drift_add hn hE hQ x
  have e2 := hW.trace_add hn hE hQ x
  change _ * (jetTrace _ W n k (deltas x) / 2 + jetDrift _ W W n k (deltas x) / 2) = _ * (jetTrace E W n k (deltas x) + jetDrift E W W n k (deltas x)) / 2 + _ * jetTrace Q W n k (deltas x) / 2 + _ * jetDrift Q W W n k (deltas x) / 2
  rw [e1, e2]
  ring

end One

/-! ### Two laws -/

/-- Two functions of the source, and the common kernel at the points of the two lattices. -/
structure LawPair (W : Fin 2 → SourceJet) (k : Fin 2 → Field) (w : Fin 2 → Fin n → Field) (K : Fin 2 → Fin 2 → Site → Site → ℝ) : Prop where
  pos : 1 ≤ n
  rapid : ∀ i, Rapid (W i) (k i) (w i)
  kernel : ∀ i i', RapidKernel (K i i')
  symm : ∀ i i' z y, K i i' z y = K i' i y z

/-- `Q ∂^{|I|+1}W̄(h)[v_I]` at the points of the `i`-th lattice. -/
@[expose] noncomputable def pairPush (W : Fin 2 → SourceJet) (k : Fin 2 → Field) (w : Fin 2 → Fin n → Field) (K : Fin 2 → Fin 2 → Site → Site → ℝ) (i : Fin 2) (I : Finset (Fin n)) : Field :=
  fun z => (∑ i', applyKernel (K i i') (partialGrad (W i') (k i') (w i') I) z) / 2

variable {W : Fin 2 → SourceJet} {k : Fin 2 → Field} {w : Fin 2 → Fin n → Field} {K : Fin 2 → Fin 2 → Site → Site → ℝ}

private theorem compl_empty_nonempty (hn : 1 ≤ n) : (∅ᶜ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, by simp⟩

section
variable (H : LawPair W k w K)
include H

private theorem LawPair.push_or (i i' : Fin 2) (I : Finset (Fin n)) : Fast (applyKernel (K i i') (partialGrad (W i') (k i') (w i') I)) ∨ Tempered (applyKernel (K i i') (partialGrad (W i') (k i') (w i') I)) ∧ Iᶜ.Nonempty := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact .inr ⟨tempered_applyKernel (H.kernel i i') ((H.rapid i').grad_tempered _), compl_empty_nonempty H.pos⟩
  · exact .inl (fast_applyKernel (H.kernel i i') ((H.rapid i').grad_fast hI))

theorem LawPair.pairPush_or (i : Fin 2) (I : Finset (Fin n)) : Fast (pairPush W k w K i I) ∨ Tempered (pairPush W k w K i I) ∧ Iᶜ.Nonempty := by
  unfold pairPush
  simp only [Fin.sum_univ_two]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact .inr ⟨((tempered_applyKernel (H.kernel i 0) ((H.rapid 0).grad_tempered _)).add (tempered_applyKernel (H.kernel i 1) ((H.rapid 1).grad_tempered _))).div 2, compl_empty_nonempty H.pos⟩
  · exact .inl (((fast_applyKernel (H.kernel i 0) ((H.rapid 0).grad_fast hI)).add (fast_applyKernel (H.kernel i 1) ((H.rapid 1).grad_fast hI))).div 2)

/-- `⟨∂^{|I^c|+1}W_i[w_{I^c}], Q ∂^{|I|+1}W_{i'}[w_I]⟩`. -/
private noncomputable def LawPair.cross (_ : LawPair W k w K) (i i' : Fin 2) (I : Finset (Fin n)) : ℝ := jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (applyKernel (K i i') (partialGrad (W i') (k i') (w i') I)))

private theorem LawPair.cross_swap (i i' : Fin 2) (I : Finset (Fin n)) : H.cross i i' I = H.cross i' i Iᶜ := by
  have hf : Fast (partialGrad (W i) (k i) (w i) Iᶜ) ∨ Fast (partialGrad (W i') (k i') (w i') I) := by
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact .inl ((H.rapid i).grad_fast (compl_empty_nonempty H.pos))
    · exact .inr ((H.rapid i').grad_fast hI)
  have e : (fun y z => K i i' z y) = K i' i := by
    funext y z
    exact H.symm i i' z y
  have h1 := pairing_swap (H.kernel i i') ((H.rapid i).grad_tempered Iᶜ) ((H.rapid i').grad_tempered I) hf
  rw [e] at h1
  have h2 := ((H.rapid i').hasSum Iᶜᶜ (H.push_or i' i Iᶜ)).tsum_eq
  rw [LawPair.cross, LawPair.cross, ← h2, ← ((H.rapid i).hasSum Iᶜ (H.push_or i i' I)).tsum_eq, h1]
  simp only [compl_compl]

theorem LawPair.summable_push (i : Fin 2) (I : Finset (Fin n)) : Summable (jetTerm (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I))) := (H.rapid i).summable Iᶜ (H.pairPush_or i I)

private theorem LawPair.push_eq_cross (i : Fin 2) (I : Finset (Fin n)) : jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I)) = (H.cross i 0 I + H.cross i 1 I) / 2 := by
  have h0 := (H.rapid i).hasSum Iᶜ (H.push_or i 0 I)
  have h1 := (H.rapid i).hasSum Iᶜ (H.push_or i 1 I)
  refine ((H.rapid i).hasSum Iᶜ (H.pairPush_or i I)).unique (((h0.add h1).div_const 2).congr_fun fun z => ?_)
  rw [pairPush, Fin.sum_univ_two]
  ring

/-- **The equation of the difference.** -/
theorem LawPair.twoLaw_identity {E Q : Fin 2 → Site → ℝ} (hE : ∀ i, Fast (E i)) (hEs : ∀ i y, E i (-y) = E i y) (hQ : ∀ i, Fast (Q i)) (hQs : ∀ i y, Q i (-y) = Q i y) (hK : ∀ i z y, K i i z y = Q i (z - y))
    (h1 : ∀ i, IsSymmAt (W i) (n + 1) (k i)) (h2 : ∀ i, IsSymmAt (W i) n (k i)) {J : Fin 2 → ℝ}
    (hJ : ∀ i, J i = jetSeries (fun l h q => jetTrace (fun y => E i y + Q i y) (W i) l h q / 2 + jetDrift (fun y => E i y + Q i y) (W i) (W i) l h q / 2) (k i) (w i) - jetSeries (jetTrace (Q i) (W i)) (k i) (w i) / 2 -
      jetSeries (W i) (k i) (snoc (w i) (pairPush W k w K i ∅)) - ∑ j, jetSeries (W i) (k i) (Function.update (w i) j (pairPush W k w K i {j}))) :
    J 0 - J 1 = ∑ I : Finset (Fin n) with 2 ≤ I.card, ∑ i : Fin 2, (-1) ^ i.val * jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I)) +
      (∑ i : Fin 2, (-1) ^ i.val * jetSeries (fun l h q => jetTrace (E i) (W i) l h q + jetDrift (E i) (W i) (W i) l h q) (k i) (w i)) / 2 := by
  have hc (i : Fin 2) (I : Finset (Fin n)) : jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (jetPush (Q i) (W i) (k i) (w i) I)) = H.cross i i I := by
    rw [LawPair.cross]
    congr 2
    funext z
    exact tsum_congr fun y => by rw [hK]; rfl
  have hJ' (i : Fin 2) : J i = jetSeries (fun l h q => jetTrace (E i) (W i) l h q + jetDrift (E i) (W i) (W i) l h q) (k i) (w i) / 2 + (∑ I, H.cross i i I) / 2 - (∑ I, H.cross i 0 I + ∑ I, H.cross i 1 I) / 2 +
      ∑ I : Finset (Fin n) with 2 ≤ I.card, jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I)) := by
    have e1 := sum_subsets fun I : Finset (Fin n) => jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I))
    have e2 : ∑ I : Finset (Fin n), jetSeries (W i) (k i) (subfamilySnoc (w i) Iᶜ (pairPush W k w K i I)) = (∑ I, H.cross i 0 I + ∑ I, H.cross i 1 I) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun I _ => H.push_eq_cross i I
    rw [e2] at e1
    simp only [jetSeries_empty (h1 i), jetSeries_singleton (h2 i)] at e1
    rw [hJ, ((H.rapid i).flow_eq H.pos (hE i) (hEs i) (hQ i) (hQs i)).2, e1]
    simp only [hc]
    ring
  have hx : ∑ I, H.cross 0 1 I = ∑ I, H.cross 1 0 I := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm compl (compl_involutive (α := Finset (Fin n)))) fun I => H.cross 1 0 I]
    exact sum_congr rfl fun I _ => H.cross_swap 0 1 I
  rw [hJ' 0, hJ' 1, hx]
  simp only [Fin.sum_univ_two, sum_add_distrib, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul, sum_neg_distrib]
  ring

end

end Phi44Eps.Proofs.Transfer
