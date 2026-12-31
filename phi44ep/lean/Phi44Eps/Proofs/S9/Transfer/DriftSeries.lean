module

public import Phi44Eps.Proofs.S9.Transfer.Fubini
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The series of the drift, continued

`driftSeries`: the series of `jetDrift Q W T` in directions `v` that decay is `∑_I ∂^{|I^c|+1}T(k)[v_{I^c}, Q ∂^{|I|+1}W(k)[v_I]]`.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {n N M M' NW u p : ℕ} {C CW κ A a : ℝ} {k : Field} {v : Fin n → Field}

theorem decay_mono (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) (h : M' ≤ M) (i : Fin n) (x : Site) : |v i x| ≤ a * (siteWeight x ^ M')⁻¹ := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv i 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
  exact (hv i x).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (siteWeight_pos _) _) (pow_le_pow_right₀ (one_le_weight x) h)) ha)

/-- The double series over the sites of the directions and over the two sites of `Q` converges absolutely. -/
theorem summable_joint {W T : SourceJet} (hW : ∀ m, m ≤ n → JetBound W (m + 1) NW u CW) (hT : ∀ m, m ≤ n → JetBound T (m + 1) (u + N + 4) p C) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹)
    (hA : 1 ≤ A) (hk : GrowsBy A k) (hn : 1 ≤ n) (hN : 4 * n ≤ N) (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) (hM' : u + p + 4 * n ≤ M) (I : Finset (Fin n)) :
    Summable fun z : (Fin n → Site) × (Site × Site) => (∏ i, v i (z.1 i)) * driftTerm Q W T I k (deltas z.1) z.2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hs : Slots v (fun _ => a) 0 M i₀ := ⟨hv i₀, fun j x => (decay_mono hv (Nat.zero_le M) j x).trans_eq (by simp)⟩
  have he : Exponents n N (u + p) 0 M := ⟨by omega, by omega⟩
  set c := κ * CW * C * A ^ (u + p) with hc
  have hCW := (hW 0 (Nat.zero_le _)).nonneg
  have hC := (hT 0 (Nat.zero_le _)).nonneg
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
  have hA0 := one_pos.trans_le hA
  have hc0 : 0 ≤ c := by positivity
  let P : Site → Site × Site → ℝ := fun x y => decay4 (y.1 - x) * decay4 (y.1 - y.2) + decay4 (y.2 - x) * decay4 (y.1 - y.2)
  have hP (x : Site) (y : Site × Site) : 0 ≤ P x y := add_nonneg (mul_nonneg (decay4_nonneg _) (decay4_nonneg _)) (mul_nonneg (decay4_nonneg _) (decay4_nonneg _))
  let G : (Fin n → Site) → ℝ := fun x => (∏ _j : Fin n, a) * domin x * c
  have ha : 0 ≤ a := hs.nonneg i₀
  have hG (x : Fin n → Site) : 0 ≤ G x := mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => ha) (domin_nonneg x)) hc0
  have h1 : Summable fun z : (Fin n → Site) × (Site × Site) => G z.1 * P (z.1 i₀) z.2 := by
    refine (summable_prod_of_nonneg fun z => mul_nonneg (hG _) (hP _ _)).2 ⟨fun x => (hasSum_drift (x i₀) (G x)).summable, ?_⟩
    have e (x : Fin n → Site) : ∑' y, G x * P (x i₀) y = G x * (2 * (weightSum * weightSum)) := (hasSum_drift (x i₀) (G x)).tsum_eq
    simp only [e]
    exact (((summable_domin n).mul_left _).mul_right c).mul_right _
  refine Summable.of_norm_bounded h1 fun z => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_prod]
  refine (mul_le_mul_of_nonneg_left (drift_term_le hW hT hNW hM hQ hA hk I z.1 i₀ z.2) (prod_nonneg fun _ _ => abs_nonneg _)).trans ?_
  have h2 := slots_weight_le he hs z.1
  calc _ = (∏ j, |v j (z.1 j)|) * (siteWeight (z.1 i₀) ^ (u + p) * ((1 + siteDiam z.1) ^ N)⁻¹) * (c * P (z.1 i₀) z.2) := by simp only [P, hc]; ring
    _ ≤ (∏ _j : Fin n, a) * domin z.1 * (c * P (z.1 i₀) z.2) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hc0 (hP _ _))
    _ = _ := by simp only [G]; ring

/-- One term of the series of the drift. -/
theorem driftSeries_term {W T : SourceJet} (hW : ∀ m, m ≤ n → JetBound W (m + 1) NW u CW) (hT : ∀ m, m ≤ n → JetBound T (m + 1) (u + N + 4) p C) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹)
    (hQs : ∀ y, Q (-y) = Q y) (hA : 1 ≤ A) (hk : GrowsBy A k) (hn : 1 ≤ n) (hN : 4 * (n + 1) ≤ N) (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) (I : Finset (Fin n)) :
    Summable (jetTerm T k (subfamilySnoc v Iᶜ (jetPush Q W k v I))) ∧ Summable (fun x : Fin n → Site => (∏ i, v i (x i)) * ∑' y, driftTerm Q W T I k (deltas x) y) ∧
      ∑' x : Fin n → Site, (∏ i, v i (x i)) * ∑' y, driftTerm Q W T I k (deltas x) y = jetSeries T k (subfamilySnoc v Iᶜ (jetPush Q W k v I)) := by
  have hcard (J : Finset (Fin n)) : J.card ≤ n := by simpa using Finset.card_le_univ J
  have hf := summable_joint hW hT hNW hM hQ hA hk hn (by omega) hv (by omega) I
  set f : (Fin n → Site) × (Site × Site) → ℝ := fun z => (∏ i, v i (z.1 i)) * driftTerm Q W T I k (deltas z.1) z.2 with hfdef
  -- the new coordinates
  let E : ((Fin Iᶜ.card → Site) × Site) × ((Fin I.card → Site) × Site) ≃ (Fin n → Site) × (Site × Site) :=
    { toFun := fun z => (splitSites I (z.2.1, z.1.1), (z.2.2, z.1.2))
      invFun := fun z => ((((splitSites I).symm z.1).2, z.2.2), (((splitSites I).symm z.1).1, z.2.1))
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  let e₁ : (Fin Iᶜ.card → Site) × Site ≃ (Fin (Iᶜ.card + 1) → Site) := (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Site)
  let e₂ : (Fin I.card → Site) × Site ≃ (Fin (I.card + 1) → Site) := (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Site)
  have he₁ (z : (Fin Iᶜ.card → Site) × Site) : e₁ z = Fin.snoc (α := fun _ => Site) z.1 z.2 := rfl
  have he₂ (z : (Fin I.card → Site) × Site) : e₂ z = Fin.snoc (α := fun _ => Site) z.1 z.2 := rfl
  have hvI (i : Fin I.card) (x : Site) : |subDir v I i x| ≤ a * (siteWeight x ^ M)⁻¹ := hv _ x
  have hc := hcard I
  have hpush (y₂ : Site) := push_eq (hW _ hc) (by omega) (by omega : u + 4 * (I.card + 1) ≤ M) hA hk hvI hQ y₂
  have hE (z : (Fin Iᶜ.card → Site) × Site) (w : (Fin I.card → Site) × Site) : f (E (z, w)) = (∏ j, subDir v Iᶜ j (z.1 j)) * T (Iᶜ.card + 1) k (deltas (e₁ z)) * jetTerm W k (snoc (subDir v I) fun y => Q (z.2 - y)) (e₂ w) := by
    have h1 : subSites (splitSites I (w.1, z.1)) I w.2 = e₂ w := by rw [he₂]; simp only [subSites, splitSites_mem]
    have h2 : subSites (splitSites I (w.1, z.1)) Iᶜ z.2 = e₁ z := by rw [he₁]; simp only [subSites, splitSites_compl]
    change (∏ i, v i (splitSites I (w.1, z.1) i)) * driftTerm Q W T I k (deltas (splitSites I (w.1, z.1))) (w.2, z.2) = _
    rw [prod_split, driftTerm, subfamilySnoc_deltas, subfamilySnoc_deltas, h1, h2, he₂, jetTerm_snoc', ← hQs, neg_sub]
    ring
  have hinner (z : (Fin Iᶜ.card → Site) × Site) : ∑' w, f (E (z, w)) = jetTerm T k (subfamilySnoc v Iᶜ (jetPush Q W k v I)) (e₁ z) := by
    simp only [hE]
    rw [tsum_mul_left, e₂.tsum_eq (jetTerm W k (snoc (subDir v I) fun y => Q (z.2 - y))), subfamilySnoc_eq, he₁, jetTerm_snoc']
    have h3 : jetPush Q W k v I z.2 = ∑' x, jetTerm W k (snoc (subDir v I) fun y => Q (z.2 - y)) x := (hpush z.2).2.2.tsum_eq
    rw [h3]
    ring
  have hfE : Summable fun z => f (E z) := E.summable_iff.2 hf
  have h1 := hfE.prod
  simp only [hinner] at h1
  have h2 := hf.prod
  have h3 (x : Fin n → Site) : ∑' y, f (x, y) = (∏ i, v i (x i)) * ∑' y, driftTerm Q W T I k (deltas x) y := by rw [← tsum_mul_left]
  simp only [h3] at h2
  refine ⟨e₁.summable_iff.1 h1, h2, ?_⟩
  calc _ = ∑' x, ∑' y, f (x, y) := by simp only [h3]
    _ = ∑' z, f z := hf.tsum_prod.symm
    _ = ∑' z, f (E z) := (E.tsum_eq f).symm
    _ = ∑' z, ∑' w, f (E (z, w)) := hfE.tsum_prod
    _ = _ := by simp only [hinner]; exact e₁.tsum_eq _

/-- **The series of the drift.** -/
theorem driftSeries {W T : SourceJet} (hW : ∀ m, m ≤ n → JetBound W (m + 1) NW u CW) (hT : ∀ m, m ≤ n → JetBound T (m + 1) (u + N + 4) p C) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹)
    (hQs : ∀ y, Q (-y) = Q y) (hA : 1 ≤ A) (hk : GrowsBy A k) (hn : 1 ≤ n) (hN : 4 * (n + 1) ≤ N) (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) :
    Summable (jetTerm (jetDrift Q W T) k v) ∧ jetSeries (jetDrift Q W T) k v = ∑ I : Finset (Fin n), jetSeries T k (subfamilySnoc v Iᶜ (jetPush Q W k v I)) := by
  have h (I : Finset (Fin n)) := driftSeries_term hW hT hNW hM hQ hQs hA hk hn hN hv I
  have e (x : Fin n → Site) : jetTerm (jetDrift Q W T) k v x = ∑ I : Finset (Fin n), (∏ i, v i (x i)) * ∑' y, driftTerm Q W T I k (deltas x) y := by
    rw [← mul_sum]; rfl
  refine ⟨(summable_sum fun I _ => (h I).2.1).congr fun x => (e x).symm, ?_⟩
  rw [jetSeries]
  simp only [e]
  rw [Summable.tsum_finsetSum fun I _ => (h I).2.1]
  exact sum_congr rfl fun I _ => (h I).2.2

end Phi44Eps.Proofs.Transfer
