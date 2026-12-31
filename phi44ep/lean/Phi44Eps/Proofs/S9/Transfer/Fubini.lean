module

public import Phi44Eps.Proofs.S9.Transfer.DriftControl
import Mathlib.Data.Fintype.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The series of the drift

In directions that decay fast, the series of `jetDrift Q W T` is the sum over `I` of the series of `T` in the directions `v_{I^c}` and `Q ∂^{|I|+1}W(h)[v_I]` (`jetPush`), as in e.src.B (line 3180).
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {n : ℕ}

theorem jetTerm_snoc' (T : SourceJet) (h : Field) (v : Fin n → Field) (u : Field) (x : Fin n → Site) (z : Site) :
    jetTerm T h (snoc v u) (Fin.snoc (α := fun _ => Site) x z) = u z * ((∏ j, v j (x j)) * T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) x z))) := by
  rw [jetTerm, Fin.prod_univ_castSucc]
  simp only [snoc_castSucc, snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  change _ * _ * T (n + 1) h (deltas _) = _
  ring

/-- The directions `v_I`. -/
@[expose] def subDir (v : Fin n → Field) (I : Finset (Fin n)) : Fin I.card → Field := fun j => v (I.orderEmbOfFin rfl j)

theorem subfamilySnoc_eq (v : Fin n → Field) (I : Finset (Fin n)) (u : Field) : subfamilySnoc v I u = snoc (subDir v I) u := rfl

variable {N M p : ℕ} {C κ A a : ℝ} {k : Field} {v : Fin n → Field}

/-- Bounds of the directions `v` and of one more direction that decays. -/
theorem slots_snoc (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) {u : Field} {c : ℝ} (hu : ∀ x, |u x| ≤ c * (siteWeight x ^ M)⁻¹) : Slots (snoc v u) (Fin.snoc (α := fun _ => ℝ) (fun _ => a) c) 0 M (Fin.last n) := by
  have h1 (b : ℝ) (f : Field) (hf : ∀ x, |f x| ≤ b * (siteWeight x ^ M)⁻¹) (x : Site) : |f x| ≤ b * siteWeight x ^ 0 := by
    have hb : 0 ≤ b := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf x)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
    rw [pow_zero]
    exact (hf x).trans (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))) hb)
  refine ⟨fun x => by rw [snoc_last, Fin.snoc_last]; exact hu x, fun j x => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [snoc_last, Fin.snoc_last]; exact h1 c u hu x
  · rw [snoc_castSucc, Fin.snoc_castSucc]; exact h1 a (v j) (hv j) x

theorem shift_decay {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹) (x y : Site) : |Q (x - y)| ≤ κ * siteWeight x ^ M * (siteWeight y ^ M)⁻¹ := by
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
  refine (hQ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have h1 : siteWeight y ≤ siteWeight x * siteWeight (x - y) := by rw [weight_sub_comm]; exact weight_le_mul_sub y x
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (pow_pos (siteWeight_pos _) _), div_mul_eq_mul_div, le_div_iff₀ (pow_pos (siteWeight_pos _) _), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (siteWeight_pos _).le h1 M

/-- **The function `Q ∂^{n+1}W(k)[v]`** converges, and it is the value in the direction `Q(x-·)`. -/
theorem push_eq {W : SourceJet} (hW : JetBound W (n + 1) N p C) (hN : 4 * (n + 1) ≤ N) (hM : p + 4 * (n + 1) ≤ M) (hA : 1 ≤ A) (hk : GrowsBy A k) (hv : ∀ i x, |v i x| ≤ a * (siteWeight x ^ M)⁻¹) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹) (x : Site) :
    (∀ y, Summable (jetTerm W k (snoc v (Pi.single y 1)))) ∧ Summable (jetTerm W k (snoc v fun y => Q (x - y))) ∧
      HasSum (fun y => Q (x - y) * jetSeries W k (snoc v (Pi.single y 1))) (jetSeries W k (snoc v fun y => Q (x - y))) := by
  have he : Exponents (n + 1) N p 0 M := ⟨by omega, by omega⟩
  have h1 (y : Site) := summable_jetTerm hW he hA hk (slots_snoc hv (single_decay y M))
  have h2 := summable_jetTerm hW he hA hk (slots_snoc hv (shift_decay hQ x))
  exact ⟨h1, h2, hasSum_grad h2 h1⟩

/-- The sites of `I` and of its complement. -/
noncomputable def splitSites (I : Finset (Fin n)) : (Fin I.card → Site) × (Fin Iᶜ.card → Site) ≃ (Fin n → Site) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (finSumEquivOfFinset rfl rfl) (Equiv.refl _))

theorem splitSites_mem (I : Finset (Fin n)) (z : (Fin I.card → Site) × (Fin Iᶜ.card → Site)) (j : Fin I.card) : splitSites I z (I.orderEmbOfFin rfl j) = z.1 j := by
  have e : I.orderEmbOfFin rfl j = finSumEquivOfFinset (s := I) rfl rfl (Sum.inl j) := rfl
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm z ((finSumEquivOfFinset (s := I) rfl rfl).symm _) = _
  rw [e, Equiv.symm_apply_apply]
  rfl

theorem splitSites_compl (I : Finset (Fin n)) (z : (Fin I.card → Site) × (Fin Iᶜ.card → Site)) (j : Fin Iᶜ.card) : splitSites I z (Iᶜ.orderEmbOfFin rfl j) = z.2 j := by
  have e : Iᶜ.orderEmbOfFin rfl j = finSumEquivOfFinset (s := I) rfl rfl (Sum.inr j) := rfl
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm z ((finSumEquivOfFinset (s := I) rfl rfl).symm _) = _
  rw [e, Equiv.symm_apply_apply]
  rfl

theorem prod_split (I : Finset (Fin n)) (z : (Fin I.card → Site) × (Fin Iᶜ.card → Site)) : ∏ i, v i (splitSites I z i) = (∏ j, subDir v I j (z.1 j)) * ∏ j, subDir v Iᶜ j (z.2 j) := by
  rw [← (finSumEquivOfFinset (s := I) rfl rfl).prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact prod_congr rfl fun j _ => by rw [finSumEquivOfFinset_inl, splitSites_mem]; rfl
  · exact prod_congr rfl fun j _ => by rw [finSumEquivOfFinset_inr, splitSites_compl]; rfl

end Phi44Eps.Proofs.Transfer
