module

public import Phi44Eps.Proofs.S9.Transfer.Fubini
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Directions that decay faster than every power

For the function `log Z` the bounds hold with every power of the diameter. So the partial series `∂^{|I|+1}W(k)[w_I, δ_y]` decays in `y` faster than every power if `I` is not empty, and it grows at most like a power if `I` is empty (`Rapid.grad_fast`, `Rapid.grad_tempered`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- `f` decays faster than every power. -/
@[expose] def Fast (f : Site → ℝ) : Prop := ∀ M : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ∀ x, |f x| ≤ a * (siteWeight x ^ M)⁻¹

/-- `f` grows at most like a power. -/
@[expose] def Tempered (f : Site → ℝ) : Prop := ∃ (g : ℕ) (a : ℝ), 0 ≤ a ∧ ∀ x, |f x| ≤ a * siteWeight x ^ g

theorem Fast.tempered {f : Site → ℝ} (hf : Fast f) : Tempered f := by
  obtain ⟨a, ha, h⟩ := hf 0
  exact ⟨0, a, ha, fun x => (h x).trans_eq (by simp)⟩

theorem fast_common {n : ℕ} {w : Fin n → Site → ℝ} (hw : ∀ j, Fast (w j)) (M : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ j x, |w j x| ≤ a * (siteWeight x ^ M)⁻¹ := by
  choose a ha h using fun j => hw j M
  refine ⟨∑ j, a j, sum_nonneg fun j _ => ha j, fun j x => (h j x).trans (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => ha j) (mem_univ j)) (inv_nonneg.2 (pow_nonneg (siteWeight_pos x).le M)))⟩

/-- A function `W` of the source with all powers of the diameter, a source and directions that decay fast. -/
structure Rapid (W : SourceJet) {n : ℕ} (k : Field) (w : Fin n → Field) : Prop where
  bound : ∀ m, 1 ≤ m → ∀ N, ∃ C, JetBound W m N 1 C
  source : IsSource k
  fast : ∀ j, Fast (w j)

/-- The partial series `∂^{|I|+1}W(k)[w_I, δ_y]`. -/
@[expose] noncomputable def partialGrad (W : SourceJet) {n : ℕ} (k : Field) (w : Fin n → Field) (I : Finset (Fin n)) (y : Site) : ℝ := jetSeries W k (subfamilySnoc w I (Pi.single y 1))

variable {W : SourceJet} {n : ℕ} {k : Field} {w : Fin n → Field}

theorem subDir_fast (hw : ∀ j, Fast (w j)) (I : Finset (Fin n)) (j : Fin I.card) : Fast (subDir w I j) := hw _

/-- The series converges if the last direction decays, or if it grows like a power and there is another direction. -/
theorem Rapid.summable (hW : Rapid W k w) (I : Finset (Fin n)) {u : Field} (hu : Fast u ∨ Tempered u ∧ I.Nonempty) : Summable (jetTerm W k (subfamilySnoc w I u)) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  rcases hu with hu | ⟨⟨g, c, hc, hu⟩, hI⟩
  · obtain ⟨C, hC⟩ := hW.bound (I.card + 1) (by omega) (4 * (I.card + 1))
    obtain ⟨a, -, ha⟩ := fast_common (subDir_fast hW.fast I) (1 + 4 * (I.card + 1))
    obtain ⟨c, -, hc⟩ := hu (1 + 4 * (I.card + 1))
    exact summable_jetTerm hC (g := 0) ⟨by omega, by omega⟩ hA hk (slots_snoc ha hc)
  · obtain ⟨C, hC⟩ := hW.bound (I.card + 1) (by omega) ((g + 4) * (I.card + 1))
    obtain ⟨a, h0, ha⟩ := fast_common (subDir_fast hW.fast I) (1 + (g + 4) * (I.card + 1))
    have hs : Slots (snoc (subDir w I) u) (Fin.snoc (α := fun _ => ℝ) (fun _ => a) c) g (1 + (g + 4) * (I.card + 1)) (Fin.castSucc ⟨0, hI.card_pos⟩) := by
      refine ⟨fun x => by rw [snoc_castSucc, Fin.snoc_castSucc]; exact ha _ x, fun j x => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [snoc_last, Fin.snoc_last]; exact hu x
      · rw [snoc_castSucc, Fin.snoc_castSucc]
        exact (ha j x).trans (mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))).trans (one_le_pow₀ (one_le_weight x))) h0)
    exact summable_jetTerm hC ⟨le_rfl, le_rfl⟩ hA hk hs

theorem fast_single (y : Site) : Fast (Pi.single y 1) := fun M => ⟨siteWeight y ^ M, pow_nonneg (siteWeight_pos y).le M, single_decay y M⟩

/-- The value in the last direction is the series of the partial series. -/
theorem Rapid.hasSum (hW : Rapid W k w) (I : Finset (Fin n)) {u : Field} (hu : Fast u ∨ Tempered u ∧ I.Nonempty) : HasSum (fun y => u y * partialGrad W k w I y) (jetSeries W k (subfamilySnoc w I u)) :=
  hasSum_grad (hW.summable I hu) fun y => hW.summable I (.inl (fast_single y))

theorem Rapid.grad_tempered (hW : Rapid W k w) (I : Finset (Fin n)) : Tempered (partialGrad W k w I) := by
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.bound (I.card + 1) (by omega) (4 * (I.card + 1))
  obtain ⟨a, h0, ha⟩ := fast_common (subDir_fast hW.fast I) (1 + 4 * (I.card + 1))
  have hA0 := one_pos.trans_le hA
  have hC0 := hC.nonneg
  have hd := dominSum_nonneg (I.card + 1)
  refine ⟨1 + 4 * (I.card + 1), a ^ I.card * (C * A ^ 1) * dominSum (I.card + 1), by positivity, fun y => ?_⟩
  refine (abs_jetSeries_le hC (g := 0) ⟨by omega, by omega⟩ hA hk (slots_snoc ha (single_decay y _))).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, prod_const, card_univ, Fintype.card_fin]
  ring

theorem Rapid.grad_fast (hW : Rapid W k w) {I : Finset (Fin n)} (hI : I.Nonempty) : Fast (partialGrad W k w I) := by
  intro M
  obtain ⟨A, hA, hk⟩ := exists_growsBy hW.source
  obtain ⟨C, hC⟩ := hW.bound (I.card + 1) (by omega) ((M + 4) * (I.card + 1))
  obtain ⟨a, h0, ha⟩ := fast_common (subDir_fast hW.fast I) (1 + (M + 4) * (I.card + 1))
  have hA0 := one_pos.trans_le hA
  have hC0 := hC.nonneg
  have hd := dominSum_nonneg (I.card + 1)
  refine ⟨a ^ I.card * (C * A ^ 1) * dominSum (I.card + 1), by positivity, fun y => ?_⟩
  have hs : Slots (snoc (subDir w I) (Pi.single y 1)) (Fin.snoc (α := fun _ => ℝ) (fun _ => a) (siteWeight y ^ M)⁻¹) M (1 + (M + 4) * (I.card + 1)) (Fin.castSucc ⟨0, hI.card_pos⟩) := by
    refine ⟨fun x => by rw [snoc_castSucc, Fin.snoc_castSucc]; exact ha _ x, fun j x => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [snoc_last, Fin.snoc_last]
      have hw := pow_pos (siteWeight_pos y) M
      by_cases h : x = y
      · subst h
        rw [Pi.single_eq_same, abs_one, inv_mul_cancel₀ hw.ne']
      · rw [Pi.single_eq_of_ne h, abs_zero]
        exact mul_nonneg (inv_nonneg.2 hw.le) (pow_nonneg (siteWeight_pos x).le M)
    · rw [snoc_castSucc, Fin.snoc_castSucc]
      exact (ha j x).trans (mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))).trans (one_le_pow₀ (one_le_weight x))) h0)
  refine (abs_jetSeries_le hC ⟨le_rfl, le_rfl⟩ hA hk hs).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, prod_const, card_univ, Fintype.card_fin]
  ring

/-! ### Kernels -/

/-- A kernel on `ℤ³` that decays faster than every power of the distance, in a form that also allows two different embeddings of `ℤ³`. -/
@[expose] def RapidKernel (K : Site → Site → ℝ) : Prop := ∀ m : ℕ, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z y, |K z y| ≤ κ * (siteWeight z ^ m)⁻¹ * siteWeight y ^ m ∧ |K z y| ≤ κ * (siteWeight y ^ m)⁻¹ * siteWeight z ^ m

theorem RapidKernel.swap {K : Site → Site → ℝ} (hK : RapidKernel K) : RapidKernel fun z y => K y z := fun m => by
  obtain ⟨κ, h0, h⟩ := hK m
  exact ⟨κ, h0, fun z y => ⟨(h y z).2, (h y z).1⟩⟩

/-- `(K G)(z) = ∑_y K(z,y) G(y)`. -/
@[expose] noncomputable def applyKernel (K : Site → Site → ℝ) (G : Site → ℝ) (z : Site) : ℝ := ∑' y, K z y * G y

variable {K : Site → Site → ℝ} {G G₀ : Site → ℝ}

private theorem cancel_pow (y : Site) (m : ℕ) : siteWeight y ^ m * (siteWeight y ^ (m + 4))⁻¹ = (siteWeight y ^ 4)⁻¹ := by
  have := (siteWeight_pos y).ne'
  rw [pow_add]
  field_simp

theorem summable_applyKernel (hK : RapidKernel K) (hG : Tempered G) (z : Site) : Summable fun y => K z y * G y := by
  obtain ⟨g, a, ha, h⟩ := hG
  obtain ⟨κ, hκ, h'⟩ := hK (g + 4)
  refine Summable.of_norm_bounded (summable_weight.mul_left (κ * siteWeight z ^ (g + 4) * a)) fun y => ?_
  have hz := siteWeight_pos z
  have hy := siteWeight_pos y
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← cancel_pow y g]
  exact (mul_le_mul (h' z y).2 (h y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem tempered_applyKernel (hK : RapidKernel K) (hG : Tempered G) : Tempered (applyKernel K G) := by
  have hs := summable_applyKernel hK hG
  obtain ⟨g, a, ha, h⟩ := hG
  obtain ⟨κ, hκ, h'⟩ := hK (g + 4)
  refine ⟨g + 4, κ * a * ∑' y : Site, (siteWeight y ^ 4)⁻¹, mul_nonneg (mul_nonneg hκ ha) (tsum_nonneg fun y => inv_nonneg.2 (pow_nonneg (siteWeight_pos y).le 4)), fun z => ?_⟩
  have hz := siteWeight_pos z
  have h1 := norm_tsum_le_tsum_norm (hs z).norm
  refine h1.trans ?_
  calc _ ≤ ∑' y, κ * a * siteWeight z ^ (g + 4) * (siteWeight y ^ 4)⁻¹ := by
        refine (hs z).norm.tsum_le_tsum (fun y => ?_) (summable_weight.mul_left _)
        have hy := siteWeight_pos y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← cancel_pow y g]
        exact (mul_le_mul (h' z y).2 (h y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [tsum_mul_left]; ring

theorem fast_applyKernel (hK : RapidKernel K) (hG : Fast G) : Fast (applyKernel K G) := by
  intro M
  have hs := summable_applyKernel hK hG.tempered
  obtain ⟨a, ha, h⟩ := hG (M + 4)
  obtain ⟨κ, hκ, h'⟩ := hK M
  refine ⟨κ * a * ∑' y : Site, (siteWeight y ^ 4)⁻¹, mul_nonneg (mul_nonneg hκ ha) (tsum_nonneg fun y => inv_nonneg.2 (pow_nonneg (siteWeight_pos y).le 4)), fun z => ?_⟩
  have hz := siteWeight_pos z
  have h1 := norm_tsum_le_tsum_norm (hs z).norm
  refine h1.trans ?_
  calc _ ≤ ∑' y, κ * a * (siteWeight z ^ M)⁻¹ * (siteWeight y ^ 4)⁻¹ := by
        refine (hs z).norm.tsum_le_tsum (fun y => ?_) (summable_weight.mul_left _)
        have hy := siteWeight_pos y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← cancel_pow y M]
        exact (mul_le_mul (h' z y).1 (h y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [tsum_mul_left]; ring

private theorem summable_pairing_aux (hK : RapidKernel K) (h₀ : Tempered G₀) (h : Fast G) : Summable fun p : Site × Site => G₀ p.1 * (K p.1 p.2 * G p.2) := by
  obtain ⟨g, b, hb, h₀⟩ := h₀
  obtain ⟨a, ha, h⟩ := h (g + 4 + 4)
  obtain ⟨κ, hκ, h'⟩ := hK (g + 4)
  have h1 : Summable fun p : Site × Site => (siteWeight p.1 ^ 4)⁻¹ * (siteWeight p.2 ^ 4)⁻¹ :=
    summable_weight.mul_of_nonneg summable_weight (fun y => inv_nonneg.2 (pow_nonneg (siteWeight_pos y).le 4)) fun y => inv_nonneg.2 (pow_nonneg (siteWeight_pos y).le 4)
  refine Summable.of_norm_bounded (h1.mul_left (b * (κ * a))) fun p => ?_
  have hz := siteWeight_pos p.1
  have hy := siteWeight_pos p.2
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← cancel_pow p.1 g, ← cancel_pow p.2 (g + 4)]
  exact (mul_le_mul (h₀ _) (mul_le_mul (h' p.1 p.2).1 (h _) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

/-- The double series converges if one of the two functions decays. -/
theorem summable_pairing (hK : RapidKernel K) (h₀ : Tempered G₀) (h : Tempered G) (h1 : Fast G₀ ∨ Fast G) : Summable fun p : Site × Site => G₀ p.1 * (K p.1 p.2 * G p.2) := by
  rcases h1 with h1 | h1
  · refine ((Equiv.prodComm Site Site).summable_iff.2 (summable_pairing_aux hK.swap h h1)).congr fun p => ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  · exact summable_pairing_aux hK h₀ h1

/-- `∑_z G₀(z) (K G)(z)` is symmetric. -/
theorem pairing_swap (hK : RapidKernel K) (h₀ : Tempered G₀) (h : Tempered G) (h1 : Fast G₀ ∨ Fast G) : ∑' z, applyKernel K G z * G₀ z = ∑' y, applyKernel (fun y z => K z y) G₀ y * G y := by
  have hs := summable_pairing hK h₀ h h1
  have e1 : ∑' z, applyKernel K G z * G₀ z = ∑' p : Site × Site, G₀ p.1 * (K p.1 p.2 * G p.2) := by
    rw [hs.tsum_prod]
    exact tsum_congr fun z => by rw [mul_comm]; exact tsum_mul_left.symm
  have hs' := (Equiv.prodComm Site Site).summable_iff.2 hs
  have e2 : ∑' y, applyKernel (fun y z => K z y) G₀ y * G y = ∑' p : Site × Site, ((fun p : Site × Site => G₀ p.1 * (K p.1 p.2 * G p.2)) ∘ Equiv.prodComm Site Site) p := by
    rw [hs'.tsum_prod]
    refine tsum_congr fun y => ?_
    rw [applyKernel, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk]
    ring
  rw [e1, e2]
  exact ((Equiv.prodComm Site Site).tsum_eq _).symm

end Phi44Eps.Proofs.Transfer
