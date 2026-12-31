module

public import SigmaModel.Proofs.Pred.ReferenceForm.PlaneEnergy
public import SigmaModel.Proofs.Pred.ReferenceForm.StripBounds

/-! CutReferenceForm, P2:L2384, L2400–2404. -/

public section

open scoped ENNReal
open SigmaModel.Pred

namespace SigmaModel

open PredReference FreeStep DriftSchur

private theorem free_entry {F : FormClass} {h : ℝ} (hh : 0 < h)
    (hF : h < F.rate / 4) {κ : Lattice → ℝ} (hk : IsForm F κ) (z : Lattice) :
    |κ z| ≤ max 1 F.upper * Real.exp (-(h / 2) * latticeSize z) := by
  have hb := hk.decay {z}
  simp only [Finset.sum_singleton] at hb
  have hn : 0 ≤ euclNorm z := Real.sqrt_nonneg _
  have he : h / 2 * latticeSize z ≤ F.rate * euclNorm z := by
    have hne := mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm z)
      (by positivity : 0 ≤ h / 2)
    nlinarith
  have hx : |κ z| * Real.exp (h / 2 * latticeSize z) ≤ max 1 F.upper :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (abs_nonneg _)).trans
      (by rw [mul_comm]; exact hb.trans (le_max_right _ _))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hx

private theorem form_mass_zero {F : FormClass} {κ : Lattice → ℝ} (hk : IsForm F κ) :
    (∑' x, κ x) = 0 := by
  have H := hk.elliptic 0 (fun _ => by simp [Real.pi_pos.le])
  simp only [latticeSymbol, formSymbol, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.cos_zero, mul_one, sub_self, mul_zero] at H
  exact le_antisymm H.2 H.1

private theorem plane_scale (a : ℝ) (κ : Lattice → ℝ) (f : Lattice → ℝ)
    (hf : (Function.support f).Finite) :
    planeQuadratic (convKer (fun z => a * κ z)) f =
      a * planeQuadratic (convKer κ) f := by
  classical
  let s := hf.toFinset
  have hs (x : Lattice) (hx : x ∉ s) : f x = 0 := by
    simpa [s, Function.mem_support] using hx
  rw [planeQuadratic_eq_sum _ _ s hs, planeQuadratic_eq_sum _ _ s hs]
  simp only [convKer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem CutReferenceForm.proof : CutReferenceForm.Stmt := by
  intro F h hh hF
  obtain ⟨M, hM, hrel⟩ := strip_relative_symbol hh
  let c := F.lower / 2
  let B := max (max 1 F.upper + 1) (max (F.upper + c) M)
  have hc : 0 < c := half_pos F.lower_pos
  have hB : 0 < B := by
    exact hM.trans_le ((le_max_right (F.upper + c) M).trans (le_max_right _ _))
  refine ⟨c, B, hc, hB, ?_⟩
  intro C_L hCL
  refine ⟨max 1 (max C_L (M * C_L / c)), le_max_left _ _, ?_⟩
  intro b κ κ₀ hb H
  obtain ⟨h₀, hs₀, hs, hz, ht, hn⟩ := H
  have hbpos : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have hE : 0 ≤ C_L / b := by positivity
  have hE1 : C_L / b ≤ 1 := (div_le_one hbpos).2
    ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
  have hME : M * (C_L / b) ≤ c := by
    have H := (le_max_right C_L (M * C_L / c)).trans ((le_max_right _ _).trans hb)
    rw [div_le_iff₀ hc] at H
    rw [← mul_div_assoc, div_le_iff₀ hbpos]
    linarith
  simp_rw [← latticeSize_eq_stepNorm] at hs₀ hs
  have htδ (x : Lattice) : (κ - κ₀) (quarterTurn x) = (κ - κ₀) x := by
    simp only [Pi.sub_apply, (ht x).1, h₀.turn]
  have hzδ : (∑' x, (κ - κ₀) x) = 0 := by
    have h1 := (weighted_to_abs hh.le hs).of_abs
    have h2 := (weighted_to_abs hh.le hs₀).of_abs
    simp only [Pi.sub_apply, h1.tsum_sub h2, hz, form_mass_zero h₀, sub_zero]
  have hsymbol := hrel hE hs hs₀ htδ hzδ hn
  have hentry := stripKernelDecay hh hE (weighted_sub hs hs₀) (even_of_turn htδ) hn
  have hκ (x : Lattice) : |κ x| ≤ B * Real.exp (-(h / 2) * latticeSize x) := by
    have h := abs_add_le ((κ - κ₀) x) (κ₀ x)
    simp only [Pi.sub_apply, sub_add_cancel] at h
    refine h.trans ((add_le_add (hentry x) (free_entry hh hF h₀ x)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have := le_max_left (max 1 F.upper + 1) (max (F.upper + c) M)
    linarith
  have hel (p : Fin 2 → ℝ) (hp : ∀ j, |p j| ≤ Real.pi) :
      c * latticeSymbol p ≤ formSymbol κ p ∧ formSymbol κ p ≤ B * latticeSymbol p := by
    have hw : 0 ≤ latticeSymbol p :=
      Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
    have he := (hsymbol p hp).trans (mul_le_mul_of_nonneg_right hME hw)
    obtain ⟨hlo, hup⟩ := h₀.elliptic p hp
    obtain ⟨hdlo, hdup⟩ := abs_le.mp he
    have hBC : F.upper + c ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hU := mul_le_mul_of_nonneg_right hBC hw
    constructor <;> dsimp [c] at * <;> linarith
  have heven := even_of_turn (fun x => (ht x).1)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    simpa only [convKer, neg_sub] using (heven (y - x)).symm
  · intro x
    have hs' := (weighted_to_abs hh.le hs).of_abs
    have hs0 : HasSum κ 0 := by rw [← hz]; exact hs'.hasSum
    change HasSum (fun y => κ (y - x)) 0
    exact (Equiv.subRight x).hasSum_iff.mpr hs0
  · intro x y
    rw [convKer, ← neg_sub x y, heven]
    simpa only [latticeSize_eq_stepNorm] using hκ (x-y)
  · intro f hf
    have hlow := plane_compare hh
      (by simpa only [mul_comm] using hs)
      (laplace_scaled_summable c (fun z => Real.exp (h * latticeSize z)))
      heven (laplace_scaled_even c)
      (fun p hp => by rw [laplace_scaled_symbol]; exact (hel p hp).1) f hf
    have hup := plane_compare hh
      (laplace_scaled_summable B (fun z => Real.exp (h * latticeSize z)))
      (by simpa only [mul_comm] using hs)
      (laplace_scaled_even B) heven
      (fun p hp => by rw [laplace_scaled_symbol]; exact (hel p hp).2) f hf
    rw [plane_scale c _ _ hf, planeLaplace_energy _ hf] at hlow
    rw [plane_scale B _ _ hf, planeLaplace_energy _ hf] at hup
    exact ⟨hlow, hup⟩
  · intro p hp
    refine (hsymbol p hp).trans ?_
    have hMB : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hw : 0 ≤ latticeSymbol p :=
      Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMB hE) hw

end SigmaModel
