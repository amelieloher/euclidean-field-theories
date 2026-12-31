module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.S5.CumulantSigns.Isolated
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Test
import Mathlib.Analysis.PSeries

/-!
# The running coupling is positive

Paper `paper/phi44eps.tex`, line 861. The free law in `{0}` is an isolated spin, so `V₂(0,0,0,0) > 0`, and all other terms of the sum in `g_R` are nonnegative. The sum converges: by (e.ferro.leb) and the
symmetry of the cumulant, `V₂` is at most the sum of any two of the three products of two-point functions. So it is at most `2(√(ab) + √(ac) + √(bc))` for these products `a`, `b`, `c`, and each root is a
product of four factors `√G`. For `R < ∞` and `χ_R < ∞` the function `G_R` has polynomial moments, so `∑_x √G_R(x) < ∞`.

* `runningCouplingPositive`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FreeLaws

/-! ### The root of the two-point function is summable -/

private noncomputable def lineWeight (m : ℤ) : ℝ := ((1 + ‖m‖) ^ 2)⁻¹

private theorem lineWeight_nonneg (m : ℤ) : 0 ≤ lineWeight m := by unfold lineWeight; positivity

private theorem summable_lineWeight : Summable lineWeight := by
  have h : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => 1 / (m : ℝ) ^ 2) h ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (lineWeight_nonneg m), one_div, ← sq_abs (m : ℝ), lineWeight, Int.norm_eq_abs]
  gcongr
  linarith

private theorem summable_siteWeight : Summable fun x : Site => ((1 + siteNorm x) ^ 6)⁻¹ := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg) lineWeight_nonneg
    fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective (i := fun m : Site => (m 0, m 1, m 2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2)
  have h0 (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  refine Summable.of_nonneg_of_le (fun x => by have := h0 x; positivity) (fun x => ?_) h
  simp only [Function.comp_apply, lineWeight, ← mul_inv, Int.norm_eq_abs]
  have h1 := KernelBounds.abs_coord_le_siteNorm x
  calc ((1 + siteNorm x) ^ 6)⁻¹ = ((1 + siteNorm x) ^ 2 * ((1 + siteNorm x) ^ 2 * (1 + siteNorm x) ^ 2))⁻¹ := by ring
    _ ≤ _ := by
      gcongr
      · exact h1 0
      · exact h1 1
      · exact h1 2

private theorem summable_sqrt {G : Site → ℝ} (hG : ∀ x, 0 ≤ G x) (h : Summable fun x => G x * (1 + siteNorm x) ^ 6) : Summable fun x => √(G x) := by
  refine Summable.of_nonneg_of_le (fun x => Real.sqrt_nonneg _) (fun x => ?_) (h.add summable_siteWeight)
  have hn : 0 ≤ siteNorm x := norm_nonneg _
  have hw : 0 < (1 + siteNorm x) ^ 6 := by positivity
  have h1 : 0 ≤ G x * (1 + siteNorm x) ^ 6 := mul_nonneg (hG x) hw.le
  have h2 : 0 < ((1 + siteNorm x) ^ 6)⁻¹ := inv_pos.2 hw
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : G x = G x * (1 + siteNorm x) ^ 6 * ((1 + siteNorm x) ^ 6)⁻¹ := (mul_inv_cancel_right₀ hw.ne' _).symm
  nlinarith [mul_nonneg h1 h2.le, sq_nonneg (G x * (1 + siteNorm x) ^ 6), sq_nonneg (((1 + siteNorm x) ^ 6)⁻¹)]

/-! ### The bound of the fourth cumulant -/

/-- A number that is at most the sum of any two of `a²`, `b²`, `c²`. -/
private theorem le_two_mul_products {V a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : V ≤ b ^ 2 + c ^ 2) (h2 : V ≤ a ^ 2 + c ^ 2)
    (h3 : V ≤ a ^ 2 + b ^ 2) : V ≤ 2 * (a * b + a * c + b * c) := by
  have hab := mul_nonneg ha hb
  have hac := mul_nonneg ha hc
  have hbc := mul_nonneg hb hc
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;> rcases le_total a c with h'' | h'' <;>
    nlinarith [mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 h'), mul_nonneg hc (sub_nonneg.2 h'),
      mul_nonneg ha (sub_nonneg.2 h''), mul_nonneg hc (sub_nonneg.2 h'')]

private theorem signedCumulant_comp_equiv (μ : Measure Field) (e : Fin 4 ≃ Fin 4) (x : Fin 4 → Site) : signedCumulant μ (x ∘ e) = signedCumulant μ x := by
  have h := (jointCumulantReindex Field μ (Fin 4) (Fin 4) e fun i φ => φ (x i)).2
  simp only [signedCumulant, Function.comp_apply, h]

/-- The fourth cumulant is at most the sum of any two of the three products of two-point functions. -/
private theorem lebowitz_three {μ : Measure Field} (h : LebowitzInequality μ) (x : Fin 4 → Site) :
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 2) * pairMoment μ (x 1) (x 3) + pairMoment μ (x 0) (x 3) * pairMoment μ (x 1) (x 2) ∧
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 1) * pairMoment μ (x 2) (x 3) + pairMoment μ (x 0) (x 3) * pairMoment μ (x 1) (x 2) ∧
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 1) * pairMoment μ (x 2) (x 3) + pairMoment μ (x 0) (x 2) * pairMoment μ (x 1) (x 3) := by
  refine ⟨(h x).2, ?_, ?_⟩
  · have h1 := (h (x ∘ Equiv.swap 1 2)).2
    rw [signedCumulant_comp_equiv] at h1
    have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0, e3, pairMoment_comm μ (x 2) (x 1)] at h1
    exact h1
  · have h1 := (h (x ∘ (Equiv.swap 1 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)))).2
    rw [signedCumulant_comp_equiv] at h1
    have e0 : (Equiv.swap 1 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
    have e1 : (Equiv.swap 1 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
    have e2 : (Equiv.swap 1 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 1 := by decide
    have e3 : (Equiv.swap 1 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    simp only [Function.comp_apply, e0, e1, e2, e3, pairMoment_comm μ (x 3) _] at h1
    exact h1

/-- A sum over families `(0,x₁,x₂,x₃)` of a product of three factors in coordinates that determine the family. -/
private theorem summable_tree {s : Site → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hs : Summable s) {u v w : PinnedFamily Site 4 → Site}
    (hinj : ∀ x y, u x = u y → v x = v y → w x = w y → x = y) : Summable fun x => s (u x) * (s (v x) * s (w x)) :=
  (hs.mul_of_nonneg (hs.mul_of_nonneg hs hs0 hs0) hs0 fun p => mul_nonneg (hs0 _) (hs0 _)).comp_injective (i := fun x => (u x, v x, w x)) fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact hinj x y h.1 h.2.1 h.2.2

private theorem pinned_ext {x y : PinnedFamily Site 4} (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) (h3 : x.1 3 = y.1 3) : x = y := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact (x.2 0 rfl).trans (y.2 0 rfl).symm
  · exact h1
  · exact h2
  · exact h3

/-- The fourth cumulants are summable if the root of the two-point function is. -/
private theorem summable_fourth {μ : Measure Field} (hL : LebowitzInequality μ) {G : Site → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ x y, pairMoment μ x y = G (y - x)) (hs : Summable fun x => √(G x)) : Summable fun x : PinnedFamily Site 4 => signedCumulant μ x.1 := by
  set s : Site → ℝ := fun x => √(G x) with hsdef
  have hs0 (x : Site) : 0 ≤ s x := Real.sqrt_nonneg _
  have hsq (x y : Site) : pairMoment μ x y = s (y - x) ^ 2 := by rw [hG, hsdef, Real.sq_sqrt (hG0 _)]
  set M := ∑' x, s x
  have hM (x : Site) : s x ≤ M := hs.le_tsum x fun y _ => hs0 y
  have hM0 : 0 ≤ M := (hs0 0).trans (hM 0)
  have t1 := summable_tree hs0 hs (u := fun x => x.1 1) (v := fun x => x.1 2) (w := fun x => x.1 3 - x.1 2) fun x y h1 h2 h3 =>
    pinned_ext h1 h2 (by simpa only [h2, sub_left_inj] using h3)
  have t2 := summable_tree hs0 hs (u := fun x => x.1 1) (v := fun x => x.1 3) (w := fun x => x.1 3 - x.1 2) fun x y h1 h2 h3 =>
    pinned_ext h1 (by simpa only [h2, sub_right_inj] using h3) h2
  have t3 := summable_tree hs0 hs (u := fun x => x.1 2) (v := fun x => x.1 3) (w := fun x => x.1 3 - x.1 1) fun x y h1 h2 h3 =>
    pinned_ext (by simpa only [h2, sub_right_inj] using h3) h1 h2
  refine Summable.of_nonneg_of_le (fun x => (hL x.1).1) (fun x => ?_) (((t1.add t2).add t3).mul_left (2 * M))
  obtain ⟨h1, h2, h3⟩ := lebowitz_three hL x.1
  have h0 : x.1 0 = 0 := x.2 0 rfl
  simp only [hsq, h0, sub_zero, ← mul_pow] at h1 h2 h3
  set s1 := s (x.1 1)
  set s2 := s (x.1 2)
  set s3 := s (x.1 3)
  set s12 := s (x.1 2 - x.1 1)
  set s13 := s (x.1 3 - x.1 1)
  set s23 := s (x.1 3 - x.1 2)
  have p1 : 0 ≤ s1 := hs0 _
  have p2 : 0 ≤ s2 := hs0 _
  have p3 : 0 ≤ s3 := hs0 _
  have p12 : 0 ≤ s12 := hs0 _
  have p13 : 0 ≤ s13 := hs0 _
  have p23 : 0 ≤ s23 := hs0 _
  have q1 : s1 * (s2 * s23) * s13 ≤ s1 * (s2 * s23) * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have q2 : s1 * (s3 * s23) * s12 ≤ s1 * (s3 * s23) * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have q3 : s2 * (s3 * s13) * s12 ≤ s2 * (s3 * s13) * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have key := le_two_mul_products (mul_nonneg p1 p23) (mul_nonneg p2 p13) (mul_nonneg p3 p12) h1 h2 h3
  linarith

/-! ### The isolated spin at the origin -/

/-- `V₂(0,0,0,0) > 0` for every free state. -/
private theorem fourth_pos {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) :
    0 < signedCumulant (freeState g b J 0) (fun _ : Fin 4 => (0 : Site)) := by
  have h1 := (isolatedSpinFourthCumulant g b (J 0) hgb).2.2.2
  have hF : IsFerromagnetic (fun _ _ : Unit => J 0) := ⟨Matrix.IsSymm.ext fun _ _ => rfl, fun x y h => absurd (Subsingleton.elim x y) h⟩
  let o : ({0} : Finset Site) := ⟨0, mem_singleton_self 0⟩
  have h2 := signedCumulant_embed (f := fun _ : Unit => o) (Function.injective_of_subsingleton _) hgb hF (isFerromagnetic_kernelMatrix hJ {0}) le_rfl
    (fun _ _ => by simp [kernelMatrix, o]) (n := 2) one_le_two fun _ => ()
  have h3 := signedCumulant_boxLaw_coe g b J fun _ : Fin (2 * 2) => o
  have h4 := ((freeLawsIncrease g b b J J hgb hJ hJ le_rfl fun _ => le_rfl).2 2 (fun _ => 0) one_le_two).2.1 {0}
  exact h1.trans_le (h2.trans (h3.symm.le.trans h4))

end FreeLaws

open FreeLaws

/-- **The running coupling is positive** (line 861). -/
theorem runningCouplingPositive : Phi44Eps.RunningCouplingPositive.Stmt := by
  intro ε hε g lam R hgb hR hχ
  have hD : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  have hJ := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)
  rw [hD] at hJ
  have hL : LebowitzInequality (cutLaw ε g lam R 0) := (freeStateInequalities g (-lam) _ hgb hJ).2.lebowitz
  have hG0 (x : Site) : 0 ≤ twoPoint (cutLaw ε g lam R 0) x := Sources.pairMoment_freeState_nonneg hgb hJ 0 x
  have hGm : Summable fun x : Site => twoPoint (cutLaw ε g lam R 0) x * (1 + siteNorm x) ^ 6 :=
    Sources.summable_twoPoint_mul_pow hgb hJ hχ (Sources.summable_interactionKernel_mul_pow hε lam hR 6)
  have hV := summable_fourth hL hG0 (Sources.pairMoment_freeState_eq hgb hJ) (summable_sqrt hG0 hGm)
  have h4 : 0 < signedCumulant (cutLaw ε g lam R 0) (fun _ : Fin 4 => (0 : Site)) := fourth_pos hgb hJ
  -- the susceptibility
  have hG : 0 < twoPoint (cutLaw ε g lam R 0) 0 := by
    refine (hG0 0).lt_of_ne fun h => ?_
    have h5 := (hL fun _ => 0).2
    simp only [← twoPoint_eq_pairMoment, ← h, mul_zero, add_zero] at h5
    exact h4.not_ge h5
  have hχ0 : 0 < cutChi ε g lam R :=
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 hG).trans_le (ENNReal.le_tsum (f := fun x => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) x)) 0)).ne' hχ.ne
  refine ⟨hχ0, hV, ?_⟩
  -- the coupling
  have hsum : 0 < ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 :=
    hV.tsum_pos (fun x => (hL x.1).1) ⟨fun _ => 0, fun _ _ => rfl⟩ h4
  have e (x : PinnedFamily Site 4) : jointCumulant (cutLaw ε g lam R 0) (fun i φ => φ (x.1 i)) = -signedCumulant (cutLaw ε g lam R 0) x.1 := by
    simp only [signedCumulant, Fintype.card_fin, Nat.reduceDiv, Nat.reduceSub, pow_one, neg_one_mul, neg_neg]
  rw [runningCoupling, tsum_congr e, tsum_neg, neg_mul_neg]
  have hRε : 0 < R ^ ε := Real.rpow_pos_of_pos hR ε
  exact mul_pos (div_pos hRε (mul_pos (by norm_num) (pow_pos hχ0 4))) hsum

end Phi44Eps.Proofs
