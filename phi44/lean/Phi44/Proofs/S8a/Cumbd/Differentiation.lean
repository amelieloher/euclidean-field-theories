module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Iterating the coarse-field derivative in Lemma 8.8, paper lines 1942–1946. -/

open Finset MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cumbd

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- First derivative bounds give the value growth required for differentiating a cumulant. -/
public theorem exp_growth_of_first {r B : ℝ} (hr : 0 ≤ r) {F : TorusField N → ℝ}
    (hF : Differentiable ℝ F) (h₁ : DerivBound r 1 F B) : HasExpGrowth F := by
  let d : ℝ := Fintype.card (TorusSite N)
  have he (φ : TorusField N) (ys : Fin 1 → TorusSite N) :
      envGrowth r 1 ys φ ≤ d ^ 2 * Real.exp ‖φ‖ := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    calc
      _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp ‖φ‖ := by
        refine sum_le_sum fun x _ => mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (sum_nonneg fun i _ => coercive_dist_nonneg x (ys i)))
        · refine sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_
          exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (coercive_dist_nonneg x z))).trans ((Real.norm_eq_abs _) ▸ norm_le_pi_norm φ z)
      _ = _ := by simp only [d, one_mul, sum_const, card_univ, nsmul_eq_mul, pow_two, mul_assoc]
  have hB (φ : TorusField N) (x : TorusSite N) :
      |fderiv ℝ F φ (Pi.single x 1)| ≤ |B| * (d ^ 2 * Real.exp ‖φ‖) := by
    have hh := h₁ φ (fun _ => x)
    rw [derivEntry, iteratedFDeriv_one_apply] at hh
    exact hh.trans (mul_le_mul (le_abs_self _) (he φ _) (by
      simp only [envGrowth, Pi.one_apply, one_mul]
      exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _))
      (abs_nonneg _))
  let C := d * (|B| * d ^ 2)
  have hC : 0 ≤ C := by dsimp [C, d]; positivity
  refine ⟨hF.continuous, ‖F 0‖ + C, 2, fun φ => ?_⟩
  let f (s : ℝ) := F (s • φ)
  have hd (s : ℝ) : HasDerivAt f (fderiv ℝ F (s • φ) φ) s := by
    change HasDerivAt (F ∘ fun u : ℝ => u • φ) (fderiv ℝ F (s • φ) φ) s
    have hu : HasDerivAt (fun u : ℝ => u • φ) φ s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const φ
    exact (hF (s • φ)).hasFDerivAt.comp_hasDerivAt s hu
  have hb (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℝ F (s • φ) φ‖ ≤ C * Real.exp ‖φ‖ * ‖φ‖ := by
    have hφ : φ = ∑ x, φ x • (Pi.single x (1 : ℝ)) := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, univ_sum_single]
    conv_lhs => arg 1; arg 2; rw [hφ]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsφ : ‖s • φ‖ ≤ ‖φ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    calc
      _ ≤ ∑ _ : TorusSite N, ‖φ‖ * (|B| * (d ^ 2 * Real.exp ‖φ‖)) := by
        refine sum_le_sum fun x _ => ?_
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul ((Real.norm_eq_abs _) ▸ norm_le_pi_norm φ x)
          ((hB (s • φ) x).trans (by gcongr))
          (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, C, d]; ring
  have hdif : ‖F φ - F 0‖ ≤ C * Real.exp ‖φ‖ * ‖φ‖ := by
    simpa only [f, one_smul, zero_smul] using
      norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hd s).hasDerivWithinAt) hb
  have hx : ‖φ‖ ≤ Real.exp ‖φ‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [← Real.norm_eq_abs]
  calc
    ‖F φ‖ = ‖(F φ - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F φ - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ C * Real.exp ‖φ‖ * Real.exp ‖φ‖ + ‖F 0‖ :=
      add_le_add_left (hdif.trans (mul_le_mul_of_nonneg_left hx (by positivity))) _
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, ← two_mul, add_mul, add_comm]
      exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))) _

private theorem insert_reindex {Ω : Type} {l n : ℕ} (F : Fin l → Ω) (Y : Ω) (G : Fin n → Ω) :
    ∃ e : Fin (l + (n + 1)) ≃ Fin ((l + n) + 1),
      Fin.append F (Fin.cons Y G) = fun i => @Fin.cons _ (fun _ => Ω) Y (Fin.append F G) (e i) := by
  let e₀ : Fin ((l + 1) + n) ≃ Fin ((l + 1) + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (finRotate (l + 1)) (Equiv.refl (Fin n))).trans finSumFinEquiv)
  have he (i : Fin ((l + 1) + n)) :
      Fin.append (Fin.snoc F Y) G i = Fin.append (Fin.cons Y F) G (e₀ i) := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    simp only [e₀, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases j <;> simp [Fin.snoc_eq_cons_rotate]
  refine ⟨(finCongr (Nat.succ_add_eq_add_succ l n).symm).trans
    (e₀.trans (finCongr (Nat.add_right_comm l 1 n))), ?_⟩
  funext i
  rw [Fin.append_right_cons, Function.comp_apply, he, Fin.append_cons]
  rfl

private noncomputable def blockEntry (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap

private theorem block_exp (y : TorusSite N) : HasExpGrowth (blockEntry (b := b) y) := by
  let L := blockEntry (b := b) y
  refine ⟨L.continuous, ‖L‖, 1, fun x => ?_⟩
  rw [← Real.norm_eq_abs, one_mul]
  exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _))

/-- Each coarse partial adds one block observable, with the indices ordered as in Proposition 7.11. -/
public theorem iterated_insert (h : JointCumulant.DerivCoarse.Stmt)
    {V : TorusField (b * N) → ℝ} {c : ℝ} (hc : 0 < c) (hV : HasBoundedHigherDerivs V)
    (hH : ∀ p : TorusField N, HessianGE c (conditionalPotential b V p))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → TorusField (b * N) → ℝ)
    (hF : ∀ j, HasExpGrowth (F j)) (k : ℕ) (p : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (fun q => jointCumulant (conditionalLaw b V q) F) p ys =
      jointCumulant (conditionalLaw b V p) (Fin.append F fun j φ => (blockAvg b N *ᵥ φ) (ys j)) := by
  let Y (y : TorusSite N) : TorusField (b * N) → ℝ := blockEntry y
  change _ = jointCumulant (conditionalLaw b V p) (Fin.append F (Y ∘ ys))
  have hs := h b N V c hc hV hH l hl F hF
  induction k generalizing p with
  | zero =>
    simp only [derivEntry, iteratedFDeriv_zero_apply, Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id]
  | succ k ih =>
    have hd := hs.2.1.differentiable_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) p
    have he : derivEntry k.succ (fun q => jointCumulant (conditionalLaw b V q) F) p ys =
        derivEntry 1 (fun z => derivEntry k (fun q => jointCumulant (conditionalLaw b V q) F) z
          (Fin.tail ys)) p (fun _ => ys 0) := by
      rw [derivEntry, hd.iteratedFDeriv_succ_apply_left', derivEntry, iteratedFDeriv_one_apply]
      rfl
    simp_rw [he, ih]
    let G := Fin.append F (Y ∘ Fin.tail ys)
    have hG (i : Fin (l + k)) : HasExpGrowth (G i) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [G, Fin.append_left] using hF j
      · simpa only [G, Fin.append_right, Function.comp_apply, Y] using block_exp (b := b) (Fin.tail ys j)
    have hsingle := (h b N V c hc hV hH (l + k) (by omega) G hG).2.2 1 p (fun _ => ys 0)
    change derivEntry 1 (fun q => jointCumulant (conditionalLaw b V q) G) p _ = _
    rw [hsingle.2]
    have hY : Y ∘ ys = Fin.cons (Y (ys 0)) (Y ∘ Fin.tail ys) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    obtain ⟨e, heq⟩ := insert_reindex F (Y (ys 0)) (Y ∘ Fin.tail ys)
    have happ : Fin.append G (fun _ : Fin 1 => Y (ys 0)) = fun i =>
        @Fin.cons _ (fun _ => TorusField (b * N) → ℝ) (Y (ys 0)) G (finRotate (l + k + 1) i) := by
      rw [show (fun _ : Fin 1 => Y (ys 0)) = Fin.cons (Y (ys 0)) Fin.elim0 from
        funext (Fin.cases rfl (fun i => Fin.elim0 i))]
      rw [Fin.append_right_cons]
      simp only [Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id, Fin.snoc_eq_cons_rotate]
    have hexp (i : Fin (l + k + 1)) :
        HasExpGrowth (@Fin.cons _ (fun _ => TorusField (b * N) → ℝ) (Y (ys 0)) G i) :=
      Fin.cases (block_exp (b := b) (ys 0)) hG i
    have hm := (h b N V c hc hV hH (l + k + 1) (by omega) _ hexp).2.2 0 p Fin.elim0
    simp only [Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id] at hm
    let : IsProbabilityMeasure (conditionalLaw b V p) := (hs.1 p).isProbabilityMeasure
    change jointCumulant (conditionalLaw b V p) (Fin.append G (fun _ : Fin 1 => Y (ys 0))) = _
    rw [hY, heq, happ, jointCumulantReindex _ _ _ _ _ _ inferInstance hm.1,
      jointCumulantReindex _ _ _ _ _ _ inferInstance hm.1]

end Phi44.Proofs.Cumbd
