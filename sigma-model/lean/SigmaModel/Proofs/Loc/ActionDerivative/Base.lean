module

public import SigmaModel.Proofs.Loc.ActionDerivative.Energy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The level-zero contribution to `LocActionDerivative` from the original
nearest-neighbor energy (L2742, L2760). -/

public section

namespace SigmaModel.LocDerivative

open scoped RealInnerProductSpace

noncomputable section

universe u

theorem base_density_jet (n r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hflow : ∀ {G : Type u} [Fintype G] [DecidableEq G] (w : LocWord G n),
      w.length = r → w.IsUnit → ∀ (q : Config G n) (x : G),
      ContDiff ℝ (⊤ : ℕ∞) (fun t => Bg.rotFlow w t (Bg.ambientConfig q) x) ∧
      (∀ t, ‖Bg.rotFlow w t (Bg.ambientConfig q) x‖ = 1) ∧
      JetBound r (fun t => Bg.rotFlow w t (Bg.ambientConfig q) x) 0 1 B)
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (π : Bg.Lattice →+ G)
    (b : ℝ) (hb : 1 ≤ b) (w : LocWord G n) (hr : w.length = r) (hw : w.IsUnit)
    (q : Config G n) :
    let F := fun t => Real.exp (-ambientEnergy π b (Bg.rotFlow w t (Bg.ambientConfig q)))
    JetBound r F 0 (F 0) (r.factorial * (4 * r * (2 * B) * b)) := by
  let u := fun t => Bg.rotFlow w t (Bg.ambientConfig q)
  let S := (w.map Prod.fst).toFinset
  let h (i : Fin 2) := π (Bg.latticeStep i)
  let T (i : Fin 2) := S ∪ S.image (fun x => x - h i)
  let e (i : Fin 2) (x : G) t := b * (1 - inner ℝ (u t x) (u t (x + h i)))
  have he (i : Fin 2) (x : G) : ContDiff ℝ (⊤ : ℕ∞) (e i x) :=
    contDiff_const.mul (contDiff_const.sub ((hflow w hr hw q x).1.inner ℝ
      (hflow w hr hw q (x + h i)).1))
  have hfix (i : Fin 2) (x : G) (hx : x ∉ T i) : e i x = fun _ => e i x 0 := by
    have h₁ : x ∉ w.map Prod.fst := by
      intro hn
      exact hx (Finset.mem_union_left _ (List.mem_toFinset.mpr hn))
    have h₂ : x + h i ∉ w.map Prod.fst := by
      intro hn
      apply hx ∘ Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨x + h i, List.mem_toFinset.mpr hn, add_sub_cancel_right ..⟩
    funext t
    simp [e, u, rotFlow_fixed w _ _ x h₁, rotFlow_fixed w _ _ (x + h i) h₂]
  have hc (i : Fin 2) : (T i).card ≤ 2 * r := by
    have hs : S.card ≤ r := (touched_card w).trans_eq hr
    calc
      _ ≤ S.card + (S.image (fun x => x - h i)).card := Finset.card_union_le _ _
      _ ≤ 2 * r := by have := Finset.card_image_le (s := S) (f := fun x => x - h i); omega
  have hd (i : Fin 2) (x : G) (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
      ‖iteratedFDeriv ℝ j (e i x) 0‖ ≤ b * (2 * B) ^ j := by
    let a := fun t => inner ℝ (u t x) (u t (x + h i))
    have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
      (hflow w hr hw q x).1.inner ℝ (hflow w hr hw q (x + h i)).1
    have hbnd := (hflow w hr hw q x).2.2.inner (hflow w hr hw q (x + h i)).2.2
      (hflow w hr hw q x).1 (hflow w hr hw q (x + h i)).1 zero_le_one (by linarith)
    have heq : e i x = (fun _ : Times w.length => b) - (fun t => b • a t) := by
      funext t
      simp only [e, a, Pi.sub_apply, smul_eq_mul]
      ring
    have ham : ContDiffAt ℝ j (fun t => b • a t) 0 :=
      (ha.const_smul b).contDiffAt.of_le (by simp)
    rw [heq, iteratedFDeriv_sub_apply contDiffAt_const ham,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_sub, norm_neg]
    have hs := hbnd.const_smul ha b j hjr
    simpa [a, two_mul, abs_of_nonneg (by linarith : 0 ≤ b)] using hs
  have hsum (i : Fin 2) (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun t => ∑ x : G, e i x t) 0‖ ≤ (2 * r : ℝ) * (b * (2 * B) ^ j) := by
    rw [iteratedFDeriv_sum (fun x _ => (he i x).of_le (by simp)), Finset.sum_apply]
    have hs : (∑ x : G, iteratedFDeriv ℝ j (e i x) 0) =
        ∑ x ∈ T i, iteratedFDeriv ℝ j (e i x) 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [hfix i x hx, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply]
    rw [hs]
    calc
      _ ≤ ∑ x ∈ T i, b * (2 * B) ^ j :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hd i x j hj hjr)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hc i
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun t => ambientEnergy π b (u t)) :=
    (ambientEnergy_smooth π b).comp ((rotFlow_smooth w).comp
      (contDiff_id.prodMk contDiff_const))
  refine exp_jet (by positivity) (hE.neg.contDiffAt.of_le (by simp)) fun j hj hjr => ?_
  change ‖iteratedFDeriv ℝ j (-(fun t => ∑ i : Fin 2, ∑ x : G, e i x t)) 0‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg,
    iteratedFDeriv_sum (fun i _ => (ContDiff.sum fun x _ => he i x).of_le (by simp)),
    Finset.sum_apply]
  calc
    _ ≤ ∑ i : Fin 2, (2 * r : ℝ) * (b * (2 * B) ^ j) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hsum i j hj hjr)
    _ = (4 * r * b) * (2 * B) ^ j := by simp; ring
    _ ≤ (4 * (r : ℝ) * b) ^ j * (2 * B) ^ j := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_pow_of_one_le _ hj
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hj.trans hjr
      exact (show (1 : ℝ) ≤ 4 by norm_num).trans
        (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hr' hb) |>.trans_eq
          (by ring))
    _ = _ := by rw [← mul_pow]; congr 1; ring

end

end SigmaModel.LocDerivative
