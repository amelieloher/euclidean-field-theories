module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.Covariance
import Phi44Eps.Proofs.S5.Lebowitz.Moments

/-!
# Lemma 5.1, Lemma 5.2 and Theorem 5.4 for the free state

Paper `paper/phi44eps.tex`, line 983: "the results of Sections 5.2 and 5.3 hold for it". The inequalities hold for the free laws in finite sets, and both sides converge. In
Lemma 5.2 the sum over a finite set is at most the sum over `ℤ³`, because the two-point functions of the free laws are at most those of the free states.

* `freeStateInequalities`, `freeStateComparison`, `freeStateCumulantSigns`: the targets.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FreeInequalities

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-! ### Lemma 5.1 -/

private theorem freeState_griffiths (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : GriffithsInequalities (freeState g b J 0) := by
  intro m n x y
  have hexp := (freeStateLimit g b J hgb hJ).2.1
  have key : ∀ᶠ Λ : Finset Site in atTop, 0 ≤ spinMoment (boxLaw g b J Λ 0) univ x ∧
      0 ≤ spinMoment (boxLaw g b J Λ 0) (univ.disjSum univ) (Sum.elim x y) -
        spinMoment (boxLaw g b J Λ 0) univ x * spinMoment (boxLaw g b J Λ 0) univ y := by
    filter_upwards [eventually_mem x, eventually_mem y, eventually_ge_atTop {0}] with Λ hx hy h0
    have hxy : ∀ i, Sum.elim x y i ∈ Λ := Sum.forall.2 ⟨hx, hy⟩
    obtain ⟨r, hr⟩ := exists_retract (h0 (mem_singleton_self 0))
    obtain ⟨hE, hG⟩ := (correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)
    obtain ⟨h1, h2⟩ := hG m n (r ∘ x) (r ∘ y)
    rw [covariance_prod hE, ← Sum.comp_elim] at h2
    rw [spinMoment_boxLaw g b J hr hx, spinMoment_boxLaw g b J hr hy, spinMoment_boxLaw g b J hr hxy]
    exact ⟨h1, h2⟩
  have tx := tendsto_spinMoment hgb hJ univ x
  refine ⟨ge_of_tendsto tx (key.mono fun _ h => h.1), ?_⟩
  rw [covariance_prod hexp]
  exact ge_of_tendsto ((tendsto_spinMoment hgb hJ _ _).sub (tx.mul (tendsto_spinMoment hgb hJ univ y))) (key.mono fun _ h => h.2)

private theorem freeState_covariance (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : CovarianceBound (freeState g b J 0) := by
  intro m n x y
  rw [covariance_prod (freeStateLimit g b J hgb hJ).2.1]
  simp only [integral_prod_mul_prod]
  refine le_of_tendsto_of_tendsto
    ((tendsto_spinMoment hgb hJ _ _).sub ((tendsto_spinMoment hgb hJ univ x).mul (tendsto_spinMoment hgb hJ univ y)))
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (tendsto_pairMoment hgb hJ (x i) (y j)).mul (tendsto_spinMoment hgb hJ _ _)) ?_
  filter_upwards [eventually_mem x, eventually_mem y, eventually_ge_atTop {0}] with Λ hx hy h0
  have hxy : ∀ i, Sum.elim x y i ∈ Λ := Sum.forall.2 ⟨hx, hy⟩
  obtain ⟨r, hr⟩ := exists_retract (h0 (mem_singleton_self 0))
  obtain ⟨hE, hG⟩ := correlationInequalitiesCovariance Λ g b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)
  have h := hG m n (r ∘ x) (r ∘ y)
  rw [covariance_prod hE] at h
  simp only [integral_prod_mul_prod, ← Sum.comp_elim] at h
  simp only [spinMoment_boxLaw g b J hr hx, spinMoment_boxLaw g b J hr hy, spinMoment_boxLaw g b J hr hxy,
    pairMoment_boxLaw g b J hr (hx _) (hy _)]
  exact h

private theorem freeState_newman (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : NewmanInequality (freeState g b J 0) := by
  intro m x z
  rw [integral_mul_prod]
  refine le_of_tendsto_of_tendsto (tendsto_spinMoment hgb hJ _ _)
    (tendsto_finsetSum _ fun i _ => (tendsto_pairMoment hgb hJ z (x i)).mul (tendsto_spinMoment hgb hJ _ _)) ?_
  filter_upwards [eventually_mem x, eventually_ge_atTop {z}] with Λ hx hz
  have hz := hz (mem_singleton_self z)
  have hzx : ∀ i, Sum.elim (fun _ : Unit => z) x i ∈ Λ := Sum.forall.2 ⟨fun _ => hz, hx⟩
  obtain ⟨r, hr⟩ := exists_retract hz
  have h := (correlationInequalitiesMoments Λ g b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.1 m (r ∘ x) (r z)
  have hc : Sum.elim (fun _ : Unit => r z) (r ∘ x) = r ∘ Sum.elim (fun _ : Unit => z) x := (Sum.comp_elim r _ x).symm
  rw [integral_mul_prod, hc] at h
  simp only [spinMoment_boxLaw g b J hr hx, spinMoment_boxLaw g b J hr hzx, pairMoment_boxLaw g b J hr hz (hx _)]
  exact h

private theorem freeState_lebowitz (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : LebowitzInequality (freeState g b J 0) := by
  intro x
  have key : ∀ᶠ Λ : Finset Site in atTop, 0 ≤ signedCumulant (boxLaw g b J Λ 0) x ∧
      signedCumulant (boxLaw g b J Λ 0) x ≤ pairMoment (boxLaw g b J Λ 0) (x 0) (x 2) * pairMoment (boxLaw g b J Λ 0) (x 1) (x 3) +
        pairMoment (boxLaw g b J Λ 0) (x 0) (x 3) * pairMoment (boxLaw g b J Λ 0) (x 1) (x 2) := by
    filter_upwards [eventually_mem x] with Λ hx
    obtain ⟨r, hr⟩ := exists_retract (hx 0)
    have h := (correlationInequalitiesMoments Λ g b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.2.2 (r ∘ x)
    simp only [signedCumulant_boxLaw g b J hr hx, pairMoment_boxLaw g b J hr (hx _) (hx _)]
    exact h
  have tx := tendsto_signedCumulant hgb hJ x
  have tG (i j : Fin 4) := tendsto_pairMoment hgb hJ (x i) (x j)
  exact ⟨ge_of_tendsto tx (key.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto tx (((tG 0 2).mul (tG 1 3)).add ((tG 0 3).mul (tG 1 2))) (key.mono fun _ h => h.2)⟩

/-! ### The Gaussian bounds -/

/-- Means of functions of `⟨f,φ⟩`, `f` with support in the finite set `s`, converge along the free laws. -/
private theorem tendsto_integral_linearSum (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (s : Finset Site) (f : Field) {G : ℝ → ℝ}
    (hG : Continuous G) (hb : ExpBounded fun z : s → ℝ => G (∑ x : s, f x * z x)) :
    Tendsto (fun Λ : Finset Site => ∫ φ, G (linearSum s f φ) ∂boxLaw g b J Λ 0) atTop (𝓝 (∫ φ, G (linearSum s f φ) ∂freeState g b J 0)) := by
  have h := ((freeStateLimit g b J hgb hJ).2.2.1 s (fun z => G (∑ x : s, f x * z x)) (by fun_prop) hb).2.2
  have e (φ : Field) : ∑ x : s, f x * restrictTo s φ x = linearSum s f φ := sum_coe_sort s fun x => f x * φ x
  simpa only [e] using h

private theorem linearSum_extendZero {Λ s : Finset Site} (hs : s ⊆ Λ) (f : Field) (φ : Λ → ℝ) :
    linearSum s f (extendZero Λ φ) = linearSum (s.subtype (· ∈ Λ)) (fun x => f x) φ := by
  unfold linearSum
  rw [← sum_subtype_of_mem _ hs]
  exact sum_congr rfl fun x _ => by simp [extendZero]

private theorem absQuadratic_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ s : Finset Site} (hs : s ⊆ Λ) {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x)
    (f : Field) : absQuadratic (boxLaw g b J Λ 0) s f = absQuadratic (ferroLaw g b (kernelMatrix J Λ) 0) (s.subtype (· ∈ Λ)) fun x => f x := by
  have hr' (x : Λ) : r x = x := Subtype.ext (hr x x.2)
  unfold absQuadratic
  rw [← sum_subtype_of_mem _ hs]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_subtype_of_mem _ hs]
  refine sum_congr rfl fun y _ => ?_
  rw [pairMoment_boxLaw g b J hr x.2 y.2, hr', hr']

private theorem tendsto_absQuadratic (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (s : Finset Site) (f : Field) :
    Tendsto (fun Λ : Finset Site => absQuadratic (boxLaw g b J Λ 0) s f) atTop (𝓝 (absQuadratic (freeState g b J 0) s f)) :=
  tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ((tendsto_pairMoment hgb hJ x y).const_mul _).mul_const _

private theorem freeState_gaussian (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : GaussianMomentBounds (freeState g b J 0) := by
  intro s f
  have hQ := tendsto_absQuadratic hgb hJ s f
  have hlin : ExpBounded fun z : s → ℝ => ∑ x : s, f x * z x :=
    OneSite.expBounded_sum _ fun x => expBounded_mul (expBounded_const _) (OneSite.expBounded_apply x)
  have hfin : ∀ᶠ Λ : Finset Site in atTop, (∀ k : ℕ, 1 ≤ k →
      ∫ φ, linearSum s f φ ^ (2 * k) ∂boxLaw g b J Λ 0 ≤ Nat.doubleFactorial (2 * k - 1) * absQuadratic (boxLaw g b J Λ 0) s f ^ k) ∧
      ∫ φ, Real.exp (linearSum s f φ) ∂boxLaw g b J Λ 0 ≤ Real.exp (absQuadratic (boxLaw g b J Λ 0) s f / 2) := by
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop {0}] with Λ hs h0
    obtain ⟨r, hr⟩ := exists_retract (h0 (mem_singleton_self 0))
    have h := (correlationInequalitiesMoments Λ g b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.2.1 (s.subtype (· ∈ Λ)) fun x => f x
    have hm : Measurable (linearSum s f) := by unfold linearSum; fun_prop
    rw [absQuadratic_boxLaw g b J hs hr, FreeState.integral_boxLaw _ _ _ _ _ hm.exp]
    simp only [FreeState.integral_boxLaw _ _ _ _ _ (hm.pow_const _), linearSum_extendZero hs]
    exact h
  refine ⟨fun k hk => ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (tendsto_integral_linearSum hgb hJ s f (continuous_pow (2 * k)) (OneSite.expBounded_pow hlin _))
      ((hQ.pow k).const_mul _) (hfin.mono fun _ h => h.1 k hk)
  · exact le_of_tendsto_of_tendsto (tendsto_integral_linearSum hgb hJ s f Real.continuous_exp (Convergence.linear_expBound _))
      ((Real.continuous_exp.tendsto _).comp (hQ.div_const 2)) (hfin.mono fun _ h => h.2)

/-! ### Sums in `[0,∞]` -/

private theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) :=
  le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) s f

end FreeInequalities

open FreeInequalities

/-- **Lemma 5.1 for the free state** (`l.ferro.ineq`, line 780, on `ℤ³` by line 983). -/
theorem freeStateInequalities : Phi44Eps.FreeStateInequalities.Stmt := fun g b J hgb hJ =>
  ⟨(freeStateLimit g b J hgb hJ).1, (freeStateLimit g b J hgb hJ).2.1, freeState_griffiths hgb hJ, freeState_covariance hgb hJ, freeState_newman hgb hJ,
    freeState_gaussian hgb hJ, freeState_lebowitz hgb hJ⟩

/-- **Theorem 5.4 for the free state** (`t.sign`, line 851, on `ℤ³` by line 983). -/
theorem freeStateCumulantSigns : Phi44Eps.FreeStateCumulantSigns.Stmt := by
  intro g b J hgb hJ
  refine ⟨(freeStateLimit g b J hgb hJ).1, (freeStateLimit g b J hgb hJ).2.1, fun ι _ _ x h2 h0 => ge_of_tendsto (tendsto_signedCumulant hgb hJ x) ?_⟩
  filter_upwards [eventually_mem x, eventually_ge_atTop {0}] with Λ hx h
  obtain ⟨r, hr⟩ := exists_retract (h (mem_singleton_self 0))
  rw [signedCumulant_boxLaw g b J hr hx]
  exact ((cumulantSigns Λ g ι (r ∘ x) h2 h0).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2

/-- **Lemma 5.2 for free states** (`l.ferro.compare`, line 809, on `ℤ³` by line 983). -/
theorem freeStateComparison : Phi44Eps.FreeStateComparison.Stmt := by
  intro g b J J' hgb hJ hJ' hle
  refine ⟨(freeStateLimit g b J hgb hJ).1, (freeStateLimit g b J' hgb hJ').1, fun x y => ?_⟩
  have hnn (z w : Site) : 0 ≤ pairMoment (freeState g b J' 0) z w := by
    rw [pairMoment_eq]
    exact (freeState_griffiths hgb hJ' 2 0 _ Fin.elim0).1
  have ht := (tendsto_pairMoment hgb hJ x y).sub (tendsto_pairMoment hgb hJ' x y)
  have key : ∀ᶠ Λ : Finset Site in atTop,
      0 ≤ pairMoment (boxLaw g b J Λ 0) x y - pairMoment (boxLaw g b J' Λ 0) x y ∧
      ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) x y - pairMoment (boxLaw g b J' Λ 0) x y) ≤
        ∑' u : Site, ∑' v : Site, ENNReal.ofReal (pairMoment (freeState g b J' 0) x u) * ENNReal.ofReal (J (u - v) - J' (u - v)) *
          ENNReal.ofReal (pairMoment (freeState g b J 0) v y) := by
    filter_upwards [eventually_ge_atTop {x}, eventually_ge_atTop {y}] with Λ hx hy
    have hx := hx (mem_singleton_self x)
    have hy := hy (mem_singleton_self y)
    obtain ⟨r, hr⟩ := exists_retract hx
    have hr' (z : Λ) : r z = z := Subtype.ext (hr z z.2)
    obtain ⟨-, -, h⟩ := interactionComparison Λ g b (kernelMatrix J Λ) (kernelMatrix J' Λ) hgb (isFerromagnetic_kernelMatrix hJ Λ)
      (isFerromagnetic_kernelMatrix hJ' Λ) fun u v => hle _
    obtain ⟨h1, h2⟩ := h (r x) (r y)
    have e1 (u : Λ) : pairMoment (ferroLaw g b (kernelMatrix J' Λ) 0) (r x) u = pairMoment (boxLaw g b J' Λ 0) x u := by
      rw [pairMoment_boxLaw g b J' hr hx u.2, hr']
    have e2 (v : Λ) : pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) v (r y) = pairMoment (boxLaw g b J Λ 0) v y := by
      rw [pairMoment_boxLaw g b J hr v.2 hy, hr']
    rw [← pairMoment_boxLaw g b J hr hx hy, ← pairMoment_boxLaw g b J' hr hx hy] at h1 h2
    simp only [e1, e2] at h2
    refine ⟨h1, (ENNReal.ofReal_le_ofReal h2).trans ?_⟩
    calc ENNReal.ofReal (∑ u : Λ, ∑ v : Λ, pairMoment (boxLaw g b J' Λ 0) x u * (kernelMatrix J Λ u v - kernelMatrix J' Λ u v) * pairMoment (boxLaw g b J Λ 0) v y)
        ≤ ∑ u : Λ, ∑ v : Λ, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u * (kernelMatrix J Λ u v - kernelMatrix J' Λ u v) *
            pairMoment (boxLaw g b J Λ 0) v y) :=
          (ofReal_sum_le _ _).trans (sum_le_sum fun _ _ => ofReal_sum_le _ _)
      _ ≤ ∑ u : Λ, ∑ v : Λ, ENNReal.ofReal (pairMoment (freeState g b J' 0) x u) * ENNReal.ofReal (J (u - v) - J' (u - v)) *
            ENNReal.ofReal (pairMoment (freeState g b J 0) v y) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
          have hd : 0 ≤ J (u - v) - J' (u - v) := sub_nonneg.2 (hle _)
          rw [← ENNReal.ofReal_mul (hnn _ _), ← ENNReal.ofReal_mul (mul_nonneg (hnn _ _) hd)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right (pairMoment_boxLaw_le hgb hJ' Λ x u) hd)
            (pairMoment_boxLaw_le hgb hJ Λ v y) ?_ (mul_nonneg (hnn _ _) hd))
          rw [pairMoment_boxLaw g b J hr v.2 hy, pairMoment_eq]
          exact (((correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2 2 0 _ Fin.elim0).1
      _ ≤ _ := by
          refine (ENNReal.sum_le_tsum _).trans ((ENNReal.tsum_le_tsum fun u => ENNReal.sum_le_tsum _).trans ?_)
          refine (ENNReal.tsum_le_tsum fun u : Λ => ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ Λ))) fun v : Site =>
            ENNReal.ofReal (pairMoment (freeState g b J' 0) x u) * ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (freeState g b J 0) v y)).trans ?_
          exact ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ Λ))) fun u : Site =>
            ∑' v : Site, ENNReal.ofReal (pairMoment (freeState g b J' 0) x u) * ENNReal.ofReal (J (u - v) - J' (u - v)) *
              ENNReal.ofReal (pairMoment (freeState g b J 0) v y)
  exact ⟨ge_of_tendsto ht (key.mono fun _ h => h.1), le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ht) (key.mono fun _ h => h.2)⟩

end Phi44Eps.Proofs
