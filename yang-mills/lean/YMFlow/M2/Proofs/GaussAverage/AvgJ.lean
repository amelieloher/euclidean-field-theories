module

public import YMFlow.M2.Proofs.GaussAverage.Lattice
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series05

/-!
# l.gaussaverage, helper: the weights and the sums of the kernel `J` (09:34)

A kernel `J` from coarse to fine links with `|J(e,f)| ≤ C e^{-c|e - bf|}` has row and column sums, against
the weight `(1 + |e - bf|)^D`, at most `M_J = C Kp(c,D) S(c/2)`; the weight of a tuple of coarse links is
at most that of a tuple of fine links times the product of the weights `(1 + |e'_r - b e_r|)^D`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

theorem one_add_sum_le_prod {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
    have := hx a
    nlinarith

/-- The diameter of coarse links is at most that of fine links plus the distances `|e'_r - b e_r|`. -/
theorem tupleDiam_coarse_le {b : ℕ} (hb : 1 ≤ b) {l : ℕ} (E e' : Fin l → Link ℤ) :
    tupleDiam E ≤ tupleDiam e' + ∑ r, pdist (e' r).1 (coarseZ b (E r).1) := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  by_cases hst : st.1 = st.2
  · rw [hst]
    simp [ldist, Lib.LatticeSym.pdist_self']
  have h1 : ldist (E st.1) (E st.2) ≤ pdist (e' st.1).1 (coarseZ b (E st.1).1) +
      ldist (e' st.1) (e' st.2) + pdist (e' st.2).1 (coarseZ b (E st.2).1) := by
    refine (Lib.LatticeSym.pdist_le_coarse hb _ _).trans ?_
    refine (Lib.LatticeSym.pdist_triangle _ (e' st.1).1 _).trans ?_
    rw [Lib.LatticeSym.pdist_comm' (coarseZ b (E st.1).1)]
    have := Lib.LatticeSym.pdist_triangle (e' st.1).1 (e' st.2).1 (coarseZ b (E st.2).1)
    unfold ldist
    omega
  have h2 : ldist (e' st.1) (e' st.2) ≤ Finset.univ.sup fun st : Fin l × Fin l => ldist (e' st.1) (e' st.2) :=
    Finset.le_sup (f := fun st : Fin l × Fin l => ldist (e' st.1) (e' st.2)) (Finset.mem_univ st)
  have h3 : pdist (e' st.1).1 (coarseZ b (E st.1).1) + pdist (e' st.2).1 (coarseZ b (E st.2).1) ≤
      ∑ r, pdist (e' r).1 (coarseZ b (E r).1) := by
    rw [← Finset.sum_pair (f := fun r => pdist (e' r).1 (coarseZ b (E r).1)) hst]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- **The weight transfer.** -/
theorem weight_coarse_le {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 0 ≤ D) {l : ℕ} (E e' : Fin l → Link ℤ) :
    (1 + (tupleDiam E : ℝ)) ^ D ≤
      (1 + (tupleDiam e' : ℝ)) ^ D * ∏ r, (1 + (pdist (e' r).1 (coarseZ b (E r).1) : ℝ)) ^ D := by
  rw [Real.finsetProd_rpow _ _ (fun r _ => by positivity), ← Real.mul_rpow (by positivity)
    (Finset.prod_nonneg fun r _ => by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hD
  have h1 : (tupleDiam E : ℝ) ≤ tupleDiam e' + ∑ r, (pdist (e' r).1 (coarseZ b (E r).1) : ℝ) := by
    exact_mod_cast tupleDiam_coarse_le hb E e'
  have h2 := one_add_sum_le_prod Finset.univ (fun r => (pdist (e' r).1 (coarseZ b (E r).1) : ℝ))
    (fun r => by positivity)
  have h3 : (0 : ℝ) ≤ tupleDiam e' := by positivity
  have h4 : (0 : ℝ) ≤ ∑ r, (pdist (e' r).1 (coarseZ b (E r).1) : ℝ) := by positivity
  nlinarith

/-- The bound of the row and column sums of `J`. -/
@[expose] def MJ (cJ CJ D : ℝ) : ℝ := CJ * Kp cJ D * Lib.Series.Sρ (cJ / 2)

theorem MJ_nonneg {cJ CJ : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ) (D : ℝ) : 0 ≤ MJ cJ CJ D := by
  unfold MJ Lib.Series.Sρ
  have := Kp_nonneg hc D
  have h1 : Real.exp (-(cJ / 2 / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 ≤ (1 - Real.exp (-(cJ / 2 / 4)))⁻¹ := inv_nonneg.2 (by linarith)
  positivity

theorem decay_weight_le {cJ CJ D : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ) (hD : 0 ≤ D) (d : ℝ) (hd : 0 ≤ d)
    {x : ℝ} (hx : |x| ≤ CJ * Real.exp (-(cJ * d))) :
    ENNReal.ofReal |x| * ENNReal.ofReal ((1 + d) ^ D) ≤
      ENNReal.ofReal (CJ * Kp cJ D) * ENNReal.ofReal (Real.exp (-(cJ / 2 * d))) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by have := Kp_nonneg hc D; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 + d) ^ D ≤ (1 + 2 * d) ^ D := Real.rpow_le_rpow (by positivity) (by linarith) hD
  have h2 := Lib.Series.one_add_rpow_le_exp hc D hd
  have hK := Kp_nonneg hc D
  have hE : Real.exp (-(cJ * d)) * Real.exp (cJ * d / 2) = Real.exp (-(cJ / 2 * d)) := by
    rw [← Real.exp_add]; ring_nf
  calc |x| * (1 + d) ^ D ≤ (CJ * Real.exp (-(cJ * d))) * (Kp cJ D * Real.exp (cJ * d / 2)) := by
        gcongr
        exact h1.trans (by unfold Kp; exact h2)
    _ = CJ * Kp cJ D * Real.exp (-(cJ / 2 * d)) := by rw [← hE]; ring

/-- **The row sums of `J`** against the weight. -/
theorem J_row_le {b : ℕ} (hb : 1 ≤ b) {cJ CJ D : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ) (hD : 0 ≤ D)
    {J : Link ℤ → Link ℤ → ℝ} (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1))))
    (e : Link ℤ) :
    ∑' f, ENNReal.ofReal |J e f| * ENNReal.ofReal ((1 + (pdist e.1 (coarseZ b f.1) : ℝ)) ^ D) ≤
      ENNReal.ofReal (MJ cJ CJ D) := by
  have hinj : Function.Injective fun f : Link ℤ => ((coarseZ b f.1, f.2) : Link ℤ) := by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (((@Lib.Misc.coarseZ_injective_Fluctuation _ hb) h.1)) h.2
  calc _ ≤ ∑' f : Link ℤ, ENNReal.ofReal (CJ * Kp cJ D) *
        ENNReal.ofReal (Real.exp (-(cJ / 2 * ldist e ((coarseZ b f.1, f.2) : Link ℤ)))) :=
        ENNReal.tsum_le_tsum fun f => decay_weight_le hc hC hD _ (Nat.cast_nonneg _) (hJ e f)
    _ ≤ ∑' f' : Link ℤ, ENNReal.ofReal (CJ * Kp cJ D) *
        ENNReal.ofReal (Real.exp (-(cJ / 2 * ldist e f'))) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun f' => ENNReal.ofReal (CJ * Kp cJ D) * ENNReal.ofReal (Real.exp (-(cJ / 2 * ldist e f'))))
    _ ≤ ENNReal.ofReal (CJ * Kp cJ D) * ENNReal.ofReal (Lib.Series.Sρ (cJ / 2)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (Lib.Series.tsum_exp_ldist_le (by positivity) e) _
    _ = ENNReal.ofReal (MJ cJ CJ D) := by
        rw [← ENNReal.ofReal_mul (by have := Kp_nonneg hc D; positivity)]; rfl

/-- **The column sums of `J`** against the weight. -/
theorem J_col_le {b : ℕ} {cJ CJ D : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ) (hD : 0 ≤ D)
    {J : Link ℤ → Link ℤ → ℝ} (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1))))
    (f : Link ℤ) :
    ∑' e, ENNReal.ofReal |J e f| * ENNReal.ofReal ((1 + (pdist e.1 (coarseZ b f.1) : ℝ)) ^ D) ≤
      ENNReal.ofReal (MJ cJ CJ D) := by
  set f' : Link ℤ := (coarseZ b f.1, f.2)
  have hd : ∀ e : Link ℤ, pdist e.1 (coarseZ b f.1) = ldist f' e := fun e => Lib.LatticeSym.pdist_comm' _ _
  calc _ ≤ ∑' e : Link ℤ, ENNReal.ofReal (CJ * Kp cJ D) *
        ENNReal.ofReal (Real.exp (-(cJ / 2 * ldist f' e))) :=
        ENNReal.tsum_le_tsum fun e => by
          rw [← hd e]; exact decay_weight_le hc hC hD _ (Nat.cast_nonneg _) (hJ e f)
    _ ≤ ENNReal.ofReal (CJ * Kp cJ D) * ENNReal.ofReal (Lib.Series.Sρ (cJ / 2)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (Lib.Series.tsum_exp_ldist_le (by positivity) f') _
    _ = ENNReal.ofReal (MJ cJ CJ D) := by
        rw [← ENNReal.ofReal_mul (by have := Kp_nonneg hc D; positivity)]; rfl

end YMFlow.M2.Proofs.GaussAverage
