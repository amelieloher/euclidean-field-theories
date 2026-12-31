module

public import YMFlow.M2.Proofs.Curls.Phi

/-!
# l.curls: the norm of `𝓕`

On tuples of norm at most one the chain of `F` is bounded by the norms `Gn F` of its coefficients, so
`|𝓕(p_1,…,p_l)| ≤ TM(Gn F)(cubes of the p_s)` with the majorant `TM` of the construction. Translating
the tuple so that the slot `i` sits at the origin, the weighted sum is at most `Nm ν' i (TM (Gn F))`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

theorem enorm_phi_le {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) (Xs : Fin (k + 2) → Lie N)
    (hX : ∀ s, ‖Xs s‖ ≤ 1) :
    ‖phi N k F ps Xs‖ₑ ≤ (mainG k).TM (Gn F) (fun s => pc (ps s)) := by
  rw [phi_apply]
  refine ((mainG k).pt _ _).trans ((mainG k).ok.1 (fun cs => ?_) _)
  refine (enorm_toCh_le F Xs cs).trans ?_
  have h1 : ∏ s, ‖Xs s‖ₑ ≤ 1 := Finset.prod_le_one' fun s _ => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hX s)
  calc (∏ s, ‖Xs s‖ₑ) * Gn F cs ≤ 1 * Gn F cs := mul_le_mul_left h1 _
    _ = Gn F cs := one_mul _

/-- The norm of a coefficient of `𝓕`. -/
theorem nnnorm_phi_le {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) :
    (‖phi N k F ps‖₊ : ℝ≥0∞) ≤ (mainG k).TM (Gn F) (fun s => pc (ps s)) := by
  set R := (mainG k).TM (Gn F) (fun s => pc (ps s))
  set f := phi N k F ps
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  refine le_trans (le_of_eq (ENNReal.ofReal_eq_coe_nnreal f.opNorm_nonneg).symm) ?_
  refine ENNReal.ofReal_le_of_le_toReal (f.opNorm_le_bound ENNReal.toReal_nonneg fun m => ?_)
  by_cases h0 : ∃ s, m s = 0
  · obtain ⟨s, hs⟩ := h0
    rw [f.map_coord_zero s hs, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at h0
    set Ys : Fin (k + 2) → Lie N := fun s => ‖m s‖⁻¹ • m s
    have hY : ∀ s, ‖Ys s‖ = 1 := fun s => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 s))]
    have key : f m = (∏ s, ‖m s‖) • f Ys := by
      rw [← f.map_smul_univ]
      congr 1
      funext s
      exact (smul_inv_smul₀ (norm_ne_zero_iff.2 (h0 s)) (m s)).symm
    have hfY : ‖f Ys‖ ≤ R.toReal := by
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hR (enorm_phi_le F ps Ys fun s => (hY s).le)
    rw [key, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hfY (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The weighted sum at one plaquette and one slot. -/
theorem sum_phi_le {k : ℕ} {F : Form N (k + 2)} (hF : F.TransInv) (ν' : ℝ) (p : Plaq ℤ)
    (i : Fin (k + 2)) :
    ∑' ps : {ps : Fin (k + 2) → Plaq ℤ // ps i = p},
        ENNReal.ofReal (Real.exp (ν' * tupleDiam (fun s => (ps.1 s).cornerLink))) *
          (‖phi N k F ps.1‖₊ : ℝ≥0∞) ≤ Nm ν' i ((mainG k).TM (Gn F)) := by
  set H := (mainG k).TM (Gn F)
  have hH : TIe H := (mainG k).ok.2.1 _ (TIe_Gn hF)
  set g : {ps : Fin (k + 2) → Plaq ℤ // ps i = p} → (Fin (k + 2) → Cell) :=
    fun ps => tau (-p.1) (fun s => pc (ps.1 s))
  have hg : Function.Injective g := by
    intro ps ps' h
    refine Subtype.ext (funext fun s => pc_injective ?_)
    exact shiftC_injective _ (congrFun h s)
  set G : (Fin (k + 2) → Cell) → ℝ≥0∞ := fun cs => if (cs i).1 = 0 then wt ν' cs * H cs else 0
  refine le_trans (ENNReal.tsum_le_tsum fun ps => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hg G)
  have hi : (g ps i).1 = 0 := by
    simp only [g, tau, shiftC, ps.2, pc]
    exact add_neg_cancel p.1
  simp only [G, if_pos hi, g, wt_tau]
  rw [hH]
  exact mul_le_mul' le_rfl (nnnorm_phi_le F ps.1)

/-- **The norm bound** through a bound of the majorant. -/
theorem wnorm_phi_le {k : ℕ} {F : Form N (k + 2)} (hF : F.TransInv) {ν ν' : ℝ} {C : ℝ≥0∞}
    (hMB : ∀ f, TIe f → ∀ i j, Nm ν' j ((mainG k).TM f) ≤ C * Nm ν i f) :
    (phi N k F).wnorm ν' ≤ C * 4 * F.wnorm ν := by
  refine iSup₂_le fun p i => (sum_phi_le hF ν' p i).trans ((hMB _ (TIe_Gn hF) 0 i).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (Nm_Gn_le ν 0 F)

end YMFlow.M2.Proofs.Curls
