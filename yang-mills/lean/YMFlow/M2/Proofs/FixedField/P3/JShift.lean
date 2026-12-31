module

public import YMFlow.M2.Proofs.FixedField.P3.LimJ
public import YMFlow.M2.Proofs.FixedField.P2.Coef
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Critical.XM3
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: `J(g + by, e) = J(g, e - y)` and the index bijections of the regrouping

`dJ_shift`: translation covariance of `U_*` (`P1.ustar_translate`) near `V = 1`, read along the finite
slices (`dirDeriv_congr_small`). `cellEquiv`: `(x, z) ↦ bx + z`, `ℤ⁴ × [0,b)⁴ ≃ ℤ⁴`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `dirDeriv` at `0` sees only fields with small coordinates. -/
theorem dirDeriv_congr_small {F G : Field ℤ (Lie N) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ A : Field ℤ (Lie N), (∀ f, ‖A f‖ ≤ δ) → F A = G A) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) : dirDeriv F 0 es Xs = dirDeriv G 0 es Xs := by
  unfold dirDeriv
  set S : ℝ := ∑ i, ‖Xs i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hev : ∀ᶠ t : Fin k → ℝ in 𝓝 0, ‖t‖ * S ≤ δ := by
    have hc : Continuous fun t : Fin k → ℝ => ‖t‖ * S := continuous_norm.mul continuous_const
    have := hc.tendsto (0 : Fin k → ℝ)
    simp only [norm_zero, zero_mul] at this
    exact this.eventually (ge_mem_nhds hδ)
  have hE : (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) =ᶠ[𝓝 0]
      fun t => G (0 + ∑ i, t i • atLink (es i) (Xs i)) := by
    refine hev.mono fun t ht => h _ fun f => ?_
    rw [zero_add, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (by rw [Finset.mul_sum] at ht; exact ht)
    rw [Pi.smul_apply, norm_smul]
    have h1 : ‖atLink (es i) (Xs i) f‖ ≤ ‖Xs i‖ := by
      by_cases hf : f = es i
      · subst hf; simp [atLink]
      · simp [atLink, hf]
    have h2 : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
    exact mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
  exact (hE.iteratedFDeriv ℝ k).eq_of_nhds ▸ rfl

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- **`J(g + by, e) = J(g, e - y)`** (coefficients). -/
theorem dJ_shift (hN : 0 < N) (hρ : 0 < ρ) (hB : CritField.Body K W0 r ρ) (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst)
    (x : Pt ℤ) (g : Link ℤ) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    dJ Ustar (Lib.Misc.tl (coarseZ K.b x) g) α e Y = dJ Ustar g α (e.shiftBy x) Y := by
  set F : Field ℤ (SU N) → ℝ := fun V => inner ℝ (lieBasis N α) (logSU (Ustar V g)) with hF
  have h1 : dJ Ustar g α (e.shiftBy x) Y = dirDeriv (fun A => F (translate x (expField A))) 0 ![e] ![Y] := by
    rw [YMFlow.Lib.SUChart.dirDeriv_translate F x ![e] ![Y]]
    unfold dJ Lib.Taylor.Gα
    rw [YMFlow.Lib.Critical.coarseChart_one]
    congr 1
    funext i; fin_cases i; rfl
  rw [h1]
  unfold dJ Lib.Taylor.Gα
  rw [YMFlow.Lib.Critical.coarseChart_one]
  refine dirDeriv_congr_small hρ (fun A hA => ?_) _ _
  have hV : ∀ f, absSU (expField A f) ≤ ρ := fun f => (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (hA f)
  simp only [hF]
  rw [P1.ustar_translate hB hfam x _ hV]
  rfl

theorem Jm_shift (hN : 0 < N) (hρ : 0 < ρ) (hB : CritField.Body K W0 r ρ)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0)
    (x : Pt ℤ) (g e : Link ℤ) :
    P2.Jm Ustar (Lib.Misc.tl (coarseZ K.b x) g) e = P2.Jm Ustar g (e.shiftBy x) := by
  ext Y
  rw [P2.Jm_apply (hsm _), P2.Jm_apply (hsm _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := dJ_shift hN hρ hB hfam x g α e Y
  unfold dJ at this
  rw [this]

/-- `(x, z) ↦ bx + z`. -/
def cellEquiv {b : ℕ} (hb : 0 < b) : Pt ℤ × (Dir → Fin b) ≃ Pt ℤ where
  toFun p := coarseZ b p.1 + P2.cpt p.2
  invFun w := (cellZ b w, fun i => ⟨(w i % (b : ℤ)).toNat, by
    have h0 := Int.emod_nonneg (w i) (show (b : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    have h1 := Int.emod_lt_of_pos (w i) (show (0 : ℤ) < b by exact_mod_cast hb)
    omega⟩)
  left_inv p := by
    obtain ⟨x, z⟩ := p
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    have hz : ∀ i, 0 ≤ ((z i : ℕ) : ℤ) ∧ ((z i : ℕ) : ℤ) < b := fun i => ⟨by positivity, by exact_mod_cast (z i).2⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp only [cellZ, coarseZ, P2.cpt, Pi.add_apply]
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ hbz.ne', Int.ediv_eq_zero_of_lt (hz i).1 (hz i).2, zero_add]
    · funext i
      apply Fin.ext
      simp only [coarseZ, P2.cpt, Pi.add_apply]
      rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hz i).1 (hz i).2]
      simp
  right_inv w := by
    funext i
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    simp only [cellZ, coarseZ, P2.cpt, Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hbz.ne')]
    exact Int.mul_ediv_add_emod (w i) b

end YMFlow.M2.Proofs.FixedField.P3
