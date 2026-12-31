module

public import YMFlow.M2.Proofs.PolyBridge.Ybound
import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.PC1
public import YMFlow.Lib.Poly.PC1
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Poly.Poly04

/-!
# x.polybridge, helper: the constants on the torus

With `|Γ(e,e')| ≤ C₀ e^{-c₀|e-e'|}`, `|J(e,f)| ≤ C₀ e^{-c₀|e - b f|}` and `0 ≤ r ≤ c₀/2`, the weighted rows of `Γ`, of
`slotTheta` and of `slotS` are bounded by constants of `c₀, C₀` (`ptSum`), uniformly in the torus. Hence the locality
bound for `𝓜_Y f` (`loc_MG`).
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The bound of the weighted rows. -/
@[expose] def rowC (c₀ C₀ : ℝ) : ℝ := |C₀| * (4 * Lib.LatticeSym.ptSum (c₀ / 2))

/-- The bound of the weighted rows of the substitutions. -/
@[expose] def subC (c₀ C₀ : ℝ) : ℝ := 1 + rowC c₀ C₀

theorem ptSum_nonneg (c : ℝ) : 0 ≤ Lib.LatticeSym.ptSum c := by
  unfold Lib.LatticeSym.ptSum Lib.Graphs.B1
  exact pow_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) 4

theorem rowC_nonneg (c₀ C₀ : ℝ) : 0 ≤ rowC c₀ C₀ := by
  unfold rowC; have := ptSum_nonneg (c₀ / 2); positivity

theorem one_le_subC (c₀ C₀ : ℝ) : 1 ≤ subC c₀ C₀ := by
  unfold subC; linarith [rowC_nonneg c₀ C₀]

theorem decay_le {c₀ C₀ r : ℝ} (hr : r ≤ c₀ / 2) {a : ℝ} (n : ℕ)
    (ha : |a| ≤ C₀ * Real.exp (-(c₀ * (n : ℝ)))) :
    |a| * Real.exp (r * (n : ℝ)) ≤ |C₀| * Real.exp (-(c₀ / 2 * (n : ℝ))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc |a| * Real.exp (r * (n : ℝ)) ≤ (|C₀| * Real.exp (-(c₀ * (n : ℝ)))) * Real.exp (r * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = |C₀| * Real.exp (-(c₀ * (n : ℝ)) + r * n) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ |C₀| * Real.exp (-(c₀ / 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)

theorem abs_le_of_decay {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {a : ℝ} (n : ℕ) (ha : |a| ≤ C₀ * Real.exp (-(c₀ * (n : ℝ)))) :
    |a| ≤ |C₀| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ha.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_)
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))

theorem row_Γ_le {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr : r ≤ c₀ / 2) {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) (x : Link (Torus Lf)) :
    ∑ y, |Γ x y| * Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inl y)) : ℕ)) ≤
      rowC c₀ C₀ := by
  calc ∑ y, |Γ x y| * Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inl y)) : ℕ))
      ≤ ∑ y : Link (Torus Lf), |C₀| * Real.exp (-(c₀ / 2 * (pdist x.1 y.1 : ℝ))) :=
        Finset.sum_le_sum fun y _ => decay_le hr _ (hΓ x y)
    _ ≤ rowC c₀ C₀ := by
        rw [← Finset.mul_sum, rowC]
        exact mul_le_mul_of_nonneg_left (Lib.LatticeSym.sum_link_le Lf (by linarith) x.1) (abs_nonneg _)

theorem row_J_le {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) (x : Link (Torus Lf)) :
    ∑ c, |J x c| * Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inr c)) : ℕ)) ≤
      rowC c₀ C₀ := by
  calc ∑ c, |J x c| * Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inr c)) : ℕ))
      ≤ ∑ c : Link (Torus Lc), |C₀| * Real.exp (-(c₀ / 2 * (pdist x.1 (coarsePosT b Lf c.1) : ℝ))) :=
        Finset.sum_le_sum fun c _ => decay_le hr _ (hJ x c)
    _ ≤ rowC c₀ C₀ := by
        rw [← Finset.mul_sum, rowC]
        exact mul_le_mul_of_nonneg_left (Lib.LatticeSym.sum_coarse_le b h (by linarith) x.1) (abs_nonneg _)

theorem row_theta_le {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (a : Link (Torus Lf) ⊕ Link (Torus Lc)) :
    ∑ b', |slotTheta J ϑ a b'| * Real.exp (r * (pdist (posAllT b Lc Lf a) (posAllT b Lc Lf b') : ℕ)) ≤
      subC c₀ C₀ := by
  rw [Fintype.sum_sum_type]
  rcases a with x | c'
  · have h1 : ∑ x', |slotTheta J ϑ (Sum.inl x) (Sum.inl x')| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inl x')) : ℕ)) ≤ 1 := by
      rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [slotTheta, Ne.symm hx']) (by simp)]
      simp only [slotTheta, if_true, posAllT, Lib.Poly.pdist_self', Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      rw [abs_of_nonneg hϑ.1]
      exact hϑ.2
    have h2 : ∑ c, |slotTheta J ϑ (Sum.inl x) (Sum.inr c)| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inr c)) : ℕ)) ≤ rowC c₀ C₀ := by
      refine le_trans (Finset.sum_le_sum fun c _ => ?_) (row_J_le hc₀ hr h hJ x)
      simp only [slotTheta, abs_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ?_) (Real.exp_pos _).le
      exact abs_le.2 ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩
    unfold subC
    linarith
  · have h1 : ∑ x, |slotTheta J ϑ (Sum.inr c') (Sum.inl x)| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inr c')) (posAllT b Lc Lf (Sum.inl x)) : ℕ)) = 0 := by
      simp [slotTheta]
    have h2 : ∑ c, |slotTheta J ϑ (Sum.inr c') (Sum.inr c)| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inr c')) (posAllT b Lc Lf (Sum.inr c)) : ℕ)) = 1 := by
      rw [Finset.sum_eq_single c' (fun c _ hc => by simp [slotTheta, Ne.symm hc]) (by simp)]
      simp [slotTheta, Lib.Poly.pdist_self']
    rw [h1, h2, zero_add]
    exact one_le_subC c₀ C₀

theorem row_slotS_le {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    (a : Link (Torus Lf) ⊕ Link (Torus Lc)) :
    ∑ c, |slotS J a c| * Real.exp (r * (pdist (posAllT b Lc Lf a) ((posAllT b Lc Lf ∘ Sum.inr) c) : ℕ)) ≤
      subC c₀ C₀ := by
  rcases a with x | c'
  · exact (row_J_le hc₀ hr h hJ x).trans (by unfold subC; linarith)
  · have h2 : ∑ c, |slotS J (Sum.inr c') c| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inr c')) ((posAllT b Lc Lf ∘ Sum.inr) c) : ℕ)) = 1 := by
      rw [Finset.sum_eq_single c' (fun c _ hc => by simp [slotS, Ne.symm hc]) (by simp)]
      simp [slotS, Lib.Poly.pdist_self']
    rw [h2]
    exact one_le_subC c₀ C₀

theorem row_Y_le {c₀ C₀ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (hc₀ : 0 < c₀)
    {Y : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {i : ℕ} (hY : Y.DegLE (i + 2))
    (hYk : ∀ d', kernANorm (posAllT b Lc Lf) c₀ (Y d') ≤ ENNReal.ofReal C₀) (y : Link (Torus Lf)) (α : LieIdx N)
    (n : ℕ) :
    ∑ s₂ : Fin n → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N,
      Real.exp (r * (spread (posAllT b Lc Lf) (Sum.inl y) s₂ : ℕ)) * |MFam.dfine Y y α n s₂| ≤ (i + 2) * |C₀| := by
  by_cases hn : n + 1 ≤ i + 2
  · refine (sum_dfine_le hr0 (by linarith) (abs_nonneg C₀) Y n
      ((hYk (n + 1)).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) y α).trans ?_
    have : (n : ℝ) + 1 ≤ (i : ℝ) + 2 := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · have h0 : MFam.dfine Y y α n = 0 := Lib.Poly.dfine_degLE hY y α n (by omega)
    rw [h0]
    simp only [Pi.zero_apply, abs_zero, mul_zero, Finset.sum_const_zero]
    positivity

/-- The constant of the locality of `𝓜_Y f`. -/
@[expose] def mgC (c₀ C₀ : ℝ) (d i : ℕ) : ℝ :=
  (d + i + 1) * ((d + i + 1) * (rowC c₀ C₀ * ((i + 2) * |C₀|) *
    (subC c₀ C₀ ^ (d + i) * (Lib.Poly.heatC |C₀| d * (d + 1)))))

theorem mgC_nonneg (c₀ C₀ : ℝ) (d i : ℕ) : 0 ≤ mgC c₀ C₀ d i := by
  unfold mgC
  have := rowC_nonneg c₀ C₀
  have := one_le_subC c₀ C₀
  have := Lib.Poly.heatC_nonneg (abs_nonneg C₀) d
  positivity

theorem MG_degLE' (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {Y P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d i : ℕ} (hY : Y.DegLE (i + 2)) (hP : P.DegLE d) :
    (MFam.MG Γ J Y P).DegLE (d + i) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [Lib.Poly.MG_eq_zero Γ J hP]
    intro e _
    rfl
  · exact Lib.Poly.degLE_mono (Lib.Poly.MG_degLE Γ J hP hY) (by omega)

theorem loc_MG {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    {Y P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d i : ℕ} (hY : Y.DegLE (i + 2))
    (hYk : ∀ d', kernANorm (posAllT b Lc Lf) c₀ (Y d') ≤ ENNReal.ofReal C₀) (hP : P.DegLE d)
    (Yset : Finset (Pt (Torus Lf))) :
    polyLocNorm (posAllT b Lc Lf) Yset r (MFam.MG Γ J Y P) ≤
      ENNReal.ofReal (mgC c₀ C₀ d i) * polyLocNorm (posAllT b Lc Lf) Yset r P := by
  rw [polyLocNorm_eq r _ (MG_degLE' Γ J hY hP), polyLocNorm_eq r _ hP,
    ← ENNReal.ofReal_mul (mgC_nonneg c₀ C₀ d i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := fun e => nrm_MG_le (pos := posAllT b Lc Lf) (Ys := Yset) hr0 Γ J Y P (abs_nonneg C₀)
    (fun x y => abs_le_of_decay hc₀ _ (hΓ x y)) (rowC_nonneg c₀ C₀) (row_Γ_le hc₀ hr hΓ) (one_le_subC c₀ C₀)
    (fun ϑ hϑ a => row_theta_le hc₀ hr h hJ hϑ a) (by positivity) (row_Y_le hr0 hr hc₀ hY hYk) hP e
  have hT := Lib.Poly.tot_nonneg (pos := posAllT b Lc Lf) (Ys := Yset) r 0 P d
  have hK := one_le_subC c₀ C₀
  have hH := Lib.Poly.heatC_nonneg (abs_nonneg C₀) d
  have hR := rowC_nonneg c₀ C₀
  unfold Lib.Poly.tot
  calc ∑ e ∈ range (d + i + 1), Lib.Poly.nrm (posAllT b Lc Lf) Yset r 0 (MFam.MG Γ J Y P e)
      ≤ ∑ _e ∈ range (d + i + 1), (d + i + 1) * (rowC c₀ C₀ * ((i + 2) * |C₀|) *
          (subC c₀ C₀ ^ (d + i) * (Lib.Poly.heatC |C₀| d * ((d + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)))) := by
        refine Finset.sum_le_sum fun e he => (hb e).trans ?_
        have he' : e ≤ d + i := by simp only [mem_range] at he; omega
        have he'' : (e : ℝ) + 1 ≤ d + i + 1 := by exact_mod_cast Nat.succ_le_succ he'
        gcongr
    _ = mgC c₀ C₀ d i * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mgC]
        push_cast
        ring

end YMFlow.M2.Proofs.PolyBridge
