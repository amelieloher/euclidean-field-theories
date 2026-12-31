module

public import YMFlow.M2.Proofs.FixedField.S2.Chart

/-!
# l.fixedfield, helper: the chart on the links of `S` and its derivatives

`contDiffAt_chart`: the chart `w ↦ G(exp(w) V₀)` on `S → 𝔰𝔲(N)` is `C^n` at `0` when `B ↦ G(exp(B)V₀)` is `C^n` along
the slices at `0`; `iteratedFDeriv_chart_basis`: its derivatives at the basis vectors are `dirDeriv`.
`iteratedFDeriv_Delta_comp`: for a map `c` whose component at the link `l` depends only on the variables `t_i` with
`f_i = l`, the full mixed derivative of `g ∘ c` is that of `Δg ∘ c` (the other terms of `Δ` do not depend on some
variable). `norm_iteratedFDeriv_cmap_le`: the derivatives of `cmap` at `0`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter Set

open YMFlow.Lib.Critical (offL)
open YMFlow.Lib.SUChart (Mat)
open YMFlow.Lib.Taylor (contDiff_m3 injL iteratedFDeriv_comp_affine killL_apply m3 norm_injL_le sum_injL)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ}

theorem extendZero_apply_basis (S : Finset (Link ℤ)) (w : S → Lie N) (e : Link ℤ) :
    extendZero S w e =
      (∑ p : S × LieIdx N, inner ℝ (lieBasis N p.2) (w p.1) • atLink p.1.1 (lieBasis N p.2)) e := by
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  unfold extendZero
  by_cases he : e ∈ S
  · rw [dif_pos he, Finset.sum_eq_single ⟨e, he⟩]
    · simp only [Pi.smul_apply, atLink, Pi.single_eq_same]
      exact ((lieBasis N).sum_repr' (w ⟨e, he⟩)).symm
    · intro l _ hl
      refine Finset.sum_eq_zero fun α _ => ?_
      have : e ≠ l.1 := fun h => hl (Subtype.ext h.symm)
      simp [atLink, this]
    · simp
  · rw [dif_neg he]
    symm
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun α _ => ?_
    have : e ≠ l.1 := fun h => he (h ▸ l.2)
    simp [atLink, this]

/-- **The chart is `C^n`** when the function is `C^n` along the slices. -/
theorem contDiffAt_chart {G : Field ℤ (SU N) → ℝ} {V₀ : Field ℤ (SU N)} {n : ℕ}
    (h : SmoothSlicesAt n (coarseChart G V₀) 0) (S : Finset (Link ℤ)) :
    ContDiffAt ℝ n (chart G S V₀) 0 := by
  set eq := Fintype.equivFin (S × LieIdx N)
  set K := Fintype.card (S × LieIdx N)
  set es : Fin K → Link ℤ := fun κ => (eq.symm κ).1.1
  set Xs : Fin K → Lie N := fun κ => lieBasis N (eq.symm κ).2
  set φ : (S → Lie N) →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi fun κ =>
    (innerSL ℝ (lieBasis N (eq.symm κ).2)).comp (ContinuousLinearMap.proj (eq.symm κ).1)
  have hφ : ∀ w κ, φ w κ = inner ℝ (lieBasis N (eq.symm κ).2) (w (eq.symm κ).1) := fun w κ => rfl
  have hid : chart G S V₀ = fun w => coarseChart G V₀ (0 + ∑ κ, φ w κ • atLink (es κ) (Xs κ)) := by
    funext w
    simp only [chart, coarseChart, zero_add, hφ]
    congr 2
    funext e
    rw [extendZero_apply_basis]
    exact congrFun (Equiv.sum_comp eq.symm
      (fun p : S × LieIdx N => inner ℝ (lieBasis N p.2) (w p.1) • atLink p.1.1 (lieBasis N p.2))).symm e
  have hs := h K es Xs
  have h0 : ContDiffAt ℝ n (fun t : Fin K → ℝ => coarseChart G V₀ (0 + ∑ i, t i • atLink (es i) (Xs i)))
      (φ 0) := by rw [map_zero]; exact hs
  rw [hid]
  exact h0.comp 0 φ.contDiff.contDiffAt

/-- **The derivatives of the chart at the basis vectors are `dirDeriv`.** -/
theorem iteratedFDeriv_chart_basis {G : Field ℤ (SU N) → ℝ} {V₀ : Field ℤ (SU N)} {S : Finset (Link ℤ)}
    {j : ℕ} (hg : ContDiffAt ℝ j (chart G S V₀) 0) (l : Fin j → S) (α : Fin j → LieIdx N) :
    iteratedFDeriv ℝ j (chart G S V₀) 0 (fun i => Pi.single (l i) (lieBasis N (α i))) =
      dirDeriv (coarseChart G V₀) 0 (fun i => (l i).1) (fun i => lieBasis N (α i)) := by
  set Λ : (Fin j → ℝ) →L[ℝ] (S → Lie N) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (l i) (lieBasis N (α i)) : S → Lie N)
  have hΛ : ∀ t, Λ t = ∑ i, t i • (Pi.single (l i) (lieBasis N (α i)) : S → Lie N) := fun t => by
    simp only [Λ, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hid : (fun t : Fin j → ℝ => coarseChart G V₀ (0 + ∑ i, t i • atLink (l i).1 (lieBasis N (α i)))) =
      fun t => chart G S V₀ (0 + Λ t) := by
    funext t
    simp only [chart, coarseChart, zero_add]
    congr 2
    funext e
    rw [hΛ, Finset.sum_apply]
    unfold extendZero
    by_cases he : e ∈ S
    · rw [dif_pos he, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, atLink, Pi.single_apply]
      by_cases hi : e = (l i).1
      · have : (⟨e, he⟩ : S) = l i := Subtype.ext hi
        rw [if_pos hi, if_pos this]
      · have : (⟨e, he⟩ : S) ≠ l i := fun h => hi (congrArg Subtype.val h)
        rw [if_neg hi, if_neg this]
    · rw [dif_neg he]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : e ≠ (l i).1 := fun h => he (h ▸ (l i).2)
      simp [atLink, this]
  unfold dirDeriv
  rw [hid, iteratedFDeriv_comp_affine Λ (p := 0) (x := 0) (by simpa using hg)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  congr 1
  funext i
  rw [hΛ, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- **The full mixed derivative of `g ∘ c` is that of `Δg ∘ c`.** -/
theorem iteratedFDeriv_Delta_comp {S : Finset (Link ℤ)} {g : (S → Lie N) → ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ n g 0) {c : (Fin n → ℝ) → (S → Lie N)} (hc : ContDiff ℝ n c) (hc0 : c 0 = 0)
    (fs : Fin n → Link ℤ) (hS : ∀ l : S, ∃ i, fs i = l.1)
    (hdep : ∀ i t, ∀ l : S, l.1 ≠ fs i → c (offL i t) l = c t l) :
    iteratedFDeriv ℝ n (fun t => Delta S g (c t)) 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℝ n (fun t => g (c t)) 0 (fun i => Pi.single i 1) := by
  have hgU : ∀ U : Finset (Link ℤ), ContDiffAt ℝ n (fun t => g (killS S U (c t))) 0 := fun U => by
    have h1 : ContDiffAt ℝ n (fun w => g (killS S U w)) (c 0) := by rw [hc0]; exact contDiffAt_kill hg U
    exact h1.comp 0 hc.contDiffAt
  have hsum : iteratedFDeriv ℝ n (fun t => Delta S g (c t)) 0 =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card • iteratedFDeriv ℝ n (fun t => g (killS S U (c t))) 0 := by
    unfold Delta
    rw [iteratedFDeriv_fun_sum_apply (f := fun U t => (-1 : ℝ) ^ U.card • g (killS S U (c t)))
      fun U _ => (hgU U).const_smul _]
    exact Finset.sum_congr rfl fun U _ => iteratedFDeriv_const_smul_apply' (hgU U)
  rw [hsum, sum_apply, Finset.sum_eq_single (∅ : Finset (Link ℤ))]
  · simp only [Finset.card_empty, pow_zero, one_smul, killS_empty]
  · intro U hU hne
    rw [smul_apply]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hxS : x ∈ S := Finset.mem_powerset.1 hU hx
    obtain ⟨i, hi⟩ := hS ⟨x, hxS⟩
    set F := fun t => g (killS S U (c t))
    have hF : F = fun t => F (0 + offL i t) := by
      funext t
      simp only [F, zero_add]
      congr 1
      funext l
      rw [killS_apply, killS_apply]
      by_cases hl : l.1 ∈ U
      · rw [if_pos hl, if_pos hl]
      · rw [if_neg hl, if_neg hl]
        exact (hdep i t l fun h => hl (h ▸ hi ▸ hx)).symm
    have hF0 : ContDiffAt ℝ n F (0 + offL i 0) := by simpa using hgU U
    rw [hF, iteratedFDeriv_comp_affine (offL i) hF0]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine smul_eq_zero_of_right _ ((iteratedFDeriv ℝ n F (0 + offL i 0)).map_coord_zero i ?_)
    funext j
    rw [killL_apply]
    by_cases h : j = i
    · simp [h]
    · simp [h]
  · intro h; exact absurd (Finset.empty_mem_powerset S) h

/-- The variables of `cmap` at the link `l` are those of the directions at `l`. -/
theorem cmap_killL {L : Mat N → Lie N} {S : Finset (Link ℤ)} {B₀ : Field ℤ (Lie N)} {n : ℕ}
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (i : Fin n) (t : Fin n → ℝ) (l : S) (hl : l.1 ≠ fs i) :
    cmap L S B₀ fs Ys (offL i t) l = cmap L S B₀ fs Ys t l := by
  have h : bvecL fs Ys l.1 (offL i t) = bvecL fs Ys l.1 t := by
    rw [bvecL_apply, bvecL_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, killL_apply]
    by_cases hj : j = i
    · subst hj; simp [atLink, hl]
    · rw [if_neg hj]
  simp only [cmap, Pl_apply, h]

/-- A bound for `D^i` of `t ↦ M(c₀ + P t)`. -/
theorem norm_iteratedFDeriv_affine_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F → Lie N} {i : ℕ} (hM : ContDiff ℝ i M) (c₀ : F)
    (P : E →L[ℝ] F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun t => M (c₀ + P t)) x‖ ≤ ‖iteratedFDeriv ℝ i M (c₀ + P x)‖ * ‖P‖ ^ i := by
  have h1 : (fun t => M (c₀ + P t)) = (fun z => M (c₀ + z)) ∘ P := rfl
  have hc : ContDiff ℝ i (fun z => M (c₀ + z)) := hM.comp (contDiff_const.add contDiff_id)
  rw [h1, P.iteratedFDeriv_comp_right hc x le_rfl, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The derivatives of `cmap` at `0`.** -/
theorem norm_iteratedFDeriv_cmap_le {L : Mat N → Lie N} {k : ℕ} (hLc : ContDiff ℝ k L)
    {S : Finset (Link ℤ)} {B₀ : Field ℤ (Lie N)} {n : ℕ} (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N)
    (hY : ∀ i, ‖Ys i‖ ≤ 1) {ρ Mk : ℝ} (hB₀ : ∀ l ∈ S, ‖B₀ l‖ ≤ ρ)
    {i : ℕ} (hik : i ≤ k)
    (hM : ∀ p ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) ρ, ‖iteratedFDeriv ℝ i (fun p => L (m3 N p)) p‖ ≤ Mk) :
    ‖iteratedFDeriv ℝ i (cmap L S B₀ fs Ys) 0‖ ≤ S.card * (Mk * n ^ i) := by
  have hM3 : ContDiff ℝ i (fun p => L (m3 N p)) := (hLc.comp contDiff_m3).of_le (by exact_mod_cast hik)
  have hcm : cmap L S B₀ fs Ys = fun t => ∑ l : S, injL S l (L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t))) := by
    funext t
    rw [sum_injL]
    rfl
  have hcd : ∀ l : S, ContDiff ℝ i (fun t => injL S l (L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t)))) :=
    fun l => (injL S l).contDiff.comp (hM3.comp (contDiff_const.add (Pl fs Ys l.1).contDiff))
  rw [hcm, iteratedFDeriv_fun_sum_apply fun l _ => (hcd l).contDiffAt]
  have hterm : ∀ l : S, ‖iteratedFDeriv ℝ i
      (fun t => injL S l (L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t)))) 0‖ ≤ Mk * n ^ i := by
    intro l
    have h1 := (injL S l).norm_iteratedFDeriv_comp_left
      (f := fun t => L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t))) (x := 0)
      ((hM3.comp (contDiff_const.add (Pl fs Ys l.1).contDiff)).contDiffAt) (n := i) le_rfl
    have h2 := norm_iteratedFDeriv_affine_le hM3 (B₀ l.1, B₀ l.1, (0 : Lie N)) (Pl fs Ys l.1) 0
    have h3 : (B₀ l.1, B₀ l.1, (0 : Lie N)) + Pl fs Ys l.1 0 ∈
        Metric.closedBall (0 : Lie N × Lie N × Lie N) ρ := by
      rw [map_zero, add_zero, Metric.mem_closedBall, dist_zero_right]
      simp only [Prod.norm_def, norm_zero]
      have hb := hB₀ l.1 l.2
      exact max_le hb (max_le hb ((norm_nonneg _).trans hb))
    have h4 := hM _ h3
    have hP : ‖Pl fs Ys l.1‖ ^ i ≤ (n : ℝ) ^ i :=
      pow_le_pow_left₀ (norm_nonneg (Pl fs Ys l.1)) (norm_Pl_le fs Ys hY l.1) i
    have hMk : 0 ≤ Mk := (norm_nonneg _).trans h4
    calc _ ≤ ‖injL (N := N) S l‖ * ‖iteratedFDeriv ℝ i
          (fun t => L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t))) 0‖ := h1
      _ ≤ 1 * (Mk * n ^ i) := by
          gcongr
          · exact norm_injL_le S l
          · exact h2.trans (mul_le_mul h4 hP (by positivity) hMk)
      _ = Mk * n ^ i := one_mul _
  calc _ ≤ ∑ l : S, ‖iteratedFDeriv ℝ i
        (fun t => injL S l (L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl fs Ys l.1 t)))) 0‖ := norm_sum_le _ _
    _ ≤ ∑ _l : S, Mk * n ^ i := Finset.sum_le_sum fun l _ => hterm l
    _ = S.card * (Mk * n ^ i) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end YMFlow.M2.Proofs.FixedField.S2
