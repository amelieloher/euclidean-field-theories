module

public import YMFlow.M2.Proofs.FixedField.S4.Comb
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Lib.Misc.Misc12

/-!
# l.fixedfield, helper: functions of finitely many links on `ℤ⁴`

For `F` depending only on the links of a finite `S`, with `Γ = Gc F S 1` (CF2) smooth at `0`:
`F(exp(X) exp(Y)) = Γ(X|_S, Y|_S)` (`F_eq_Gc`), the jets of `F` are its derivative forms (`jetF_eq_derivForm`),
`GLf F L₀` is smooth for every `L₀` (`contDiffAt_GLf`), and `Λ(derivForm F S)(L0Z g g' fs, tdirsZ …)` vanishes
when some `fs_i` is not in `S` (`lam_vanish`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (expSU_zero')
open YMFlow.Lib.Taylor (Gc iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ}

theorem restr_sum (S : Finset (Link ℤ)) {m : ℕ} (σ : Fin m → ℝ) (x : Fin m → Field ℤ (Lie N)) :
    Lib.Misc.rT S (∑ k, σ k • x k) = ∑ k, σ k • Lib.Misc.rT S (x k) := by
  funext l
  simp [Lib.Misc.rT, Finset.sum_apply]

theorem restr_zero (S : Finset (Link ℤ)) : Lib.Misc.rT S (0 : Field ℤ (Lie N)) = 0 := rfl

theorem F_eq_Gc {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} (hd : DependsOn F (S : Set (Link ℤ)))
    (X Y : Field ℤ (Lie N)) : F (expMul X (expMul Y 1)) = Gc F S 1 (Lib.Misc.rT S X, Lib.Misc.rT S Y) := by
  unfold Gc
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [expMul, extendZero, dif_pos hl', Lib.Misc.rT]

theorem expMul_zero_one : expMul (0 : Field ℤ (Lie N)) 1 = 1 := by
  funext e
  simp [expMul, expSU_zero']

theorem chart_eq_Gc (F : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) :
    chart F S 1 = fun a => Gc F S 1 (0, a) := by
  funext a
  simp only [chart, Gc]
  congr 1
  funext e
  simp [expMul, extendZero, expSU_zero']

theorem contDiffAt_chart {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} {m : ℕ}
    (hG : ContDiffAt ℝ m (Gc F S 1) 0) : ContDiffAt ℝ m (chart F S 1) 0 := by
  rw [chart_eq_Gc]
  have h0 : ContDiffAt ℝ m (Gc F S 1) (ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N) 0) := by
    rw [map_zero]; exact hG
  exact h0.comp _ (ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N)).contDiff.contDiffAt

/-- **The jets of a function of the links of `S` are its derivative forms.** -/
theorem jetF_eq_derivForm {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} (hd : DependsOn F (S : Set (Link ℤ)))
    {k : ℕ} (hc : ContDiffAt ℝ k (chart F S 1) 0) (ls : Fin k → Link ℤ) (Zs : Fin k → Lie N) :
    jetF F k ls Zs = derivForm F S k ls Zs := by
  let v : Fin k → (S → Lie N) := fun i => Lib.Misc.rT S (atLink (ls i) (Zs i))
  let Lt : (Fin k → ℝ) →L[ℝ] (S → Lie N) := ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
  have hLt : ∀ t, Lt t = ∑ i, t i • v i := fun t => by
    simp only [Lt, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hfun : (fun t : Fin k → ℝ => coarseChart F 1 (0 + ∑ i, t i • atLink (ls i) (Zs i))) = chart F S 1 ∘ Lt := by
    funext t
    simp only [coarseChart, zero_add, Function.comp_apply, chart, hLt]
    apply hd
    intro l hl
    have hl' : l ∈ S := hl
    simp only [expMul, extendZero, dif_pos hl', Finset.sum_apply, Pi.smul_apply, v, Lib.Misc.rT]
  have h0 : ContDiffAt ℝ k (chart F S 1) (Lt 0) := by rw [map_zero]; exact hc
  have hs : ∀ i, Lt (Pi.single i 1) = v i := fun i => by
    rw [hLt]
    simp [Pi.single_apply]
  unfold jetF dirDeriv
  rw [hfun, iteratedFDeriv_comp_clm_at Lt h0 le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hs]
  unfold derivForm
  split_ifs with h
  · simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    unfold derivX
    congr 1
    funext i
    funext l
    change Pi.single (M := fun _ : Link ℤ => Lie N) (ls i) (Zs i) (l : Link ℤ) = Pi.single (M := fun _ : S => Lie N) (⟨ls i, h i⟩ : S) (Zs i) l
    by_cases hl : l = ⟨ls i, h i⟩
    · subst hl
      simp
    · have hl' : (l : Link ℤ) ≠ ls i := fun h' => hl (Subtype.ext h')
      simp [hl, hl']
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hvi : v i = 0 := by
      funext l
      simp only [v, Lib.Misc.rT, atLink, Pi.zero_apply]
      rw [Pi.single_apply, if_neg]
      intro hl
      exact hi (hl ▸ l.2)
    rw [ContinuousMultilinearMap.map_coord_zero _ i hvi]
    rfl

/-- `GLf F L₀` is smooth at `0`. -/
theorem contDiffAt_GLf {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} (hd : DependsOn F (S : Set (Link ℤ)))
    {m : ℕ} (hG : ContDiffAt ℝ m (Gc F S 1) 0) (L₀ : Finset (Link ℤ)) : ContDiffAt ℝ m (GLf F L₀) 0 := by
  let M : (L₀ → Lie N) →L[ℝ] (S → Lie N) × (S → Lie N) :=
    (ContinuousLinearMap.pi fun l : S =>
      if h : (l : Link ℤ) ∈ L₀ then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L₀ => Lie N) ⟨l, h⟩
      else 0).prod 0
  have hfun : GLf F L₀ = Gc F S 1 ∘ M := by
    funext C
    simp only [GLf, Function.comp_apply]
    have h1 : F (expMul (extendZero L₀ C) 1) = F (expMul (extendZero L₀ C) (expMul 0 1)) := by
      rw [expMul_zero_one]
    rw [h1, F_eq_Gc hd]
    congr 1
    refine Prod.ext ?_ ?_
    · funext l
      simp only [Lib.Misc.rT, extendZero, M, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
      split_ifs <;> rfl
    · rfl
  rw [hfun]
  have h0 : ContDiffAt ℝ m (Gc F S 1) (M 0) := by rw [map_zero]; exact hG
  exact h0.comp _ M.contDiff.contDiffAt

theorem tdirsZ_supp {n : ℕ} (g g' : Link ℤ) (u u' : Lie N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    ∀ k l, l ∉ L0Z g g' fs → (tdirsZ g g' u u' fs Ys k).1 l = 0 ∧ (tdirsZ g g' u u' fs Ys k).2 l = 0 := by
  intro k l hl
  simp only [L0Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hl
  obtain ⟨hg, hg', hf⟩ := hl
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun i => ?_) k) k
  · simp [tdirsZ, atLink, hg']
  · simp [tdirsZ, atLink, hg]
  · simp [tdirsZ, atLink, Ne.symm (hf i)]

/-- **`Λ` vanishes when a `t`-direction sits outside `S`.** -/
theorem lam_vanish {n : ℕ} {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} (g g' : Link ℤ) (u u' : Lie N)
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) {i : Fin n} (hi : fs i ∉ S) :
    Lam (fun k ls Zs => derivForm F S k ls Zs) (L0Z g g' fs) (tdirsZ g g' u u' fs Ys) = 0 := by
  unfold Lam
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun ls _ => ?_
  by_cases hl : (ls (c.index (Fin.castSucc (Fin.castSucc i))) : Link ℤ) = fs i
  · have h : ¬ ∀ j, (ls j : Link ℤ) ∈ S := fun h => hi (hl ▸ h _)
    simp only [derivForm, dif_neg h]
    rfl
  · have hw : wv (tdirsZ g g' u u' fs Ys) c (c.index (Fin.castSucc (Fin.castSucc i)))
        (ls (c.index (Fin.castSucc (Fin.castSucc i)))) = 0 := by
      unfold wv
      refine ContinuousMultilinearMap.map_coord_zero _ (c.invEmbedding (Fin.castSucc (Fin.castSucc i))) ?_
      rw [c.emb_invEmbedding]
      simp [tdirsZ, atLink, hl]
    exact ContinuousMultilinearMap.map_coord_zero _ _ hw

end YMFlow.M2.Proofs.FixedField.S4
