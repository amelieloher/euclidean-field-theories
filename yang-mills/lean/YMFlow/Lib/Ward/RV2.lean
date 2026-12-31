module

public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Ward.Ward11
public import YMFlow.Lib.Ward.PH1

/-!
# YMFlow.Lib.Ward.RV2

Library subject `Ward`: a criterion for `IsVertex` (Appendix B, the definition before Lemma B.6).

`VOk X dS V`: the family `V i` of coefficients (in `ℝ[t]/(t³)`) of configurations of `m` slots with the sites `dS` is covariant under the
magnetic translations (`cv`), invariant under `exp(x ad_X)` acting on all the slots (`rot`), and decays exponentially in the distances from
the site of any one slot, uniformly in `i` (`dec`). `VOk.isVertex`: then `V` is a vertex. The class is stable under permutations of the
slots and sums.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.SUChart (Ex Ex_add Ex_zero Ex_transpose Upsilon_eq_Ex)
variable {N : ℕ}

/-! ## Products of matrices acting on functions of the colours -/

/-- The product of the matrices `M_r` acting on a function of `m` colour indices. -/
def cAct {m : ℕ} (M : Fin m → LieEnd N) (f : (Fin m → LieIdx N) → ℝ) (α : Fin m → LieIdx N) : ℝ :=
  ∑ β, (∏ r, M r (α r) (β r)) * f β

theorem cAct_cAct {m : ℕ} (M M' : Fin m → LieEnd N) (f : (Fin m → LieIdx N) → ℝ) :
    cAct M (cAct M' f) = cAct (fun r => M r * M' r) f := by
  funext α
  unfold cAct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (LieIdx N))) fun r b => M r (α r) b * M' r b (γ r)
  rw [Fintype.piFinset_univ] at h
  simp only [Matrix.mul_apply, h, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]

/-- A common rotation, written with the transposed matrix. -/
theorem cAct_rot {m : ℕ} (X : Lie N) (x : ℝ) (f : (Fin m → LieIdx N) → ℝ) (α : Fin m → LieIdx N) :
    cAct (fun _ => Ex X (-x)) f α = ∑ β, (∏ r, Ex X x (β r) (α r)) * f β := by
  unfold cAct
  simp only [← Ex_transpose, Matrix.transpose_apply]

/-! ## The polynomial of an element of `ℝ[t]/(t³)` -/

/-- The polynomial `a₀ + a₁t + a₂t²`. -/
def polT (a : T3) (t : ℝ) : ℝ := ∑ j : Fin 3, t ^ (j : ℕ) * a j

theorem contDiff_polT (a : T3) {n : WithTop ℕ∞} : ContDiff ℝ n (polT a) := by
  unfold polT; fun_prop

theorem tT_polT (a : T3) : tT (polT a) = a := by
  refine T3.ext fun n => ?_
  have e : polT a = fun t => ∑ j : Fin 3, t ^ (j : ℕ) * a j := rfl
  rw [e, tT_sum _ (fun (j : Fin 3) (t : ℝ) => t ^ (j : ℕ) * a j) fun j => by fun_prop, T3.finset_sum_apply]
  simp only [tT_pow_mul]
  rw [Finset.sum_eq_single n (fun j _ hj => if_neg fun q => hj (Fin.ext q).symm) (by simp), if_pos rfl]

/-- A finite sum of products depends only on the `2`-jets of the second factors. -/
theorem tT_sum_congr {ι : Type*} (s : Finset ι) {M f g : ι → ℝ → ℝ} (hM : ∀ i, ContDiffAt ℝ 2 (M i) 0)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) (hg : ∀ i, ContDiffAt ℝ 2 (g i) 0) (h : ∀ i, tT (f i) = tT (g i)) :
    tT (fun t => ∑ i ∈ s, M i t * f i t) = tT fun t => ∑ i ∈ s, M i t * g i t := by
  rw [tT_sum s (fun i t => M i t * f i t) fun i => (hM i).mul (hf i), tT_sum s (fun i t => M i t * g i t) fun i => (hM i).mul (hg i)]
  exact Finset.sum_congr rfl fun i _ => by rw [tT_mul (hM i) (hf i), tT_mul (hM i) (hg i), h i]

theorem tT_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    tT (fun t => ∏ i ∈ s, f i t) = ∏ i ∈ s, tT (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, tT_const, one_smul]
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    rw [tT_mul (hf j).contDiffAt (contDiff_prod fun i _ => hf i).contDiffAt, ih]

theorem n3_prod_le {ι : Type*} (s : Finset ι) (f : ι → T3) {B : ℝ} (hB : ∀ i ∈ s, n3 (f i) ≤ B) :
    n3 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n3]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
    have h1 := hB j (Finset.mem_insert_self _ _)
    exact (n3_mul_le _ _).trans (mul_le_mul h1 (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)) (n3_nonneg _)
      ((n3_nonneg _).trans h1))

/-! ## Values in transport frames -/

section Frames

variable {m : ℕ} (X : Lie N)

theorem polT_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → T3) (t : ℝ) :
    polT (∑ i ∈ s, c i • a i) t = ∑ i ∈ s, c i * polT (a i) t := by
  unfold polT
  simp only [T3.finset_sum_apply, T3.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The value at `t` in transport frames, from the point `x₀` to the positions `p_r` of the slots, of the polynomials of the
coefficients `P`. -/
def frV (x₀ : Dir → ℝ) (p : Fin m → Dir → ℝ) (P : (Fin m → LieIdx N) → T3) (α : Fin m → LieIdx N) (t : ℝ) : ℝ :=
  cAct (fun r => Upsilon X t x₀ (p r)) (fun β => polT (P β) t) α

theorem contDiff_frV (x₀ : Dir → ℝ) (p : Fin m → Dir → ℝ) (P : (Fin m → LieIdx N) → T3) (α : Fin m → LieIdx N)
    {n : WithTop ℕ∞} : ContDiff ℝ n (frV X x₀ p P α) := by
  unfold frV cAct
  exact ContDiff.sum fun β _ => (contDiff_prod fun r _ => contDiff_Ups X _ _ _ _).mul (contDiff_polT _)

variable {X}

/-- The frames commute with `exp(x ad_X)`. -/
theorem frV_rot {P : (Fin m → LieIdx N) → T3}
    (hP : ∀ (x : ℝ) α, ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) • P β = P α) (x₀ : Dir → ℝ) (p : Fin m → Dir → ℝ)
    (x t : ℝ) (α : Fin m → LieIdx N) : ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) * frV X x₀ p P β t = frV X x₀ p P α t := by
  rw [← cAct_rot X x (fun β => frV X x₀ p P β t)]
  show cAct _ (cAct _ _) α = cAct _ _ α
  have e : (fun r : Fin m => Ex X (-x) * Upsilon X t x₀ (p r)) = fun r => Upsilon X t x₀ (p r) * Ex X (-x) := by
    funext r
    rw [Upsilon_eq_Ex, ← Ex_add, ← Ex_add, add_comm]
  rw [cAct_cAct, e, ← cAct_cAct]
  congr 1
  funext β
  rw [cAct_rot, ← polT_sum, hP]

/-- **Invariance under translations** of the value in frames, for coefficients covariant under the magnetic translations. -/
theorem tT_frV_shift {P P' : (Fin m → LieIdx N) → T3}
    (hP : ∀ (x : ℝ) α, ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) • P β = P α) (u : Pt ℤ) (x₀ : Dir → ℝ)
    (p : Fin m → Dir → ℝ)
    (hP' : ∀ α, P' α = ∑ β : Fin m → LieIdx N, (∏ r, tT fun t => phT X t u (p r) (β r) (α r)) * P β) (α : Fin m → LieIdx N) :
    tT (frV X (x₀ + ptR u) (fun r => p r + ptR u) P' α) = tT (frV X x₀ p P α) := by
  set Q : (Fin m → LieIdx N) → ℝ → ℝ := fun β t =>
    cAct (fun r => Ex X (-(t * ((u 0 : ℝ) * p r 1)))) (fun γ => polT (P γ) t) β with hQ
  have eQ : ∀ β, Q β = fun t => ∑ γ : Fin m → LieIdx N, (∏ r, phT X t u (p r) (γ r) (β r)) * polT (P γ) t := fun β => by
    funext t
    simp only [hQ, cAct, ← Ex_transpose, Matrix.transpose_apply]
    rfl
  have sph : ∀ β γ : Fin m → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, phT X t u (p r) (γ r) (β r) := fun β γ =>
    contDiff_prod fun r _ => contDiff_phT X u _ _ _
  have sQ : ∀ β, ContDiffAt ℝ 2 (Q β) 0 := fun β => by
    rw [eQ]
    exact (ContDiff.sum fun γ _ => (sph β γ).mul (contDiff_polT _)).contDiffAt
  have tQ : ∀ β, tT (polT (P' β)) = tT (Q β) := fun β => by
    rw [tT_polT, hP', eQ, tT_sum _ (fun (γ : Fin m → LieIdx N) t => (∏ r, phT X t u (p r) (γ r) (β r)) * polT (P γ) t)
      fun γ => ((sph β γ).mul (contDiff_polT _)).contDiffAt]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [tT_mul (sph β γ).contDiffAt (contDiff_polT _).contDiffAt, tT_polT, tT_prod _ fun r => contDiff_phT X u _ _ _]
  have sU : ∀ β : Fin m → LieIdx N, ContDiffAt ℝ 2 (fun t => ∏ r, Upsilon X t (x₀ + ptR u) (p r + ptR u) (α r) (β r)) 0 :=
    fun β => (contDiff_prod fun r _ => contDiff_Ups X _ _ _ _).contDiffAt
  refine (tT_sum_congr Finset.univ sU (fun β => (contDiff_polT (P' β)).contDiffAt) sQ tQ).trans (congrArg tT (funext fun t => ?_))
  show cAct _ (cAct _ _) α = _
  have e : (fun r : Fin m => Upsilon X t (x₀ + ptR u) (p r + ptR u) * Ex X (-(t * ((u 0 : ℝ) * p r 1)))) =
      fun r => Ex X (-(t * ((u 0 : ℝ) * x₀ 1))) * Upsilon X t x₀ (p r) := by
    funext r
    rw [Upsilon_eq_Ex, Upsilon_eq_Ex, ← Ex_add, ← Ex_add]
    congr 1
    simp only [Pi.add_apply, show ptR u 0 = (u 0 : ℝ) from rfl]
    ring
  rw [cAct_cAct, e, ← cAct_cAct, cAct_rot]
  exact frV_rot hP x₀ p _ t α

/-- The infinitesimal form of the invariance under `exp(x ad_X)`. -/
theorem ad_of_rot {g : (Fin m → LieIdx N) → ℝ}
    (hg : ∀ (x : ℝ) α, ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) * g β = g α) (α : Fin m → LieIdx N) :
    ∑ r, ∑ γ, adMat X γ (α r) * g (Function.update α r γ) = 0 := by
  classical
  have hE : ∀ a b, HasDerivAt (fun x => Ex X x a b) (adMat X a b) 0 := fun a b => by
    have e : (fun x => Ex X x a b) = fun x => YMFlow.Lib.SUChart.ex (adMat X) (1 * x) a b := by
      funext x; rw [one_mul]; rfl
    have h1 : taylorCoeff 1 (fun x => Ex X x a b) = adMat X a b := by
      rw [e, YMFlow.Lib.Taylor.taylorCoeff_ex_entry]; simp
    have h2 : DifferentiableAt ℝ (fun x => Ex X x a b) 0 := by
      rw [e]
      exact (YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) 1 a b (n := 1)).differentiable (by simp) 0
    rw [← h1]
    simpa [taylorCoeff, iteratedDeriv_one] using h2.hasDerivAt
  have h1 : HasDerivAt (fun x => ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) * g β)
      (∑ β : Fin m → LieIdx N, (∑ r, (∏ r' ∈ Finset.univ.erase r, Ex X 0 (β r') (α r')) • adMat X (β r) (α r)) * g β) 0 :=
    HasDerivAt.fun_sum fun β _ => (HasDerivAt.fun_finsetProd fun r _ => hE (β r) (α r)).mul_const _
  have h2 : HasDerivAt (fun x => ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) * g β) 0 0 := by
    simp only [hg]; exact hasDerivAt_const _ _
  rw [← h1.unique h2]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → LieIdx N)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_of_injOn (fun γ => Function.update α r γ) (fun a _ b _ hab => ?_) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun β _ hβ => ?_) fun γ _ => ?_
  · have := congrFun hab r
    simpa using this
  · have : ∃ r', r' ≠ r ∧ β r' ≠ α r' := by
      by_contra q
      push Not at q
      refine hβ ⟨β r, by simp, funext fun r' => ?_⟩
      by_cases e : r' = r
      · subst e; simp
      · show Function.update α r (β r) r' = β r'
        rw [Function.update_of_ne e, q r' e]
    obtain ⟨r', h1, h2⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h1, Finset.mem_univ r'⟩) (by rw [Ex_zero, Matrix.one_apply_ne h2]), zero_smul, zero_mul]
  · rw [Finset.prod_eq_one fun r' hr' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr'), Ex_zero, Matrix.one_apply_eq], one_smul, Function.update_self]

end Frames

/-! ## The criterion -/

/-- **The properties of the coefficients of a vertex**: covariance under the magnetic translations, invariance under `exp(x ad_X)`,
exponential decay in the distances from the site of any slot, uniform in the index `i` of the family. -/
structure VOk {ι : Type*} {S : Type} (X : Lie N) (dS : SiteData S) {m : ℕ} (V : ι → (Fin m → S × LieIdx N) → T3) : Prop where
  cv : ∀ i (u : Pt ℤ) (s : Fin m → S) (α : Fin m → LieIdx N), V i (fun r => (dS.shift u (s r), α r)) =
    ∑ β : Fin m → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) * V i fun r => (s r, β r)
  rot : ∀ i (x : ℝ) (s : Fin m → S) (α : Fin m → LieIdx N),
    ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) • V i (fun r => (s r, β r)) = V i fun r => (s r, α r)
  dec : ∃ c : ℝ, 0 < c ∧ ∀ (r₀ : Fin m) (s₀ : S), ∃ C : ℝ, ∀ i (s : Fin m → S) (α : Fin m → LieIdx N), s r₀ = s₀ → ∀ r,
    n3 (V i fun r => (s r, α r)) ≤ C * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos s₀)))

namespace VOk

variable {ι κ : Type*} {S : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : ι → (Fin m → S × LieIdx N) → T3}

/-- A permutation of the slots. -/
theorem perm (h : VOk X dS V) (σ : Equiv.Perm (Fin m)) : VOk X dS fun i cfg => V i fun r => cfg (σ r) where
  cv i u s α := by
    rw [h.cv i u (fun r => s (σ r)) fun r => α (σ r), ← (Equiv.arrowCongr σ.symm (Equiv.refl (LieIdx N))).sum_comp]
    refine Finset.sum_congr rfl fun β _ => congrArg₂ (· * ·) ?_ rfl
    exact Equiv.prod_comp σ fun r => tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)
  rot i x s α := by
    refine Eq.trans ?_ (h.rot i x (fun r => s (σ r)) fun r => α (σ r))
    refine Eq.trans ?_ ((Equiv.arrowCongr σ.symm (Equiv.refl (LieIdx N))).sum_comp fun β : Fin m → LieIdx N =>
      (∏ r, Ex X x (β r) (α (σ r))) • V i fun r => (s (σ r), β r))
    refine Finset.sum_congr rfl fun β _ => congrArg₂ (· • ·) ?_ rfl
    exact (Equiv.prod_comp σ fun r => Ex X x (β r) (α r)).symm
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    refine ⟨c, hc, fun r₀ s₀ => ?_⟩
    obtain ⟨C, hC⟩ := hd (σ.symm r₀) s₀
    refine ⟨C, fun i s α hs r => ?_⟩
    have := hC i (fun r => s (σ r)) (fun r => α (σ r)) (by simpa using hs) (σ.symm r)
    simpa using this

/-- A family reindexed (in particular a constant family). -/
theorem reindex (h : VOk X dS V) (g : κ → ι) : VOk X dS fun k => V (g k) where
  cv k := h.cv (g k)
  rot k := h.rot (g k)
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    exact ⟨c, hc, fun r₀ s₀ => (hd r₀ s₀).imp fun C hC k => hC (g k)⟩

theorem add {V' : ι → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (h' : VOk X dS V') :
    VOk X dS fun i cfg => V i cfg + V' i cfg where
  cv i u s α := by
    rw [h.cv, h'.cv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by rw [mul_add]
  rot i x s α := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [h.rot, h'.rot]
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    obtain ⟨c', hc', hd'⟩ := h'.dec
    refine ⟨min c c', lt_min hc hc', fun r₀ s₀ => ?_⟩
    obtain ⟨C, hC⟩ := hd r₀ s₀
    obtain ⟨C', hC'⟩ := hd' r₀ s₀
    refine ⟨|C| + |C'|, fun i s α hs r => (n3_add_le _ _).trans ?_⟩
    have hx := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos (s r) - dS.pos s₀)
    rw [add_mul]
    refine add_le_add ((hC i s α hs r).trans ?_) ((hC' i s α hs r).trans ?_)
    · exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)))
        (Real.exp_pos _).le (abs_nonneg _)
    · exact mul_le_mul (le_abs_self C') (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)))
        (Real.exp_pos _).le (abs_nonneg _)

end VOk

/-! ## The sites of the joint space -/

section Sites

variable {b : ℕ}

theorem sok_jointLink (hb : 0 < b) : SOk (jointLinkSites b) where
  neg u s := by
    have e : coarseZ b (-u) = -coarseZ b u := by funext i; simp [coarseZ]
    cases s <;> simp [jointLinkSites, fineLinkSites, linkSites, e]
  pos u s := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    cases s with
    | inl e =>
      show (b : ℝ)⁻¹ • midpt (e.1 + coarseZ b u, e.2) = (b : ℝ)⁻¹ • midpt e + ptR u
      rw [YMFlow.Lib.Misc.midpt_shift, smul_add, YMFlow.Lib.Misc.ptR_coarseZ, smul_smul, inv_mul_cancel₀ hb', one_smul]
    | inr e => exact YMFlow.Lib.Misc.midpt_shift e u

theorem sok_finePts (hb : 0 < b) : SOk (finePtSites b) where
  neg u s := by
    have e : coarseZ b (-u) = -coarseZ b u := by funext i; simp [coarseZ]
    simp [finePtSites, e]
  pos u s := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    show (b : ℝ)⁻¹ • ptR (s + coarseZ b u) = (b : ℝ)⁻¹ • ptR s + ptR u
    rw [YMFlow.Lib.Misc.ptR_add, smul_add, YMFlow.Lib.Misc.ptR_coarseZ, smul_smul, inv_mul_cancel₀ hb', one_smul]

theorem sok_jointSite (hb : 0 < b) : SOk (jointSiteSites b) where
  neg u s := by
    cases s with
    | inl e => exact congrArg Sum.inl ((sok_jointLink hb).neg u e)
    | inr x => exact congrArg Sum.inr ((sok_finePts hb).neg u x)
  pos u s := by
    cases s with
    | inl e => exact (sok_jointLink hb).pos u e
    | inr x => exact (sok_finePts hb).pos u x

theorem ediv_coarse (hb : 0 < b) (x u : Pt ℤ) : (fun k => (x + coarseZ b u) k / (b : ℤ)) = (fun k => x k / (b : ℤ)) + u := by
  funext k
  simp only [coarseZ, Pi.add_apply]
  rw [mul_comm]
  exact Int.add_mul_ediv_right _ _ (by exact_mod_cast hb.ne')

/-- The cell point commutes with the coarse translations. -/
theorem sCellPt_tr (hb : 0 < b) (u : Pt ℤ) (s : JSite) : sCellPt b ((jointSiteSites b).shift u s) = sCellPt b s + u := by
  rcases s with (e | e) | x
  · exact ediv_coarse hb e.1 u
  · rfl
  · exact ediv_coarse hb x u

/-- Finitely many joint sites have the cell point `0`. -/
theorem finite_cell (hb : 0 < b) : {s : JSite | sCellPt b s = 0}.Finite := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 : {x : Pt ℤ | (fun k => x k / (b : ℤ)) = 0}.Finite := by
    refine (Set.Finite.pi fun _ : Dir => Set.finite_Icc (0 : ℤ) b).subset fun x hx k _ => ?_
    have h := congrFun (show (fun k => x k / (b : ℤ)) = 0 from hx) k
    simp only [Pi.zero_apply] at h
    have h2 := Int.emod_add_mul_ediv (x k) b
    rw [h, mul_zero, add_zero] at h2
    exact ⟨h2 ▸ Int.emod_nonneg _ hb'.ne', h2 ▸ (Int.emod_lt_of_pos _ hb').le⟩
  refine (((h1.prod (Set.finite_univ (α := Dir))).image Sum.inl).image Sum.inl |>.union
    ((((Set.finite_singleton (0 : Pt ℤ)).prod (Set.finite_univ (α := Dir))).image Sum.inr).image Sum.inl) |>.union
      (h1.image Sum.inr)).subset ?_
  rintro ((e | e) | x) hs
  · exact .inl (.inl ⟨_, ⟨e, ⟨hs, trivial⟩, rfl⟩, rfl⟩)
  · exact .inl (.inr ⟨_, ⟨e, ⟨hs, trivial⟩, rfl⟩, rfl⟩)
  · exact .inr ⟨x, hs, rfl⟩

theorem shiftCfg_inv (hb : 0 < b) {m : ℕ} (u : Pt ℤ) (cfg : Fin m → JSlot N) : shiftCfg b u (shiftCfg b (-u) cfg) = cfg := by
  funext r
  have := (sok_jointSite hb).neg (-u) (cfg r).1
  rw [neg_neg] at this
  exact Prod.ext this rfl

theorem cfgDist_tr (hb : 0 < b) {k : ℕ} (u : Pt ℤ) (cfg : Fin (k + 1) → JSlot N) : cfgDist b (shiftCfg b u cfg) = cfgDist b cfg := by
  unfold cfgDist shiftCfg
  simp only [(sok_jointSite hb).pos, sCellPt_tr hb, YMFlow.Lib.Misc.ptR_add, add_sub_add_right_eq_sub]

end Sites

/-! ## The bound in transport frames -/

/-- The coefficients of the transport from the origin. -/
theorem n3_Ups_zero_le (X : Lie N) {δ : ℝ} (hδ : 0 < δ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : Dir → ℝ) α β,
    n3 (tT fun t => Upsilon X t 0 p α β) ≤ A * Real.exp (δ * enorm4 p) := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  obtain ⟨K, hK0, hK⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hδ 4
  refine ⟨1 + 3 * YMFlow.Lib.Taylor.cA (adMat X) * K, by
    have : 0 ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * K := by positivity
    linarith, fun p α β => ?_⟩
  have hp := YMFlow.Lib.Misc.enorm4_nonneg p
  have hk : |YMFlow.Lib.Misc.kU 0 p| ≤ enorm4 p ^ 2 := by
    have e : YMFlow.Lib.Misc.kU 0 p = 1 / 2 * (p 0 * p 1) := by simp [YMFlow.Lib.Misc.kU]; ring
    rw [e, abs_mul, abs_mul]
    have h0 := YMFlow.Lib.Misc.abs_le_enorm4 p 0
    have h1 := YMFlow.Lib.Misc.abs_le_enorm4 p 1
    have := mul_le_mul h0 h1 (abs_nonneg _) hp
    have h2 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [h2]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  have e : (fun t => Upsilon X t 0 p α β) = fun t => YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Misc.kU 0 p * t) α β :=
    funext fun t => by rw [YMFlow.Lib.SUChart.Upsilon_eq]
  rw [e]
  refine (n3_tT_ex _ _ _ _).trans ?_
  have h3 : (1 + |YMFlow.Lib.Misc.kU 0 p|) ^ 2 ≤ (1 + enorm4 p) ^ 4 := by
    calc (1 + |YMFlow.Lib.Misc.kU 0 p|) ^ 2 ≤ ((1 + enorm4 p) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      _ = (1 + enorm4 p) ^ 4 := by ring
  have h4 := h3.trans (hK _ hp)
  have hE := Real.exp_pos (δ * enorm4 p)
  calc 3 * (1 + |YMFlow.Lib.Misc.kU 0 p|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
      ≤ 3 * (K * Real.exp (δ * enorm4 p)) * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
    _ = 3 * YMFlow.Lib.Taylor.cA (adMat X) * K * Real.exp (δ * enorm4 p) := by ring
    _ ≤ _ := by gcongr; linarith

/-! ## The criterion for `IsVertex` -/

section Main

variable {b : ℕ} {X : Lie N} {k : ℕ}

theorem vertexFrame_eq (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (cfg : Fin (k + 3) → JSlot N) :
    vertexFrame b X V cfg = frV X (ptR (sCellPt b (cfg 0).1)) (fun r => (jointSiteSites b).pos (cfg r).1)
      (fun β => T3.mk (V fun r => ((cfg r).1, β r))) fun r => (cfg r).2 := rfl

variable {ι : Type*} {V : ι → (Fin (k + 3) → JSlot N) → Fin 3 → ℝ}

/-- Clause (a) of `IsVertex`, all the coefficients. -/
theorem VOk.frame_shift (h : VOk X (jointSiteSites b) fun i cfg => T3.mk (V i cfg)) (hb : 0 < b) (i : ι) (u : Pt ℤ)
    (cfg : Fin (k + 3) → JSlot N) : tT (vertexFrame b X (V i) (shiftCfg b u cfg)) = tT (vertexFrame b X (V i) cfg) := by
  rw [vertexFrame_eq, vertexFrame_eq]
  have e1 : ptR (sCellPt b (shiftCfg b u cfg 0).1) = ptR (sCellPt b (cfg 0).1) + ptR u := by
    rw [← YMFlow.Lib.Misc.ptR_add, ← sCellPt_tr hb]; rfl
  have e2 : (fun r => (jointSiteSites b).pos (shiftCfg b u cfg r).1) = fun r => (jointSiteSites b).pos (cfg r).1 + ptR u :=
    funext fun r => (sok_jointSite hb).pos u _
  rw [e1, e2]
  exact tT_frV_shift (fun x α => h.rot i x (fun r => (cfg r).1) α) u _ _ (fun α => h.cv i u (fun r => (cfg r).1) α) _

/-- **The criterion**: a family (in the index `i`) of coefficients with the properties `VOk` satisfies the three clauses of `IsVertex`. -/
theorem VOk.frame (h : VOk X (jointSiteSites b) fun i cfg => T3.mk (V i cfg)) (hb : 0 < b) :
    (∀ i (u : Pt ℤ) (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
      taylorCoeff j (vertexFrame b X (V i) (shiftCfg b u cfg)) = taylorCoeff j (vertexFrame b X (V i) cfg)) ∧
    (∀ i (cfg : Fin (k + 3) → JSlot N) (j : Fin 3), ∑ r, ∑ γ, adMat X γ (cfg r).2 *
      taylorCoeff j (vertexFrame b X (V i) (Function.update cfg r ((cfg r).1, γ))) = 0) ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ i (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
      |taylorCoeff j (vertexFrame b X (V i) cfg)| ≤ C * Real.exp (-(c * cfgDist b cfg)) := by
  classical
  refine ⟨fun i u cfg j => congrArg (fun a : T3 => a j) (h.frame_shift hb i u cfg), fun i cfg j => ?_, ?_⟩
  · set F : (Fin (k + 3) → LieIdx N) → ℝ → ℝ := frV X (ptR (sCellPt b (cfg 0).1)) (fun r => (jointSiteSites b).pos (cfg r).1)
      (fun β => T3.mk (V i fun r => ((cfg r).1, β r))) with hF
    have hg : ∀ (x : ℝ) α, ∑ β : Fin (k + 3) → LieIdx N, (∏ r, Ex X x (β r) (α r)) * taylorCoeff j (F β) = taylorCoeff j (F α) :=
      fun x α => by
        have e : F α = fun t => ∑ β : Fin (k + 3) → LieIdx N, (∏ r, Ex X x (β r) (α r)) * F β t :=
          funext fun t => (frV_rot (fun x α => h.rot i x (fun r => (cfg r).1) α) _ _ x t α).symm
        have e2 := congrArg (fun a : T3 => a j) (tT_sum Finset.univ
          (fun (β : Fin (k + 3) → LieIdx N) t => (∏ r, Ex X x (β r) (α r)) * F β t)
          fun β => (contDiff_const.mul (contDiff_frV X _ _ _ _)).contDiffAt)
        simp only [T3.finset_sum_apply, tT_apply] at e2
        conv_rhs => rw [e]
        rw [e2]
        exact Finset.sum_congr rfl fun β _ => (YMFlow.Lib.Taylor.taylorCoeff_const_mul _ _ _).symm
    refine Eq.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun γ _ => ?_) (ad_of_rot hg fun r => (cfg r).2)
    congr 2
    have e : Function.update cfg r ((cfg r).1, γ) = fun r' => ((cfg r').1, Function.update (fun r => (cfg r).2) r γ r') := by
      funext r'
      by_cases q : r' = r
      · subst q; simp
      · simp [Function.update_of_ne q]
    rw [e]
    rfl
  · obtain ⟨c, hc, hd⟩ := h.dec
    choose C hC using hd 0
    have hm : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    obtain ⟨A, hA1, hA⟩ := n3_Ups_zero_le X (δ := c / (2 * ((k : ℝ) + 3))) (by positivity)
    set E : Finset JSite := (finite_cell hb).toFinset with hE
    set M : ℝ := ∑ s ∈ E, |C s| * Real.exp (c * enorm4 ((jointSiteSites b).pos s)) with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun s _ => by positivity
    set B : ℝ := (Fintype.card (Fin (k + 3) → LieIdx N) : ℝ) * (A ^ (k + 3) * M) with hB
    have key : ∀ i (cfg : Fin (k + 3) → JSlot N) (j : Fin 3), sCellPt b (cfg 0).1 = 0 →
        |taylorCoeff j (vertexFrame b X (V i) cfg)| ≤ B * Real.exp (-(c / 2 * cfgDist b cfg)) := fun i cfg j h0 => by
      set D := cfgDist b cfg with hD
      have hbd : BddAbove (Set.range fun r => enorm4 ((jointSiteSites b).pos (cfg r).1 - ptR (sCellPt b (cfg 0).1))) :=
        (Set.finite_range _).bddAbove
      have hp : ∀ r, enorm4 ((jointSiteSites b).pos (cfg r).1) ≤ D := fun r => by
        have := le_ciSup hbd r
        rw [h0, YMFlow.Lib.Misc.ptR_zero, sub_zero] at this
        refine this.trans (le_of_eq ?_)
        rw [hD, cfgDist, h0, YMFlow.Lib.Misc.ptR_zero]
      obtain ⟨r₁, hr₁⟩ : ∃ r, enorm4 ((jointSiteSites b).pos (cfg r).1) = D := by
        obtain ⟨r, hr⟩ := exists_eq_ciSup_of_finite (f := fun r => enorm4 ((jointSiteSites b).pos (cfg r).1 - ptR (sCellPt b (cfg 0).1)))
        refine ⟨r, ?_⟩
        rw [hD, cfgDist, ← hr, h0, YMFlow.Lib.Misc.ptR_zero, sub_zero]
      have hV : ∀ β : Fin (k + 3) → LieIdx N, n3 (T3.mk (V i fun r => ((cfg r).1, β r))) ≤ M * Real.exp (-(c * D)) := fun β => by
        have h1 := hC (cfg 0).1 i (fun r => (cfg r).1) β rfl r₁
        have h2 : D - enorm4 ((jointSiteSites b).pos (cfg 0).1) ≤
            enorm4 ((jointSiteSites b).pos (cfg r₁).1 - (jointSiteSites b).pos (cfg 0).1) := by
          rw [← hr₁]
          have := YMFlow.Lib.Taylor.enorm4_add_le ((jointSiteSites b).pos (cfg r₁).1 - (jointSiteSites b).pos (cfg 0).1)
            ((jointSiteSites b).pos (cfg 0).1)
          rw [sub_add_cancel] at this
          linarith
        have h3 : |C (cfg 0).1| * Real.exp (c * enorm4 ((jointSiteSites b).pos (cfg 0).1)) ≤ M :=
          Finset.single_le_sum (f := fun s => |C s| * Real.exp (c * enorm4 ((jointSiteSites b).pos s))) (fun _ _ => by positivity)
            ((finite_cell hb).mem_toFinset.2 h0)
        refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
        nlinarith
      have hU : ∀ β : Fin (k + 3) → LieIdx N, n3 (tT fun t => ∏ r, Upsilon X t (ptR (sCellPt b (cfg 0).1))
          ((jointSiteSites b).pos (cfg r).1) (cfg r).2 (β r)) ≤ A ^ (k + 3) * Real.exp (c / 2 * D) := fun β => by
        rw [h0, YMFlow.Lib.Misc.ptR_zero, tT_prod _ fun r => contDiff_Ups X _ _ _ _]
        refine (n3_prod_le _ _ (B := A * Real.exp (c / (2 * ((k : ℝ) + 3)) * D)) fun r _ => (hA _ _ _).trans ?_).trans
          (le_of_eq ?_)
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hp r) (by positivity))) (by linarith)
        · rw [Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          field_simp
      refine (abs_le_n3 (tT (vertexFrame b X (V i) cfg)) j).trans ?_
      have e : tT (vertexFrame b X (V i) cfg) = ∑ β : Fin (k + 3) → LieIdx N, (tT fun t => ∏ r, Upsilon X t
          (ptR (sCellPt b (cfg 0).1)) ((jointSiteSites b).pos (cfg r).1) (cfg r).2 (β r)) * T3.mk (V i fun r => ((cfg r).1, β r)) := by
        rw [vertexFrame_eq]
        refine (tT_sum Finset.univ (fun (β : Fin (k + 3) → LieIdx N) t => (∏ r, Upsilon X t (ptR (sCellPt b (cfg 0).1))
          ((jointSiteSites b).pos (cfg r).1) (cfg r).2 (β r)) * polT (T3.mk (V i fun r => ((cfg r).1, β r))) t) fun β =>
            ((contDiff_prod fun r _ => contDiff_Ups X _ _ _ _).mul (contDiff_polT _)).contDiffAt).trans
          (Finset.sum_congr rfl fun β _ => ?_)
        rw [tT_mul (contDiff_prod fun r _ => contDiff_Ups X _ _ _ _).contDiffAt (contDiff_polT _).contDiffAt, tT_polT]
      rw [e]
      refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => (n3_mul_le _ _).trans
        (mul_le_mul (hU β) (hV β) (n3_nonneg _) (by positivity))).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB]
      have e2 : Real.exp (c / 2 * D) * Real.exp (-(c * D)) = Real.exp (-(c / 2 * D)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← e2]; ring
    refine ⟨B, c / 2, by positivity, fun i cfg j => ?_⟩
    have h1 := key i (shiftCfg b (-sCellPt b (cfg 0).1) cfg) j (by
      show sCellPt b ((jointSiteSites b).shift _ (cfg 0).1) = 0
      rw [sCellPt_tr hb, add_neg_cancel])
    have h2 := congrArg (fun a : T3 => a j) (h.frame_shift hb i (-sCellPt b (cfg 0).1) cfg)
    simp only [tT_apply] at h2
    rwa [h2, cfgDist_tr hb] at h1

/-- **A family `V R`, `R ≥ 2`, with the properties `VOk` is a vertex.** -/
theorem VOk.isVertex {V : ℝ → (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} (hb : 0 < b)
    (h : VOk X (jointSiteSites b) fun (R : Set.Ici (2 : ℝ)) cfg => T3.mk (V R cfg)) : IsVertex b X V := by
  obtain ⟨h1, h2, C, c, hc, h3⟩ := h.frame (V := fun (R : Set.Ici (2 : ℝ)) => V R) hb
  exact ⟨fun R hR => h1 ⟨R, hR⟩, fun R hR => h2 ⟨R, hR⟩, C, c, hc, fun R hR => h3 ⟨R, hR⟩⟩

/-- A vertex which does not depend on `R`. -/
theorem VOk.isVertex_const {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} (hb : 0 < b)
    (h : VOk X (jointSiteSites b) fun (_ : Unit) cfg => T3.mk (V cfg)) : IsVertex b X fun _ => V :=
  VOk.isVertex hb (h.reindex fun _ => ())

end Main

end YMFlow.Lib.Ward
