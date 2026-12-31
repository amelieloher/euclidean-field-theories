module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# l.planes, helper: symmetry of iterated derivatives and polarization

The `n`-th derivative of a `C^n` function is symmetric (`iteratedFDeriv_comp_perm'`): the exchange of the first two
directions (`iteratedFDeriv_swap01`, copied from M3 `Vertex/Slice.lean`), then of two adjacent directions by
induction, and the adjacent transpositions generate the permutations (`mclosure_swap_castSucc_succ`).
Polarization (`polar`): for a multilinear `M`, `Σ_{δ ⊆ [k]} (-1)^{k-|δ|} M(w_δ,…,w_δ) = Σ_τ M(r∘τ)`, `w_δ = Σ_{i∈δ} rᵢ`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exchange of the first two directions** of an iterated derivative of a `C^{k+2}` function. -/
theorem iteratedFDeriv_swap01 {φ : E → ℝ} {x : E} {k : ℕ} (hφ : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) φ x)
    (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) φ x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (k + 2) φ x v := by
  set u := Fin.tail (Fin.tail v)
  set h : E → ℝ := fun z => iteratedFDeriv ℝ k φ z u
  have hh : ContDiffAt ℝ 2 h x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ u).contDiff.contDiffAt.comp x
      (hφ.iteratedFDeriv_right (by norm_cast; omega))
  have hsym := hh.isSymmSndFDerivAt (by simp)
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ w : Fin (k + 2) → E, Fin.tail (Fin.tail w) = u →
      iteratedFDeriv ℝ (k + 2) φ x w = fderiv ℝ (fderiv ℝ h) x (w 0) (w 1) := by
    intro w hw
    have d1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) φ) x :=
      (hφ.iteratedFDeriv_right (m := 1) (i := k + 1) (by norm_cast; omega)).differentiableAt
        one_ne_zero
    rw [d1.iteratedFDeriv_succ_apply_left']
    have hev : (fun y => iteratedFDeriv ℝ (k + 1) φ y (Fin.tail w)) =ᶠ[nhds x]
        fun y => fderiv ℝ h y (w 1) := by
      have : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ y :=
        (hφ.of_le (by norm_cast; omega)).eventually (by simp)
      filter_upwards [this] with y hy
      have dy : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ) y :=
        (hy.iteratedFDeriv_right (m := 1) (i := k) (by norm_cast; omega)).differentiableAt one_ne_zero
      rw [dy.iteratedFDeriv_succ_apply_left']
      simp only [h, ← hw]
      rfl
    rw [hev.fderiv_eq, fderiv_clm_apply hdh (differentiableAt_const _)]
    simp
  rw [key v rfl, key (v ∘ Equiv.swap 0 1), hsym]
  · simp
  · funext i
    simp only [u, Fin.tail, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]

theorem swap_succ_succ {m : ℕ} (a b i : Fin m) :
    Equiv.swap a.succ b.succ i.succ = (Equiv.swap a b i).succ := by
  rcases eq_or_ne i a with rfl | ha
  · simp
  rcases eq_or_ne i b with rfl | hb
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne] <;> simp [ha, hb]

/-- **Exchange of two adjacent directions.** -/
theorem iteratedFDeriv_swap_adj {φ : E → ℝ} (m : ℕ) (j : Fin m) {x : E}
    (hφ : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) φ x) (v : Fin (m + 1) → E) :
    iteratedFDeriv ℝ (m + 1) φ x (v ∘ Equiv.swap j.castSucc j.succ) = iteratedFDeriv ℝ (m + 1) φ x v := by
  induction m generalizing x with
  | zero => exact j.elim0
  | succ k ih =>
    induction j using Fin.cases with
    | zero => exact iteratedFDeriv_swap01 (k := k) hφ v
    | succ j' =>
      have d1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) φ) x :=
        (hφ.iteratedFDeriv_right (m := 1) (i := k + 1) (by norm_cast; omega)).differentiableAt one_ne_zero
      rw [d1.iteratedFDeriv_succ_apply_left', d1.iteratedFDeriv_succ_apply_left']
      have ht : Fin.tail (v ∘ Equiv.swap j'.succ.castSucc j'.succ.succ) =
          Fin.tail v ∘ Equiv.swap j'.castSucc j'.succ := by
        funext i
        simp only [Fin.tail, Function.comp_apply]
        rw [← Fin.succ_castSucc, swap_succ_succ]
      have hev : (fun y => iteratedFDeriv ℝ (k + 1) φ y (Fin.tail (v ∘ Equiv.swap j'.succ.castSucc j'.succ.succ)))
          =ᶠ[nhds x] fun y => iteratedFDeriv ℝ (k + 1) φ y (Fin.tail v) := by
        have : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ y :=
          (hφ.of_le (by norm_cast; omega)).eventually (by simp)
        filter_upwards [this] with y hy
        rw [ht]
        exact ih j' hy (Fin.tail v)
      rw [hev.fderiv_eq]
      have h0 : (Equiv.swap j'.succ.castSucc j'.succ.succ) 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      simp only [Function.comp_apply, h0]

/-- **The `n`-th derivative of a `C^n` function is symmetric.** -/
theorem iteratedFDeriv_comp_perm' {φ : E → ℝ} {x : E} {n : ℕ} (hφ : ContDiffAt ℝ (n : WithTop ℕ∞) φ x)
    (τ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n φ x (v ∘ τ) = iteratedFDeriv ℝ n φ x v := by
  rcases n with _ | m
  · congr 1; funext i; exact i.elim0
  · have hmem : τ ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    revert v
    induction hmem using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨j, rfl⟩ := hτ
      exact fun v => iteratedFDeriv_swap_adj m j hφ v
    | one => intro v; rfl
    | mul a b _ _ ha hb =>
      intro v
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hb (v ∘ a), ha v]

/-! ## Polarization -/

theorem coeff_bool {k : ℕ} (f : Fin k → Fin k) :
    ∑ δ : Fin k → Bool, (∏ i, if δ i then (1 : ℝ) else -1) * (if ∀ j, δ (f j) = true then 1 else 0) =
      if Function.Surjective f then 1 else 0 := by
  classical
  have e1 : ∀ δ : Fin k → Bool, (∏ i, if δ i then (1 : ℝ) else -1) * (if ∀ j, δ (f j) = true then 1 else 0) =
      ∏ i, if δ i then (1 : ℝ) else -(if i ∈ Set.range f then 0 else 1) := by
    intro δ
    by_cases h : ∀ j, δ (f j) = true
    · rw [if_pos h, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : δ i = true
      · simp [hi]
      · have : i ∉ Set.range f := by rintro ⟨j, rfl⟩; exact hi (h j)
        simp [hi, this]
    · rw [if_neg h, mul_zero]
      push Not at h
      obtain ⟨j, hj⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (f j)) ?_
      simp [hj]
  simp only [e1]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then (1 : ℝ) else -(if i ∈ Set.range f then 0 else 1))]
  have e2 : ∀ i, (∑ b : Bool, if b then (1 : ℝ) else -(if i ∈ Set.range f then 0 else 1)) =
      if i ∈ Set.range f then 1 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ Set.range f <;> simp [hi]
  simp only [e2]
  rw [Finset.prod_boole]
  congr 1
  simp [Function.Surjective, Set.mem_range]

/-- **Polarization** of a multilinear form. -/
theorem polar {k : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ) (r : Fin k → F) :
    ∑ δ : Fin k → Bool, (∏ i, if δ i then (1 : ℝ) else -1) * M (fun _ => ∑ i, if δ i then r i else 0) =
      ∑ τ : Equiv.Perm (Fin k), M (r ∘ τ) := by
  classical
  have e1 : ∀ δ : Fin k → Bool, M (fun _ => ∑ i, if δ i then r i else 0) =
      ∑ f : Fin k → Fin k, (if ∀ j, δ (f j) = true then 1 else 0) * M (r ∘ f) := by
    intro δ
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : ∀ j, δ (f j) = true
    · rw [if_pos h, one_mul]
      congr 1
      funext j
      simp [h j]
    · rw [if_neg h, zero_mul]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact M.map_coord_zero j (by simp [hj])
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ f : Fin k → Fin k, ∑ δ : Fin k → Bool, (∏ i, if δ i then (1 : ℝ) else -1) *
      ((if ∀ j, δ (f j) = true then 1 else 0) * M (r ∘ f)) =
      (if Function.Surjective f then 1 else 0) * M (r ∘ f) := by
    intro f
    rw [← coeff_bool f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  rw [Finset.sum_congr rfl fun f _ => e2 f]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => ⇑τ) (fun τ _ => ?_) (fun a _ b _ h => ?_) (fun f hf => ?_)
    (fun τ _ => rfl)
  · simp [τ.surjective]
  · exact Equiv.ext (congrFun h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hf, hf⟩, Finset.mem_univ _, rfl⟩

end YMFlow.M3.Proofs.Planes
