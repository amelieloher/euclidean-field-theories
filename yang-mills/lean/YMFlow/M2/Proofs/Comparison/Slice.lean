module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# p.comparison: derivatives along slices

The iterated derivative of `t ↦ G(a + ℓ t)`, the invariance of `dirDeriv` under permutations of the
slots, its invariance under changes of the field off the links a function depends on, and the derivative
of `τ ↦ dirDeriv f (A + τ w) es Xs` for a finitely supported `w` (the mean value step of Step 4).
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-- The iterated derivative of `G` composed with an affine map. -/
theorem iteratedFDeriv_affine {K M n : ℕ} {G : (Fin M → ℝ) → ℝ} (hG : ContDiff ℝ n G) (hK : K ≤ n)
    (a : Fin M → ℝ) (ℓ : (Fin K → ℝ) →L[ℝ] (Fin M → ℝ)) (u : Fin K → Fin K → ℝ) :
    iteratedFDeriv ℝ K (fun t => G (a + ℓ t)) 0 u = iteratedFDeriv ℝ K G a (fun i => ℓ (u i)) := by
  have e : (fun t => G (a + ℓ t)) = (fun z => G (z + a)) ∘ ℓ := by
    funext t; simp [add_comm]
  have hG' : ContDiff ℝ n (fun z => G (z + a)) := hG.comp (contDiff_id.add contDiff_const)
  rw [e, ℓ.iteratedFDeriv_comp_right hG' 0 (by exact_mod_cast hK),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right,
    map_zero, zero_add]

/-- The slice of `f` at `A` along the directions `Xs` at the links `es`. -/
@[expose] def slice {k : ℕ} (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) : ℝ :=
  f (A + ∑ i, t i • atLink (es i) (Xs i))

theorem dirDeriv_eq_slice {k : ℕ} (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv f A es Xs = iteratedFDeriv ℝ k (slice f A es Xs) 0 (fun i => Pi.single i 1) := rfl

/-- The coordinates permuted by `σ`, as a continuous linear map. -/
@[expose] def permCLM {k : ℕ} (σ : Equiv.Perm (Fin k)) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => t ∘ σ.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem permCLM_single {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    permCLM σ (Pi.single i 1) = Pi.single (σ i) 1 := by
  funext j
  simp only [permCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp]
  by_cases h : j = σ i
  · subst h; simp
  · have : σ.symm j ≠ i := fun h' => h (by rw [← h']; simp)
    simp [h, this]

/-- `dirDeriv` is invariant under the permutations of the slots (Schwarz). -/
theorem dirDeriv_perm {k n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f) (hk : k ≤ n)
    (A : Field ℤ (Lie N)) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (σ : Equiv.Perm (Fin k)) :
    dirDeriv f A (es ∘ σ) (Xs ∘ σ) = dirDeriv f A es Xs := by
  have hs : slice f A (es ∘ σ) (Xs ∘ σ) = fun t => slice f A es Xs (0 + permCLM σ t) := by
    funext t
    simp only [slice, zero_add, permCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp]
    congr 2
    simpa using Equiv.sum_comp σ (fun j => t (σ.symm j) • atLink (es j) (Xs j))
  rw [dirDeriv_eq_slice, dirDeriv_eq_slice, hs,
    iteratedFDeriv_affine (G := slice f A es Xs) (hf k A es Xs) hk 0 (permCLM σ)]
  simp_rw [permCLM_single]
  exact YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm k (slice f A es Xs) 0
    ((hf k A es Xs).contDiffAt.of_le (by exact_mod_cast hk)) σ (fun i => Pi.single i 1)

/-- `dirDeriv` of a function of the links of `X` depends only on the field on `X`. -/
theorem dirDeriv_congr_dep {k : ℕ} {f : Field ℤ (Lie N) → ℝ} {X : Set (Link ℤ)} (hf : DependsOn f X)
    {A₁ A₂ : Field ℤ (Lie N)} (h : ∀ x ∈ X, A₁ x = A₂ x) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv f A₁ es Xs = dirDeriv f A₂ es Xs := by
  rw [dirDeriv_eq_slice, dirDeriv_eq_slice]
  congr 2
  funext t
  exact hf _ _ fun x hx => by simp [h x hx]

/-! ## The derivative of `dirDeriv` along a finitely supported direction -/

/-- `t ↦ Fin.append 0 t`, as a continuous linear map. -/
@[expose] def appR (m k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin (m + k) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => Fin.append (0 : Fin m → ℝ) t
      map_add' := fun t t' => by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp
      map_smul' := fun a t => by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp }

theorem appR_apply (m k : ℕ) (t : Fin k → ℝ) : appR m k t = Fin.append (0 : Fin m → ℝ) t := rfl

/-- `s ↦ s₀ e_{j} + Fin.append 0 (tail s)`, as a continuous linear map. -/
@[expose] def consL {m k : ℕ} (j : Fin m) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (m + k) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => s 0 • (Pi.single (Fin.castAdd k j) 1 : Fin (m + k) → ℝ) +
        Fin.append (0 : Fin m → ℝ) (Fin.tail s)
      map_add' := fun t t' => by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp [Fin.tail] <;> ring
      map_smul' := fun a t => by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp [Fin.tail] <;> ring }

theorem consL_apply {m k : ℕ} (j : Fin m) (s : Fin (k + 1) → ℝ) :
    consL j s = s 0 • (Pi.single (Fin.castAdd k j) 1 : Fin (m + k) → ℝ) +
      Fin.append (0 : Fin m → ℝ) (Fin.tail s) := rfl

/-- The sum over the `m + k` slots of the appended tuples. -/
theorem sum_append_slots {m k : ℕ} (xs : Fin m → Link ℤ) (vs : Fin m → Lie N) (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (z : Fin (m + k) → ℝ) :
    ∑ i, z i • atLink (Fin.append xs es i) (Fin.append vs Xs i) =
      ∑ j, z (Fin.castAdd k j) • atLink (xs j) (vs j) + ∑ r, z (Fin.natAdd m r) • atLink (es r) (Xs r) := by
  rw [Fin.sum_univ_add]
  simp

/-- **The derivative of `dirDeriv` along a finitely supported direction**: for `w = Σ_j (v_j at x_j)`,
`d/dτ dirDeriv f (A + τ w) es Xs = Σ_j dirDeriv f (A + τ w) (x_j, es) (v_j, Xs)`. -/
theorem hasDerivAt_dirDeriv_line {k m n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f)
    (hk : k + 1 ≤ n) (A : Field ℤ (Lie N)) (xs : Fin m → Link ℤ) (vs : Fin m → Lie N)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => dirDeriv f (A + τ • ∑ j, atLink (xs j) (vs j)) es Xs)
      (∑ j, dirDeriv f (A + τ • ∑ j, atLink (xs j) (vs j)) (Fin.cons (xs j) es)
        (Fin.cons (vs j) Xs)) τ := by
  have hne : ∀ (x : Fin k) (j : Fin m), Fin.natAdd m x ≠ Fin.castAdd k j := fun x j h => by
    have := congrArg Fin.val h; simp at this; omega
  set w : Field ℤ (Lie N) := ∑ j, atLink (xs j) (vs j) with hw
  set G := slice f A (Fin.append xs es) (Fin.append vs Xs) with hGdef
  have hG : ContDiff ℝ n G := hf (m + k) A _ _
  set v₀ : Fin (m + k) → ℝ := Fin.append (fun _ => (1 : ℝ)) 0 with hv₀
  set u : Fin k → Fin (m + k) → ℝ := fun i => appR m k (Pi.single i 1) with hu
  -- the derivative of order `k` along the line
  have h1 : ∀ τ : ℝ, dirDeriv f (A + τ • w) es Xs = iteratedFDeriv ℝ k G (τ • v₀) u := by
    intro τ
    have hs : slice f (A + τ • w) es Xs = fun t => G (τ • v₀ + appR m k t) := by
      funext t
      simp only [hGdef, slice, sum_append_slots, appR_apply, hv₀, Pi.add_apply, Pi.smul_apply,
        Fin.append_left, Fin.append_right, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero,
        Pi.zero_apply, hw, Finset.smul_sum, add_assoc]
    rw [dirDeriv_eq_slice, hs, iteratedFDeriv_affine hG (by omega) (τ • v₀) (appR m k)]
  -- the derivatives of order `k + 1`
  have h2 : ∀ j : Fin m, dirDeriv f (A + τ • w) (Fin.cons (xs j) es) (Fin.cons (vs j) Xs) =
      iteratedFDeriv ℝ (k + 1) G (τ • v₀) (Fin.cons (Pi.single (Fin.castAdd k j) 1) u) := by
    intro j
    have hs : slice f (A + τ • w) (Fin.cons (xs j) es) (Fin.cons (vs j) Xs) =
        fun s => G (τ • v₀ + consL j s) := by
      funext s
      simp only [hGdef, slice, sum_append_slots, consL_apply, hv₀, Pi.add_apply, Pi.smul_apply,
        Fin.append_left, Fin.append_right, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero,
        Pi.zero_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      congr 1
      simp only [Pi.single_apply, Fin.castAdd_inj, mul_ite, mul_one, mul_zero, add_smul,
        Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hw, Finset.smul_sum, hne]
      simp [add_assoc]
    rw [dirDeriv_eq_slice, hs, iteratedFDeriv_affine hG hk (τ • v₀) (consL j)]
    congr 1
    funext r
    refine Fin.cases ?_ (fun r' => ?_) r
    · have h0 : Fin.tail (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) = 0 := by
        funext i; simp [Fin.tail, Fin.succ_ne_zero]
      have h00 : Fin.append (0 : Fin m → ℝ) (0 : Fin k → ℝ) = 0 := by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp
      simp [consL_apply, h0, h00]
    · simp only [consL_apply, Fin.cons_succ, hu, appR_apply]
      have : Fin.tail (Pi.single r'.succ (1 : ℝ) : Fin (k + 1) → ℝ) = Pi.single r' 1 := by
        funext i; simp [Fin.tail, Pi.single_apply]
      simp [this]
  -- the derivative in `τ`
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k G) :=
    hG.differentiable_iteratedFDeriv (by exact_mod_cast hk)
  have hΦ : HasFDerivAt (fun x => iteratedFDeriv ℝ k G x u)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (m + k) → ℝ) ℝ u).comp
        (fderiv ℝ (iteratedFDeriv ℝ k G) (τ • v₀))) (τ • v₀) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (m + k) → ℝ) ℝ u).hasFDerivAt.comp _
      (hd _).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => τ • v₀) v₀ τ := by
    simpa using (hasDerivAt_id τ).smul_const v₀
  have hcomp := hΦ.comp_hasDerivAt τ hline
  have hval : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (m + k) → ℝ) ℝ u).comp
      (fderiv ℝ (iteratedFDeriv ℝ k G) (τ • v₀))) v₀ =
      ∑ j : Fin m, iteratedFDeriv ℝ (k + 1) G (τ • v₀) (Fin.cons (Pi.single (Fin.castAdd k j) 1) u) := by
    have hv : v₀ = ∑ j : Fin m, (Pi.single (Fin.castAdd k j) 1 : Fin (m + k) → ℝ) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun r => ?_) i
      · simp [hv₀, Finset.sum_apply, Pi.single_apply]
      · simp [hv₀, Finset.sum_apply, hne]
    have e0 : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (m + k) → ℝ) ℝ u).comp
        (fderiv ℝ (iteratedFDeriv ℝ k G) (τ • v₀))) v₀ =
        iteratedFDeriv ℝ (k + 1) G (τ • v₀) (Fin.cons v₀ u) := by
      rw [iteratedFDeriv_succ_apply_left]
      simp
    rw [e0]
    set D := iteratedFDeriv ℝ (k + 1) G (τ • v₀)
    have hlin : ∀ y, D (Fin.cons y u) = D.toContinuousLinearMap (Fin.cons 0 u) 0 y := by
      intro y
      simp [ContinuousMultilinearMap.toContinuousLinearMap_apply, Fin.update_cons_zero]
    rw [hlin, hv, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hlin _).symm
  rw [hval] at hcomp
  have ef : (fun τ : ℝ => dirDeriv f (A + τ • w) es Xs) =
      (fun x => iteratedFDeriv ℝ k G x u) ∘ fun τ : ℝ => τ • v₀ := funext fun τ => h1 τ
  rw [ef]
  exact hcomp.congr_deriv (Finset.sum_congr rfl fun j _ => (h2 j).symm)

end YMFlow.M2.Proofs.Comparison
