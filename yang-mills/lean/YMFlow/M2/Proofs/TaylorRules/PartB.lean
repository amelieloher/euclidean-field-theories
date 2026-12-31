module

public import YMFlow.M2.Proofs.TaylorRules.AE
public import YMFlow.M2.Proofs.TaylorRules.FdB

/-!
# x.taylorrules (b): the chain rule for the inserted series

For `fs : Fin n → Link`, Faà di Bruno at `0` for `Ψ ∘ (slice of F_i along (fs, A ∘ fs))_i` writes
`D^n(Ψ ∘ F)(0)[A_fs]` as `Σ_c D^{|c|}Ψ(F 0)[(g_{|c_j|}(fs ∘ c.emb j))_j]` with
`g_k(gs) = (D^kF_i(0)[A_gs])_i`. The sum over `fs` splits along the blocks (`ofpEquiv`) into the multilinear map of
the sums `Σ_gs g_k(gs) = k! a_k`, `a_k = (taylorInsert (F i) A k)_i`. Faà di Bruno for the polynomial
`P(t) = Σ_{k ≤ n} t^k a_k` (`D^kP(0)[1..1] = k! a_k`) gives the same sum.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem taylorInsert_zero (G : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) :
    taylorInsert G A 0 = G 0 := by
  simp [taylorInsert, dirDeriv]

/-- The vector of the derivatives of the `F_i` along `(gs, A ∘ gs)`. -/
@[expose] def gk {m : ℕ} (F : Fin m → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (k : ℕ)
    (gs : Fin k → Link ℤ) : Fin m → ℝ :=
  fun i => dirDeriv (F i) 0 gs fun l => A (gs l)

theorem summable_norm_gk {m : ℕ} {F : Fin m → Field ℤ (Lie N) → ℝ} {xs : Fin m → Pt ℤ}
    (hF : ∀ i, HasDecayCoeffs (F i) (xs i)) {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (k : ℕ) :
    Summable fun gs => ‖gk F A k gs‖ := by
  have hs : ∀ i, Summable fun gs : Fin k → Link ℤ => |dirDeriv (F i) 0 gs fun l => A (gs l)| :=
    fun i => partA (F i) (xs i) (hF i) A hA k
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun gs => ?_)
    (summable_sum (s := Finset.univ) fun i _ => hs i)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |dirDeriv (F i) 0 gs fun l => A (gs l)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem tsum_gk {m : ℕ} {F : Fin m → Field ℤ (Lie N) → ℝ} {xs : Fin m → Pt ℤ}
    (hF : ∀ i, HasDecayCoeffs (F i) (xs i)) {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (k : ℕ) :
    ∑' gs, gk F A k gs = fun i => (k.factorial : ℝ) * taylorInsert (F i) A k := by
  funext i
  rw [tsum_apply (summable_norm_gk hF hA k).of_norm]
  unfold taylorInsert gk
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- Faà di Bruno for the derivative of `Ψ ∘ F` along `(fs, A ∘ fs)`. -/
theorem dirDeriv_comp_eq {m n : ℕ} {F : Fin m → Field ℤ (Lie N) → ℝ} {xs : Fin m → Pt ℤ}
    (hF : ∀ i, HasDecayCoeffs (F i) (xs i)) {Ψ : (Fin m → ℝ) → ℝ}
    (hΨ : ∀ j : ℕ, ContDiffAt ℝ j Ψ fun i => F i 0) (A : Field ℤ (Lie N)) (fs : Fin n → Link ℤ) :
    dirDeriv (fun B => Ψ fun i => F i B) 0 fs (fun l => A (fs l)) =
      ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length Ψ (fun i => F i 0)
        (fun j => gk F A (c.partSize j) (fs ∘ c.emb j)) := by
  set X : Fin n → Field ℤ (Lie N) := fun j => atLink (fs j) (A (fs j))
  set φ : (Fin n → ℝ) → (Fin m → ℝ) := fun u i => sliceX (F i) 0 X u
  have hS : ∀ i, ContDiffAt ℝ n (sliceX (F i) 0 X) 0 := fun i => by
    obtain ⟨c, C, _, hs, _⟩ := hF i n
    exact hs n fs fun j => A (fs j)
  have hφ : ContDiffAt ℝ n φ 0 := contDiffAt_pi.2 hS
  have hφ0 : φ 0 = fun i => F i 0 := by
    funext i
    simp [φ, sliceX]
  have hΨ' : ContDiffAt ℝ n Ψ (φ 0) := hφ0 ▸ hΨ n
  have e1 : dirDeriv (fun B => Ψ fun i => F i B) 0 fs (fun l => A (fs l)) =
      iteratedFDeriv ℝ n (Ψ ∘ φ) 0 (ev n) := rfl
  rw [e1, fdb_at hφ hΨ' (ev n), hφ0]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext j
  funext i
  have hk : c.partSize j ≤ n := c.partSize_le j
  rw [iteratedFDeriv_pi_apply (hφ.of_le (by exact_mod_cast hk))]
  have := iteratedFDeriv_sliceX_comp (F i) 0 X (c.emb j) ((hS i).of_le (by exact_mod_cast hk))
  exact this.symm

/-- The Taylor coefficients of a polynomial. -/
theorem iteratedDeriv_poly (b : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t : ℝ => ∑ k' ∈ Finset.range (n + 1), t ^ k' * b k') 0 =
      k.factorial * b k := by
  rw [iteratedDeriv_fun_sum (fun k' _ => ((contDiff_id.pow k').mul contDiff_const).contDiffAt)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Faà di Bruno for `Ψ` of a polynomial. -/
theorem taylorCoeff_comp_poly {m n : ℕ} (Ψ : (Fin m → ℝ) → ℝ) (a : ℕ → Fin m → ℝ)
    (hΨ : ContDiffAt ℝ n Ψ (a 0)) :
    YMFlow.taylorCoeff n (fun t => Ψ fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * a k i) =
      (n.factorial : ℝ)⁻¹ * ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length Ψ (a 0)
        (fun j => fun i => ((c.partSize j).factorial : ℝ) * a (c.partSize j) i) := by
  set P : ℝ → (Fin m → ℝ) := fun t i => ∑ k ∈ Finset.range (n + 1), t ^ k * a k i
  have hP : ContDiff ℝ n P := contDiff_pi.2 fun i =>
    ContDiff.sum fun k _ => (contDiff_id.pow k).mul contDiff_const
  have hP0 : P 0 = a 0 := by
    funext i
    simp only [P]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  unfold YMFlow.taylorCoeff
  rw [div_eq_inv_mul]
  congr 1
  rw [show (fun t => Ψ fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * a k i) = Ψ ∘ P from rfl,
    iteratedDeriv_eq_iteratedFDeriv, fdb_at hP.contDiffAt (hP0 ▸ hΨ), hP0]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext j
  funext i
  have hk : c.partSize j ≤ n := c.partSize_le j
  rw [iteratedFDeriv_pi_apply (hP.contDiffAt.of_le (by exact_mod_cast hk))]
  have := iteratedDeriv_poly (fun k => a k i) hk
  rw [iteratedDeriv_eq_iteratedFDeriv] at this
  exact this

theorem partB : TaylorRules.PartB N := by
  intro m F xs hF Ψ hΨ A hA n
  set M := fun c : OrderedFinpartition n => iteratedFDeriv ℝ c.length Ψ (fun i => F i 0)
  set T := fun (c : OrderedFinpartition n) (fs : Fin n → Link ℤ) =>
    M c (fun j => gk F A (c.partSize j) (fs ∘ c.emb j))
  have hT : ∀ c, HasSum (T c) (M c fun j => ∑' gs, gk F A (c.partSize j) gs) := by
    intro c
    have := hasSum_multilinear c.length (fun j => Fin (c.partSize j) → Link ℤ) (M c)
      (fun j => gk F A (c.partSize j)) (fun j => summable_norm_gk hF hA _)
    rw [← (ofpEquiv c (Link ℤ)).hasSum_iff] at this
    convert this using 1
    funext fs
    simp only [T, Function.comp_apply, ofpEquiv_apply]
  have hTn : ∀ c, Summable fun fs => ‖T c fs‖ := by
    intro c
    have hp := summable_pi_prod_dep c.length (fun j => Fin (c.partSize j) → Link ℤ)
      (fun j gs => ‖gk F A (c.partSize j) gs‖) (fun j => summable_norm_gk hF hA _)
      (fun _ _ => norm_nonneg _)
    have hp' := ((ofpEquiv c (Link ℤ)).summable_iff.2 hp).mul_left ‖M c‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun fs => ?_) hp'
    refine ((M c).le_opNorm _).trans (le_of_eq ?_)
    simp [ofpEquiv_apply]
  have hD : ∀ fs : Fin n → Link ℤ,
      dirDeriv (fun B => Ψ fun i => F i B) 0 fs (fun l => A (fs l)) = ∑ c, T c fs :=
    fun fs => dirDeriv_comp_eq hF hΨ A fs
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun fs => ?_)
      (summable_sum (s := Finset.univ) fun c _ => hTn c)
    rw [hD]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [Real.norm_eq_abs]))
  · show (n.factorial : ℝ)⁻¹ * ∑' fs, dirDeriv (fun B => Ψ fun i => F i B) 0 fs
      (fun l => A (fs l)) = _
    rw [tsum_congr hD, (hasSum_sum fun c _ => hT c).tsum_eq]
    simp_rw [tsum_gk hF hA]
    set a : ℕ → Fin m → ℝ := fun k i => taylorInsert (F i) A k
    have ha0 : a 0 = fun i => F i 0 := by
      funext i
      exact taylorInsert_zero _ _
    have := taylorCoeff_comp_poly Ψ a (ha0 ▸ hΨ n)
    rw [this, ha0]

end YMFlow.M2.Proofs.TaylorRules
