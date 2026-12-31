module

public import YMFlow.M3.Proofs.Kernels.NDef

/-!
# l.kernels, helper: the remainder of `𝒩`

The difference of the coefficients of `𝒩_R` and of `N̊_R = D^{(2)}S̊_R` is a function `FNc` of the class `S^{2j-5,1}` which
does not depend on `R`: central differences minus derivatives of the kernel of the continuum, and differences of `F`.
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

/-- `½e_i`. -/
def uh (i : Dir) : Dir → ℝ := (1 / 2 : ℝ) • Pi.single i 1

lemma norm_uh (i : Dir) : ‖uh i‖ ≤ 1 / 2 := by
  unfold uh
  rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- The kernel of the continuum on the points, cut off at the origin. -/
def Eb (X : Lie N) (n : ℕ) (α β : LieIdx N) (d : Dir → ℝ) : ℂ := bmp d • EX X 1 n (none, α) (none, β) d

/-- `F` on the points, cut off at the origin. -/
def Fb (F : EntF N) (n : ℕ) (α β : LieIdx N) (d : Dir → ℝ) : ℂ := bmp d • F n none none α β d

lemma gcl_Eb (X : Lie N) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) : GCl (2 * n - 2) (Eb X n α β) :=
  gcl_bump (isCl_EX X 1 hn (none, α) (none, β))

lemma gcl_Fb (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) : GCl (2 * n - 4) (Fb F n α β) :=
  gcl_bump (C.cl n hn none none α β)

/-- The symmetric difference `f(d+u) - f(d-u)`. -/
lemma GCl.sdiff {s : ℝ} {f : (Dir → ℝ) → ℂ} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) :
    GCl (s - 1) fun d => f (d + u) - f (d - u) := by
  have h := (hf.diff hu).add (hf.diff (u := -u) (by rwa [norm_neg])).neg
  convert h using 2 with d
  rw [← sub_eq_add_neg d u]; ring

/-- The term of order one in `κ`. -/
def N1 (X : Lie N) (F : EntF N) (i : Dir) (n : ℕ) (γ β : LieIdx N) (d : Dir → ℝ) : ℂ :=
  (Eb X n γ β (d + uh i) + Eb X n γ β (d - uh i) - (2 : ℝ) • Eb X n γ β d) +
    (Fb F n γ β (d + uh i) + Fb F n γ β (d + -uh i))

/-- The remainder. -/
def FNc (X : Lie N) (F : EntF N) (i : Dir) (α β : LieIdx N) : ℕ → (Dir → ℝ) → ℂ
  | 0 => fun d => -(cdR (Eb X 0 α β) (uh i) d + (Fb F 0 α β (d + uh i) - Fb F 0 α β (d - uh i)))
  | 1 => fun d => -(cdR (Eb X 1 α β) (uh i) d + (Fb F 1 α β (d + uh i) - Fb F 1 α β (d - uh i))) +
      prp (some i) d * ∑ γ, (-(1 / 4) * (adMat X α γ : ℂ)) * N1 X F i 0 γ β d
  | 2 => fun d => -(cdR (Eb X 2 α β) (uh i) d + (Fb F 2 α β (d + uh i) - Fb F 2 α β (d - uh i))) +
      prp (some i) d * ∑ γ, (-(1 / 4) * (adMat X α γ : ℂ)) * N1 X F i 1 γ β d +
      (prp (some i) d * prp (some i) d) * ∑ γ, (-(1 / 32) * ((adMat X ^ 2) α γ : ℂ)) *
        ((Eb X 0 γ β (d + uh i) - Eb X 0 γ β (d - uh i)) + (Fb F 0 γ β (d + uh i) - Fb F 0 γ β (d - uh i)))
  | _ => fun _ => 0

lemma IsCl.cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s s' : ℝ} {m : ℕ} {f : (Dir → ℝ) → E}
    (h : IsCl s m f) (e : s = s') : IsCl s' m f := e ▸ h

lemma isCl_N0 (C : Corr χ X p F h) (i : Dir) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) : IsCl (2 * n - 5) 1 fun d =>
    -(cdR (Eb X n α β) (uh i) d + (Fb F n α β (d + uh i) - Fb F n α β (d - uh i))) := by
  have hu : ‖uh i‖ ≤ 1 := (norm_uh i).trans (by norm_num)
  have h1 := ((gcl_Eb X hn α β).cd hu).isCl.cast (s' := 2 * n - 5) (by ring)
  have h2 := ((gcl_Fb C hn α β).sdiff hu).isCl.cast (s' := 2 * n - 5) (by ring)
  exact (h1.add h2).neg

lemma isCl_N1 (C : Corr χ X p F h) (i : Dir) {n : ℕ} (hn : n ≤ 2) (γ β : LieIdx N) : IsCl (2 * n - 4) 1 (N1 X F i n γ β) := by
  have hu : ‖uh i‖ ≤ 1 := (norm_uh i).trans (by norm_num)
  have h1 := ((gcl_Eb X hn γ β).diff2 hu).isCl.cast (s' := 2 * n - 4) (by ring)
  exact h1.add (((gcl_Fb C hn γ β).shift hu).add ((gcl_Fb C hn γ β).shift (u := -uh i) (by rwa [norm_neg]))).isCl

/-- **The class of the remainder.** -/
theorem isCl_FNc (C : Corr χ X p F h) (i : Dir) (α β : LieIdx N) {j : ℕ} (hj : j ≤ 2) :
    IsCl (2 * j - 5) 1 (FNc X F i α β j) := by
  have hu : ‖uh i‖ ≤ 1 := (norm_uh i).trans (by norm_num)
  have hA : ∀ n : ℕ, n ≤ 2 → ∀ c : LieIdx N → ℂ, IsCl (2 * n - 3) 1 fun d => prp (some i) d * ∑ γ, c γ * N1 X F i n γ β d :=
    fun n hn c => (((isCl_prp (some i)).mul (IsCl.sum _ fun γ _ => (isCl_N1 C i hn γ β).const_mulC (c γ))).cast
      (by ring)).mono le_rfl le_rfl
  interval_cases j
  · exact isCl_N0 C i (by norm_num) α β
  · exact (isCl_N0 C i (by norm_num) α β).add ((hA 0 (by norm_num) _).cast (by norm_num))
  · refine ((isCl_N0 C i le_rfl α β).add ((hA 1 (by norm_num) _).cast (by norm_num))).add ?_
    have h1 : ∀ γ, IsCl (-3) 1 fun d => (Eb X 0 γ β (d + uh i) - Eb X 0 γ β (d - uh i)) +
        (Fb F 0 γ β (d + uh i) - Fb F 0 γ β (d - uh i)) := fun γ =>
      (((gcl_Eb X (Nat.zero_le 2) γ β).sdiff hu).isCl.cast (s' := -3) (by norm_num)).add
        ((((gcl_Fb C (Nat.zero_le 2) γ β).sdiff hu).isCl.cast (s' := -5) (by norm_num)).mono (by norm_num) le_rfl)
    exact (((isCl_prp (some i)).mul (isCl_prp (some i))).mul (IsCl.sum _ fun γ _ => (h1 γ).const_mulC _)).cast
      (by norm_num)

/-! ## The kernel `N̊_R` -/

/-- The coefficients of `N̊_R`. -/
def bN (X : Lie N) (R : ℝ) (i : Dir) (α β : LieIdx N) (x : Dir → ℝ) (n : ℕ) : ℂ :=
  -pd i (EX X R n (none, α) (none, β)) x - prp (some i) x / 2 * ∑ γ, (adMat X α γ : ℂ) *
    (if n = 0 then 0 else EX X R (n - 1) (none, γ) (none, β) x)

lemma isCl_EX' (X : Lie N) (R : ℝ) (n : ℕ) (P P' : Ui N) : IsCl 2 1 (EX X R n P P') := by
  by_cases hn : n ≤ 2
  · exact (isCl_EX X R hn P P').mono (by
      have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith) le_rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have : EX X R (k + 3) P P' = fun _ => 0 := by funext d; simp only [EX]
    rw [this]; exact isCl_zero _ _

lemma posDeriv_S (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ∈ Uo) (i : Dir) (α β : LieIdx N) :
    posDeriv (Scirc X t R) i x α β = ∑ n ∈ Finset.range 3, t ^ n * (pd i (EX X R n (none, α) (none, β)) x).re := by
  have hc : Continuous fun s : ℝ => x + s • (Pi.single i 1 : Dir → ℝ) := by fun_prop
  have hx0 : x ≠ 0 := ne_zero_of_Uo hx
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), Scirc X t R (x + s • Pi.single i 1) α β =
      ∑ n ∈ Finset.range 3, t ^ n * (EX X R n (none, α) (none, β) (x + s • Pi.single i 1)).re := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa using hx0 : x + (0 : ℝ) • (Pi.single i 1 : Dir → ℝ) ≠ 0)] with s hs
    have := congrArg re (Scirc_poly X t hR hs α β)
    rw [ofReal_re, re_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun n _ => by rw [← ofReal_pow, re_ofReal_mul]
  refine (Filter.EventuallyEq.deriv_eq h1).trans (HasDerivAt.deriv ?_)
  refine HasDerivAt.fun_sum fun n _ => HasDerivAt.const_mul _ ?_
  have h2 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Dir → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Dir → ℝ)).const_add x
  have h3 : HasFDerivAt (EX X R n (none, α) (none, β)) (fderiv ℝ (EX X R n (none, α) (none, β)) x)
      (x + (0 : ℝ) • (Pi.single i 1 : Dir → ℝ)) := by
    rw [zero_smul, add_zero]; exact (differentiableAt_of_Uo (isCl_EX' X R n _ _) hx).hasFDerivAt
  have h4 : HasDerivAt (fun s : ℝ => EX X R n (none, α) (none, β) (x + s • (Pi.single i 1 : Dir → ℝ)))
      (pd i (EX X R n (none, α) (none, β)) x) 0 := by
    have h5 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h3 h2
    exact h5
  exact reCLM.hasFDerivAt.comp_hasDerivAt 0 h4

/-- The entries of `N̊_R`. -/
lemma Ncirc_poly (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ∈ Uo) (i : Dir) (α β : LieIdx N) :
    Ncirc X t R i x α β = ∑ n ∈ Finset.range 4, t ^ n * (bN X R i α β x n).re := by
  have h1 : Ncirc X t R i x α β = -posDeriv (Scirc X t R) i x α β -
      (1 / 2 * perpV x i) * (t * ∑ γ, adMat X α γ * Scirc X t R x γ β) := by
    unfold Ncirc Dop2 zfrak
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, smul_eq_mul]
  have hb : ∀ n, (bN X R i α β x n).re = -(pd i (EX X R n (none, α) (none, β)) x).re - perpV x i / 2 *
      ∑ γ, adMat X α γ * (if n = 0 then 0 else EX X R (n - 1) (none, γ) (none, β) x).re := fun n => by
    unfold bN
    have e : prp (some i) x / 2 = ((perpV x i / 2 : ℝ) : ℂ) := by rw [prp_some]; push_cast; rfl
    rw [e, sub_re, neg_re, re_ofReal_mul, re_sum]
    simp only [re_ofReal_mul]
  have h3 : pd i (EX X R 3 (none, α) (none, β)) x = 0 := by
    have : EX X R 3 (none, α) (none, β) = fun _ => 0 := by funext d; simp only [EX]
    rw [this, pd, fderiv_fun_const]; rfl
  have hS : ∀ γ, Scirc X t R x γ β = ∑ n ∈ Finset.range 3, t ^ n * (EX X R n (none, γ) (none, β) x).re := fun γ => by
    have := congrArg re (Scirc_poly X t hR (ne_zero_of_Uo hx) γ β)
    rw [ofReal_re, re_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun n _ => by rw [← ofReal_pow, re_ofReal_mul]
  have hS' : ∑ γ, adMat X α γ * Scirc X t R x γ β =
      ∑ n ∈ Finset.range 3, t ^ n * ∑ γ, adMat X α γ * (EX X R n (none, γ) (none, β) x).re := by
    simp only [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun γ _ => by ring
  rw [h1, posDeriv_S X t hR hx, hS']
  simp only [hb]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h3, zero_re, if_true, mul_zero, Finset.sum_const_zero,
    one_ne_zero, OfNat.ofNat_ne_zero, if_false]
  ring

end YMFlow.M3.Proofs.Kernels
