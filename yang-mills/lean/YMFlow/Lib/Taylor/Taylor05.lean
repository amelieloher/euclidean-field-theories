module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04

/-!
# YMFlow.Lib.Taylor.Taylor05

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Line`
- `YMFlow.M2.Proofs.Vertices.Zero`
- `YMFlow.M2.Proofs.BypartsP.Taylor1`
- `YMFlow.M2.Proofs.CovOps.Alg`
- `YMFlow.M2.Proofs.CriticalField.Sums`
- `YMFlow.M2.Proofs.ExactStep.Smooth`
- `YMFlow.M2.Proofs.JetForm.Coup`
- `YMFlow.M2.Proofs.LaplaceAsymp.Taylor`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- **The Taylor coefficient along a line of finite support** (the insertion of a field of finite support). -/
theorem taylorCoeff_line (G : Field ℤ (Lie N) → ℝ) (B₀ B : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (hB : ∀ f, f ∉ S → B f = 0) (n : ℕ) (hG : SmoothSlicesAt n G B₀) :
    taylorCoeff n (fun s => G (B₀ + s • B)) =
      (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ, dirDeriv G B₀ fs fun i => B (fs i) := by
  classical
  set K := S.card
  set l : Fin K → Link ℤ := fun i => (S.equivFin.symm i : Link ℤ)
  have hl : Function.Injective l := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
  have hlS : ∀ i, l i ∈ S := fun i => (S.equivFin.symm i).2
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (l i) (B (l i))
  have hsumX : ∑ i, X i = B := by
    rw [eq_sum_atLink S B hB]
    refine (Finset.sum_bij (fun i _ => l i) (fun i _ => hlS i) (fun i _ j _ h => hl h) ?_ ?_)
    · intro f hf
      exact ⟨S.equivFin ⟨f, hf⟩, Finset.mem_univ _, by simp [l]⟩
    · intro i _; rfl
  set φ := YMFlow.Lib.Taylor.sliceX_TaylorRules G B₀ X
  have hφ : ContDiffAt ℝ n φ 0 := by
    exact hG K l (fun i => B (l i))
  set L : ℝ →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (fun _ => 1)
  have hline : (fun s : ℝ => G (B₀ + s • B)) = fun s => φ (0 + L s) := by
    funext s
    simp only [φ, YMFlow.Lib.Taylor.sliceX_TaylorRules, zero_add, L, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    rw [← Finset.smul_sum, hsumX]
  have h1 : iteratedDeriv n (fun s : ℝ => G (B₀ + s • B)) 0 =
      ∑ ι : Fin n → Fin K, iteratedFDeriv ℝ n φ 0 (fun m => Pi.single (ι m) 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hline,
      iteratedFDeriv_comp_affine L (by simpa using hφ)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
    have hL1 : L 1 = ∑ i : Fin K, (Pi.single i (1 : ℝ) : Fin K → ℝ) := by
      funext j
      simp [L, Finset.sum_apply, Pi.single_apply]
    simp only [hL1]
    rw [ContinuousMultilinearMap.map_sum]
  have h2 : ∀ ι : Fin n → Fin K, iteratedFDeriv ℝ n φ 0 (fun m => Pi.single (ι m) 1) =
      dirDeriv G B₀ (l ∘ ι) fun i => B ((l ∘ ι) i) := by
    intro ι
    have := YMFlow.Lib.Taylor.iteratedFDeriv_sliceX_sub_ev_TaylorRules G B₀ X ι 0 (by simpa using hφ)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at this
    rw [← this]
    rfl
  have h3 : ∑' fs : Fin n → Link ℤ, dirDeriv G B₀ fs (fun i => B (fs i)) =
      ∑ ι : Fin n → Fin K, dirDeriv G B₀ (l ∘ ι) fun i => B ((l ∘ ι) i) := by
    rw [tsum_eq_sum (s := Finset.univ.image fun ι : Fin n → Fin K => l ∘ ι)]
    · rw [Finset.sum_image]
      intro ι _ ι' _ h
      funext m
      exact hl (congrFun h m)
    · intro fs hfs
      have : ∃ k, fs k ∉ S := by
        by_contra hc
        push Not at hc
        apply hfs
        refine Finset.mem_image.2 ⟨fun m => S.equivFin ⟨fs m, hc m⟩, Finset.mem_univ _, ?_⟩
        funext m
        simp [l]
      obtain ⟨k, hk⟩ := this
      exact dirDeriv_zero_dir G B₀ fs _ k (hB _ hk) (hG n fs _)
  unfold taylorCoeff
  rw [h1, h3, div_eq_inv_mul]
  exact congrArg _ (Finset.sum_congr rfl fun ι _ => h2 ι)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem fderiv_apply_eq_zero_of_invariant (g : E → G) (v : E)
    (hg : ∀ (x : E) (c : ℝ), g (x + c • v) = g x) (x : E) : fderiv ℝ g x v = 0 := by
  by_cases hd : DifferentiableAt ℝ g x
  · have h1 : HasDerivAt (fun c : ℝ => x + c • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasDerivAt (fun c : ℝ => g (x + c • v)) (fderiv ℝ g x v) 0 := by
      have : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
      exact this.comp_hasDerivAt (0 : ℝ) h1
    have h3 : (fun c : ℝ => g (x + c • v)) = fun _ => g x := funext fun c => hg x c
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const 0 (g x))
  · simp [fderiv_zero_of_not_differentiableAt hd]

theorem iteratedFDeriv_eq_zero_of_invariant (f : E → G) (v : E)
    (hf : ∀ (x : E) (c : ℝ), f (x + c • v) = f x) :
    ∀ (n : ℕ) (x : E) (m : Fin n → E), (∃ i, m i = v) → iteratedFDeriv ℝ n f x m = 0 := by
  have hinv : ∀ (n : ℕ) (x : E) (c : ℝ),
      iteratedFDeriv ℝ n f (x + c • v) = iteratedFDeriv ℝ n f x := by
    intro n x c
    rw [← iteratedFDeriv_comp_add_right]
    congr 1
    funext y
    exact hf y c
  intro n
  induction n with
  | zero => intro x m ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    intro x m ⟨i, hi⟩
    rw [iteratedFDeriv_succ_apply_left]
    induction i using Fin.cases with
    | zero =>
      rw [hi, fderiv_apply_eq_zero_of_invariant _ v (hinv n) x]
      rfl
    | succ i =>
      by_cases hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x
      · rw [← fderiv_continuousMultilinear_apply_const_apply hd]
        have : (fun y => iteratedFDeriv ℝ n f y (Fin.tail m)) = fun _ => 0 :=
          funext fun y => ih y _ ⟨i, hi⟩
        rw [this]
        simp
      · simp [fderiv_zero_of_not_differentiableAt hd]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
variable {N : ℕ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- The Taylor kernel of a function of the mixed field which depends only on the components in `S`
vanishes at slots outside `S`. -/
theorem taylorKernel_eq_zero_of_dep (g : (Fi ⊕ Co → Lie N) → ℝ) (S : Set (Fi ⊕ Co))
    (hg : ∀ X Y : Fi ⊕ Co → Lie N, (∀ k ∈ S, X k = Y k) → g X = g Y) {d : ℕ}
    (s : Fin d → MSlot Fi Co N) (hs : ∃ i, (s i).1 ∉ S) : taylorKernel g d s = 0 := by
  obtain ⟨i, hi⟩ := hs
  unfold taylorKernel
  rw [iteratedFDeriv_eq_zero_of_invariant _ (Pi.single i 1) _ d 0 _ ⟨i, rfl⟩, mul_zero]
  intro t c
  apply hg
  intro k hk
  have hki : k ≠ (s i).1 := fun h => hi (h ▸ hk)
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases h : i' = i
  · subst h
    simp [hki]
  · simp [Pi.single_apply, h]

/-- The contrapositive: a nonzero Taylor kernel has all its slots in `S`. -/
theorem mem_of_taylorKernel_ne_zero (g : (Fi ⊕ Co → Lie N) → ℝ) (S : Set (Fi ⊕ Co))
    (hg : ∀ X Y : Fi ⊕ Co → Lie N, (∀ k ∈ S, X k = Y k) → g X = g Y) {d : ℕ}
    (s : Fin d → MSlot Fi Co N) (hs : taylorKernel g d s ≠ 0) (i : Fin d) : (s i).1 ∈ S := by
  by_contra h
  exact hs (taylorKernel_eq_zero_of_dep g S hg s ⟨i, h⟩)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The linear map `X ↦ D^{k+1}T(0)[P,…,P,ιX]`. -/
def slotL (T : E → ℝ) (k : ℕ) (P : E) (ι : G →L[ℝ] E) : G →L[ℝ] ℝ :=
  ((iteratedFDeriv ℝ (k + 1) T 0).toContinuousLinearMap (Fin.snoc (fun _ => P) 0) (Fin.last k)).comp ι

theorem slotL_apply (T : E → ℝ) (k : ℕ) (P : E) (ι : G →L[ℝ] E) (X : G) :
    slotL T k P ι X = iteratedFDeriv ℝ (k + 1) T 0 (Fin.snoc (fun _ => P) (ι X)) := by
  simp [slotL, Fin.update_snoc_last]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ι ι' ι'' : Type}

/-- `exp(twA)P` modulo `t³`. -/
def rexp [Fintype ι] (w : ℝ) (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ) : Fin 3 → Matrix ι ι' ℝ :=
  ![P 0, P 1 + w • (A * P 0), P 2 + w • (A * P 1) + (w ^ 2 / 2) • (A * (A * P 0))]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ι ι' ι'' : Type}
variable [Fintype ι] (w : ℝ) (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ)

theorem rexp_0 : rexp w A P 0 = P 0 := rfl

theorem rexp_1 : rexp w A P 1 = P 1 + w • (A * P 0) := rfl

theorem rexp_2 : rexp w A P 2 = P 2 + w • (A * P 1) + (w ^ 2 / 2) • (A * (A * P 0)) := rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ι ι' ι'' : Type}

theorem rexp_rexp [Fintype ι] (w w' : ℝ) (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ) :
    rexp w A (rexp w' A P) = rexp (w + w') A P := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · simp only [rexp_0]
  · simp only [rexp_0, rexp_1, add_smul]; abel
  · simp only [rexp_0, rexp_1, rexp_2, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    module

theorem rexp_zero [Fintype ι] (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ) : rexp 0 A P = P := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp [rexp_0, rexp_1, rexp_2]

theorem wr_zero (z : Pt ℤ) : YMFlow.Lib.OneStep.wr 0 z = (z 0 : ℝ) * (z 1 : ℝ) / 2 := by
  simp [YMFlow.Lib.OneStep.wr]; ring

/-- The stated `covCoeff` is `rexp`. -/
theorem covCoeff_eq [Fintype ι] (A : Matrix ι ι ℝ) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (y z : Pt ℤ)
    (n : Fin 3) : covCoeff A Oz y z n = rexp (YMFlow.Lib.OneStep.wr y z) A (Oz z) n := by
  fin_cases n
  · simp [covCoeff, rexp_0, Fin.sum_univ_three]
  · simp only [covCoeff, Fin.sum_univ_three]
    simp [rexp_1, YMFlow.Lib.OneStep.wr]
  · simp only [covCoeff, Fin.sum_univ_three]
    simp [rexp_2, YMFlow.Lib.OneStep.wr, Function.iterate_succ, Function.comp]

/-- **The covariance criterion**: intertwining coefficients, exponential decay, and the kernel in the form
`rexp (YMFlow.Lib.OneStep.wr y z) adE (Oz z)`. -/
theorem isCovariantWith_of [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hint : ∀ z n, adE * Oz z n = Oz z n * adE')
    (hdec : ∃ c C : ℝ, 0 < c ∧ ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0)))
    (hO : ∀ y z n, O n y (y + z) = rexp (YMFlow.Lib.OneStep.wr y z) adE (Oz z) n) :
    O.IsCovariantWith adE adE' Oz := by
  refine ⟨fun z n => ?_, hdec, fun y z n => ?_⟩
  · simp [adOp, hint]
  · rw [covCoeff_eq]; exact hO y z n

/-- The coefficients of a covariant `t`-kernel are those of its row `y = 0`. -/
theorem coeff_eq [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (z : Pt ℤ) : Oz z = rexp (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) adE (fun n => O n 0 z) := by
  have h1 : (fun n => O n 0 z) = rexp (YMFlow.Lib.OneStep.wr 0 z) adE (Oz z) := by
    funext n
    have := h.2.2 0 z n
    rw [zero_add, covCoeff_eq] at this
    exact this
  rw [h1, rexp_rexp, wr_zero, neg_add_cancel, rexp_zero]

/-- A decay bound may be taken with `C ≥ 0`. -/
theorem decay_nonneg {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : ∃ c C : ℝ, 0 < c ∧ ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0)) := by
  obtain ⟨c, C, hc, hC⟩ := h
  refine ⟨c, max C 0, hc, le_max_right _ _, fun z n i j => (hC z n i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Sums of covariant `t`-kernels. -/
theorem isCovariantWith_add [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O O' : TKernel ι ι'} {Oz Oz' : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) (h' : O'.IsCovariantWith adE adE' Oz') :
    (O + O').IsCovariantWith adE adE' (Oz + Oz') := by
  obtain ⟨c, C, hc, hC0, hC⟩ := decay_nonneg h.2.1
  obtain ⟨c', C', hc', hC0', hC'⟩ := decay_nonneg h'.2.1
  refine ⟨fun z n => ?_, ⟨min c c', C + C', lt_min hc hc', fun z n i j => ?_⟩, fun y z n => ?_⟩
  · have h1 := h.1 z n
    have h2 := h'.1 z n
    simp only [adOp, sub_eq_zero] at h1 h2 ⊢
    simp [Matrix.mul_add, Matrix.add_mul, h1, h2]
  · simp only [Pi.add_apply, Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((hC z n i j).trans (mul_le_mul_of_nonneg_left (YMFlow.Lib.Misc.exp_mono_le (min_le_left _ _) _) hC0))
      ((hC' z n i j).trans (mul_le_mul_of_nonneg_left (YMFlow.Lib.Misc.exp_mono_le (min_le_right _ _) _) hC0'))
  · have h1 := h.2.2 y z n
    have h2 := h'.2.2 y z n
    simp only [Pi.add_apply, h1, h2, covCoeff_eq]
    fin_cases n <;> simp [rexp_0, rexp_1, rexp_2, Matrix.mul_add] <;> module

/-- A constant `t`-kernel: the matrix `M` on the diagonal at order `t⁰`. -/
theorem isCovariantWith_const [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} (M : Matrix ι ι' ℝ) (hM : adE * M = M * adE')
    (hO : ∀ n y y', O n y y' = if n = 0 ∧ y = y' then M else 0) :
    O.IsCovariantWith adE adE' (fun z n => if z = 0 ∧ n = 0 then M else 0) := by
  refine isCovariantWith_of (fun z n => ?_) ?_ (fun y z n => ?_)
  · split_ifs <;> simp [hM]
  · refine ⟨1, ∑ i, ∑ j, |M i j|, one_pos, fun z n i j => ?_⟩
    split_ifs with hz
    · obtain ⟨rfl, -⟩ := hz
      rw [YMFlow.Lib.LatticeSym.pdist_self']
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      calc |M i j| ≤ ∑ j', |M i j'| :=
            Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', |M i' j'| :=
            Finset.single_le_sum (f := fun i' => ∑ j', |M i' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · simp only [Matrix.zero_apply, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.exp_pos _).le
  · rw [hO]
    by_cases hz : z = 0
    · subst hz
      fin_cases n <;> simp [rexp_0, rexp_1, rexp_2, YMFlow.Lib.OneStep.wr]
    · have : y ≠ y + z := fun h => hz (by simpa using h.symm)
      fin_cases n <;> simp [rexp_0, rexp_1, rexp_2, hz, this]

theorem constCov_of [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} (M : Matrix ι ι' ℝ) (hM : adE * M = M * adE')
    (hO : ∀ n y y', O n y y' = if n = 0 ∧ y = y' then M else 0) : M2.ConstCov adE adE' O := by
  refine ⟨_, isCovariantWith_const M hM hO, fun z n hzn => ?_⟩
  rcases hzn with h | h <;> simp [h]

theorem adIdx_transpose {κ : Type} [DecidableEq κ] (X : Lie N) (rest : ι → κ) (lie : ι → LieIdx N) :
    (M2.adIdx X rest lie).transpose = -M2.adIdx X rest lie := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, M2.adIdx]
  have h := congrFun (congrFun (YMFlow.Lib.SUChart.adMat_transpose X) (lie i)) (lie j)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  by_cases hij : rest i = rest j
  · rw [if_pos hij.symm, if_pos hij, h]
  · rw [if_neg (Ne.symm hij), if_neg hij, neg_zero]

theorem adCell_transpose (X : Lie N) (b : ℕ) : (M2.adCell X b).transpose = -M2.adCell X b :=
  adIdx_transpose X _ _

theorem adFree_transpose (X : Lie N) (b : ℕ) : (M2.adFree X b).transpose = -M2.adFree X b :=
  adIdx_transpose X _ _

theorem adFun_transpose (X : Lie N) (b : ℕ) : (M2.adFun X b).transpose = -M2.adFun X b :=
  adIdx_transpose X _ _

theorem adInt_transpose (X : Lie N) (b : ℕ) : (M2.adInt X b).transpose = -M2.adInt X b :=
  adIdx_transpose X _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The sum over tuples of a product is the power of the sum. -/
theorem tsum_pi_prod {α : Type} (g : α → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ m : ℕ, ∑' x : Fin m → α, ∏ i, g (x i) = (∑' a, g a) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := tsum_pi_prod g hg hg0 m
    have hs := YMFlow.Lib.Series.summable_pi_prod_TaylorRules g hg hg0 m
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).tsum_eq]
    have e : ∀ p : α × (Fin m → α), ∏ i, g (Fin.consEquiv (fun _ : Fin (m + 1) => α) p i) =
        g p.1 * ∏ i, g (p.2 i) := fun p => by simp [Fin.prod_univ_succ, Fin.consEquiv]
    simp only [e]
    have hn1 : Summable fun a => ‖g a‖ := hg.congr fun a => (Real.norm_of_nonneg (hg0 a)).symm
    have hn2 : Summable fun x : Fin m → α => ‖∏ i, g (x i)‖ :=
      hs.congr fun x => (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hg0 _)).symm
    rw [← tsum_mul_tsum_of_summable_norm hn1 hn2, ih, pow_succ, mul_comm]

/-- The field `B` on the links whose base point has distance at most `R` from the origin, `0` elsewhere. -/
def cutF {M : Type} [Zero M] (R : ℕ) (B : Field ℤ M) : Field ℤ M := fun f =>
  if pdist f.1 0 ≤ R then B f else 0

/-- The links whose base point has distance at most `R` from the origin. -/
def ballF (R : ℕ) : Finset (Link ℤ) :=
  (Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ

theorem pdist_le_of_mem_ballF {R : ℕ} {f : Link ℤ} : f ∈ ballF R ↔ pdist f.1 0 ≤ R := by
  simp only [ballF, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
  unfold pdist
  rw [Finset.sup_le_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_implies, CoordAbs.cabs, Pi.zero_apply, sub_zero]
  omega

theorem cutF_support {M : Type} [Zero M] (R : ℕ) (B : Field ℤ M) (f : Link ℤ) (hf : f ∉ ballF R) :
    cutF R B f = 0 := by
  rw [pdist_le_of_mem_ballF] at hf
  simp [cutF, hf]

theorem norm_cutF_le {M : Type} [NormedAddCommGroup M] (R : ℕ) (B : Field ℤ M) (f : Link ℤ) :
    ‖cutF R B f‖ ≤ ‖B f‖ := by
  unfold cutF; split_ifs <;> simp

theorem cutF_eventually {M : Type} [Zero M] (B : Field ℤ M) (f : Link ℤ) :
    ∀ᶠ R : ℕ in atTop, cutF R B f = B f :=
  eventually_atTop.2 ⟨pdist f.1 0, fun R hR => by simp [cutF, hR]⟩

/-- The bound of the terms of an insertion, by decay from the anchor and polynomial growth. -/
theorem term_le {G : Field ℤ (Lie N) → ℝ} {x : Pt ℤ} {n : ℕ} {c C : ℝ} (hG : YMFlow.M2.CoeffBound G 0 ![x] n c C)
    {B : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}
    (hB : ∀ f, ‖B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ q) (fs : Fin n → Link ℤ) :
    |dirDeriv G 0 fs fun i => B (fs i)| ≤ |C| * CA ^ n *
      (Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
        ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) := by
  refine (hG.2 fs _).trans ?_
  have hp : ∏ i, ‖B (fs i)‖ ≤ CA ^ n * ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q := by
    calc ∏ i, ‖B (fs i)‖ ≤ ∏ i, (CA * (1 + (pdist (fs i).1 0 : ℝ)) ^ q) :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hB _
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc C * Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) * ∏ i, ‖B (fs i)‖
      ≤ |C| * Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) * ∏ i, ‖B (fs i)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ |C| * Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
          (CA ^ n * ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ}

/-- `M ↦ Re tr M` as a continuous real linear map. -/
def retr (N : ℕ) : YMFlow.Lib.SUChart.Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.trace.re
      map_add' := fun _ _ => by simp [Matrix.trace_add]
      map_smul' := fun _ _ => by simp [Matrix.trace_smul] }

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ}
variable {ι : Type}
variable [Fintype ι]

/-- `exp(-γ Σ_e ρ(V_e))`. -/
def Psi (γ : ℝ) (V : ι → SU N) : ℝ := Real.exp (-(γ * ∑ e, YMFlow.rho (V e)))

/-- The function `(a, M) ↦ exp(-γ Σ_e (1 - N⁻¹ Re tr(exp(a_e) M_e)))` on the ambient matrices. -/
def Phi_ExactStep (γ : ℝ) (p : (ι → Lie N) × (ι → YMFlow.Lib.SUChart.Mat N)) : ℝ :=
  Real.exp (-(γ * ∑ e, (1 - retr N (NormedSpace.exp (YMFlow.Lib.SUChart.iota N (p.1 e)) * p.2 e) / N)))

theorem contDiff_Phi (γ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (YMFlow.Lib.Taylor.Phi_ExactStep (N := N) (ι := ι) γ) := by
  unfold YMFlow.Lib.Taylor.Phi_ExactStep
  refine Real.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun e _ => ?_)).neg
  refine contDiff_const.sub (ContDiff.div_const ((retr N).contDiff.comp (ContDiff.mul ?_ ?_)) _)
  · exact YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp
      ((contDiff_apply ℝ (Lie N) e).comp contDiff_fst))
  · exact (contDiff_apply ℝ (YMFlow.Lib.SUChart.Mat N) e).comp contDiff_snd

theorem Psi_expMul (γ : ℝ) (a : ι → Lie N) (V : ι → SU N) :
    Psi γ (HS.expMul a V) = YMFlow.Lib.Taylor.Phi_ExactStep γ (a, YMFlow.Lib.SUChart.cf V) := rfl

theorem contDiff_Psi (γ : ℝ) (V : ι → SU N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun a : ι → Lie N => Psi γ (HS.expMul a V)) := by
  have h : ContDiff ℝ n (fun a : ι → Lie N => YMFlow.Lib.Taylor.Phi_ExactStep (N := N) γ (a, YMFlow.Lib.SUChart.cf V)) :=
    (contDiff_Phi γ).comp (contDiff_id.prodMk contDiff_const)
  have e : (fun a : ι → Lie N => Psi γ (HS.expMul a V)) = fun a => YMFlow.Lib.Taylor.Phi_ExactStep γ (a, YMFlow.Lib.SUChart.cf V) :=
    funext fun a => Psi_expMul γ a V
  rw [e]; exact h

theorem continuous_iteratedFDeriv_Psi (γ : ℝ) (k : ℕ) :
    Continuous fun p : (ι → Lie N) × (ι → SU N) =>
      iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x p.2)) p.1 := by
  have h := (continuous_iteratedFDeriv_slice (contDiff_Phi (N := N) (ι := ι) γ) k).comp
    (continuous_fst.prodMk (YMFlow.Lib.SUChart.continuous_cf.comp continuous_snd) :
      Continuous fun p : (ι → Lie N) × (ι → SU N) => (p.1, YMFlow.Lib.SUChart.cf p.2))
  have e : (fun p : (ι → Lie N) × (ι → SU N) =>
      iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x p.2)) p.1) =
      fun p => iteratedFDeriv ℝ k (fun x => YMFlow.Lib.Taylor.Phi_ExactStep γ (x, YMFlow.Lib.SUChart.cf p.2)) p.1 := by
    simp_rw [Psi_expMul]
  rw [e]; exact h

/-- The derivatives of `a ↦ Psi γ (e^a V)` are bounded for `‖a‖ ≤ R`, uniformly in `V`. -/
theorem exists_bound_Psi (N : ℕ) (ι : Type) [Fintype ι] (γ R : ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ a : ι → Lie N, ‖a‖ ≤ R → ∀ V : ι → SU N,
      ‖iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x V)) a‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : ι → Lie N) R ×ˢ (Set.univ : Set (ι → SU N))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedFDeriv_Psi (N := N) (ι := ι) γ k).continuousOn
  exact ⟨B, fun a ha V => hB (a, V) ⟨by simpa using ha, Set.mem_univ _⟩⟩

theorem Gabs_expMul {Z : Type} [MeasurableSpace Z] (P : Measure Z) (γ : ℝ) (W : Z → ι → SU N)
    (a : ι → Lie N) (V : ι → SU N) :
    YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V) =
      ∫ z, Psi γ (HS.expMul a (fun e => V e * W z e)) ∂P := by
  unfold YMFlow.Lib.Haar.Gabs Psi HS.expMul
  simp only [mul_assoc]

theorem measurable_iteratedFDeriv_Psi {Z : Type} [MeasurableSpace Z] (P : Measure Z) (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (k : ℕ) (a : ι → Lie N) :
    AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x (W z))) a) P := by
  have h0 : Continuous fun U : ι → SU N => ((a, U) : (ι → Lie N) × (ι → SU N)) :=
    continuous_const.prodMk continuous_id
  have h1 := ((continuous_iteratedFDeriv_Psi γ k).comp h0).stronglyMeasurable
  have h2 := h1.comp_measurable hW
  have e : (fun z => iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x (W z))) a) =
      ((fun p : (ι → Lie N) × (ι → SU N) =>
        iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x p.2)) p.1) ∘ fun U => (a, U)) ∘ W := by
    funext z
    simp only [Function.comp_apply]
  rw [e]
  exact h2.aestronglyMeasurable

theorem Psi_param {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (R : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun a => ∫ z, Psi γ (HS.expMul a (W z)) ∂P) (Metric.ball 0 R) ∧
      ∀ a ∈ Metric.ball (0 : ι → Lie N) R, ∀ k ≤ n,
        iteratedFDeriv ℝ k (fun a => ∫ z, Psi γ (HS.expMul a (W z)) ∂P) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x (W z))) a ∂P := by
  refine param_contDiff (ι → Lie N) P (Metric.ball 0 R) Metric.isOpen_ball n ℝ
    (fun a z => Psi γ (HS.expMul a (W z))) (fun z => contDiff_Psi γ _) ?_ ?_
  · intro k _ a _
    exact measurable_iteratedFDeriv_Psi P γ hW k a
  · intro k _
    obtain ⟨B, hB⟩ := exists_bound_Psi N ι γ R k
    exact ⟨B, fun z a ha => hB a (le_of_lt (by simpa using ha)) _⟩

theorem Gabs_param {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (V : ι → SU N) (R : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun a => YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V)) (Metric.ball 0 R) ∧
      ∀ a ∈ Metric.ball (0 : ι → Lie N) R, ∀ k ≤ n,
        iteratedFDeriv ℝ k (fun a => YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V)) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => Psi γ (HS.expMul x (fun e => V e * W z e))) a ∂P := by
  have hV : Measurable fun z => fun e => V e * W z e :=
    measurable_pi_lambda _ fun e => measurable_const.mul ((measurable_pi_apply e).comp hW)
  have e : (fun a => YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V)) =
      fun a => ∫ z, Psi γ (HS.expMul a (fun e => V e * W z e)) ∂P :=
    funext fun a => Gabs_expMul P γ W a V
  rw [e]
  exact Psi_param P γ hV R n

theorem contDiff_Gabs {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (V : ι → SU N) :
    ContDiff ℝ ∞ (fun a : ι → Lie N => YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V)) := by
  refine contDiff_infty.2 fun n => contDiff_iff_contDiffAt.2 fun a => ?_
  exact (Gabs_param P γ hW V (‖a‖ + 1) n).1.contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-- The derivatives at `0` of `a ↦ G(e^a V)` are bounded by a constant which depends only on `γ`, the
links, `N` and the order. -/
theorem bound_Gabs (N : ℕ) (ι : Type) [Fintype ι] (γ : ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ (Z : Type) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (W : Z → ι → SU N), Measurable W → ∀ V : ι → SU N,
        ‖iteratedFDeriv ℝ k (fun a => YMFlow.Lib.Haar.Gabs P γ W (HS.expMul a V)) 0‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_Psi N ι γ 0 k
  refine ⟨B, fun Z _ P _ W hW V => ?_⟩
  rw [(Gabs_param P γ hW V 1 k).2 0 (by simp) k le_rfl]
  refine (norm_integral_le_of_norm_le_const (μ := P) (C := B)
    (Eventually.of_forall fun z => hB 0 (by simp) _)).trans ?_
  simp

theorem Gabs_bounds {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 ≤ γ) {W : Z → ι → SU N} (hW : Measurable W) (V : ι → SU N) :
    Real.exp (-(γ * (2 * Fintype.card ι))) ≤ YMFlow.Lib.Haar.Gabs P γ W V ∧ YMFlow.Lib.Haar.Gabs P γ W V ≤ 1 := by
  have hb : ∀ z, Real.exp (-(γ * (2 * Fintype.card ι))) ≤
      Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W z e))) ∧ Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W z e))) ≤ 1 := by
    intro z
    obtain ⟨h0, h2⟩ := YMFlow.Lib.Haar.sum_rho_mem_Icc fun e => V e * W z e
    exact ⟨Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 hγ)),
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ h0))⟩
  have hm : Measurable fun z => Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W z e))) := by
    have : Measurable fun x => ∑ e, YMFlow.rho (V e * W x e) :=
      Finset.measurable_sum _ fun e _ => (YMFlow.continuous_rho N).measurable.comp
        (measurable_const.mul ((measurable_pi_apply e).comp hW))
    fun_prop
  have hi : Integrable (fun z => Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W z e)))) P :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hb z).2)
  constructor
  · have := integral_mono (integrable_const _) hi fun z => (hb z).1
    simpa [YMFlow.Lib.Haar.Gabs] using this
  · have := integral_mono hi (integrable_const _) fun z => (hb z).2
    simpa [YMFlow.Lib.Haar.Gabs] using this

/-- A family of functions of the field which are smooth in the exponential chart at every field, with
derivatives at `0` bounded uniformly in the parameter and in the field. -/
structure RegFam {X : Type} (p : X → (ι → SU N) → ℝ) : Prop where
  smooth : ∀ x V, ContDiff ℝ ∞ (fun a : ι → Lie N => p x (HS.expMul a V))
  bound : ∀ k : ℕ, ∃ C : ℝ, ∀ x V,
    ‖iteratedFDeriv ℝ k (fun a : ι → Lie N => p x (HS.expMul a V)) 0‖ ≤ C

theorem regFam_Gabs {X Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (γ : ℝ)
    {W : X → Z → ι → SU N} (hW : ∀ x, Measurable (W x)) :
    RegFam fun (x : X) V => YMFlow.Lib.Haar.Gabs P γ (W x) V :=
  ⟨fun x V => contDiff_Gabs P γ (hW x) V, fun k => by
    obtain ⟨B, hB⟩ := bound_Gabs N ι γ k
    exact ⟨B, fun x V => hB Z P (W x) (hW x) V⟩⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.RegFam

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ}
variable {ι : Type}
variable [Fintype ι]

theorem const_mul {X : Type} {p : X → (ι → SU N) → ℝ} (h : RegFam p) (c : ℝ) :
    RegFam fun x V => c * p x V := by
  refine ⟨fun x V => contDiff_const.mul (h.smooth x V), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.bound k
  refine ⟨|c| * C, fun x V => ?_⟩
  have e := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) (x := (0 : ι → Lie N)) (i := k)
    ((h.smooth x V).of_le (by exact_mod_cast le_top)).contDiffAt
  have e' : iteratedFDeriv ℝ k (fun a : ι → Lie N => c * p x (HS.expMul a V)) 0 =
      c • iteratedFDeriv ℝ k (fun a : ι → Lie N => p x (HS.expMul a V)) 0 := e
  rw [e', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x V) (abs_nonneg _)

end YMFlow.Lib.Taylor.RegFam

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ}
variable {ι : Type}
variable [Fintype ι]

theorem contDiffOn_neg_log : ContDiffOn ℝ ∞ (fun y : ℝ => -Real.log y) (Set.Ioi 0) :=
  (Real.contDiffOn_log.mono fun y (hy : 0 < y) => by simpa using hy.ne').neg

/-- The derivatives of `-log` up to the order `n` are bounded on `[c, A]`, `c > 0`. -/
theorem exists_bound_log {c : ℝ} (hc : 0 < c) (A : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ i ≤ n, ∀ y ∈ Set.Icc c A,
      ‖iteratedFDerivWithin ℝ i (fun y : ℝ => -Real.log y) (Set.Ioi 0) y‖ ≤ C := by
  have h1 : ∀ i : ℕ, ∃ C : ℝ, ∀ y ∈ Set.Icc c A,
      ‖iteratedFDerivWithin ℝ i (fun y : ℝ => -Real.log y) (Set.Ioi 0) y‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((contDiffOn_neg_log.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
        isOpen_Ioi.uniqueDiffOn).mono fun y hy => hc.trans_le hy.1)
  choose C hC using h1
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, fun i hi y hy => ?_⟩
  exact ((hC i y hy).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.RegFam

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ}
variable {ι : Type}
variable [Fintype ι]

theorem neg_log {X : Type} {p : X → (ι → SU N) → ℝ} (h : RegFam p) {c A : ℝ} (hc : 0 < c)
    (hp : ∀ x V, c ≤ p x V ∧ p x V ≤ A) : RegFam fun x V => -Real.log (p x V) := by
  have hmaps : ∀ x V, Set.MapsTo (fun a : ι → Lie N => p x (HS.expMul a V)) Set.univ (Set.Ioi 0) :=
    fun x V a _ => hc.trans_le (hp x _).1
  refine ⟨fun x V => ((h.smooth x V).log fun a => (hmaps x V (Set.mem_univ a)).ne').neg,
    fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_log hc A k
  choose D hD using h.bound
  set D' : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |D i| with hD'
  have h0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), |D i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨k.factorial * C * D' ^ k, fun x V => ?_⟩
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := ∞) (n := k) (s := Set.univ)
    (t := Set.Ioi 0) (x := (0 : ι → Lie N)) (g := fun y : ℝ => -Real.log y)
    (f := fun a : ι → Lie N => p x (HS.expMul a V)) contDiffOn_neg_log
    (h.smooth x V).contDiffOn (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ
    (hmaps x V) (Set.mem_univ _) (C := C) (D := D') (fun i hi => hC i hi _ (hp x _)) ?_
  · rw [iteratedFDerivWithin_univ] at key
    exact key
  · intro i hi1 hi2
    rw [iteratedFDerivWithin_univ]
    have h1 : |D i| ≤ ∑ i ∈ Finset.range (k + 1), |D i| := Finset.single_le_sum
      (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    calc _ ≤ D i := hD i x V
      _ ≤ D' := by linarith [le_abs_self (D i)]
      _ ≤ D' ^ i := le_self_pow₀ (by linarith) (by omega)

end YMFlow.Lib.Taylor.RegFam

namespace YMFlow.Lib.Taylor

open Filter Asymptotics Polynomial
open scoped Topology

/-- `u(x) = Σ_{i'=1}^q a_{i'} x^{i'}` as a polynomial. -/
def uPoly (q : ℕ) (a : ℕ → ℝ) : ℝ[X] := ∑ i' ∈ Finset.Icc 1 q, C (a i') * X ^ i'

theorem uPoly_eval (q : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (uPoly q a).eval x = ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i' := by
  simp [uPoly, eval_finsetSum]

theorem uPoly_coeff (q : ℕ) (a : ℕ → ℝ) (d : ℕ) :
    (uPoly q a).coeff d = if d ∈ Finset.Icc 1 q then a d else 0 := by
  simp only [uPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq _ _ _

theorem sum_zero_pow (q : ℕ) (a : ℕ → ℝ) : ∑ i' ∈ Finset.Icc 1 q, a i' * (0 : ℝ) ^ i' = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [Finset.mem_Icc] at hi
    simp [zero_pow (by omega : i ≠ 0)]

/-- The function `F_h` is smooth at `0`. -/
theorem coup_contDiffAt (q : ℕ) (a : ℕ → ℝ) (h : ℕ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x : ℝ => (1 + ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i') ^ ((1 : ℤ) - h)) 0 := by
  have h0 : (1 + ∑ i' ∈ Finset.Icc 1 q, a i' * (0 : ℝ) ^ i') ≠ 0 := by
    rw [sum_zero_pow]; norm_num
  exact (contDiffAt_zpow' ((1 : ℤ) - h) h0 n).comp (0 : ℝ)
    (f := fun x : ℝ => 1 + ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i') (by fun_prop)

theorem coupCoeff_zero (q : ℕ) (a : ℕ → ℝ) (h : ℕ) : M2.coupCoeff q a h 0 = 1 := by
  simp [M2.coupCoeff, taylorCoeff, sum_zero_pow]

theorem coupCoeff_zero_left (q : ℕ) (a : ℕ → ℝ) (i : ℕ) (h1 : 1 ≤ i) (hq : i ≤ q) :
    M2.coupCoeff q a 0 i = a i := by
  unfold M2.coupCoeff
  have hP : (fun x : ℝ => (1 + ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i') ^ ((1 : ℤ) - (0 : ℕ)) -
      (1 + uPoly q a).eval x) =o[𝓝 (0 : ℝ)] fun x => x ^ i := by
    refine (isLittleO_zero (fun x : ℝ => x ^ i) (𝓝 (0 : ℝ))).congr_left fun x => ?_
    simp [uPoly_eval]
  rw [taylorCoeff_eq_of_isLittleO (coup_contDiffAt q a 0 i) _ hP le_rfl, coeff_add, uPoly_coeff,
    coeff_one, if_neg (by omega), if_pos (Finset.mem_Icc.2 ⟨h1, hq⟩), zero_add]

/-- The truncated `u` with variables: `Σ_{k<i} X_k T^{k+1}`. -/
def uVar (i : ℕ) : (MvPolynomial (Fin i) ℝ)[X] :=
  ∑ k : Fin i, C (MvPolynomial.X k) * X ^ ((k : ℕ) + 1)

theorem uVar_map_coeff (i : ℕ) (a : ℕ → ℝ) {d : ℕ} (hd : d ≤ i) :
    ((uVar i).map (MvPolynomial.eval fun k : Fin i => a ((k : ℕ) + 1))).coeff d =
      if d ∈ Finset.Icc 1 i then a d else 0 := by
  simp only [uVar, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    MvPolynomial.eval_X, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h0 : d = 0
  · subst h0
    rw [if_neg (by simp)]
    exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · rw [if_pos (Finset.mem_Icc.2 ⟨by omega, hd⟩)]
    rw [Fintype.sum_eq_single (⟨d - 1, by omega⟩ : Fin i)]
    · rw [if_pos (by simp; omega)]
      congr 1
      simp; omega
    · intro k hk
      refine if_neg fun h => hk ?_
      ext
      simp; omega

/-- The coefficient of order `i ≤ q` of `Σ_m c_m u^m` only depends on `a_1, …, a_i`. -/
theorem comp_coeff_eq (q i : ℕ) (hi : i ≤ q) (a : ℕ → ℝ) (c : ℕ → ℝ) :
    (∑ m ∈ Finset.range (i + 1), C (c m) * (uPoly q a) ^ m).coeff i =
      (∑ m ∈ Finset.range (i + 1), C (c m) *
        ((uVar i).map (MvPolynomial.eval fun k : Fin i => a ((k : ℕ) + 1))) ^ m).coeff i := by
  set V := (uVar i).map (MvPolynomial.eval fun k : Fin i => a ((k : ℕ) + 1))
  have hdvd : X ^ (i + 1) ∣ uPoly q a - V := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, uPoly_coeff, uVar_map_coeff i a (by omega)]
    by_cases h1 : 1 ≤ d
    · rw [if_pos (Finset.mem_Icc.2 ⟨h1, by omega⟩), if_pos (Finset.mem_Icc.2 ⟨h1, by omega⟩),
        sub_self]
    · rw [if_neg (by simp; omega), if_neg (by simp; omega), sub_self]
  have hdvd' : X ^ (i + 1) ∣ (∑ m ∈ Finset.range (i + 1), C (c m) * (uPoly q a) ^ m) -
      ∑ m ∈ Finset.range (i + 1), C (c m) * V ^ m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hdvd.trans (sub_dvd_pow_sub_pow _ _ m)) _
  have h := (X_pow_dvd_iff.1 hdvd') i (by omega)
  rw [coeff_sub] at h
  linarith

theorem coupCoeff_poly (q h i : ℕ) (hi : i ≤ q) : ∃ p : MvPolynomial (Fin i) ℝ, ∀ a : ℕ → ℝ,
    M2.coupCoeff q a h i = MvPolynomial.eval (fun k : Fin i => a ((k : ℕ) + 1)) p := by
  set φ : ℝ → ℝ := fun y => (1 + y) ^ ((1 : ℤ) - h)
  set c : ℕ → ℝ := fun m => taylorCoeff m φ
  refine ⟨(∑ m ∈ Finset.range (i + 1), C (MvPolynomial.C (c m)) * (uVar i) ^ m).coeff i,
    fun a => ?_⟩
  have hφ : ContDiffAt ℝ i φ 0 := by
    have h0 : (1 + (0 : ℝ)) ≠ 0 := by norm_num
    exact (contDiffAt_zpow' ((1 : ℤ) - h) h0 i).comp (0 : ℝ) (f := fun y : ℝ => 1 + y) (by fun_prop)
  set U := uPoly q a
  have hU0 : U.coeff 0 = 0 := by rw [uPoly_coeff, if_neg (by simp)]
  have hUt : Tendsto (fun x => U.eval x) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have := (U.continuous.tendsto 0)
    rwa [← coeff_zero_eq_eval_zero, hU0] at this
  have hUO : (fun x => U.eval x) =O[𝓝 (0 : ℝ)] fun x => x := by
    have hr : (fun x => (divX U).eval x) =O[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) :=
      ((divX U).continuous.tendsto 0).isBigO_one ℝ
    have := (isBigO_refl (fun x : ℝ => x) (𝓝 (0 : ℝ))).mul hr
    simp only [mul_one] at this
    refine this.congr_left fun x => ?_
    conv_rhs => rw [← divX_mul_X_add U]
    simp [hU0, mul_comm]
  have h1 := ((tp_isLittleO hφ).comp_tendsto hUt).trans_isBigO (hUO.pow i)
  have hP : (fun x : ℝ => (1 + ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i') ^ ((1 : ℤ) - h) -
      (∑ m ∈ Finset.range (i + 1), C (c m) * U ^ m).eval x) =o[𝓝 (0 : ℝ)] fun x => x ^ i := by
    refine h1.congr_left fun x => ?_
    simp only [Function.comp_apply, φ, tp_eval, eval_finsetSum, eval_mul, eval_C, eval_pow,
      uPoly_eval, U, c]
  unfold M2.coupCoeff
  rw [taylorCoeff_eq_of_isLittleO (coup_contDiffAt q a h i) _ hP le_rfl, comp_coeff_eq q i hi a c,
    ← coeff_map]
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    MvPolynomial.eval_C]

theorem coupling_eq (q : ℕ) (a : ℕ → ℝ) (h : ℕ) :
    (fun s : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - h)) =
      (fun x : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * x ^ h') ^ ((1 : ℤ) - h)) ∘
        fun s : ℝ => s ^ 2 := by
  funext s
  simp only [Function.comp_apply, pow_mul]

/-- The factor `(1 + Σ a_{h'} s^{2h'})^{1-h}` of `reproducedCoeff` is smooth at `0`. -/
theorem coupling_contDiffAt (q : ℕ) (a : ℕ → ℝ) (h : ℕ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - h))
      0 := by
  rw [coupling_eq]
  have h2 : ContDiffAt ℝ n (fun x : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * x ^ h') ^ ((1 : ℤ) - h))
      ((fun s : ℝ => s ^ 2) 0) := by
    simpa using coup_contDiffAt q a h n
  exact h2.comp (0 : ℝ) (f := fun s : ℝ => s ^ 2) (by fun_prop)

/-- Its Taylor coefficients are the numbers `a^{(h)}_i` in the even orders. -/
theorem taylorCoeff_coupling (q : ℕ) (a : ℕ → ℝ) (h k : ℕ) :
    taylorCoeff k (fun s : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - h)) =
      if 2 ∣ k then M2.coupCoeff q a h (k / 2) else 0 := by
  rw [coupling_eq]
  exact taylorCoeff_comp_sq (F := fun x : ℝ => (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * x ^ h') ^
    ((1 : ℤ) - h)) (coup_contDiffAt q a h _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The line `s ↦ s v` as a continuous linear map. -/
def rayL (v : E) : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v

theorem rayL_apply (v : E) (s : ℝ) : rayL v s = s • v := by simp [rayL]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iteratedDeriv_rayM {f : E → ℝ} {v : E} {t : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f (t • v)) :
    iteratedDeriv k (fun s => f (s • v)) t = iteratedFDeriv ℝ k f (t • v) (fun _ => v) := by
  have e : (fun s : ℝ => f (s • v)) = f ∘ YMFlow.Lib.Taylor.rayL v := by funext s; simp [YMFlow.Lib.Taylor.rayL_apply]
  have hf' : ContDiffAt ℝ k f (YMFlow.Lib.Taylor.rayL v t) := by rwa [YMFlow.Lib.Taylor.rayL_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv, e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (YMFlow.Lib.Taylor.rayL v) hf' le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, YMFlow.Lib.Taylor.rayL_apply]
  congr 1
  funext _
  simp [YMFlow.Lib.Taylor.rayL_apply]

/-- The derivatives of `σ ↦ DT(σP)δ`. -/
theorem iteratedDeriv_grad_ray {T : E → ℝ} {P δ : E} {σ : ℝ} {k : ℕ}
    (hT : ContDiffAt ℝ (k + 1) T (σ • P)) :
    iteratedDeriv k (fun t => fderiv ℝ T (t • P) δ) σ =
      iteratedFDeriv ℝ (k + 1) T (σ • P) (Fin.snoc (fun _ => P) δ) := by
  have hg : ContDiffAt ℝ k (fun y => fderiv ℝ T y δ) (σ • P) := by
    have : ContDiffAt ℝ k (fderiv ℝ T) (σ • P) := hT.fderiv_right (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ δ).contDiff.contDiffAt.comp _ this
  rw [iteratedDeriv_rayM (f := fun y => fderiv ℝ T y δ) hg, iteratedFDeriv_apply_fderiv hT,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

theorem contDiffAt_grad_ray {T : E → ℝ} {P δ : E} {σ : ℝ} {k : ℕ}
    (hT : ContDiffAt ℝ (k + 1) T (σ • P)) :
    ContDiffAt ℝ k (fun t => fderiv ℝ T (t • P) δ) σ := by
  have hg : ContDiffAt ℝ k (fun y => fderiv ℝ T y δ) (σ • P) := by
    have : ContDiffAt ℝ k (fderiv ℝ T) (σ • P) := hT.fderiv_right (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ δ).contDiff.contDiffAt.comp _ this
  have e : (fun t : ℝ => fderiv ℝ T (t • P) δ) = (fun y => fderiv ℝ T y δ) ∘ YMFlow.Lib.Taylor.rayL P := by
    funext t; simp [YMFlow.Lib.Taylor.rayL_apply]
  rw [e]
  exact (show ContDiffAt ℝ k (fun y => fderiv ℝ T y δ) (YMFlow.Lib.Taylor.rayL P σ) by rwa [YMFlow.Lib.Taylor.rayL_apply]).comp σ
    (YMFlow.Lib.Taylor.rayL P).contDiff.contDiffAt

end YMFlow.Lib.Taylor
