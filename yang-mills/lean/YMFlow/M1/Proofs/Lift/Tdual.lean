module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Lift.Tsym
public import YMFlow.M1.Proofs.Lift.Per
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus02

/-!
# Lift: the block average on `ℓ¹` fields (helper of Lift)

`T = Tker b r` has nonnegative entries and bounded absolute row sums (from (e.tj) at `k = 0`), and
`(T^* g)^(k) = T̂(k)^* ĝ(bk)` for every `g ∈ ℓ¹`: the dual of the plane wave identity.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem hasSum_slice {F : Link ℤ → ℂ} {s : ℂ} (i : Dir) (hF : ∀ e : Link ℤ, e.2 ≠ i → F e = 0)
    (h : HasSum F s) : HasSum (fun x : Pt ℤ => F (x, i)) s := by
  have hinj : Function.Injective (fun x : Pt ℤ => ((x, i) : Link ℤ)) :=
    fun a b h => (Prod.mk.inj h).1
  have hs : ∀ e ∉ Set.range (fun x : Pt ℤ => ((x, i) : Link ℤ)), F e = 0 := by
    intro e he
    have : e.2 ≠ i := fun h' => he ⟨e.1, Prod.ext rfl h'.symm⟩
    exact hF e this
  exact (hinj.hasSum_iff hs).2 h

/-- The plane wave identity in the slice `e.2 = i`, as a sum over the base points. -/
theorem tslice {b r : ℕ} (hP : Symbols.PlaneWave b r 1) (k : Dir → ℝ) (f : Link ℤ) (i : Dir) :
    HasSum (fun x : Pt ℤ => (Tker b r f (x, i) : ℂ) * ewave k x)
      (ewave (((b : ℝ) ^ 1) • k) f.1 * (That b r 1 (realK k) f.2 i)) := by
  have h := hP k (Pi.single i 1) f
  have e1 : (That b r 1 (realK k) *ᵥ (Pi.single i 1 : Dir → ℂ)) f.2 = That b r 1 (realK k) f.2 i := by
    simp
  rw [e1] at h
  have h2 := hasSum_slice i (fun e he => by simp [he]) h
  refine h2.congr_fun fun x => ?_
  simp [Lib.Torus.Tpow_one]

theorem Tker_slice_bound {b r : ℕ} (hP : Symbols.PlaneWave b r 1) (f : Link ℤ) (i : Dir) :
    Summable (fun x : Pt ℤ => Tker b r f (x, i)) ∧
      ∑' x : Pt ℤ, Tker b r f (x, i) ≤ ∑ a : Dir, ∑ i' : Dir, ‖That b r 1 (realK 0) a i'‖ := by
  have h := tslice hP 0 f i
  have h2 := Complex.reCLM.hasSum h
  have h3 : HasSum (fun x : Pt ℤ => Tker b r f (x, i))
      (Complex.re (ewave (((b : ℝ) ^ 1) • (0 : Dir → ℝ)) f.1 * (That b r 1 (realK 0) f.2 i))) := by
    refine h2.congr_fun fun x => ?_
    simp [ewave, kdot]
  refine ⟨h3.summable, ?_⟩
  rw [h3.tsum_eq]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, show ‖ewave (((b : ℝ) ^ 1) • (0 : Dir → ℝ)) f.1‖ = 1 from norm_ewave _ _, one_mul]
  exact (Finset.single_le_sum (f := fun i' => ‖That b r 1 (realK 0) f.2 i'‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun a => ∑ i' : Dir, ‖That b r 1 (realK 0) a i'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ f.2))

/-- Summability of `(x,f) ↦ T(f,(x,i)) |g_f|`. -/
theorem Tker_summable_prod {b r : ℕ} (hP : Symbols.PlaneWave b r 1) (i : Dir) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) :
    Summable (fun p : Pt ℤ × Link ℤ => Tker b r p.2 (p.1, i) * |g p.2|) := by
  set R := ∑ a : Dir, ∑ i' : Dir, ‖That b r 1 (realK 0) a i'‖ with hR
  have h0 : ∀ (f : Link ℤ) (x : Pt ℤ), 0 ≤ Tker b r f (x, i) * |g f| := fun f x =>
    mul_nonneg (Lib.Misc.Tker_nonneg _ _ _ _) (abs_nonneg _)
  let F : Link ℤ × Pt ℤ → ℝ := fun p => Tker b r p.1 (p.2, i) * |g p.1|
  have hsw : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => h0 p.1 p.2)).2 ⟨fun f => ?_, ?_⟩
    · show Summable fun y : Pt ℤ => Tker b r f (y, i) * |g f|
      exact ((Tker_slice_bound hP f i).1).mul_right (|g f|)
    · refine Summable.of_nonneg_of_le (fun f => tsum_nonneg fun x => h0 f x) (fun f => ?_)
        (hg.mul_left R)
      show ∑' x : Pt ℤ, Tker b r f (x, i) * |g f| ≤ R * |g f|
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (Tker_slice_bound hP f i).2 (abs_nonneg _)
  exact hsw.prod_symm

/-- The dual plane wave identity: `(T^* g)^(k) = T̂(k)^* ĝ(bk)` for `g ∈ ℓ¹`. -/
theorem fourierField_Tdual {b r : ℕ} (hP : Symbols.PlaneWave b r 1) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) (k : Dir → ℝ) :
    fourierField ((Tker b r).transpose.act g) k =
      (That b r 1 (realK k))ᴴ *ᵥ fourierField g (((b : ℝ) ^ 1) • k) := by
  funext i
  set T : Matrix Dir Dir ℂ := That b r 1 (realK k) with hT
  set q : Dir → ℝ := ((b : ℝ) ^ 1) • k with hq
  -- the double series
  let F : Pt ℤ → Link ℤ → ℂ := fun x f => ((Tker b r f (x, i) * g f : ℝ) : ℂ) * star (ewave k x)
  have hFs : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (Tker_summable_prod hP i g hg) fun p => ?_
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, norm_star, norm_ewave, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (Lib.Misc.Tker_nonneg b r _ _)]
    exact le_rfl
  have h1 : fourierField ((Tker b r).transpose.act g) k i = ∑' x : Pt ℤ, ∑' f : Link ℤ, F x f := by
    unfold fourierField
    refine tsum_congr fun x => ?_
    rw [Lib.Misc.transpose_act_apply, Complex.ofReal_tsum, ← tsum_mul_right]
  have h2 : ∀ f : Link ℤ, ∑' x : Pt ℤ, F x f =
      (g f : ℂ) * star (ewave q f.1 * T f.2 i) := by
    intro f
    have hs := (tslice hP k f i).star.mul_left (g f : ℂ)
    rw [← hs.tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [F, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [h1, ← hFs.tsum_comm]
  simp only [h2]
  -- the sum over the links
  set M : ℝ := ∑ a : Dir, ∑ i' : Dir, ‖T a i'‖ with hM
  have hH : Summable fun f : Link ℤ => (g f : ℂ) * star (ewave q f.1 * T f.2 i) := by
    refine Summable.of_norm_bounded (hg.mul_left M) fun f => ?_
    rw [norm_mul, Complex.norm_real, norm_star, norm_mul, norm_ewave, one_mul, Real.norm_eq_abs,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun i' => ‖T f.2 i'‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun a => ∑ i' : Dir, ‖T a i'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ f.2))
  rw [hH.tsum_prod, Matrix.mulVec, dotProduct]
  have hsl : ∀ a : Dir, Summable fun y : Pt ℤ => (g (y, a) : ℂ) * star (ewave q y * T a i) :=
    fun a => hH.comp_injective (i := fun y : Pt ℤ => ((y, a) : Link ℤ))
      fun u v h => (Prod.mk.inj h).1
  simp only [tsum_fintype]
  rw [Summable.tsum_finsetSum (fun a _ => hsl a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold fourierField
  simp only [conjTranspose_apply]
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [star_mul']
  ring

end YMFlow.M1.Lift

end
