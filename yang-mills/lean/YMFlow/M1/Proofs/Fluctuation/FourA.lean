module

public import YMFlow.M1.Proofs.Fluctuation.FourT
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Torus.Torus02

/-!
# The transforms of `T X` and `T* g` (helper of Fluctuation)

`(T*g)^(k)_i = conj(T̂(k)_{ii}) ĝ(bk)_i` and the alias formula `(TX)^(k) = b⁻⁴ Σ_z T̂(k_z) X̂(k_z)`,
for absolutely summable fields, from (e.tj) (`Symbols.PlaneWave` at `j = 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

/-- The transform of `X* g` for a kernel with bounded absolute row sums. -/
theorem fourier_tr_gen {X : Kern} {S : ℝ} (hX : Lib.Misc.RowB X S) {g : Field ℤ ℝ} (hg : L1 g)
    (q : Dir → ℝ) (i' : Dir) :
    fourierField (X.transpose.act g) q i' =
      ∑' f, (g f : ℂ) * star (∑' x : Pt ℤ, (X f (x, i') : ℂ) * ewave q x) := by
  have hsl : ∀ f, Summable fun x : Pt ℤ => |X f (x, i')| := fun f =>
    (hX f).1.comp_injective (i := fun x : Pt ℤ => ((x, i') : Link ℤ)) fun _ _ h => (Prod.mk.inj h).1
  have hsl' : ∀ f, ∑' x : Pt ℤ, |X f (x, i')| ≤ S := fun f =>
    (tsum_comp_le_tsum_of_inj (f := fun e => |X f e|) (hX f).1 (fun _ => abs_nonneg _)
      (i := fun x : Pt ℤ => ((x, i') : Link ℤ)) (fun _ _ h => (Prod.mk.inj h).1)).trans (hX f).2
  let φ : Pt ℤ → Link ℤ → ℂ := fun x f => ((X f (x, i') * g f : ℝ) : ℂ) * star (ewave q x)
  let G : Link ℤ × Pt ℤ → ℝ := fun fx => |X fx.1 (fx.2, i')| * |g fx.1|
  have hG0 : ∀ fx, 0 ≤ G fx := fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcol : ∀ f : Link ℤ, Summable fun x : Pt ℤ => G (f, x) := fun f => (hsl f).mul_right |g f|
  have hG : Summable G := by
    refine (summable_prod_of_nonneg hG0).2 ⟨hcol, ?_⟩
    refine ((Summable.mul_left S hg)).of_nonneg_of_le (fun f => tsum_nonneg fun x => hG0 (f, x))
      fun f => ?_
    have h1 : ∑' x : Pt ℤ, G (f, x) = (∑' x : Pt ℤ, |X f (x, i')|) * |g f| := by
      show ∑' x : Pt ℤ, |X f (x, i')| * |g f| = _
      exact tsum_mul_right
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hsl' f) (abs_nonneg _)
  have hs : Summable (Function.uncurry φ) := by
    refine Summable.of_norm ((hG.prod_symm).congr fun p => ?_)
    simp [φ, G, Function.uncurry, norm_ewave]
  have e1 : ∀ x : Pt ℤ, ((X.transpose.act g (x, i') : ℝ) : ℂ) * star (ewave q x) = ∑' f, φ x f := by
    intro x
    simp only [Kern.transpose, Kern.act, smul_eq_mul, φ]
    rw [Complex.ofReal_tsum, tsum_mul_right]
  unfold fourierField
  simp_rw [e1]
  rw [← hs.tsum_comm' (fun x => hs.prod_factor x) (fun f => (hs.prod_symm).prod_factor f)]
  refine tsum_congr fun f => ?_
  rw [tsum_star, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [φ, star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The row of `T` against a plane wave in the direction `i'`. -/
theorem row_wave (b r : ℕ) (hPW : Symbols.PlaneWave b r 1) (q : Dir → ℝ) (i' : Dir) (f : Link ℤ) :
    ∑' x : Pt ℤ, (Tker b r f (x, i') : ℂ) * ewave q x =
      ewave (((b : ℝ) ^ 1) • q) f.1 * That b r 1 (realK q) f.2 i' := by
  have h := hPW q (Pi.single i' 1) f
  rw [Lib.Torus.Tpow_one] at h
  rw [Matrix.mulVec_single_one] at h
  replace h : HasSum (fun e : Link ℤ => (Tker b r f e : ℂ) * (ewave q e.1 * (Pi.single i' 1 : Dir → ℂ) e.2))
      (ewave (((b : ℝ) ^ 1) • q) f.1 * That b r 1 (realK q) f.2 i') := h
  let F : Link ℤ → ℂ := fun e => (Tker b r f e : ℂ) * (ewave q e.1 * (Pi.single i' 1 : Dir → ℂ) e.2)
  have hinj : Function.Injective fun x : Pt ℤ => ((x, i') : Link ℤ) := fun _ _ h => (Prod.mk.inj h).1
  have hsupp : Function.support F ⊆ Set.range fun x : Pt ℤ => ((x, i') : Link ℤ) := by
    intro e he
    refine ⟨e.1, Prod.ext rfl ?_⟩
    by_contra hne
    exact he (by simp [F, Pi.single_apply, Ne.symm hne])
  rw [← h.tsum_eq, ← hinj.tsum_eq hsupp]
  refine tsum_congr fun x => ?_
  simp [F]

theorem That_offdiag' (b r j : ℕ) (k : Dir → ℂ) {i i' : Dir} (h : i ≠ i') : That b r j k i i' = 0 := by
  simp [That, Matrix.diagonal_apply_ne _ h]

/-- `(T*g)^(q)_i = conj(T̂(q)_{ii}) ĝ(bq)_i`. -/
theorem fourier_Tt (b r : ℕ) (hPW : Symbols.PlaneWave b r 1) {g : Field ℤ ℝ}
    (hg : L1 g) (q : Dir → ℝ) (i' : Dir) :
    fourierField ((Tker b r).transpose.act g) q i' =
      star (That b r 1 (realK q) i' i') * fourierField g (((b : ℝ) ^ 1) • q) i' := by
  rw [fourier_tr_gen (Tker_row b r) hg]
  simp_rw [row_wave b r hPW]
  let F : Link ℤ → ℂ := fun f => (g f : ℂ) *
    star (ewave (((b : ℝ) ^ 1) • q) f.1 * That b r 1 (realK q) f.2 i')
  have hinj : Function.Injective fun x : Pt ℤ => ((x, i') : Link ℤ) := fun _ _ h => (Prod.mk.inj h).1
  have hsupp : Function.support F ⊆ Set.range fun x : Pt ℤ => ((x, i') : Link ℤ) := by
    intro e he
    refine ⟨e.1, Prod.ext rfl ?_⟩
    by_contra hne
    exact he (by simp [F, That_offdiag' b r 1 _ (Ne.symm hne)])
  rw [show (∑' f, (g f : ℂ) * star (ewave (((b : ℝ) ^ 1) • q) f.1 * That b r 1 (realK q) f.2 i')) =
    ∑' f, F f from rfl, ← hinj.tsum_eq hsupp]
  unfold fourierField
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [F, star_mul']
  ring

/-- The value of `TX` at `(y,i)` as a finite sum over the row of `T` at `(0,i)`. -/
theorem Tact_eq (b r : ℕ) (X : Field ℤ ℝ) (y : Pt ℤ) (i : Dir) :
    (Tker b r).act X (y, i) =
      ∑ e ∈ rowT b r ((0 : Pt ℤ), i), Tker b r ((0 : Pt ℤ), i) e * X (e.1 + coarseZ b y, e.2) := by
  let E : Link ℤ ≃ Link ℤ := Equiv.prodCongr (Equiv.addRight (coarseZ b y)) (Equiv.refl Dir)
  simp only [Kern.act, smul_eq_mul]
  rw [← E.tsum_eq]
  have h1 : ∀ e : Link ℤ, Tker b r (y, i) (E e) * X (E e) =
      Tker b r ((0 : Pt ℤ), i) e * X (e.1 + coarseZ b y, e.2) := fun e => by
    have := Tker_shift b r ((0 : Pt ℤ), i) e y
    simp only [zero_add] at this
    show Tker b r (y, i) (e.1 + coarseZ b y, e.2) * X (e.1 + coarseZ b y, e.2) = _
    rw [this]
  simp_rw [h1]
  refine tsum_eq_sum fun e he => ?_
  have : Tker b r ((0 : Pt ℤ), i) e = 0 := by
    by_contra h
    exact he (mem_rowT b r h)
  rw [this, zero_mul]

/-- The alias formula `(TX)^(k) = b⁻⁴ Σ_z T̂(k_z) X̂(k_z)`. -/
theorem fourier_T {b : ℕ} (hb : Odd b) (r : ℕ) (hPW : Symbols.PlaneWave b r 1) {X : Field ℤ ℝ}
    (hX : L1 X) (k : Dir → ℝ) (i : Dir) :
    fourierField ((Tker b r).act X) k i = ((b : ℂ) ^ 4)⁻¹ * ∑ z ∈ centredCube b,
      (That b r 1 (realK (fineMom b 1 k z)) *ᵥ fourierField X (fineMom b 1 k z)) i := by
  have hsl : ∀ e : Link ℤ, Summable fun x : Pt ℤ => |X (x, e.2)| := fun e => hX.slice e.2
  have hs : ∀ e ∈ rowT b r ((0 : Pt ℤ), i), Summable fun y : Pt ℤ =>
      ((Tker b r ((0 : Pt ℤ), i) e : ℂ) * (X (e.1 + coarseZ b y, e.2) : ℂ)) * star (ewave k y) := by
    intro e _
    have hinj : Function.Injective fun y : Pt ℤ => coarseZ b y + e.1 := by
      intro y y' h
      funext α
      have := congrFun h α
      simp only [coarseZ, Pi.add_apply, add_left_inj] at this
      exact mul_left_cancel₀ (by exact_mod_cast hb.pos.ne') this
    have h2 := ((hsl e).comp_injective hinj).mul_left |Tker b r ((0 : Pt ℤ), i) e|
    refine Summable.of_norm (h2.congr fun y => ?_)
    simp [norm_ewave, add_comm]
  have e0 : fourierField ((Tker b r).act X) k i = ∑' y : Pt ℤ, ∑ e ∈ rowT b r ((0 : Pt ℤ), i),
      ((Tker b r ((0 : Pt ℤ), i) e : ℂ) * (X (e.1 + coarseZ b y, e.2) : ℂ)) * star (ewave k y) := by
    unfold fourierField
    refine tsum_congr fun y => ?_
    rw [Tact_eq]
    push_cast
    rw [Finset.sum_mul]
  rw [e0, Summable.tsum_finsetSum hs]
  have h3 : ∀ e ∈ rowT b r ((0 : Pt ℤ), i), ∑' y : Pt ℤ, ((Tker b r ((0 : Pt ℤ), i) e : ℂ) *
      (X (e.1 + coarseZ b y, e.2) : ℂ)) * star (ewave k y) =
      ∑ z ∈ centredCube b, ((b : ℂ) ^ 4)⁻¹ * ((Tker b r ((0 : Pt ℤ), i) e : ℂ) *
        (ewave (fineMom b 1 k z) e.1 * fourierField X (fineMom b 1 k z) e.2)) := by
    intro e _
    have h5 : ∑' y : Pt ℤ, ((Tker b r ((0 : Pt ℤ), i) e : ℂ) *
        (X (e.1 + coarseZ b y, e.2) : ℂ)) * star (ewave k y) =
        (Tker b r ((0 : Pt ℤ), i) e : ℂ) *
          ∑' y : Pt ℤ, (X (coarseZ b y + e.1, e.2) : ℂ) * star (ewave k y) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [add_comm, mul_assoc]
    rw [h5, decim hb (fun x => X (x, e.2)) (hsl e) e.1 k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [fourierPt]
    unfold fourierField
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h4 := hPW (fineMom b 1 k z) (fourierField X (fineMom b 1 k z)) ((0 : Pt ℤ), i)
  rw [Lib.Torus.Tpow_one, Lib.OneStep.ewave_zero, one_mul] at h4
  rw [← h4.tsum_eq, tsum_eq_sum (s := rowT b r ((0 : Pt ℤ), i))]
  intro e he
  have : Tker b r ((0 : Pt ℤ), i) e = 0 := by
    by_contra h
    exact he (mem_rowT b r h)
  rw [this]; simp

end YMFlow.M1.Fluctuation
