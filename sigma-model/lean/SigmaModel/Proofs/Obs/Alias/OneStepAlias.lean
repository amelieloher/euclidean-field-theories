module

public import SigmaModel.Statements.Obs.Scalar
public import SigmaModel.Proofs.Bg.Kernels.Fourier.BlockFourier
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The one-step alias formula

Proves `OneStepAlias` using the counting adjoint and the free covariance
identity from L804-L823 and L6672-L6680.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel

private theorem mem_block_iff_index_zero {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    x ∈ g.block ↔ g.index x = 0 := by
  classical
  simp only [StepGrid.block, Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  have hside : (0 : ℤ) < g.side := by exact_mod_cast hg.side_pos
  have hdiv : (0 : ℤ) < 2 * (g.side : ℤ) ^ 2 := by positivity
  have hs (i : Fin 2) : |g.slope x i| ≤ (g.side : ℤ) ^ 2 := by
    let m := g.slope x i + (g.side : ℤ) ^ 2
    have h0 : m / (2 * (g.side : ℤ) ^ 2) = 0 := congrFun hx i
    have h1 := Int.emod_nonneg m hdiv.ne'
    have h2 := Int.emod_lt_of_pos m hdiv
    have h3 := Int.mul_ediv_add_emod m (2 * (g.side : ℤ) ^ 2)
    rw [h0, mul_zero, zero_add] at h3
    exact abs_le.mpr ⟨by dsimp [m] at h3; linarith,
      by dsimp [m] at h3; linarith⟩
  let v : Fin 2 → ℤ := fun i => 2 * x i - g.twiceCentre i
  have hsquares : (g.side : ℤ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) =
      g.slope x 0 ^ 2 + g.slope x 1 ^ 2 := by
    rw [← hg.norm_sq]
    obtain ⟨h0, h1⟩ := g.slope_apply x
    rw [h0, h1]
    simp only [v, StepGrid.twiceCentre, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hv : v 0 ^ 2 + v 1 ^ 2 ≤ 2 * (g.side : ℤ) ^ 2 := by
    apply le_of_mul_le_mul_left ?_ (sq_pos_of_pos hside)
    rw [hsquares]
    nlinarith [sq_le_sq.mpr ((hs 0).trans (le_abs_self _)),
      sq_le_sq.mpr ((hs 1).trans (le_abs_self _))]
  have hcoord (i : Fin 2) : |v i| ≤ 2 * (g.side : ℤ) := by
    rw [← abs_of_nonneg (show 0 ≤ 2 * (g.side : ℤ) by positivity), ← sq_le_sq]
    fin_cases i
    · change v 0 ^ 2 ≤ _
      nlinarith [sq_nonneg (v 1), sq_nonneg (g.side : ℤ)]
    · change v 1 ^ 2 ≤ _
      nlinarith [sq_nonneg (v 0), sq_nonneg (g.side : ℤ)]
  rw [Finset.mem_Icc]
  exact ⟨fun i => by
    have h := (abs_le.mp (hcoord i)).1
    dsimp [v] at h
    change -(2 * (g.side : ℤ) + |g.twiceCentre i|) ≤ x i
    linarith [abs_nonneg (g.twiceCentre i), neg_abs_le (g.twiceCentre i)], fun i => by
    have h := (abs_le.mp (hcoord i)).2
    dsimp [v] at h
    change x i ≤ 2 * (g.side : ℤ) + |g.twiceCentre i|
    linarith [abs_nonneg (g.twiceCentre i), le_abs_self (g.twiceCentre i)]⟩

private theorem block_digits {g : StepGrid} (hg : g.IsLawful) :
    Bg.IsDigitSet g.mat g.block := by
  have hi (t : g.block × Lattice) : g.index (g.mat *ᵥ t.2 + t.1.val) = t.2 := by
    rw [add_comm, hg.index_add, (mem_block_iff_index_zero hg _).mp t.1.property, zero_add]
  constructor
  · intro a b hab
    have he : a.2 = b.2 := (hi a).symm.trans ((congrArg g.index hab).trans (hi b))
    refine Prod.ext (Subtype.ext ?_) he
    change g.mat *ᵥ a.2 + a.1.val = g.mat *ᵥ b.2 + b.1.val at hab
    rw [← he] at hab
    exact add_left_cancel hab
  · intro x
    let z := x - g.mat *ᵥ g.index x
    have hz : z + g.mat *ᵥ g.index x = x := sub_add_cancel _ _
    have hidx := hg.index_add z (g.index x)
    rw [hz] at hidx
    have hzero : g.index z = 0 := add_right_cancel (hidx.symm.trans (zero_add _).symm)
    exact ⟨(⟨z, (mem_block_iff_index_zero hg _).mpr hzero⟩, g.index x),
      (add_comm _ _).trans hz⟩

private theorem grid_det {g : StepGrid} (hg : g.IsLawful) :
    g.mat.det = (g.side : ℤ) ^ 2 := by
  rw [Matrix.det_fin_two, ← hg.norm_sq]
  simp [StepGrid.mat]
  ring

private abbrev complexMomentum (p : Fin 2 → ℝ) : Fin 2 → ℂ := fun i => (p i : ℂ)

private theorem symbol_periodic (κ : Lattice → ℝ) (p : Fin 2 → ℝ) (n : Lattice) :
    formSymbol κ (fun i => p i + (n i : ℝ) * (2 * Real.pi)) = formSymbol κ p ∧
      latticeSymbol (fun i => p i + (n i : ℝ) * (2 * Real.pi)) = latticeSymbol p := by
  constructor
  · unfold formSymbol
    apply tsum_congr
    intro x
    have h : (∑ i, (p i + (n i : ℝ) * (2 * Real.pi)) * (x i : ℝ)) =
        (∑ i, p i * (x i : ℝ)) + ((∑ i, n i * x i : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      simp only [Fin.sum_univ_two]
      ring
    rw [h, Real.cos_add_int_mul_two_pi]
  · unfold latticeSymbol
    exact Finset.sum_congr rfl fun i _ => by rw [Real.cos_add_int_mul_two_pi]

private theorem latticeSymbol_nonneg (p : Fin 2 → ℝ) : 0 ≤ latticeSymbol p :=
  Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]

private theorem formSymbol_pos {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (hp : latticeSymbol p ≠ 0) : 0 < formSymbol κ p := by
  let q : Fin 2 → ℝ := fun i => toIocMod Real.two_pi_pos (-Real.pi) (p i)
  let n : Lattice := fun i => toIocDiv Real.two_pi_pos (-Real.pi) (p i)
  have he : p = fun i => q i + (n i : ℝ) * (2 * Real.pi) := by
    funext i
    exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (p i)).symm.trans
      (by rw [zsmul_eq_mul])
  have hq : ∀ i, |q i| ≤ Real.pi := by
    intro i
    have hi := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (p i)
    exact abs_le.mpr ⟨hi.1.le, by dsimp [q]; linarith [hi.2]⟩
  obtain ⟨hform, hsym⟩ := symbol_periodic κ q n
  rw [← he] at hform hsym
  have hp' : 0 < latticeSymbol q :=
    lt_of_le_of_ne (latticeSymbol_nonneg q) (hsym ▸ hp).symm
  rw [hform]
  exact (mul_pos F.lower_pos hp').trans_le (hκ.elliptic q hq).1

private theorem alias_real_eq {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : W.det ≠ 0)
    (p : Fin 2 → ℝ) (a : Lattice) :
    let k := Bg.aliasMomentum W (complexMomentum p) a
    complexMomentum (fun i => (k i).re) = k ∧
      ∀ i, (∑ j, (W j i : ℝ) * (k j).re) = p i + (a i : ℝ) * (2 * Real.pi) := by
  dsimp only
  let M := Wᵀ.map (fun z : ℤ => (z : ℂ))
  let k := Bg.aliasMomentum W (complexMomentum p) a
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [← Int.cast_det, Matrix.det_transpose]
    exact_mod_cast hW
  have hmul : M *ᵥ k = fun i => (p i : ℂ) + (2 * Real.pi : ℝ) * (a i : ℂ) := by
    change M *ᵥ (M⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hre (i : Fin 2) : (∑ j, (W j i : ℝ) * (k j).re) =
      p i + (a i : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.re (congrFun hmul i)
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, sub_zero,
      mul_comm (2 * Real.pi)] using hi
  refine ⟨Matrix.mulVec_injective_of_det_ne_zero hdet ?_, hre⟩
  rw [hmul]
  funext i
  change (∑ j, (W j i : ℂ) * ((k j).re : ℂ)) =
    (p i : ℂ) + (2 * Real.pi : ℝ) * (a i : ℂ)
  rw [mul_comm ((2 * Real.pi : ℝ) : ℂ)]
  exact_mod_cast hre i

private theorem alias_symbol_pos {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : W.det ≠ 0)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (p : Fin 2 → ℝ)
    (hp : latticeSymbol p ≠ 0) (a : Lattice) :
    0 < formSymbol κ (fun i => (Bg.aliasMomentum W (complexMomentum p) a i).re) := by
  let k : Fin 2 → ℝ := fun i => (Bg.aliasMomentum W (complexMomentum p) a i).re
  apply formSymbol_pos hκ k
  intro hk
  have hcos (i : Fin 2) : Real.cos (k i) = 1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) =>
      show 0 ≤ 2 - 2 * Real.cos (k i) by linarith [Real.cos_le_one (k i)]).mp hk
    linarith [hz i (Finset.mem_univ i)]
  choose n hn using fun i => (Real.cos_eq_one_iff (k i)).mp (hcos i)
  let m : Lattice := fun i => (∑ j, W j i * n j) - a i
  have he : p = fun i => (0 : Fin 2 → ℝ) i + (m i : ℝ) * (2 * Real.pi) := by
    funext i
    have h := (alias_real_eq hW p a).2 i
    change (∑ j, (W j i : ℝ) * k j) = _ at h
    simp_rw [← hn] at h
    simp only [Pi.zero_apply, zero_add, m]
    push_cast
    simp only [Fin.sum_univ_two] at h ⊢
    linarith
  apply hp
  rw [he, (symbol_periodic κ 0 m).2]
  simp [latticeSymbol]

private theorem wave_add (p : Fin 2 → ℂ) (x y : Lattice) :
    Bg.latticeWave p (x + y) = Bg.latticeWave p x * Bg.latticeWave p y := by
  simp only [Bg.latticeWave, ← Complex.exp_add, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]

private theorem wave_real_phase (p : Fin 2 → ℝ) (x : Lattice) :
    Bg.latticeWave (complexMomentum p) x =
      Complex.exp (Complex.I * ((∑ i, p i * (x i : ℝ) : ℝ) : ℂ)) := by
  simp only [Bg.latticeWave, complexMomentum]
  push_cast
  rfl

private theorem wave_norm (p : Fin 2 → ℝ) (x : Lattice) :
    ‖Bg.latticeWave (complexMomentum p) x‖ = 1 := by
  rw [wave_real_phase, Complex.norm_exp_I_mul_ofReal]

private theorem wave_conj (p : Fin 2 → ℝ) (x : Lattice) :
    (starRingEnd ℂ) (Bg.latticeWave (complexMomentum p) x) =
      Bg.latticeWave (-complexMomentum p) x := by
  rw [wave_real_phase, ← Complex.exp_conj]
  simp only [Bg.latticeWave, complexMomentum, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  push_cast
  rfl

private theorem wave_conj_site (p : Fin 2 → ℝ) (x : Lattice) :
    (starRingEnd ℂ) (Bg.latticeWave (complexMomentum p) x) =
      Bg.latticeWave (complexMomentum p) (-x) := by
  rw [wave_conj]
  simp only [Bg.latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

private theorem wave_re (p : Fin 2 → ℝ) (x : Lattice) :
    (Bg.latticeWave (complexMomentum p) x).re = Real.cos (∑ i, p i * (x i : ℝ)) := by
  rw [wave_real_phase, mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem wave_zero (p : Fin 2 → ℝ) : Bg.latticeWave (complexMomentum p) 0 = 1 := by
  simp [Bg.latticeWave]

private theorem amplitude_conj (B : Finset Lattice) (w : B → ℝ) (p : Fin 2 → ℝ) :
    Bg.blockAmplitude B w (-complexMomentum p) =
      (starRingEnd ℂ) (Bg.blockAmplitude B w (complexMomentum p)) := by
  simp only [Bg.blockAmplitude, map_sum, map_mul, Complex.conj_ofReal, wave_conj]

private theorem form_abs_summable {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Summable (fun x => |κ x|) ∧ (∑' x, |κ x|) ≤ F.upper := by
  have h (S : Finset Lattice) : ∑ x ∈ S, |κ x| ≤ F.upper :=
    (Finset.sum_le_sum fun x _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))).trans (hκ.decay S)
  have hs := summable_of_sum_le (fun x => abs_nonneg (κ x)) h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

private theorem wave_form_series {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) :
    (∑' x, (κ x : ℂ) * Bg.latticeWave (complexMomentum p) x) = (formSymbol κ p : ℂ) := by
  let f := fun x => (κ x : ℂ) * Bg.latticeWave (complexMomentum p) x
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_norm, mul_one]
      using (form_abs_summable hκ).1
  have hreal : (∑' x, f x).re = formSymbol κ p := by
    change Complex.reCLM (∑' x, f x) = _
    rw [Complex.reCLM.map_tsum hf]
    simp only [formSymbol, f, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, wave_re]
  have heven (x : Lattice) : κ (-x) = κ x := by
    have hx : quarterTurn (quarterTurn x) = -x := by
      funext i
      fin_cases i <;> simp [quarterTurn]
    rw [← hx, hκ.turn, hκ.turn]
  have hconj : (starRingEnd ℂ) (∑' x, f x) = ∑' x, f x := by
    change Complex.conjCLE.toContinuousLinearMap (∑' x, f x) = _
    rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hf]
    have hn := (Equiv.neg Lattice).tsum_eq f
    change (∑' x, f (-x)) = ∑' x, f x at hn
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, f, map_mul,
      Complex.conj_ofReal, wave_conj_site, heven] using hn
  rw [← hreal]
  exact ((Complex.conj_eq_iff_re).mp hconj).symm

private noncomputable def applyKernel (K : Lattice → Lattice → ℝ)
    (f : Lattice → ℂ) (x : Lattice) : ℂ := ∑' y, (K x y : ℂ) * f y

private theorem summable_applyKernel {K : Lattice → Lattice → ℝ} {x : Lattice}
    (hK : Summable fun y => |K x y|) {f : Lattice → ℂ} {M : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ M) : Summable fun y => (K x y : ℂ) * f y :=
  (hK.mul_right M).of_norm_bounded fun y => by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hf y) (abs_nonneg (K x y))

private theorem conv_row_abs {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Lattice) : Summable (fun y => |convKer κ x y|) ∧
      (∑' y, |convKer κ x y|) ≤ F.upper := by
  let e := Equiv.addRight (-x)
  have h (y : Lattice) : e y = y - x := (sub_eq_add_neg _ _).symm
  have hh := form_abs_summable hκ
  have hs := e.summable_iff.mpr hh.1
  change Summable (fun y => |κ (e y)|) at hs
  refine ⟨by simpa only [h, convKer] using hs, ?_⟩
  simpa only [h, convKer] using (e.tsum_eq (fun y => |κ y|)).trans_le hh.2

private theorem wave_eigenform {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (x : Lattice) :
    applyKernel (convKer κ) (Bg.latticeWave (complexMomentum p)) x =
      (formSymbol κ p : ℂ) * Bg.latticeWave (complexMomentum p) x := by
  let f := fun y => (convKer κ x y : ℂ) * Bg.latticeWave (complexMomentum p) y
  rw [applyKernel, ← (Equiv.addRight x).tsum_eq f]
  change (∑' y, (κ (y + x - x) : ℂ) * Bg.latticeWave (complexMomentum p) (y + x)) = _
  simp_rw [add_sub_cancel_right, wave_add, ← mul_assoc]
  rw [tsum_mul_right, wave_form_series hκ]

private theorem applyKernel_sum_waves {K : Lattice → Lattice → ℝ}
    (hK : ∀ x, Summable fun y => |K x y|) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (p : ι → Fin 2 → ℝ) (x : Lattice) :
    applyKernel K (fun y => ∑ a, c a * Bg.latticeWave (complexMomentum (p a)) y) x =
      ∑ a, c a * applyKernel K (Bg.latticeWave (complexMomentum (p a))) x := by
  unfold applyKernel
  simp_rw [Finset.mul_sum, mul_left_comm (K x _ : ℂ)]
  rw [Summable.tsum_finsetSum]
  · simp_rw [tsum_mul_left]
  · intro a _
    exact (summable_applyKernel (hK x) (fun y => (wave_norm (p a) y).le)).mul_left (c a)

private noncomputable def blockSites (g : StepGrid) (Y : Lattice) : Finset Lattice :=
  g.block.image fun z => g.mat *ᵥ Y + z

private theorem mem_blockSites {g : StepGrid} (hg : g.IsLawful) (Y y : Lattice) :
    y ∈ blockSites g Y ↔ g.index y = Y := by
  unfold blockSites
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [add_comm, hg.index_add, (mem_block_iff_index_zero hg _).mp hz, zero_add]
  · intro hy
    let z := y - g.mat *ᵥ Y
    have hz : g.mat *ᵥ Y + z = y := add_sub_cancel _ _
    have hidx := hg.index_add z Y
    rw [add_comm, hz, hy] at hidx
    exact ⟨z, (mem_block_iff_index_zero hg _).mpr
      (add_right_cancel (hidx.symm.trans (zero_add _).symm)), hz⟩

private theorem sum_same_block {g : StepGrid} (hg : g.IsLawful)
    {E : Type} [AddCommMonoid E] [TopologicalSpace E] (Y : Lattice) (f : Lattice → E) :
    (∑' y, if Y = g.index y then f y else 0) = ∑ z ∈ g.block, f (g.mat *ᵥ Y + z) := by
  classical
  rw [tsum_eq_sum (s := blockSites g Y) (fun y hy => by
    have hne : Y ≠ g.index y := fun h => hy ((mem_blockSites hg Y y).mpr h.symm)
    simp [hne])]
  calc
    _ = ∑ y ∈ blockSites g Y, f y := Finset.sum_congr rfl fun y hy =>
      by simp [((mem_blockSites hg Y y).mp hy).symm]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)

private noncomputable def blockMassAbs (g : StepGrid) : ℝ := ∑ z ∈ g.block, |g.weight z|

private theorem block_weight_bound {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    |g.avg (g.index x) x| ≤ blockMassAbs g := by
  let z := x - g.mat *ᵥ g.index x
  have hz : g.mat *ᵥ g.index x + z = x := add_sub_cancel _ _
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp ((mem_blockSites hg (g.index x) x).mpr rfl)
  have hzw : z = w := add_left_cancel (hz.trans he.symm)
  have hzmem : z ∈ g.block := hzw.symm ▸ hw
  exact Finset.single_le_sum (fun y _ => abs_nonneg (g.weight y)) hzmem

private noncomputable def blockPrecision (g : StepGrid) (x y : Lattice) : ℝ :=
  if g.index x = g.index y then g.avg (g.index x) x * g.avg (g.index x) y else 0

private theorem summable_blockPrecision {g : StepGrid} (hg : g.IsLawful)
    {E : Type} [AddCommMonoid E] [TopologicalSpace E] (x : Lattice)
    (f : Lattice → ℝ → E) (hf : ∀ y, f y 0 = 0) :
    Summable (fun y => f y (blockPrecision g x y)) := by
  classical
  apply summable_of_ne_finset_zero (s := blockSites g (g.index x))
  intro y hy
  have hne : g.index x ≠ g.index y := fun h =>
    hy ((mem_blockSites hg (g.index x) y).mpr h.symm)
  simp [blockPrecision, hne, hf]

private theorem precision_rows {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ∀ x, Summable (fun y => |g.precision κ x y|) ∧
      (∑' y, |g.precision κ x y|) ≤ F.upper + blockMassAbs g ^ 2 := by
  intro x
  classical
  have hb := summable_blockPrecision hg x (fun _ t => |t|) (fun _ => abs_zero)
  have hs : Summable (fun y => |g.precision κ x y|) :=
    ((conv_row_abs hκ x).1.add hb).of_nonneg_of_le (fun _ => abs_nonneg _) fun y =>
      abs_add_le _ _
  have hb_eq : (∑' y, |blockPrecision g x y|) =
      |g.avg (g.index x) x| * blockMassAbs g := by
    simp only [blockPrecision, apply_ite (abs : ℝ → ℝ), abs_zero]
    rw [sum_same_block hg]
    have havg (z : Lattice) : g.avg (g.index x) (g.mat *ᵥ g.index x + z) = g.weight z := by
      simp [StepGrid.avg]
    simp only [abs_mul, havg, ← Finset.mul_sum, blockMassAbs]
  refine ⟨hs, (hs.tsum_le_tsum (fun y => abs_add_le _ _) ((conv_row_abs hκ x).1.add hb)).trans ?_⟩
  change (∑' y, (|convKer κ x y| + |blockPrecision g x y|)) ≤ _
  rw [(conv_row_abs hκ x).1.tsum_add hb, hb_eq, pow_two]
  exact add_le_add (conv_row_abs hκ x).2
    (mul_le_mul_of_nonneg_right (block_weight_bound hg x)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private noncomputable def blockAverage (g : StepGrid) (f : Lattice → ℂ) (Y : Lattice) : ℂ :=
  ∑ z ∈ g.block, (g.weight z : ℂ) * f (g.mat *ᵥ Y + z)

private theorem precision_action {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (f : Lattice → ℂ)
    {M : ℝ} (hf : ∀ y, ‖f y‖ ≤ M) (x : Lattice) :
    applyKernel (g.precision κ) f x = applyKernel (convKer κ) f x +
      (g.avg (g.index x) x : ℂ) * blockAverage g f (g.index x) := by
  classical
  have hb := summable_blockPrecision hg x (fun y t => (t : ℂ) * f y) (by simp)
  have hc := summable_applyKernel (conv_row_abs hκ x).1 hf
  change (∑' y, ((convKer κ x y + blockPrecision g x y : ℝ) : ℂ) * f y) = _
  simp only [Complex.ofReal_add, add_mul]
  rw [hc.tsum_add hb]
  congr 1
  simp only [blockPrecision, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [sum_same_block hg]
  simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, blockAverage, StepGrid.avg,
    add_sub_cancel_left]

private theorem covariance_row {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) (x : Lattice) : Summable (fun y => |C x y|) := by
  obtain ⟨a, B, ha, hB⟩ := hC.decay
  exact (hB.1 x).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun y =>
    le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))

private theorem covariance_undoes_precision {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C)
    {f : Lattice → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y, ‖f y‖ ≤ M) (x : Lattice) :
    applyKernel C (applyKernel (g.precision κ) f) x = f x := by
  classical
  let A := g.precision κ
  let R := F.upper + blockMassAbs g ^ 2
  let b (y z : Lattice) := (C x y : ℂ) * (A y z : ℂ) * f z
  -- The uniform precision row bound gives an absolute majorant for the double sum.
  let m (yz : Lattice × Lattice) := |C x yz.1| * (|A yz.1 yz.2| * M)
  have hm : Summable m := by
    refine (summable_prod_of_nonneg (f := m) (fun _ => by dsimp [m]; positivity)).2 ⟨?_, ?_⟩
    · intro y
      change Summable (fun z => |C x y| * (|A y z| * M))
      exact ((precision_rows hg hκ y).1.mul_right M).mul_left |C x y|
    · simp only [m, tsum_mul_left, tsum_mul_right]
      exact ((covariance_row hC x).mul_right (R * M)).of_nonneg_of_le
        (fun y => by positivity) (fun y =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (precision_rows hg hκ y).2 hM) (abs_nonneg _))
  have hb : Summable (Function.uncurry b) := hm.of_norm_bounded fun yz => by
    change ‖(C x yz.1 : ℂ) * (A yz.1 yz.2 : ℂ) * f yz.2‖ ≤
      |C x yz.1| * (|A yz.1 yz.2| * M)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf yz.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    applyKernel C (applyKernel A f) x = ∑' y, ∑' z, b y z := by
      simp only [applyKernel, b, mul_assoc, tsum_mul_left]
    _ = ∑' z, ∑' y, b y z := hb.tsum_comm.symm
    _ = ∑' z, (kerMul C A x z : ℂ) * f z := by
      apply tsum_congr
      intro z
      simp only [b, ← Complex.ofReal_mul, tsum_mul_right, kerMul, Complex.ofReal_tsum]
    _ = f x := by
      change (∑' z, (kerMul C (g.precision κ) x z : ℂ) * f z) = _
      rw [hC.left, tsum_eq_single x]
      · simp [kerOne]
      · intro z hz
        simp [kerOne, Ne.symm hz]

private noncomputable def adjointWave (g : StepGrid) (p : Fin 2 → ℝ) (x : Lattice) : ℂ :=
  (g.avg (g.index x) x : ℂ) * Bg.latticeWave (complexMomentum p) (g.index x)

private theorem adjointWave_bound {g : StepGrid} (hg : g.IsLawful)
    (p : Fin 2 → ℝ) (x : Lattice) : ‖adjointWave g p x‖ ≤ blockMassAbs g := by
  simpa only [adjointWave, norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_norm, mul_one]
    using block_weight_bound hg x

private theorem adjointWave_on_block {g : StepGrid} (hg : g.IsLawful)
    (p : Fin 2 → ℝ) (Y : Lattice) (z : g.block) :
    adjointWave g p (g.mat *ᵥ Y + z.val) =
      (g.weight z.val : ℂ) * Bg.latticeWave (complexMomentum p) Y := by
  have hidx : g.index (g.mat *ᵥ Y + z.val) = Y :=
    (mem_blockSites hg Y _).mp (Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩)
  simp [adjointWave, hidx, StepGrid.avg]

private theorem covariance_adjointWave {g : StepGrid} (hg : g.IsLawful)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) (p : Fin 2 → ℝ) (x : Lattice) :
    Summable (fun Y => (g.pred C x Y : ℂ) * Bg.latticeWave (complexMomentum p) Y) ∧
      applyKernel C (adjointWave g p) x =
        ∑' Y, (g.pred C x Y : ℂ) * Bg.latticeWave (complexMomentum p) Y := by
  let site : Lattice × g.block ≃ Lattice := (Equiv.prodComm _ _).trans
    (Equiv.ofBijective _ (block_digits hg))
  let f := fun y => (C x y : ℂ) * adjointWave g p y
  have hf : Summable f := summable_applyKernel (covariance_row hC x) (adjointWave_bound hg p)
  have hsite (Y : Lattice) (z : g.block) : site (Y, z) = g.mat *ᵥ Y + z.val := rfl
  have hs : Summable (fun t => f (site t)) := site.summable_iff.mpr hf
  have hblock (Y : Lattice) : (∑' z, f (site (Y, z))) =
      (g.pred C x Y : ℂ) * Bg.latticeWave (complexMomentum p) Y := by
    simp_rw [hsite, f, adjointWave_on_block hg, ← mul_assoc]
    rw [tsum_fintype, ← Finset.sum_mul]
    simp only [StepGrid.pred, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_coe_sort g.block
      (fun z => (C x (g.mat *ᵥ Y + z) : ℂ) * (g.weight z : ℂ))]
  refine ⟨?_, ?_⟩
  · simpa only [hblock] using hs.prod
  · rw [applyKernel, ← site.tsum_eq f, hs.tsum_prod]
    exact tsum_congr hblock

private theorem next_symbol {g : StepGrid} (hg : g.IsLawful)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C)
    (p : Fin 2 → ℝ) :
    formSymbol (g.nextForm C) p =
      1 - (blockAverage g (applyKernel C (adjointWave g p)) 0).re := by
  classical
  let f (z Y : Lattice) := (g.weight z : ℂ) *
    ((g.pred C z Y : ℂ) * Bg.latticeWave (complexMomentum p) Y)
  have hf (z : Lattice) : Summable (f z) :=
    (covariance_adjointWave hg hC p z).1.mul_left _
  let c (Y : Lattice) := ∑ z ∈ g.block, f z Y
  have hc : Summable c := summable_sum (s := g.block) fun z _ => hf z
  have hblock : blockAverage g (applyKernel C (adjointWave g p)) 0 = ∑' Y, c Y := by
    simp only [blockAverage, Matrix.mulVec_zero, zero_add, (covariance_adjointWave hg hC p _).2]
    rw [Summable.tsum_finsetSum (fun z _ => hf z)]
    simp only [f, ← tsum_mul_left]
  have hre (Y : Lattice) : (c Y).re =
      (∑ z ∈ g.block, g.weight z * g.pred C z Y) * Real.cos (∑ i, p i * (Y i : ℝ)) := by
    simp only [c, f, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, wave_re, Finset.sum_mul]
  let d (Y : Lattice) : ℝ := (if Y = 0 then 1 else 0) * Real.cos (∑ i, p i * (Y i : ℝ))
  have hd : Summable d := summable_of_ne_finset_zero (s := {0}) (by
    intro Y hY
    simpa [d] using fun (h : Y = 0) => False.elim (hY (by simp [h])))
  rw [hblock]
  change _ = 1 - Complex.reCLM (∑' Y, c Y)
  rw [Complex.reCLM.map_tsum hc]
  have he : formSymbol (g.nextForm C) p = ∑' Y, (d Y - (c Y).re) := by
    refine tsum_congr fun Y => ?_
    rw [hre]
    exact sub_mul _ _ _
  rw [he]
  change (∑' Y, (d Y - Complex.reCLM (c Y))) = _
  rw [hd.tsum_sub (Complex.reCLM.summable hc)]
  congr 1
  rw [tsum_eq_single 0]
  · simp [d]
  · intro Y hY
    simp [d, hY]

private theorem inverse_symbol_of_trial {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C) (p : Fin 2 → ℝ)
    (f : Lattice → ℂ) {M s : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    (hconv : ∀ x, applyKernel (convKer κ) f x = adjointWave g p x)
    (havg : ∀ Y, blockAverage g f Y = (s : ℂ) * Bg.latticeWave (complexMomentum p) Y) :
    (formSymbol (g.nextForm C) p)⁻¹ = 1 + s := by
  have hprec (x : Lattice) : applyKernel (g.precision κ) f x =
      ((1 + s : ℝ) : ℂ) * adjointWave g p x := by
    rw [precision_action hg hκ f hf, hconv, havg]
    simp only [adjointWave, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hpoint (x : Lattice) : f x =
      ((1 + s : ℝ) : ℂ) * applyKernel C (adjointWave g p) x := by
    calc
      f x = applyKernel C (applyKernel (g.precision κ) f) x :=
        (covariance_undoes_precision hg hκ hC hM hf x).symm
      _ = applyKernel C (fun y => ((1 + s : ℝ) : ℂ) * adjointWave g p y) x :=
        congrArg (fun v => applyKernel C v x) (funext hprec)
      _ = _ := by simp only [applyKernel, mul_left_comm (C x _ : ℂ), tsum_mul_left]
  have hzero : (s : ℂ) = ((1 + s : ℝ) : ℂ) *
      blockAverage g (applyKernel C (adjointWave g p)) 0 := by
    have h := havg 0
    rw [wave_zero, mul_one] at h
    refine h.symm.trans ?_
    unfold blockAverage
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [hpoint]; ac_rfl
  have hre := congrArg Complex.re hzero
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [next_symbol hg hC p]
  apply inv_eq_of_mul_eq_one_right
  nlinarith only [hre]

private theorem blockAverage_sum_waves (g : StepGrid) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (p : ι → Fin 2 → ℝ) (Y : Lattice) :
    blockAverage g (fun y => ∑ a, c a * Bg.latticeWave (complexMomentum (p a)) y) Y =
      ∑ a, c a * blockAverage g (Bg.latticeWave (complexMomentum (p a))) Y := by
  unfold blockAverage
  simp_rw [Finset.mul_sum, mul_left_comm (g.weight _ : ℂ)]
  rw [Finset.sum_comm]

private theorem alias_trial {g : StepGrid} (hg : g.IsLawful)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (D : Finset Lattice) (hD : Bg.IsDigitSet g.matᵀ D) (p : Fin 2 → ℝ)
    (hp : latticeSymbol p ≠ 0) :
    let k := fun (a : D) i => (Bg.aliasMomentum g.mat (complexMomentum p) a i).re
    let s := ∑ a : D,
      ‖Bg.blockAmplitude g.block (fun x => g.weight x) (complexMomentum (k a))‖ ^ 2 /
        ((g.side : ℝ) ^ 2 * formSymbol κ (k a))
    ∃ (f : Lattice → ℂ) (M : ℝ), 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧
      (∀ x, applyKernel (convKer κ) f x = adjointWave g p x) ∧
      (∀ Y, blockAverage g f Y = (s : ℂ) * Bg.latticeWave (complexMomentum p) Y) := by
  classical
  let k := fun (a : D) i => (Bg.aliasMomentum g.mat (complexMomentum p) a i).re
  let amp := Bg.blockAmplitude g.block (fun x => g.weight x)
  let d (a : D) : ℝ := (g.side : ℝ) ^ 2 * formSymbol κ (k a)
  let r (a : D) : ℝ := ‖amp (complexMomentum (k a))‖ ^ 2 / d a
  -- Divide the counting-adjoint coefficients by their fine precision eigenvalues.
  let c (a : D) : ℂ := amp (-complexMomentum (k a)) / (d a : ℂ)
  let f (x : Lattice) := ∑ a : D, c a * Bg.latticeWave (complexMomentum (k a)) x
  have hdet : g.mat.det ≠ 0 := by rw [grid_det hg]; have := hg.side_pos; positivity
  have hk (a : D) : 0 < formSymbol κ (k a) := alias_symbol_pos hdet hκ p hp a
  have hcast (a : D) : complexMomentum (k a) = Bg.aliasMomentum g.mat (complexMomentum p) a :=
    (alias_real_eq hdet p a).1
  have hcard : g.block.card = g.side ^ 2 := by
    rw [(Bg.GridDigits.proof g.mat hdet).2 g.block (block_digits hg), grid_det hg]
    simp
  have hcardC : (g.block.card : ℂ) = (((g.side : ℝ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hcard
  have hsideC : (g.block.card : ℂ) ≠ 0 := by
    exact_mod_cast (hcard ▸ pow_ne_zero 2 (Nat.ne_of_gt hg.side_pos) :
      g.block.card ≠ 0)
  obtain ⟨hforward, hadjoint⟩ := (Bg.BlockFourier.proof g.mat g.block D hdet
    (block_digits hg) hD).2.2 (complexMomentum p) |>.2.2.2 (fun x => g.weight x)
  have hforward' (a : D) (Y : Lattice) :
      blockAverage g (Bg.latticeWave (complexMomentum (k a))) Y =
        amp (complexMomentum (k a)) * Bg.latticeWave (complexMomentum p) Y := by
    rw [hcast]
    unfold blockAverage
    rw [← Finset.sum_coe_sort]
    exact hforward a Y
  have hcoef (a : D) : c a * (formSymbol κ (k a) : ℂ) =
      (g.block.card : ℂ)⁻¹ * amp (-complexMomentum (k a)) := by
    have hne : (formSymbol κ (k a) : ℂ) ≠ 0 := by exact_mod_cast (hk a).ne'
    dsimp only [c, d]
    rw [Complex.ofReal_mul, ← hcardC]
    field_simp [hsideC, hne]
  have hnormcoef (a : D) : c a * amp (complexMomentum (k a)) = (r a : ℂ) := by
    have h := Complex.mul_conj' (amp (complexMomentum (k a)))
    rw [← amplitude_conj] at h
    dsimp only [r, c]
    rw [div_mul_eq_mul_div, mul_comm (amp (-complexMomentum (k a))), h, Complex.ofReal_div,
      Complex.ofReal_pow]
  refine ⟨f, ∑ a : D, ‖c a‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_, ?_, ?_⟩
  · intro x
    simpa only [f, norm_mul, wave_norm, mul_one] using
      norm_sum_le Finset.univ (fun a : D => c a * Bg.latticeWave (complexMomentum (k a)) x)
  · intro x
    obtain ⟨⟨z, Y⟩, rfl⟩ := (block_digits hg).2 x
    change applyKernel (convKer κ) f (g.mat *ᵥ Y + z.val) = _
    rw [adjointWave_on_block hg, hadjoint Y z]
    unfold f
    rw [applyKernel_sum_waves (fun x => (conv_row_abs hκ x).1) c k]
    simp only [wave_eigenform hκ, ← mul_assoc, hcoef]
    simp only [mul_assoc, ← Finset.mul_sum, hcast, amp]
  · intro Y
    change blockAverage g f Y = ((∑ a : D, r a : ℝ) : ℂ) *
      Bg.latticeWave (complexMomentum p) Y
    simp only [f, blockAverage_sum_waves, hforward', ← mul_assoc, hnormcoef,
      ← Finset.sum_mul, Complex.ofReal_sum]

/-- The inverse coarse precision is the weighted fine inverse over its aliases, plus one. -/
theorem OneStepAlias.proof : OneStepAlias.Stmt := by
  intro A F g hg κ C hκ hC D hD p hp
  have hdet : g.mat.det ≠ 0 := by rw [grid_det hg.lawful]; have := hg.lawful.side_pos; positivity
  refine ⟨fun a => alias_symbol_pos hdet hκ p hp a, ?_⟩
  obtain ⟨f, M, hM, hf, hconv, havg⟩ := alias_trial hg.lawful hκ D hD p hp
  exact inverse_symbol_of_trial hg.lawful hκ hC p f hM hf hconv havg

end SigmaModel

