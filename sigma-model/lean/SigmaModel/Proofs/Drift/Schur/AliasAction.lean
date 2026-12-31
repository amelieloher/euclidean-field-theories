module

public import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Fourier action of the Schur precision

Bounded waves test the fine convolution and the block average in L2317–L2320.
The transformed prediction is the covariance applied to the counting adjoint,
as used in L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

@[expose] noncomputable def waveAction (K : Lattice → Lattice → ℝ) (u : Lattice → ℂ)
    (x : Lattice) : ℂ := ∑' y, (K x y : ℂ) * u y

@[expose] noncomputable def waveMean (g : StepGrid) (u : Lattice → ℂ) (Y : Lattice) : ℂ :=
  ∑ k ∈ g.block, (g.weight k : ℂ) * u (g.mat *ᵥ Y + k)

@[expose] noncomputable def waveAdjoint (g : StepGrid) (p : Fin 2 → ℝ) (x : Lattice) : ℂ :=
  (g.avg (g.index x) x : ℂ) * Bg.latticeWave (realMomentum p) (g.index x)

theorem wave_add_site (p : Fin 2 → ℂ) (x y : Lattice) :
    Bg.latticeWave p (x + y) = Bg.latticeWave p x * Bg.latticeWave p y := by
  simp only [Bg.latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

theorem waveAction_eigen {κ : Lattice → ℝ} (_hs : Summable (fun x => |κ x|))
    (q : Fin 2 → ℝ) (x : Lattice) :
    waveAction (convKer κ) (Bg.latticeWave (realMomentum q)) x =
      waveSymbol κ (realMomentum q) * Bg.latticeWave (realMomentum q) x := by
  let e := Equiv.addLeft x
  unfold waveAction
  rw [← e.tsum_eq]
  have he (y : Lattice) : (convKer κ x (e y) : ℂ) * Bg.latticeWave (realMomentum q) (e y) =
      Bg.latticeWave (realMomentum q) x * ((κ y : ℂ) * Bg.latticeWave (realMomentum q) y) := by
    change (κ ((x + y) - x) : ℂ) * Bg.latticeWave (realMomentum q) (x + y) = _
    rw [add_sub_cancel_left, wave_add_site]
    ring
  rw [tsum_congr he, tsum_mul_left, waveSymbol, mul_comm]

private theorem abs_summable_of_bound {K : Lattice → Lattice → ℝ} {x : Lattice}
    (hK : Summable (fun y => |K x y|)) {u : Lattice → ℂ} {M : ℝ} (hu : ∀ y, ‖u y‖ ≤ M) :
    Summable (fun y => (K x y : ℂ) * u y) := by
  apply Summable.of_norm
  exact (hK.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu y) (abs_nonneg _)

theorem waveAction_sum {K : Lattice → Lattice → ℝ} {ι : Type} (s : Finset ι)
    (f : ι → Lattice → ℂ) (c : ι → ℂ) (x : Lattice)
    (hK : Summable (fun y => |K x y|)) (h : ∀ i ∈ s, ∃ M : ℝ, ∀ y, ‖f i y‖ ≤ M) :
    waveAction K (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * waveAction K (f i) x := by
  unfold waveAction
  simp_rw [Finset.mul_sum, mul_left_comm (K x _ : ℂ)]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · intro i hi
    obtain ⟨M, hM⟩ := h i hi
    exact (abs_summable_of_bound hK hM).mul_left _

theorem waveAdjoint_on_block {g : StepGrid} (hg : g.IsLawful)
    (p : Fin 2 → ℝ) (Y : Lattice) (k : g.block) :
    waveAdjoint g p (g.mat *ᵥ Y + k.val) =
      (g.weight k : ℂ) * Bg.latticeWave (realMomentum p) Y := by
  have hk := (Finset.mem_filter.mp k.property).2
  have hi : g.index (g.mat *ᵥ Y + k.val) = Y := by
    rw [add_comm, hg.index_add, hk, zero_add]
  rw [waveAdjoint, hi, StepGrid.avg, add_sub_cancel_left]

private theorem waveAdjoint_norm_le {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (p : Fin 2 → ℝ) (x : Lattice) :
    ‖waveAdjoint g p x‖ ≤ A 0 / (g.side : ℝ) ^ 2 := by
  have hw (y : Lattice) : 0 ≤ g.weight y := by
    apply div_nonneg _ hg.mass_pos.le
    unfold StepGrid.rawWeight
    split_ifs
    · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
    · exact le_rfl
  simp only [waveAdjoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_real_norm,
    mul_one, StepGrid.avg, abs_of_nonneg (hw _)]
  exact hg.weight_le _

theorem waveAction_precision {g : StepGrid} (hg : g.IsLawful)
    {κ : Lattice → ℝ} (hs : Summable (fun z => |κ z|))
    (u : Lattice → ℂ) {M : ℝ} (hu : ∀ x, ‖u x‖ ≤ M) (x : Lattice) :
    waveAction (g.precision κ) u x =
      waveAction (convKer κ) u x + (g.avg (g.index x) x : ℂ) * waveMean g u (g.index x) := by
  let Y := g.index x
  let q y := (if g.index y = Y then (g.avg Y y : ℂ) * u y else 0)
  have hq (y : Lattice) : q y = (g.avg Y y : ℂ) * u y := by
    change (if g.index y = Y then (g.avg Y y : ℂ) * u y else 0) = _
    by_cases h : g.index y = Y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ObsFold.avg_eq_zero_of_index_ne hg h, Complex.ofReal_zero, zero_mul]
  let e := Equiv.addLeft (g.mat *ᵥ Y)
  have hq₀ (k : Lattice) (hk : k ∉ g.block) : q (e k) = 0 := by
    rw [hq]
    have hw : g.weight k = 0 := by
      have hidx : g.index k ≠ 0 := fun h =>
        hk ((ObsGrid.mem_block_iff_index hg k).mpr h)
      simp [StepGrid.weight, StepGrid.rawWeight, hidx]
    have he : g.avg Y (e k) = g.weight k := by
      change g.weight (g.mat *ᵥ Y + k - g.mat *ᵥ Y) = _
      rw [add_sub_cancel_left]
    rw [he, hw, Complex.ofReal_zero, zero_mul]
  have hsQ : Summable q := e.summable_iff.mp (summable_of_ne_finset_zero hq₀)
  have htQ : (∑' y, q y) = waveMean g u Y := by
    rw [← e.tsum_eq q, tsum_eq_sum hq₀]
    apply Finset.sum_congr rfl
    intro k _
    rw [hq]
    change (g.weight (g.mat *ᵥ Y + k - g.mat *ᵥ Y) : ℂ) * u (g.mat *ᵥ Y + k) = _
    rw [add_sub_cancel_left]
  have hκ : Summable (fun y => |convKer κ x y|) := (Equiv.subRight x).summable_iff.mpr hs
  have he (y : Lattice) : (g.precision κ x y : ℂ) * u y =
      (convKer κ x y : ℂ) * u y + (g.avg Y x : ℂ) * q y := by
    rw [hq, StepGrid.precision]
    by_cases hy : g.index x = g.index y
    · rw [ite_eq_left hy]
      change ((convKer κ x y + g.avg Y x * g.avg Y y : ℝ) : ℂ) * u y = _
      push_cast
      ring
    · rw [ite_eq_right hy, ObsFold.avg_eq_zero_of_index_ne hg (Ne.symm hy)]
      simp
  unfold waveAction
  rw [tsum_congr he, (abs_summable_of_bound hκ hu).tsum_add (hsQ.mul_left _), tsum_mul_left, htQ]

theorem pred_waveAction {g : StepGrid} (hg : g.IsLawful) (hD : Bg.IsDigitSet g.mat g.block)
    {C : Lattice → Lattice → ℝ} (x : Lattice) (hC : Summable (fun y => |C x y|))
    {A : ℕ → ℝ} (hr : g.IsRegular A) (p : Fin 2 → ℝ) :
    Summable (fun Y => (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y) ∧
      waveAction C (waveAdjoint g p) x =
        ∑' Y, (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y := by
  let e : Lattice × g.block ≃ Lattice := (Equiv.prodComm _ _).trans (Equiv.ofBijective _ hD)
  let f y := (C x y : ℂ) * waveAdjoint g p y
  have hf : Summable f := abs_summable_of_bound hC (waveAdjoint_norm_le hr p)
  have hprod : Summable (fun t => f (e t)) := e.summable_iff.mpr hf
  have hblock (Y : Lattice) : (∑' k, f (e (Y, k))) =
      (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y := by
    have he (k : g.block) : e (Y, k) = g.mat *ᵥ Y + k.val := rfl
    simp_rw [f, he, waveAdjoint_on_block hg, ← mul_assoc]
    rw [tsum_fintype, ← Finset.sum_mul]
    simp only [StepGrid.pred, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_coe_sort g.block (fun k => (C x (g.mat *ᵥ Y + k) : ℂ) * g.weight k)]
  refine ⟨by simpa only [hblock] using hprod.prod, ?_⟩
  rw [waveAction, ← e.tsum_eq f, hprod.tsum_prod]
  exact tsum_congr hblock

end SigmaModel.DriftSchur
