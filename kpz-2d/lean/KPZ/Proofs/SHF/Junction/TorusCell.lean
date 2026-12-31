module

public import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.TorusUnfold
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Common.Lattice

/-!
# Corollary 3.5 of the SHF paper on a torus: the cell integral as a plane integral

For one sample point: let `Q_i ≥ 0` (`i ≤ k`) be positive kernels on the plane, invariant under
common lattice translations of both ends, and `q_i` real kernels that agree with the torus
kernels `∑_β Q_i(x, y + β)` (as real numbers) wherever these are finite. For periodic `A₀, B ≥ 0`
and a periodic bounded `ψ`, if `∫ 1_cell(y₀) A₀(y₀) B(y_{k+1}) ∏_i Q_i(y_i, y_{i+1}) dy < ∞`, then
(`torus_cell_integral`)

`∫_{cell^{k+2}} ∏_i q_i(x_i, x_{i+1}) (A₀(x₀) B(x_{k+1})).toReal ψ(x) dx`
`  = ∫_{(ℝ²)^{k+2}} (1_cell A₀(y₀) B(y_{k+1}) ∏_i Q_i(y_i, y_{i+1})).toReal ψ(y) dy`.

Both sides are split into positive and negative parts of `ψ` and the lower integrals are unfolded
by `torus_unfold`; the finiteness makes the torus kernels finite almost everywhere where
`A₀ B ≠ 0`, so that the real kernels `q_i` may be replaced by the `ℝ≥0∞`-valued ones.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {l : ℝ≥0∞}

/-- A set integral over `cell^n` as an integral with the product of the indicators. -/
public theorem torus_setLIntegral_pi {n : ℕ} {F : (Fin n → Plane) → ℝ≥0∞} :
    ∫⁻ x in univ.pi (fun _ : Fin n => cell l), F x =
      ∫⁻ x, (∏ j, (cell l).indicator 1 (x j)) * F x := by
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => Maps.measurableSet_cell l)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ univ.pi (fun _ : Fin n => cell l)
  · rw [indicator_of_mem hx, Finset.prod_eq_one fun j _ => by
      rw [indicator_of_mem (hx j (mem_univ j)), Pi.one_apply], one_mul]
  · rw [indicator_of_notMem hx]
    simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [indicator_of_notMem hj]), zero_mul]

/-- Each factor of a finite product of nonzero terms is finite. -/
private theorem torus_ne_top_of_prod {n : ℕ} {a : Fin n → ℝ≥0∞} (h0 : ∀ i, a i ≠ 0)
    (ht : ∏ i, a i ≠ ⊤) (i : Fin n) : a i ≠ ⊤ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at ht
  have hc : ∏ j ∈ Finset.univ.erase i, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  intro hi
  exact ht (by rw [hi, ENNReal.top_mul hc])

private theorem torus_indicator_mul (A₀ : Plane → ℝ≥0∞) (y : Plane) :
    (cell l).indicator 1 y * A₀ y = (cell l).indicator A₀ y := by
  by_cases hy : y ∈ cell l
  · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]

/-- **The cell integral as a plane integral** (one sample point). See the module docstring. -/
public theorem torus_cell_integral (hl : 0 < l) {k : ℕ}
    (Q : Fin (k + 1) → Plane → Plane → ℝ≥0∞) (q : Fin (k + 1) → Plane → Plane → ℝ)
    (hQ : ∀ i, Measurable (Function.uncurry (Q i)))
    (hQinv : ∀ i x y a, a ∈ lattice l → Q i (x + a) (y + a) = Q i x y)
    (hQ0 : ∀ i x y, Q i x y ≠ 0)
    (hq : ∀ i x y, ∑' β : lattice l, Q i x (y + β) ≠ ⊤ →
      q i x y = (∑' β : lattice l, Q i x (y + β)).toReal)
    {A₀ B : Plane → ℝ≥0∞} (hA : Measurable A₀) (hB : Measurable B)
    (hAper : ∀ y a, a ∈ lattice l → A₀ (y + a) = A₀ y)
    (hBper : ∀ y a, a ∈ lattice l → B (y + a) = B y)
    {ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hψper : ∀ x β, (∀ i, β i ∈ lattice l) → ψ (x + β) = ψ x)
    (hfin : ∫⁻ y : Fin (k + 2) → Plane, (cell l).indicator A₀ (y 0) * B (y (Fin.last (k + 1))) *
      ∏ i : Fin (k + 1), Q i (y i.castSucc) (y i.succ) ≠ ⊤) :
    ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
        (∏ i : Fin (k + 1), q i (x i.castSucc) (x i.succ)) *
          ((A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) =
      ∫ y : Fin (k + 2) → Plane, ((cell l).indicator A₀ (y 0) * B (y (Fin.last (k + 1))) *
        ∏ i : Fin (k + 1), Q i (y i.castSucc) (y i.succ)).toReal * ψ y := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  have hc := Maps.measurableSet_cell l
  set μc := (volume : Measure (Fin (k + 2) → Plane)).restrict
    (univ.pi fun _ : Fin (k + 2) => cell l) with hμc
  have h0 : Measurable fun x : Fin (k + 2) → Plane => x 0 := measurable_pi_apply 0
  have hlast : Measurable fun x : Fin (k + 2) → Plane => x (Fin.last (k + 1)) :=
    measurable_pi_apply _
  have hQx (i : Fin (k + 1)) {f g : (Fin (k + 2) → Plane) → Plane} (hf : Measurable f)
      (hg : Measurable g) : Measurable fun x => Q i (f x) (g x) :=
    (hQ i).comp (hf.prodMk hg)
  -- the torus product `∏_i ∑_β Q_i` and the plane product `∏_i Q_i`
  set S : (Fin (k + 2) → Plane) → ℝ≥0∞ := fun x =>
    ∏ i : Fin (k + 1), ∑' β : lattice l, Q i (x i.castSucc) (x i.succ + β) with hS
  set PQ : (Fin (k + 2) → Plane) → ℝ≥0∞ := fun y =>
    ∏ i : Fin (k + 1), Q i (y i.castSucc) (y i.succ) with hPQ
  have hSm : Measurable S := Finset.measurable_prod _ fun i _ => Measurable.tsum fun β =>
    hQx i (measurable_pi_apply _) ((measurable_pi_apply _).add_const _)
  have hPQm : Measurable PQ := Finset.measurable_prod _ fun i _ =>
    hQx i (measurable_pi_apply _) (measurable_pi_apply _)
  -- unfolding with a periodic weight `A₀(x₀) B(x_{k+1}) c(x)`
  have hunf (c : (Fin (k + 2) → Plane) → ℝ≥0∞) (hcm : Measurable c)
      (hcper : ∀ x β, (∀ i, β i ∈ lattice l) → c (x + β) = c x) :
      ∫⁻ x, A₀ (x 0) * B (x (Fin.last (k + 1))) * S x * c x ∂μc =
        ∫⁻ y, (cell l).indicator A₀ (y 0) * B (y (Fin.last (k + 1))) * PQ y * c y := by
    have hG : Measurable fun x : Fin (k + 2) → Plane =>
        A₀ (x 0) * B (x (Fin.last (k + 1))) * c x :=
      ((hA.comp h0).mul (hB.comp hlast)).mul hcm
    have hGper : ∀ x (β : Fin (k + 2) → Plane), (∀ i, β i ∈ lattice l) →
        A₀ ((x + β) 0) * B ((x + β) (Fin.last (k + 1))) * c (x + β) =
          A₀ (x 0) * B (x (Fin.last (k + 1))) * c x := by
      intro x β hβ
      simp only [Pi.add_apply, hAper _ _ (hβ 0), hBper _ _ (hβ _), hcper x β hβ]
    have h := torus_unfold hl (k + 1) Q _ hQ hG hQinv hGper
    rw [hμc, torus_setLIntegral_pi]
    refine (lintegral_congr fun x => ?_).trans (h.trans (lintegral_congr fun y => ?_))
    · simp only [hS]
      ring
    · rw [← torus_indicator_mul A₀ (y 0)]
      simp only [hPQ]
      ring
  -- the finiteness on the cell
  have hW : Measurable fun x : Fin (k + 2) → Plane => A₀ (x 0) * B (x (Fin.last (k + 1))) * S x :=
    ((hA.comp h0).mul (hB.comp hlast)).mul hSm
  have hWfin : ∫⁻ x, A₀ (x 0) * B (x (Fin.last (k + 1))) * S x ∂μc ≠ ⊤ := by
    have h := hunf 1 measurable_const (fun _ _ _ => rfl)
    simp only [Pi.one_apply, mul_one] at h
    rw [h]
    exact hfin
  have hψp : Measurable fun x => ENNReal.ofReal (ψ x) := ENNReal.measurable_ofReal.comp hψ
  have hψn : Measurable fun x => ENNReal.ofReal (-ψ x) := ENNReal.measurable_ofReal.comp hψ.neg
  -- the left side as positive and negative parts
  have hL : ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
      (∏ i : Fin (k + 1), q i (x i.castSucc) (x i.succ)) *
        ((A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) =
      ∫ x, (A₀ (x 0) * B (x (Fin.last (k + 1))) * S x).toReal * ψ x ∂μc := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top hW hWfin] with x hx
    by_cases hAB : A₀ (x 0) * B (x (Fin.last (k + 1))) = 0
    · simp only [hAB, zero_mul, ENNReal.toReal_zero, mul_zero]
    have hSt : S x ≠ ⊤ := by
      intro h
      rw [h, ENNReal.mul_top hAB] at hx
      exact lt_irrefl _ hx
    have hS0 (i : Fin (k + 1)) :
        ∑' β : lattice l, Q i (x i.castSucc) (x i.succ + β) ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (hQ0 i (x i.castSucc) (x i.succ)))
        ?_)
      have h := ENNReal.le_tsum (f := fun β : lattice l => Q i (x i.castSucc) (x i.succ + β))
        ⟨0, WeightAux.zero_mem_lattice l⟩
      simpa only [add_zero] using h
    have hq' (i : Fin (k + 1)) : q i (x i.castSucc) (x i.succ) =
        (∑' β : lattice l, Q i (x i.castSucc) (x i.succ + β)).toReal :=
      hq i _ _ (torus_ne_top_of_prod hS0 hSt i)
    simp only [Finset.prod_congr rfl fun i _ => hq' i, hS, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    ring
  have hWp : Measurable fun y : Fin (k + 2) → Plane =>
      (cell l).indicator A₀ (y 0) * B (y (Fin.last (k + 1))) * PQ y :=
    (((hA.indicator hc).comp h0).mul (hB.comp hlast)).mul hPQm
  rw [hL, multi_integral_toReal_mul hW hWfin hψ hM, multi_integral_toReal_mul hWp hfin hψ hM,
    hunf _ hψp (fun x β hβ => by simp only [hψper x β hβ]),
    hunf _ hψn (fun x β hβ => by simp only [hψper x β hβ])]

end KPZ.SHF
