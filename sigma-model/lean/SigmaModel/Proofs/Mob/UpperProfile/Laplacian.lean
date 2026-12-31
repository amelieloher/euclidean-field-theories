module

public import SigmaModel.Proofs.Spin.Planar.Green
public import SigmaModel.Proofs.Spin.Planar.Vanishing
public import SigmaModel.Proofs.Obs.Fold.LaplaceForm

/-! Finite Laplacians and the planar minus-one norm, L5660.
The identification uses the Green solution and uniqueness from Spin/Planar.
The finite stencil calculation adapts Spin/Planar/Vanishing.lean in this repository. -/

public section

namespace SigmaModel
namespace FiniteLaplacian

open Filter SpinPlanar ObsFold
open scoped Topology

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- Translation of a finitely supported array, read at x+a. -/
@[expose] def shift (a : G) (f : G →₀ ℂ) : G →₀ ℂ :=
  Finsupp.equivMapDomain (Equiv.addRight (-a)) f

@[simp] theorem shift_apply (a : G) (f : G →₀ ℂ) (x : G) :
    shift a f x = f (x + a) := by
  rw [shift, Finsupp.equivMapDomain_apply]
  simp

/-- Positive Laplacian with a pair of shifts in each coordinate. -/
@[expose] def lap (u : Fin 2 → G) (f : G →₀ ℂ) : G →₀ ℂ :=
  ∑ i, ((2 : ℂ) • f - shift (u i) f - shift (-u i) f)

theorem lap_apply (u : Fin 2 → G) (f : G →₀ ℂ) (x : G) :
    lap u f x = ∑ i, (2 * f x - f (x + u i) - f (x - u i)) := by
  simp [lap, sub_eq_add_neg]

theorem lap_smul {G : Type*} [AddCommGroup G] (u : Fin 2 → G) (z : ℂ) (f : G →₀ ℂ) :
    lap u (z • f) = z • lap u f := by
  ext x
  simp only [lap_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mapDomain_shift {H : Type*} [AddCommGroup H] (p : G → H) (a : G) (b : H)
    (hp : ∀ x, p (x - a) = p x - b) (f : G →₀ ℂ) :
    Finsupp.mapDomain p (shift a f) = shift b (Finsupp.mapDomain p f) := by
  simp only [shift, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  congr 1
  funext x
  simpa [sub_eq_add_neg] using hp x

theorem mapDomain_lap {H : Type*} [AddCommGroup H] (p : G → H) (u : Fin 2 → G)
    (v : Fin 2 → H) (hp : ∀ x a, p (x + a) = p x + (p a - p 0))
    (hu : ∀ i, p (u i) - p 0 = v i) (f : G →₀ ℂ) :
    Finsupp.mapDomain p (lap u f) = lap v (Finsupp.mapDomain p f) := by
  have h (a : G) (b : H) (hab : ∀ x, p (x + a) = p x + b) :
      ∀ x, p (x - a) = p x - b := by
    intro x
    have := hab (x - a)
    rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  have hpos (i : Fin 2) : ∀ x, p (x + u i) = p x + v i := fun x => by rw [hp, hu]
  simp only [lap, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mapDomain_shift p _ _ (h _ _ (hpos i)), mapDomain_shift p _ (-v i)]
  intro x
  simpa [sub_eq_add_neg] using hpos i x

omit [AddCommGroup G] in
theorem sum_eq_tsum (f : G →₀ ℂ) : f.sum (fun _ a => a) = ∑' x, f x := by
  rw [Finsupp.sum, tsum_eq_sum]
  intro x hx
  exact Finsupp.notMem_support_iff.mp hx

omit [AddCommGroup G] in
theorem summable_mul (f : G →₀ ℂ) (v : G → ℂ) :
    Summable (fun x => f x * v x) :=
  summable_of_ne_finset_zero (s := f.support) fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

omit [AddCommGroup G] in
theorem norm_summable (f : G →₀ ℂ) : Summable (fun x => ‖f x‖) :=
  summable_of_ne_finset_zero (s := f.support) fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, norm_zero]

theorem lap_mass (u : Fin 2 → G) (f : G →₀ ℂ) :
    (lap u f).sum (fun _ a => a) = 0 := by
  rw [sum_eq_tsum]
  have hs (a : G) : Summable (fun x => f (x + a)) :=
    (Equiv.addRight a).summable_iff.mpr (norm_summable f).of_norm
  simp only [lap_apply]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have he : (fun x => f (x - u i)) = fun x => f (x + -u i) := by
      funext x
      rw [sub_eq_add_neg]
    rw [Summable.tsum_sub ((norm_summable f).of_norm.mul_left 2 |>.sub (hs _))
        (by rw [he]; exact hs _),
      Summable.tsum_sub ((norm_summable f).of_norm.mul_left 2) (hs _), tsum_mul_left]
    have hpos : (∑' x, f (x + u i)) = ∑' x, f x :=
      (Equiv.addRight (u i)).tsum_eq (fun x => f x)
    rw [hpos]
    have hh : (∑' x, f (x - u i)) = ∑' x, f x := by
      rw [he]
      exact (Equiv.addRight (-u i)).tsum_eq _
    rw [hh]
    ring
  · intro i _
    exact (((norm_summable f).of_norm.mul_left 2).sub (hs _)).sub
      (by simpa only [sub_eq_add_neg] using hs (-u i))

theorem plane_lap_action (f : Lattice →₀ ℂ) :
    fieldAction (convKer laplaceForm) f = lap unitStep f := by
  funext x
  rw [fieldAction, ← (Equiv.addLeft x).tsum_eq]
  change (∑' z, (laplaceForm (x + z - x) : ℂ) * f (x + z)) = _
  simp only [add_sub_cancel_left, ObsFold.laplace_coeff, Complex.ofReal_sub,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_ofNat, sub_mul]
  have he (z y : Lattice) (a : ℂ) :
      (if z = y then a else 0) * f (x + z) = if z = y then a * f (x + y) else 0 := by
    split_ifs with h
    · rw [h]
    · exact zero_mul _
  simp only [he, one_mul]
  have hs (y : Lattice) (a : ℂ) : Summable (fun z : Lattice => if z = y then a else 0) :=
    summable_of_ne_finset_zero (s := {y}) fun z hz => ite_eq_right (by simpa using hz)
  rw [(((hs _ _).sub (hs _ _)).sub (hs _ _)).sub (hs _ _) |>.tsum_sub (hs _ _),
    (((hs _ _).sub (hs _ _)).sub (hs _ _)).tsum_sub (hs _ _),
    ((hs _ _).sub (hs _ _)).tsum_sub (hs _ _), (hs _ _).tsum_sub (hs _ _)]
  simp only [tsum_ite_eq, add_zero, lap_apply, Fin.sum_univ_two]
  have h0 : unitStep 0 = ![1, 0] := by ext i; fin_cases i <;> simp [unitStep]
  have h1 : unitStep 1 = ![0, 1] := by ext i; fin_cases i <;> simp [unitStep]
  have hn0 : -unitStep 0 = ![-1, 0] := by rw [h0]; ext i; fin_cases i <;> rfl
  have hn1 : -unitStep 1 = ![0, -1] := by rw [h1]; ext i; fin_cases i <;> rfl
  rw [show x - unitStep 0 = x + ![-1, 0] by rw [sub_eq_add_neg, hn0],
    show x - unitStep 1 = x + ![0, -1] by rw [sub_eq_add_neg, hn1], h0, h1]
  ring

omit [AddCommGroup G] in
private theorem square_summable (f : G →₀ ℂ) : Summable (fun x => ‖f x‖ ^ 2) :=
  summable_of_ne_finset_zero (s := f.support) fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, norm_zero, zero_pow (by decide)]

private theorem cross_summable (f : G →₀ ℂ) (a : G) :
    Summable (fun x => (f (x + a) * star (f x)).re) := by
  refine summable_of_ne_finset_zero (s := f.support) fun x hx => ?_
  simp [Finsupp.notMem_support_iff.mp hx]

private theorem edge_pair_point (z p m : ℂ) :
    ((2 * z - p - m) * star z).re =
      2 * ‖z‖ ^ 2 - (p * star z).re - (z * star m).re := by
  simp only [sub_mul, Complex.sub_re, Complex.star_def, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

private theorem edge_pair (f : G →₀ ℂ) (a : G) :
    (∑' x, ((2 * f x - f (x + a) - f (x - a)) * star (f x)).re) =
      ∑' x, ‖f (x + a) - f x‖ ^ 2 := by
  let A := fun x => ‖f x‖ ^ 2
  let C := fun x => (f (x + a) * star (f x)).re
  have hsA : Summable A := square_summable f
  have hsC : Summable C := cross_summable f a
  have htA : Summable (fun x => A (x + a)) := by
    simpa only [Equiv.coe_addRight, Function.comp_def] using
      (Equiv.addRight a).summable_iff.mpr hsA
  have htC : Summable (fun x => C (x - a)) := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight, Function.comp_def] using
      (Equiv.addRight (-a)).summable_iff.mpr hsC
  have he (x : G) : ((2 * f x - f (x + a) - f (x - a)) * star (f x)).re =
      2 * A x - C x - C (x - a) := by
    simpa only [C, A, sub_add_cancel] using edge_pair_point (f x) (f (x + a)) (f (x - a))
  have hf (x : G) : ‖f (x + a) - f x‖ ^ 2 =
      A (x + a) + A x - 2 * C x := by
    simp only [A, C, Complex.sq_norm, Complex.normSq_sub, Complex.star_def]
  simp_rw [he, hf]
  rw [Summable.tsum_sub ((hsA.mul_left 2).sub hsC) htC,
    Summable.tsum_sub (hsA.mul_left 2) hsC,
    Summable.tsum_sub (htA.add hsA) (hsC.mul_left 2),
    Summable.tsum_add htA hsA, tsum_mul_left, tsum_mul_left]
  have hA : (∑' x, A (x + a)) = ∑' x, A x := by
    simpa only [Equiv.coe_addRight] using (Equiv.addRight a).tsum_eq A
  have hC : (∑' x, C (x - a)) = ∑' x, C x := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using
      (Equiv.addRight (-a)).tsum_eq C
  rw [hA, hC]
  ring

/-- Summation by parts for the positive finite Laplacian. -/
theorem lap_pair {G : Type} [AddCommGroup G] (u : Fin 2 → G) (f : G →₀ ℂ) :
    fieldPair (lap u f) f = ∑ i, ∑' x, ‖f (x + u i) - f x‖ ^ 2 := by
  unfold fieldPair
  have hr : (∑' x, lap u f x * star (f x)).re =
      ∑' x, (lap u f x * star (f x)).re :=
    Complex.reCLM.map_tsum (summable_mul (lap u f) fun x => star (f x))
  rw [hr]
  simp_rw [lap_apply, Finset.sum_mul, Complex.re_sum]
  rw [Summable.tsum_finsetSum]
  · simp_rw [edge_pair]
  · intro i _
    refine summable_of_ne_finset_zero (s := f.support) fun x hx => ?_
    simp [Finsupp.notMem_support_iff.mp hx]

/-- The Dirichlet energy of a finite array is its squared minus-one Laplacian norm. -/
theorem minusSq_pair {F : FormClass} (hF : IsForm F laplaceForm) (f : Lattice →₀ ℂ) :
    spinMinusSq (lap unitStep f) = fieldPair (lap unitStep f) f := by
  classical
  let b := lap unitStep f
  have hs := norm_summable b
  have hz : HasSum (fun x => b x) 0 := by
    rw [← lap_mass unitStep f, sum_eq_tsum]
    exact hs.of_norm.hasSum
  let M := ∑ x ∈ b.support, euclNorm x * ‖b x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hm (s : Finset Lattice) : ∑ y ∈ s, euclNorm y * ‖b y‖ ≤ M := by
    calc
      _ = ∑ y ∈ s ∩ b.support, euclNorm y * ‖b y‖ := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro x hx hn
        have hb : x ∉ b.support := fun h => hn (Finset.mem_inter.mpr ⟨hx, h⟩)
        simp [Finsupp.notMem_support_iff.mp hb]
      _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun x _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hi := greenDensity_integrable hF hM hs hz hm
  have hsol := greenField_solves hF hs hz hi
  have he := laplace_vanishing_unique (greenField_cofinite laplaceForm b)
    (norm_summable f).of_norm.tendsto_cofinite_zero (hsol.trans (plane_lap_action f).symm)
  have hp := greenField_energy laplaceForm hs hi
  rw [he] at hp
  unfold spinMinusSq
  rw [← funext LaplaceForm.proof.2, ← row_fourier_finsupp]
  exact hp.symm

end

end FiniteLaplacian
end SigmaModel


