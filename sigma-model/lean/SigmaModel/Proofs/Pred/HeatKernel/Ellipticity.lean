module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Drift.Schur.LaplaceEnergy
public import SigmaModel.Proofs.Pred.HeatKernel.Box

/-!
# Elliptic lower bound on the real Fourier symbol (P2:L2423)

Apply the plane quadratic form to the real and imaginary parts of a finitely
supported complex plane wave, then take the square-truncation limit.
-/

public section

namespace SigmaModel.CutHeat

open SigmaModel.Pred Complex FreeStep

private theorem quadratic_finite (K : Lattice → Lattice → ℝ)
    (s : Finset Lattice) (f : Lattice → ℝ) (hf : ∀ x ∉ s, f x = 0) :
    planeQuadratic K f = ∑ x : s, ∑ y : s, f x * K x y * f y := by
  classical
  unfold planeQuadratic
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [hf x hx])]
  rw [Finset.sum_coe_sort s (fun x => ∑ y : s, f x * K x y * f y)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [tsum_eq_sum (s := s) (fun y hy => by simp [hf y hy]),
    Finset.sum_coe_sort s (fun y => f x * K x y * f y)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by ring

private theorem grad_finite {s : Finset Lattice} {f : Lattice → ℝ}
    (hf : ∀ x ∉ s, f x = 0) (i : Fin 2) :
    Summable (fun x => grad f (x,i)^2) := by
  classical
  apply summable_of_ne_finset_zero (s := s ∪ s.map (Equiv.subRight (unitStep i)).toEmbedding)
  intro x hx
  have h₁ : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
  have h₂ : x + unitStep i ∉ s := fun h => hx (Finset.mem_union_right _
    (Finset.mem_map.mpr ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩))
  simp [grad, hf _ h₁, hf _ h₂]

private theorem dirichlet_sum {s : Finset Lattice} {f : Lattice → ℝ}
    (hf : ∀ x ∉ s, f x = 0) :
    planeDirichlet f = ∑' x, ∑ i, grad f (x,i)^2 := by
  unfold planeDirichlet
  have hs (i : Fin 2) := grad_finite hf i
  have hsum : Summable (fun e : Edge => grad f e ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun x => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Fin.sum_univ_two]
    exact (hs 0).add (hs 1)
  rw [hsum.tsum_prod]
  simp only [tsum_fintype]

private theorem finite_form_compare {c B rate : ℝ} {κ : Lattice → ℝ}
    (h : PlaneForm c B rate (convKer κ)) (s : Finset Lattice) (v : s → ℂ) :
    c * (∑ x : s, ∑ y : s, star (v x) *
      (laplaceForm (y.val - x.val) : ℂ) * v y).re ≤
      (∑ x : s, ∑ y : s, star (v x) * (κ (y.val - x.val) : ℂ) * v y).re := by
  classical
  let u (x : Lattice) : ℂ := if hx : x ∈ s then v ⟨x,hx⟩ else 0
  let f (x : Lattice) := (u x).re
  let g (x : Lattice) := (u x).im
  have hf (x : Lattice) (hx : x ∉ s) : f x = 0 := by simp [f, u, hx]
  have hg (x : Lattice) (hx : x ∉ s) : g x = 0 := by simp [g, u, hx]
  have hfs : (Function.support f).Finite :=
    s.finite_toSet.subset fun x hx => by by_contra h'; exact hx (hf x h')
  have hgs : (Function.support g).Finite :=
    s.finite_toSet.subset fun x hx => by by_contra h'; exact hx (hg x h')
  have hQ := add_le_add (h.2.2.2 f hfs).1 (h.2.2.2 g hgs).1
  rw [quadratic_finite _ s f hf, quadratic_finite _ s g hg,
    dirichlet_sum hf, dirichlet_sum hg, ← mul_add] at hQ
  have hE := DriftSchur.laplaceEnergy s v
  change _ = ∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2 at hE
  rw [hE]
  have he (x : Lattice) (i : Fin 2) :
      ‖u (x + unitStep i) - u x‖ ^ 2 = grad f (x,i)^2 + grad g (x,i)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [grad, f, g, Complex.sub_re, Complex.sub_im, pow_two]
  simp_rw [he, Finset.sum_add_distrib]
  have hsf : Summable (fun x => ∑ i, grad f (x,i)^2) := by
    simp only [Fin.sum_univ_two]
    exact (grad_finite hf 0).add (grad_finite hf 1)
  have hsg : Summable (fun x => ∑ i, grad g (x,i)^2) := by
    simp only [Fin.sum_univ_two]
    exact (grad_finite hg 0).add (grad_finite hg 1)
  rw [hsf.tsum_add hsg]
  refine hQ.trans_eq ?_
  simp only [← Finset.sum_add_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [convKer, f, g, u, x.property, y.property, Complex.mul_re, Complex.mul_im]

private theorem plane_wave_pair (κ : Lattice → ℝ) (p : Fin 2 → ℝ)
    (x y : Lattice) :
    (star (Bg.latticeWave (realMomentum p) x) *
      (κ (y - x) : ℂ) * Bg.latticeWave (realMomentum p) y).re =
        κ (y - x) * Real.cos (∑ i, p i * ((y - x) i : ℝ)) := by
  rw [Complex.star_def, wave_real_conj]
  have he : Bg.latticeWave (-realMomentum p) x *
      Bg.latticeWave (realMomentum p) y = Bg.latticeWave (realMomentum p) (y - x) := by
    unfold Bg.latticeWave
    rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.sub_apply]
    ring
  rw [mul_comm _ (κ (y - x) : ℂ), mul_assoc, he, Complex.mul_re, wave_real_re]
  simp

theorem planeForm_elliptic {c B rate : ℝ} {κ : Lattice → ℝ}
    (h : PlaneForm c B rate (convKer κ)) (hκ : Summable fun z => |κ z|)
    (p : Fin 2 → ℝ) : c * latticeSymbol p ≤ formSymbol κ p := by
  let ψ (x : Lattice) := κ x - c * laplaceForm x
  have hψ : Summable fun z => |ψ z| := by
    have hl : Summable (fun z => |c * laplaceForm z|) := by
      simpa using DriftSchur.laplace_scaled_summable c (fun _ => 1)
    exact (hκ.add hl).of_nonneg_of_le (fun _ => abs_nonneg _) fun z => abs_sub _ _
  have hfinite (s : Finset Lattice) (q : Fin 2 → ℝ) :
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, ψ (y - x) *
        Real.cos (∑ i, q i * ((y - x) i : ℝ)) := by
    have hc := finite_form_compare h s (fun x => Bg.latticeWave (realMomentum q) x.val)
    simp only [Complex.re_sum, plane_wave_pair] at hc
    have he : (∑ x ∈ s, ∑ y ∈ s, ψ (y-x) *
        Real.cos (∑ i, q i * ((y-x) i : ℝ))) =
        ∑ x : s, ∑ y : s, ψ (y.val-x.val) *
          Real.cos (∑ i, q i * ((y.val-x.val) i : ℝ)) := by
      rw [Finset.sum_coe_sort s (fun x => ∑ y : s, ψ (y.val-x) *
        Real.cos (∑ i, q i * ((y.val-x) i : ℝ)))]
      exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort s (fun y =>
        ψ (y-x) * Real.cos (∑ i, q i * ((y-x) i : ℝ)))).symm
    rw [he]
    dsimp [ψ]
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_nonneg.mpr hc
  have hpos := symbol_nonneg_of_finite ψ hψ hfinite p
  have ht (z : Lattice) : ψ z * Real.cos (∑ i, p i * (z i : ℝ)) =
      κ z * Real.cos (∑ i, p i * (z i : ℝ)) -
        (c * laplaceForm z) * Real.cos (∑ i, p i * (z i : ℝ)) := by
    dsimp [ψ]
    ring
  have hsum (f : Lattice → ℝ) (hf : Summable fun z => |f z|) :
      Summable fun z => f z * Real.cos (∑ i, p i * (z i : ℝ)) := by
    apply Summable.of_norm
    refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold formSymbol at hpos
  simp_rw [ht] at hpos
  have hl : Summable (fun z => |c * laplaceForm z|) := by
    simpa using DriftSchur.laplace_scaled_summable c (fun _ => 1)
  rw [(hsum κ hκ).tsum_sub (hsum _ hl)] at hpos
  change 0 ≤ formSymbol κ p - formSymbol (fun z => c * laplaceForm z) p at hpos
  rw [DriftSchur.laplace_scaled_symbol] at hpos
  linarith

end SigmaModel.CutHeat

