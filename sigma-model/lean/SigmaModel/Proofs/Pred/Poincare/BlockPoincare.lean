module

public import SigmaModel.Proofs.Pred.Poincare.BlockPartition
public import SigmaModel.Proofs.Pred.Poincare.GridCoordinates
import SigmaModel.Proofs.Compact.GridFacts.Weights

/-! CutBlockPoincare, P2:L2398. -/

public section

open scoped Matrix

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Poincare CompactGridFacts

private theorem torus_block_sum (g : Grid) (hg : g.Legal) (Y : g.Y)
    (F : g.X → ℝ) (hF : ∀ x, g.index x ≠ Y → F x = 0) :
    (∑ p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val),
      F (torusPoint g Y p.1 p.2)) = ∑ x, F x := by
  classical
  let s := Finset.univ.image
    (fun p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val) => torusPoint g Y p.1 p.2)
  have hinj : Function.Injective
      (fun p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val) => torusPoint g Y p.1 p.2) := by
    intro p q h
    have he : torusEquiv g hg ⟨Y,p⟩ = torusEquiv g hg ⟨Y,q⟩ := by
      rw [torusEquiv_apply, torusEquiv_apply]; exact h
    simpa using (torusEquiv g hg).injective he
  have hzero (x : g.X) (hx : x ∉ s) : F x = 0 := by
    apply hF
    intro h
    obtain ⟨i, hi, j, hj, hrep⟩ := torusPoint_repr g hg x
    rw [h] at hi hj hrep
    exact hx (Finset.mem_image.mpr ⟨(⟨i,hi⟩,⟨j,hj⟩), Finset.mem_univ _, hrep⟩)
  calc
    _ = ∑ x ∈ s, F x := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hzero x hx

private theorem plane_block_sum (g : Grid) (hg : g.Legal) (Y : Lattice)
    (F : Lattice → ℝ) (hF : ∀ x, g.liftIndex x ≠ Y → F x = 0) :
    (∑ p : Fin (g.width (coarseResidue g Y).1.val) × Fin (g.width (coarseResidue g Y).2.val),
      F (planePoint g Y p.1 p.2)) = ∑' x, F x := by
  classical
  let s := Finset.univ.image
    (fun p : Fin (g.width (coarseResidue g Y).1.val) ×
      Fin (g.width (coarseResidue g Y).2.val) => planePoint g Y p.1 p.2)
  have hinj : Function.Injective
      (fun p : Fin (g.width (coarseResidue g Y).1.val) ×
        Fin (g.width (coarseResidue g Y).2.val) => planePoint g Y p.1 p.2) := by
    intro p q h
    have he : planeEquiv g hg ⟨Y,p⟩ = planeEquiv g hg ⟨Y,q⟩ := by
      rw [planeEquiv_apply, planeEquiv_apply]; exact h
    simpa using (planeEquiv g hg).injective he
  have hzero (x : Lattice) (hx : x ∉ s) : F x = 0 := by
    apply hF
    intro h
    obtain ⟨⟨Z,p⟩, hp⟩ := (planeEquiv g hg).surjective x
    rw [planeEquiv_apply] at hp
    have hZY : Z = Y := by rw [← planePoint_index g hg Z p.1.isLt p.2.isLt, hp, h]
    subst Z
    exact hx (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
  calc
    _ = ∑ x ∈ s, F x := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ = _ := (tsum_eq_sum hzero).symm

private theorem Q_lift_point (g : Grid) (hg : g.Legal) (φ : ℝ → ℝ) (Y : Lattice)
    {i j : ℕ} (hi : i < g.width (coarseResidue g Y).1.val)
    (hj : j < g.width (coarseResidue g Y).2.val) :
    g.liftQ φ Y (planePoint g Y i j) =
      g.Q φ (coarseResidue g Y) (torusPoint g (coarseResidue g Y) i j) := by
  rw [Grid.liftQ, ite_eq_left (planePoint_index g hg Y hi hj)]
  simp only [planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, axisPlanePoint_cast]
  rfl

private theorem finite_grid (g : Grid) (hg : g.Legal) (φ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ Y x, 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ M)
    (h1 : ∀ Y, ∑ x, g.Q φ Y x = 1) (f : g.X → ℝ) :
    (∑ x, f x^2) ≤ 4 * M * ((g.L+1 : ℕ) : ℝ)^4 * dirichlet f +
      2 * ((g.L+1 : ℕ) : ℝ)^2 * ∑ Y, ((g.Q φ *ᵥ f) Y)^2 := by
  let w (Y : g.Y) (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) :=
    g.Q φ Y (torusPoint g Y p.1 p.2)
  have hsum (Y : g.Y) : ∑ p, w Y p = 1 :=
    (torus_block_sum g hg Y _ (fun x hx => by simp [Grid.Q, Grid.raw, hx])).trans (h1 Y)
  have hwidth (y : ℕ) : g.width y ≤ g.L+1 := by unfold Grid.width; split <;> omega
  have hh := partition_poincare (torusPoint g) (torusEquiv g hg)
    (torusEquiv_apply g hg) (fun x μ => x + step g.fine g.fine μ)
    (fun _ _ _ h => add_right_cancel h)
    (torusPoint_succ₀ g) (torusPoint_succ₁ g)
    (fun Y => hwidth Y.1.val) (fun Y => hwidth Y.2.val)
    hM w (fun Y p => hw Y _) hsum f (Set.toFinite _)
  simp only [tsum_fintype] at hh
  have hmean (Y : g.Y) :
      ∑ p, w Y p * f (torusEquiv g hg ⟨Y,p⟩) = (g.Q φ *ᵥ f) Y := by
    simp only [torusEquiv_apply, w, Matrix.mulVec, dotProduct]
    exact torus_block_sum g hg Y (fun x => g.Q φ Y x * f x)
      (fun x hx => by simp [Grid.Q, Grid.raw, hx])
  have henergy : (∑ x : g.X, ∑ μ : Fin 2, (f (x + step g.fine g.fine μ) - f x)^2) =
      dirichlet f := by
    unfold dirichlet
    exact (Fintype.sum_prod_type (fun e : Bond g.fine => (f e.tip - f e.1)^2)).symm
  simpa only [hmean, henergy] using hh

private theorem plane_grid (g : Grid) (hg : g.Legal) (φ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ Y x, 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ M)
    (h1 : ∀ Y, ∑ x, g.Q φ Y x = 1) (f : Lattice → ℝ)
    (hf : (Function.support f).Finite) :
    (∑' x, f x^2) ≤ 4 * M * ((g.L+1 : ℕ) : ℝ)^4 * planeDirichlet f +
      2 * ((g.L+1 : ℕ) : ℝ)^2 * ∑' Y, (∑' x, g.liftQ φ Y x * f x)^2 := by
  let w (Y : Lattice) (p : Fin (g.width (coarseResidue g Y).1.val) ×
      Fin (g.width (coarseResidue g Y).2.val)) :=
    g.Q φ (coarseResidue g Y) (torusPoint g (coarseResidue g Y) p.1 p.2)
  have hsum (Y : Lattice) : ∑ p, w Y p = 1 :=
    (torus_block_sum g hg (coarseResidue g Y) _
      (fun x hx => by simp [Grid.Q, Grid.raw, hx])).trans (h1 _)
  have hwidth (y : ℕ) : g.width y ≤ g.L+1 := by unfold Grid.width; split <;> omega
  have hh := partition_poincare (planePoint g) (planeEquiv g hg)
    (planeEquiv_apply g hg) (fun x μ => x + unitStep μ)
    (fun _ _ _ h => add_right_cancel h) (planePoint_succ₀ g) (planePoint_succ₁ g)
    (fun Y => hwidth (coarseResidue g Y).1.val) (fun Y => hwidth (coarseResidue g Y).2.val)
    hM w (fun Y p => hw _ _) hsum f hf
  have hmean (Y : Lattice) :
      ∑ p, w Y p * f (planeEquiv g hg ⟨Y,p⟩) = ∑' x, g.liftQ φ Y x * f x := by
    rw [← plane_block_sum g hg Y _ (fun x hx => by simp [Grid.liftQ, hx])]
    apply Finset.sum_congr rfl
    intro p _
    rw [planeEquiv_apply, Q_lift_point g hg φ Y p.1.isLt p.2.isLt]
  have hfinite : (Function.support (fun e : Edge => grad f e ^ 2)).Finite := by
    classical
    let t : Finset Edge := hf.toFinset ×ˢ Finset.univ
    let s := t ∪ t.image (fun e => (e.1 - unitStep e.2, e.2))
    apply s.finite_toSet.subset
    intro e he
    change e ∈ s
    by_contra hn
    have h₀ : f e.1 = 0 := by
      by_contra h
      exact hn (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨hf.mem_toFinset.mpr h, Finset.mem_univ _⟩))
    have h₁ : f (e.1 + unitStep e.2) = 0 := by
      by_contra h
      exact hn (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(e.1 + unitStep e.2,e.2), Finset.mem_product.mpr
          ⟨hf.mem_toFinset.mpr h, Finset.mem_univ _⟩, by simp⟩))
    exact he (by simp [grad, h₀, h₁])
  have henergy : (∑' x : Lattice, ∑ μ : Fin 2, (f (x + unitStep μ) - f x)^2) =
      planeDirichlet f := by
    unfold planeDirichlet
    rw [(summable_of_hasFiniteSupport hfinite).tsum_prod]
    simp only [tsum_fintype, grad]
  simpa only [hmean, henergy] using hh

theorem CutBlockPoincare.proof : CutBlockPoincare.Stmt := by
  intro φ hφ
  obtain ⟨B, hB, hw⟩ := Q_uniform hφ
  refine ⟨64 * B + 8, by positivity, 80, by norm_num, ?_⟩
  intro g hg hL
  have hLp : 0 < (g.L : ℝ) := by exact_mod_cast (by omega : 0 < g.L)
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (by omega : 1 ≤ g.L)
  have hweight (Y x) : 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ B / (g.L : ℝ)^2 :=
    ⟨Q_nonneg hφ g Y x, hw g hg hL Y x⟩
  have hsum := Q_sum hφ hg (by omega : 10 ≤ g.L)
  have hN : (((g.L + 1 : ℕ) : ℝ)) ≤ 2 * g.L := by push_cast; linarith
  have hcoef₀ : 4 * (B / (g.L : ℝ)^2) * ((g.L+1 : ℕ) : ℝ)^4 ≤
      64 * B * (g.L : ℝ)^2 := by
    calc
      _ ≤ 4 * (B / (g.L : ℝ)^2) * (2 * (g.L : ℝ))^4 := by gcongr
      _ = _ := by field_simp; ring
  have hcoef₁ : 2 * ((g.L+1 : ℕ) : ℝ)^2 ≤ 8 * (g.L : ℝ)^2 := by
    calc
      _ ≤ 2 * (2 * (g.L : ℝ))^2 := by gcongr
      _ = _ := by ring
  have hcombine (u v s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : s ≤ 4 * (B / (g.L : ℝ)^2) * ((g.L+1 : ℕ) : ℝ)^4 * u +
        2 * ((g.L+1 : ℕ) : ℝ)^2 * v) :
      s ≤ (64 * B + 8) * (g.L : ℝ)^2 * (u+v) := by
    have h0 := mul_le_mul_of_nonneg_right hcoef₀ hu
    have h1 := mul_le_mul_of_nonneg_right hcoef₁ hv
    have h2 := mul_nonneg (show 0 ≤ 64 * B * (g.L : ℝ)^2 by positivity) hv
    nlinarith [mul_nonneg (show 0 ≤ 8 * (g.L : ℝ)^2 by positivity) hu]
  constructor
  · intro f
    exact hcombine _ _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (finite_grid g hg φ (by positivity) hweight hsum f)
  · intro f hf
    exact hcombine _ _ _ (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
      (plane_grid g hg φ (by positivity) hweight hsum f hf)

end SigmaModel



