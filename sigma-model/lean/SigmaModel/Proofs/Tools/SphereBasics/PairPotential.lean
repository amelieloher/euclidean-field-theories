module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Differentiation of finite pair potentials (L5729, L5895–L5969, L6029).
Use the curve formulas for arbitrary velocities and accelerations, including
site-dependent rotation generators; no symmetry of the bond coefficients is required.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Tools

open FormCalc NormedSpace

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A finite pair potential is smooth in the ambient coordinates. -/
theorem pairPotential_contDiff (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  unfold pairPotential
  have hi (i : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) i
  exact ((contDiff_const.mul (((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul ((hi i).inner ℝ (hi j))).div_const 2).add
      (ContDiff.sum fun i _ => contDiff_const.inner ℝ (hi i)))).neg)

/-- First derivative of the pair potential along a coordinatewise differentiable curve. -/
theorem hasDerivAt_pairPotential (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u : ℝ → ι → Amb n) (v : ι → Amb n) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (v i) t) :
    HasDerivAt (fun s => pairPotential β c g (u s))
      (-(β * ((∑ i, ∑ j, c i j * (⟪v i, u t j⟫_ℝ + ⟪u t i, v j⟫_ℝ)) / 2 +
        ∑ i, ⟪g i, v i⟫_ℝ))) t := by
  have h1 (i j : ι) : HasDerivAt (fun s => c i j * ⟪u s i, u s j⟫_ℝ)
      (c i j * (⟪v i, u t j⟫_ℝ + ⟪u t i, v j⟫_ℝ)) t := by
    simpa [add_comm] using ((hu i).inner ℝ (hu j)).const_mul (c i j)
  have h2 (i : ι) : HasDerivAt (fun s => ⟪g i, u s i⟫_ℝ) ⟪g i, v i⟫_ℝ t := by
    simpa using (hasDerivAt_const t (g i)).inner ℝ (hu i)
  have h3 := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun j _ => h1 i j
  have h4 := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ => h2 i
  exact (((h3.div_const 2).add h4).const_mul β).neg

/-- The derivative of the ambient potential in an arbitrary direction. -/
theorem fderiv_pairPotential (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u v : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u v =
      -(β * ((∑ i, ∑ j, c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) / 2 +
        ∑ i, ⟪g i, v i⟫_ℝ)) := by
  have hcurve : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hD := (pairPotential_contDiff β c g).differentiable (by simp) u |>.hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => pairPotential β c g (u + t • v))
      (fderiv ℝ (pairPotential β c g) u v) 0 := by
    have h0 : u = u + (0 : ℝ) • v := by simp
    exact (h0 ▸ hD :
      HasFDerivAt (pairPotential β c g) (fderiv ℝ (pairPotential β c g) u) (u + (0 : ℝ) • v))
      |>.comp_hasDerivAt 0 hcurve
  have hc (i : ι) : HasDerivAt (fun t : ℝ => u i + t • v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (u i)
  have hd := hasDerivAt_pairPotential β c g (fun t i => u i + t • v i) v 0 hc
  simp only [zero_smul, add_zero] at hd
  exact h.unique hd

/-- The rotation score depends on generator differences along internal bonds. -/
theorem fderiv_pairPotential_skew (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : ι → Amb n →L[ℝ] Amb n) (hA : ∀ i, Bg.SpinSkew (A i)) (u : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u (fun i => A i (u i)) =
      -(β * ((∑ i, ∑ j, c i j * ⟪(A i - A j) (u i), u j⟫_ℝ) / 2 +
        ∑ i, ⟪g i, A i (u i)⟫_ℝ)) := by
  rw [fderiv_pairPotential]
  have h (i j : ι) :
      ⟪A i (u i), u j⟫_ℝ + ⟪u i, A j (u j)⟫_ℝ =
        ⟪(A i - A j) (u i), u j⟫_ℝ := by
    rw [sub_apply, inner_sub_left, hA j]
    ring
  simp_rw [h]

end SigmaModel.Tools
