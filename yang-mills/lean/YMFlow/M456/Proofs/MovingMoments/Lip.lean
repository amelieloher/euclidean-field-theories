module

public import YMFlow.M456.Proofs.MovingMoments.Smooth
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.movingmoments: speed of products of links along the curves `t ↦ e^{tB}U`

A map `F` of the field to `SU(N)` has speed at most `K` (`CurveLip F K`) if along every curve
`t ↦ e^{tB}U` the matrix of `F` moves at most `K b |t - s|` between the times `s` and `t`, where `b` bounds
the matrix norms of the `B_e`. A link has speed `1` (the derivative of `e^{tX}V` is `Xe^{tX}V`, of norm
`|X|`); speeds add under products and are kept by inverses (Frobenius norms are unitarily invariant). The
tree gauge of `Y_R` at a point has speed at most `4R`: it is a product of at most `4R` links (13:264, the
derivatives of `𝖵` in the bound of `|∇𝖵|²`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ}

theorem norm_mat_mul (V : SU N) (M : Mat N) : ‖M * (V : Mat N)‖ = ‖M‖ :=
  norm_mul_unitary _ _ (mem_unitary V)

theorem norm_mul_mat (V : SU N) (M : Mat N) : ‖(V : Mat N) * M‖ = ‖M‖ := by
  rw [← norm_star_mat, star_mul, norm_mul_unitary _ _ (Unitary.star_mem (mem_unitary V)), norm_star_mat]

section General

variable {ι : Type}

/-- Along the curves `t ↦ e^{tB}U` the matrix of `F` moves at most `K b |t - s|`, `b ≥ |B_e|`. -/
def CurveLip (F : (ι → SU N) → SU N) (K : ℝ) : Prop :=
  ∀ (U : ι → SU N) (B : ι → Lie N) (b : ℝ), 0 ≤ b → (∀ e, ‖(B e).mat‖ ≤ b) → ∀ s t : ℝ,
    ‖((F (HS.expMul (t • B) U) : SU N) : Mat N) - F (HS.expMul (s • B) U)‖ ≤ K * b * |t - s|

theorem curveLip_mono {F : (ι → SU N) → SU N} {K K' : ℝ} (h : CurveLip F K) (hK : K ≤ K') :
    CurveLip F K' := fun U B b hb hB s t =>
  (h U B b hb hB s t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hb) (abs_nonneg _))

theorem curveLip_const (V : SU N) : CurveLip (fun _ : ι → SU N => V) 0 := fun U B b hb hB s t => by
  simp

theorem curveLip_eval (e : ι) : CurveLip (fun U : ι → SU N => U e) 1 := by
  intro U B b hb hB s t
  set X := (B e).mat
  set g : ℝ → Mat N := fun u => NormedSpace.exp (u • X) * (U e : Mat N)
  have hg : ∀ u, ((HS.expMul (u • B) U e : SU N) : Mat N) = g u := fun u => rfl
  rw [hg, hg, one_mul]
  have hd : ∀ u : ℝ, u ∈ Set.univ → HasDerivWithinAt g (X * NormedSpace.exp (u • X) * (U e : Mat N)) Set.univ u :=
    fun u _ => ((hasDerivAt_exp_smul_const' X u).mul_const _).hasDerivWithinAt
  have hb' : ∀ u : ℝ, u ∈ Set.univ → ‖X * NormedSpace.exp (u • X) * (U e : Mat N)‖ ≤ b := by
    intro u _
    have : NormedSpace.exp (u • X) * (U e : Mat N) = ((HS.expMul (u • B) U e : SU N) : Mat N) := rfl
    rw [mul_assoc, this, norm_mat_mul]
    exact hB e
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb' convex_univ (Set.mem_univ s)
    (Set.mem_univ t)
  rwa [Real.norm_eq_abs] at this

theorem curveLip_mul {F G : (ι → SU N) → SU N} {K K' : ℝ} (hF : CurveLip F K) (hG : CurveLip G K') :
    CurveLip (fun U => F U * G U) (K + K') := by
  intro U B b hb hB s t
  set F1 : Mat N := ((F (HS.expMul (t • B) U) : SU N) : Mat N)
  set F0 : Mat N := ((F (HS.expMul (s • B) U) : SU N) : Mat N)
  set G1 : Mat N := ((G (HS.expMul (t • B) U) : SU N) : Mat N)
  set G0 : Mat N := ((G (HS.expMul (s • B) U) : SU N) : Mat N)
  have e : ((F (HS.expMul (t • B) U) * G (HS.expMul (t • B) U) : SU N) : Mat N) -
      ((F (HS.expMul (s • B) U) * G (HS.expMul (s • B) U) : SU N) : Mat N) =
      (F1 - F0) * G1 + F0 * (G1 - G0) := by
    simp only [F1, F0, G1, G0, Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mat_mul, norm_mul_mat]
  have := add_le_add (hF U B b hb hB s t) (hG U B b hb hB s t)
  linarith

theorem curveLip_inv {F : (ι → SU N) → SU N} {K : ℝ} (hF : CurveLip F K) :
    CurveLip (fun U => (F U)⁻¹) K := by
  intro U B b hb hB s t
  rw [coe_inv_SU, coe_inv_SU, ← star_sub, norm_star_mat]
  exact hF U B b hb hB s t

end General

section Lattice

variable {L : ℕ+}

theorem curveLip_segPos (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    CurveLip (fun U : Field (Torus L) (SU N) => segPos U p i k) k := by
  induction k with
  | zero => intro U B b hb hB s t; simp [segPos]
  | succ k ih =>
      have := curveLip_mul ih (curveLip_eval (N := N) (p + (k : Torus L) • unit i, i))
      push_cast
      exact this

theorem curveLip_segNeg (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    CurveLip (fun U : Field (Torus L) (SU N) => segNeg U p i k) k := by
  induction k with
  | zero => intro U B b hb hB s t; simp [segNeg]
  | succ k ih =>
      have := curveLip_mul ih (curveLip_inv (curveLip_eval (N := N)
        (p - ((k + 1 : ℕ) : Torus L) • unit i, i)))
      push_cast
      exact this

theorem curveLip_segProd (p : Pt (Torus L)) (i : Dir) (t : ℤ) :
    CurveLip (fun U : Field (Torus L) (SU N) => segProd U p i t) t.natAbs := by
  unfold segProd
  by_cases h : 0 ≤ t
  · have e : (t.toNat : ℝ) = t.natAbs := by
      have : (t.toNat : ℤ) = t.natAbs := by omega
      exact_mod_cast this
    simpa [h, e] using curveLip_segPos (N := N) p i t.toNat
  · have e : ((-t).toNat : ℝ) = t.natAbs := by
      have : ((-t).toNat : ℤ) = t.natAbs := by omega
      exact_mod_cast this
    simpa [h, e] using curveLip_segNeg (N := N) p i (-t).toNat

theorem curveLip_pathProd (o : Pt (Torus L)) (z : Pt ℤ) :
    CurveLip (fun U : Field (Torus L) (SU N) => pathProd U o z) (∑ k, ((z k).natAbs : ℝ)) := by
  unfold pathProd
  have := curveLip_mul (curveLip_mul (curveLip_mul (curveLip_segProd (N := N) (pathPt o z 0) 0 (z 0))
    (curveLip_segProd (pathPt o z 1) 1 (z 1))) (curveLip_segProd (pathPt o z 2) 2 (z 2)))
    (curveLip_segProd (pathPt o z 3) 3 (z 3))
  rw [Fin.sum_univ_four]
  exact this

theorem sum_natAbs_le {R : ℕ} {z : Pt ℤ} (h : ∀ k, |z k| ≤ (R : ℤ)) :
    ∑ k, ((z k).natAbs : ℝ) ≤ 4 * R := by
  have : ∀ k, ((z k).natAbs : ℝ) ≤ R := fun k => by
    have := abs_le.mp (h k)
    have : (z k).natAbs ≤ R := by omega
    exact_mod_cast this
  calc ∑ k, ((z k).natAbs : ℝ) ≤ ∑ _k : Dir, (R : ℝ) := Finset.sum_le_sum fun k _ => this k
    _ = 4 * R := by simp

/-- The tree gauge of `Y_R` has speed at most `4R`. -/
theorem curveLip_treeGauge (o : Pt (Torus L)) (R : ℕ) (x : Pt (Torus L)) :
    CurveLip (fun U : Field (Torus L) (SU N) => torusTreeGauge o R U x) (4 * R) := by
  unfold torusTreeGauge
  by_cases h : InCube 0 R (fun i => (x i - o i).valMinAbs)
  · simp only [h, if_true]
    refine curveLip_mono (curveLip_pathProd o _) (sum_natAbs_le fun k => ?_)
    have := h k
    simpa using this
  · simp only [h, if_false]
    exact curveLip_mono (curveLip_const 1) (by positivity)

end Lattice

end YMFlow.M456.Proofs.MovingMoments
