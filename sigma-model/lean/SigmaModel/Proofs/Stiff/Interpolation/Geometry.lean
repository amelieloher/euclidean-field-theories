module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
public import SigmaModel.Proofs.Compact.MinimumMatch.Prediction
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# ConditionalInterpolation: facts about the grid
Uniform sums of the block kernel in fine distances, the absolute row sum of the precision
matrix, and the size of the centre coordinates, P2:L2472–2482 and L2538–2542.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumComparison
open scoped RealInnerProductSpace

/-- Sums of the block kernel over fine sites, also against the fine range weight. -/
theorem block_kernel {ρ cstar : ℝ} (hρ : 0 < ρ) (hc : cstar ≤ ρ/8)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ Γ Γ₂ : ℝ, 0 < Γ ∧ 0 < Γ₂ ∧ ∀ g : Grid, g.Legal → g.L = L → ∀ x : g.X,
      (∑ y, Real.exp (-ρ * siteDist (g.index x) (g.index y)) ≤ Γ) ∧
      ∑ y, Real.exp (-ρ * siteDist (g.index x) (g.index y)) *
        ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / L)) ≤ Γ₂ := by
  obtain ⟨B₁, hB₁, hmass⟩ := graph_exp_mass (half_pos hρ)
  set Γ : ℝ := ((L+1 : ℕ) : ℝ)^2 * B₁ with hΓdef
  set K : ℝ := ((L : ℝ) + 1)^2 * (32 / ρ^2) * Real.exp (2*ρ) with hKdef
  have hΓ : 0 < Γ := by positivity
  have hK : 0 < K := by positivity
  refine ⟨Γ, K * Γ, hΓ, mul_pos hK hΓ, fun g hg hgL x => ?_⟩
  have hhalf : ∑ y, Real.exp (-(ρ/2) * siteDist (g.index x) (g.index y)) ≤ Γ := by
    have h := block_sum_le g hg (fun Y => Real.exp (-(ρ/2) * siteDist (g.index x) Y))
      (fun _ => (Real.exp_pos _).le)
    rw [hgL] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hmass _ _) (by positivity))
  constructor
  · refine le_trans (Finset.sum_le_sum fun y _ => ?_) hhalf
    refine Real.exp_le_exp.mpr ?_
    have := mul_nonneg hρ.le
      (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y)))
    linarith
  · refine le_trans (Finset.sum_le_sum fun y _ => ?_) (le_of_eq (Finset.mul_sum _ _ _).symm
      |>.trans (mul_le_mul_of_nonneg_left hhalf hK.le))
    set n : ℝ := (siteDist (g.index x) (g.index y) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    set s : ℝ := (siteDist x y : ℝ) with hs
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hsn : s ≤ ((L : ℝ) + 1) * (n + 4) := by
      have h := fine_dist_le g hg x y
      rw [hgL] at h
      rw [hs, hn]
      exact_mod_cast h
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    set u : ℝ := ρ/4 * (n+4) with hu
    have hu0 : 0 ≤ u := by positivity
    have hexp : cstar * s / L ≤ u := by
      have hL0 : (0 : ℝ) < L := by linarith
      rw [div_le_iff₀ hL0]
      have h1 : s ≤ 2 * L * (n+4) := by
        refine hsn.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      refine (mul_le_mul hc h1 hs0 (by positivity)).trans_eq ?_
      rw [hu]
      ring
    have hsq : (n+4)^2 ≤ 32 / ρ^2 * Real.exp u := by
      have h := Real.quadratic_le_exp_of_nonneg hu0
      have h2 : u^2 ≤ 2 * Real.exp u := by nlinarith
      have e : (n+4)^2 = 16 / ρ^2 * u^2 := by
        rw [hu]
        field_simp
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      ring
    have hs2 : s^2 ≤ ((L : ℝ) + 1)^2 * (32 / ρ^2 * Real.exp u) := by
      refine (pow_le_pow_left₀ hs0 hsn 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have htot : Real.exp (-ρ * n) * (Real.exp u * Real.exp u) =
        Real.exp (2*ρ) * Real.exp (-(ρ/2) * n) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hu]
      ring_nf
    have h3 : s^2 * Real.exp (cstar * s / L) ≤
        (((L : ℝ) + 1)^2 * (32 / ρ^2 * Real.exp u)) * Real.exp u :=
      mul_le_mul hs2 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-ρ * n)).le).trans_eq ?_
    rw [hKdef]
    linear_combination (((L : ℝ) + 1)^2 * (32 / ρ^2)) * htot

/-- The absolute row sum of the precision matrix, from its range bound and its diagonal. -/
theorem row_abs_le {g : Grid} {φ : ℝ → ℝ} (hφ : IsBump φ) (K : Matrix g.X g.X ℝ)
    {c B a csp : ℝ} (ha : 0 ≤ a) (hK : IsQuadratic c B csp K)
    (hr : ∀ x, ∑ y, |g.A φ K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) (x : g.X) :
    ∑ y, |g.A φ K x y| ≤ 2 * B + 1 := by
  classical
  have hdist : ∀ y, y ≠ x → (1 : ℝ) ≤ siteDist x y := by
    intro y hy
    have : siteDist x y ≠ 0 := by
      intro h
      refine hy ?_
      unfold siteDist at h
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
      rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
      exact Prod.ext h1.symm h2.symm
    exact_mod_cast Nat.pos_of_ne_zero this
  have hoff : ∑ y ∈ Finset.univ.erase x, |g.A φ K x y| ≤ B := by
    refine le_trans (Finset.sum_le_sum fun y hy => ?_)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
        fun y _ _ => by positivity).trans (hr x))
    have h1 := hdist y (Finset.ne_of_mem_erase hy)
    have h2 : (1:ℝ) ≤ (siteDist x y : ℝ)^2 := one_le_pow₀ h1
    have h3 : (1:ℝ) ≤ Real.exp (a * siteDist x y / g.L) :=
      Real.one_le_exp (by positivity)
    exact (le_mul_of_one_le_right (abs_nonneg _) h2).trans
      (le_mul_of_one_le_right (by positivity) h3)
  have hdiag : |g.A φ K x x| ≤ B + 1 := by
    have hKxx : |K x x| ≤ B := by
      refine (hK.2.2.2 x x).trans_eq ?_
      have : siteDist x x = 0 := by simp [siteDist]
      rw [this, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hQ : |((g.Q φ).transpose * g.Q φ) x x| ≤ 1 := by
      have e : ((g.Q φ).transpose * g.Q φ) x x = g.Q φ (g.index x) x * g.Q φ (g.index x) x := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (g.index x)]
        · rfl
        · intro Y _ hY
          have h0 : g.Q φ Y x = 0 := by
            unfold Grid.Q Grid.raw
            rw [ite_eq_right (Ne.symm hY), zero_div]
          rw [h0, mul_zero]
        · simp
      rw [e, abs_of_nonneg (mul_nonneg (Q_nonneg hφ _ _ _) (Q_nonneg hφ _ _ _))]
      exact (mul_le_mul (Q_le_one hφ _ _ _) (Q_le_one hφ _ _ _) (Q_nonneg hφ _ _ _)
        zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (add_le_add hKxx hQ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  linarith

/-- Coordinates of a vector in a frame are no longer than its normal displacement. -/
theorem frame_coord_le {d : ℕ} {T S : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hT : ∀ a, ⟪T, e a⟫ = 0) :
    ‖(WithLp.toLp 2 (fun k => ⟪e (WithLp.toLp 2 (Pi.single k 1)), S⟫) : Amb d)‖ ≤
      ‖S - T‖ := by
  set u : Amb d :=
    WithLp.toLp 2 (fun k => ⟪e (WithLp.toLp 2 (Pi.single k 1)), S⟫) with hu
  have hk : ∀ k, u k = ⟪e (EuclideanSpace.single k (1 : ℝ)), S - T⟫ := by
    intro k
    rw [inner_sub_right, real_inner_comm T, hT, sub_zero]
    rfl
  have hsum : u = ∑ k, u k • EuclideanSpace.single k (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
    simp
  have h1 : ‖u‖^2 = ⟪e u, S - T⟫ := by
    conv_rhs => rw [hsum]
    rw [map_sum, sum_inner, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, ← hk, sq]
  have h2 : ‖u‖^2 ≤ ‖u‖ * ‖S - T‖ := by
    rw [h1]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [e.norm_map]
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [sq] at h2) h0

/-- The chord majorant on a chart. -/
theorem majorant_le {g : Grid} {n : ℕ} {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
    {V : Config g.Y n} (hV : V ∈ chart (2*τ)) (x : g.X) :
    g.majorant a V x ≤ 2 * τ * (4 * CompactMargins.expMass a) := by
  have h : g.majorant a V x ≤
      ∑ e : Bond g.coarse, Real.exp (-a * bondDistance (g.index x) e) * (2*τ) :=
    Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (le_of_lt (hV e)) (Real.exp_pos _).le
  rw [← Finset.sum_mul, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (CompactMargins.bond_exp_sum ha _) (by positivity))

end SigmaModel.ConditionalInterpolation
