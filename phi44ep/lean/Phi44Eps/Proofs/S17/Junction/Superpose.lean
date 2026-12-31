module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S17.Junction.Cover
import Phi44Eps.Proofs.S17.Junction.Linear
import Phi44Eps.Proofs.S17.Long.Weights
import Phi44Eps.Proofs.S20.Kernels.Weight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The remainder, from one cell to all of the torus

Paper `paper/phi44eps.tex`, lines 7411–7422, e.junc.Rs from e.junc.cell. If `u ≥ 0` lives at sites with `ς_{R,x}(h) ≤ Λ/2`, then every ball of radius `R` that meets the support of `u` has a centre `z` with
`ς_{R,z}(h) ≤ Λ`, by the second part of e.obs.size. So e.junc.cell can be used for `x₀ = z` and the part of `u` in the ball.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

/-- `K_s^{1/2} ∂F'_s(q)` (line 7418). -/
@[expose] noncomputable def remGrad (M : ObsModel) (J : JunctionConstants) (T κ s : ℝ) (h u q : M.Fld) : M.Fld := M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q

theorem measurable_remGrad (J : JunctionConstants) (T κ s : ℝ) (h u : M.Fld) : Measurable (remGrad M J T κ s h u) := by
  apply Measurable.of_eval
  intro x
  simp only [remGrad, Matrix.mulVec, dotProduct, ObsModel.meanGrad, spinGradient]
  exact Finset.measurable_fun_sum _ fun z _ => (measurable_fderiv_apply_const ℝ (fun k => ∫ η, M.cellRemainder J T κ h u η ∂M.etaLaw (.ofReal s) k) (Pi.single z 1)).const_mul (M.smooth s x z)

/-- The size at a site at distance at most `R`. -/
private theorem size_near {R Λ : ℝ} (hR : 0 < R) (h : M.Fld) {x z : TorusSite M.N} (hx : M.size R x h ≤ Λ / 2) (hxz : torusNorm (z - x) ≤ R) : M.size R z h ≤ Λ := by
  have h1 := (obsSizeShift M.N M.ε R h z x hR).1
  have h2 : 0 ≤ torusNorm (z - x) / R := div_nonneg (LowerKernel.torusNorm_nonneg _) hR.le
  have h3 : √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h4 : torusNorm (z - x) / R ≤ 1 := (div_le_one hR).2 hxz
    have h5 := Real.exp_pos 1
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    linarith [Real.exp_one_lt_d9]
  have h6 : 1 ≤ M.size R x h := one_le_obsSize hR.le x h
  calc M.size R z h ≤ √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) * M.size R x h := h1
    _ ≤ 2 * (Λ / 2) := mul_le_mul h3 hx (by linarith) (by norm_num)
    _ = Λ := by ring

/-- **e.junc.Rs from e.junc.cell** (line 7413), with the number `X` of the bound for one cell. -/
theorem lintegral_remGrad_le (hM : M.IsAdmissible) (J : JunctionConstants) (T : ℝ) {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ) (hR2 : 2 ≤ M.farLength J T κ)
    (hN : M.farLength J T κ ≤ M.N) (h : M.Fld) {X : ℝ} (hX : 0 ≤ X)
    (hcell : ∀ (v : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ v → (∀ x, v x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ) →
      M.weightedSq (M.farLength J T κ) h x₀ s (remGrad M J T κ s h v) ≤ .ofReal (X * sqNorm v))
    {u : M.Fld} (hu : 0 ≤ u) (hsupp : ∀ x, u x ≠ 0 → M.size (M.farLength J T κ) x h ≤ J.Λ / 2) :
    ∫⁻ q, .ofReal (∑ x, M.size s x q * remGrad M J T κ s h u q x ^ 2) ∂M.obsLaw s (.ofReal (M.farLength J T κ)) h ≤ .ofReal (512 * X * sqNorm u) := by
  set R := M.farLength J T κ with hRdef
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s := hM.s₀_pos.trans hs
  have hn := ballCard_ge hR2 hN
  have hn0 : 0 < ballCard M.N R := lt_of_lt_of_le (by positivity) hn
  have hς (x : TorusSite M.N) (q : M.Fld) : 0 ≤ M.size s x q := zero_le_one.trans (one_le_obsSize hs0.le x q)
  have hw (x z : TorusSite M.N) : 0 ≤ (1 + torusNorm (x - z) / R) ^ 8 := by
    have := LowerKernel.torusNorm_nonneg (x - z)
    positivity
  have hsum (q : M.Fld) : remGrad M J T κ s h u q = ∑ z, remGrad M J T κ s h (part R u z) q := by
    obtain ⟨L, hL⟩ := exists_linear hM J T hκ hs hsR h q
    simp only [remGrad, ← hL]
    rw [← map_sum, sum_part hn0]
  have hz (z : TorusSite M.N) : M.weightedSq R h z s (remGrad M J T κ s h (part R u z)) ≤ .ofReal (X * sqNorm (part R u z)) := by
    by_cases h0 : part R u z = 0
    · have h1 (q : M.Fld) : remGrad M J T κ s h (part R u z) q = 0 := by
        obtain ⟨L, hL⟩ := exists_linear hM J T hκ hs hsR h q
        rw [remGrad, ← hL, h0, map_zero]
      simp [ObsModel.weightedSq, h1]
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      obtain ⟨h1, h2⟩ := of_part_ne_zero hx
      refine hcell _ z (size_near hR0 h (hsupp x h2) ?_) (part_nonneg hn0 hu z) fun y hy => (of_part_ne_zero hy).1
      rwa [← neg_sub, ObsSize.torusNorm_neg]
  have hpt (q : M.Fld) : ENNReal.ofReal (∑ x, M.size s x q * remGrad M J T κ s h u q x ^ 2) ≤
      .ofReal (64 * R ^ 3) * ∑ z, .ofReal (∑ x, (1 + torusNorm (x - z) / R) ^ 8 * M.size s x q * remGrad M J T κ s h (part R u z) q x ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x z) (hς x q)) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := sq_sum_le (by linarith : 1 ≤ R) x fun z => remGrad M J T κ s h (part R u z) q x
    rw [hsum q, Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left h1 (hς x q)).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  have hmeas (z : TorusSite M.N) : Measurable fun q => ENNReal.ofReal (∑ x, (1 + torusNorm (x - z) / R) ^ 8 * M.size s x q * remGrad M J T κ s h (part R u z) q x ^ 2) := by
    refine (Finset.measurable_fun_sum _ fun x _ => ?_).ennreal_ofReal
    exact ((LongLengths.measurable_size M s x).const_mul _).mul (((measurable_pi_apply x).comp (measurable_remGrad J T κ s h _)).pow_const 2)
  calc _ ≤ ∫⁻ q, .ofReal (64 * R ^ 3) * ∑ z, .ofReal (∑ x, (1 + torusNorm (x - z) / R) ^ 8 * M.size s x q * remGrad M J T κ s h (part R u z) q x ^ 2) ∂M.obsLaw s (.ofReal R) h :=
        lintegral_mono hpt
    _ = .ofReal (64 * R ^ 3) * ∑ z, M.weightedSq R h z s (remGrad M J T κ s h (part R u z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun z _ => hmeas z]
        rfl
    _ ≤ .ofReal (64 * R ^ 3) * ∑ z, .ofReal (X * sqNorm (part R u z)) := mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ => hz z)
    _ = .ofReal (64 * R ^ 3 * (X * ((ballCard M.N R)⁻¹ * sqNorm u))) := by
        have h1 (z : TorusSite M.N) : 0 ≤ X * sqNorm (part R u z) := mul_nonneg hX (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => h1 z, ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum, sum_sqNorm_part hn0]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : R ^ 3 * (ballCard M.N R)⁻¹ ≤ 8 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hn0]
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hX h1)
        linarith

end Phi44Eps.Proofs.Junction
