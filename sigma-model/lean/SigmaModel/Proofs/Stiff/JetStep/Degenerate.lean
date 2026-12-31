module

public import SigmaModel.Proofs.Stiff.JetStep.Kernel
public import SigmaModel.Defs.Pred.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A folded form cannot be small

For `ReferenceJetStep` (P2:L2977). The statement does not say that the chart radius is
positive. For an empty chart the output energy vanishes, so the Schur matrix of the step
would be of the size of the inverse coupling. This contradicts the ellipticity of the next
reference form at the momentum `2π⌊s/2⌋/s`.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open SigmaModel.Pred

theorem form_abs_summable {F : FormClass} {f : Lattice → ℝ} (hF : IsForm F f) :
    Summable (fun x => |f x|) := by
  refine summable_of_sum_le (fun _ => abs_nonneg _) (c := F.upper) fun S => ?_
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hF.decay S)
  exact le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))

/-- A symbol at a momentum of the finite square is bounded by the row of the folded kernel. -/
theorem symbol_le_of_fold {s : ℕ} [NeZero s] (hs : 3 ≤ s) {F : FormClass} {f : Lattice → ℝ}
    (hF : IsForm F f) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (h : ∀ y : Site s s, |planeFold s (convKer f) 0 y| ≤ M * Real.exp (-ρ * siteDist 0 y)) :
    3 * F.lower ≤ M * latticeMass ρ := by
  classical
  let P := Periods.square s s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set n : ℕ := s / 2 with hn
  set θ : ℝ := 2 * Real.pi * n / s with hθ
  let p : Fin 2 → ℝ := ![θ, 0]
  have h2n : (2 : ℝ) * n ≤ s := by exact_mod_cast (show 2 * n ≤ s by omega)
  have h3n : (s : ℝ) ≤ 3 * n := by exact_mod_cast (show s ≤ 3 * n by omega)
  have hθ0 : 0 ≤ θ := by positivity
  have hθπ : θ ≤ Real.pi := by
    rw [hθ, div_le_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left h2n Real.pi_pos.le]
  have hθ23 : 2 * Real.pi / 3 ≤ θ := by
    rw [hθ, div_le_div_iff₀ (by norm_num) hs0]
    nlinarith [mul_le_mul_of_nonneg_left h3n Real.pi_pos.le]
  have hcos : Real.cos θ ≤ -(1 / 2) := by
    have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← h1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθπ hθ23
  have hp : ∀ μ, |p μ| ≤ Real.pi := by
    intro μ
    fin_cases μ
    · simp only [p, Matrix.cons_val_zero, Fin.zero_eta, abs_of_nonneg hθ0]
      exact hθπ
    · simp [p, Real.pi_pos.le]
  have hsym : 3 ≤ latticeSymbol p := by
    simp only [latticeSymbol, Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_zero]
    linarith
  have hlow := (hF.elliptic p hp).1
  -- the symbol only depends on the class of the displacement
  let c (z : Lattice) : ℝ := Real.cos (∑ μ, p μ * z μ)
  have hc (z : Lattice) (y : Site s s) (hz : P.proj z = y) : c z = c (P.lift y) := by
    have h0 : (((z 0 - P.lift y 0 : ℤ)) : ZMod s) = 0 := by
      have h1 : P.proj (z - P.lift y) = 0 := by
        rw [map_sub, hz, P.proj_lift, sub_self]
      exact congrArg Prod.fst h1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    have hz0 : (z 0 : ℝ) = (P.lift y 0 : ℝ) + s * k := by
      have : z 0 = P.lift y 0 + s * k := by omega
      exact_mod_cast this
    simp only [c, Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    have he : θ * (z 0 : ℝ) = θ * (P.lift y 0 : ℝ) + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hz0, hθ]
      push_cast
      field_simp
    rw [he, Real.cos_add_int_mul_two_pi]
  have habs := form_abs_summable hF
  have hsum : Summable (fun z => f z * c z) := by
    refine Summable.of_norm_bounded habs fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hlift : P.lift 0 = 0 := by
    change (![(0 : ZMod s).valMinAbs, (0 : ZMod s).valMinAbs] : Lattice) = 0
    funext i
    fin_cases i <;> simp
  have hrow (y : Site s s) : (∑' z : {z // P.proj z = y}, f z.val * c z.val) =
      planeFold s (convKer f) 0 y * c (P.lift y) := by
    have he : planeFold s (convKer f) 0 y = ∑' z : {z // P.proj z = y}, f z.val := by
      change (∑' z : {z // P.proj z = y}, f (z.val - P.lift 0)) = _
      simp only [hlift, sub_zero]
    rw [he, ← tsum_mul_right]
    exact tsum_congr fun z => by rw [hc z.val y z.property]
  have hsplit : formSymbol f p = ∑ y : Site s s, planeFold s (convKer f) 0 y * c (P.lift y) := by
    have h1 := (hsum.hasSum).tsum_fiberwise (g := fun z => P.proj z)
    have h2 := h1.tsum_eq
    rw [tsum_fintype] at h2
    unfold formSymbol
    refine h2.symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    exact hrow y
  have hmass : ∑ y : Site s s, Real.exp (-ρ * siteDist 0 y) ≤ latticeMass ρ := by
    have hd (y : Site s s) : siteDist 0 y = stepNorm (P.lift y) := by
      change _ = stepNorm ![y.1.valMinAbs, y.2.valMinAbs]
      simp [siteDist, stepNorm, ZMod.natAbs_valMinAbs_neg]
    have hinj : Function.Injective P.lift := fun x y hxy => by
      have := congrArg P.proj hxy
      rwa [P.proj_lift, P.proj_lift] at this
    simp only [hd]
    unfold latticeMass
    refine le_trans (le_of_eq ?_) (Summable.sum_le_tsum (Finset.univ.image P.lift)
      (fun _ _ => (Real.exp_pos _).le) (summable_latticeMass hρ))
    rw [Finset.sum_image fun x _ y _ hxy => hinj hxy]
  have hup : formSymbol f p ≤ M * latticeMass ρ := by
    rw [hsplit]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_)
      (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left hmass hM))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (h y)
  have h3 := mul_le_mul_of_nonneg_left hsym F.lower_pos.le
  linarith

end

end SigmaModel.ReferenceJetStep
