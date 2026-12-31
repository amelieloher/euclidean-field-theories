module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.Exist.Symmetry
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S12.Testing.Energy
import Phi44.Proofs.S12.Testing.Translation
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! The sector restriction and the full form of the tested equation, paper lines 4341–4345. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
variable {s : ℝ} {k : TorusSite N} {z f q : TorusField N → ℂ}
variable {v u : TorusField N → TorusSite N → ℂ}

private theorem full_resolvent (hH : Continuous H) (hD : HasGibbsDensity H) (hs : 0 < s)
    (hz : MemLp z 2 (gibbsLaw H)) :
    ∃ U V, IsFormResolvent (gibbsLaw H) Set.univ s z U V ∧
      ∀ f G, IsFormResolvent (gibbsLaw H) Set.univ s z f G →
        U =ᵐ[gibbsLaw H] f ∧
          ∀ i, (fun φ => V φ i) =ᵐ[gibbsLaw H] fun φ => G φ i := by
  obtain ⟨U, V, hU, _, he, hu⟩ := S12Exist.solveForm hH hD ⊤
    (by simpa only [Submodule.top_coe] using isClosed_univ) hs hz
  exact ⟨U, V, ⟨hz, Set.mem_univ _, hU, fun h K _ hh => he h K hh Submodule.mem_top⟩,
    fun f G hf => hu f G hf.2.2.1 Submodule.mem_top
      (fun h K hh _ => hf.2.2.2 h K (Set.mem_univ _) hh)⟩

/-- The unrestricted resolvent commutes with the translations of the Gibbs law. -/
public theorem full_resolvent_inSector (hH : Continuous H) (hD : HasGibbsDensity H)
    (hSym : ∀ (a : TorusSite N) φ, H (fun x => φ (x + a)) = H φ) (hs : 0 < s)
    (hz : InSector (gibbsLaw H) k z)
    (hf : IsFormResolvent (gibbsLaw H) Set.univ s z f v) :
    InSector (gibbsLaw H) k f := by
  obtain ⟨U, V, _, hu⟩ := full_resolvent hH hD hs hf.1
  let μ := gibbsLaw H
  intro a
  let c := Complex.exp (wavePhase k a * Complex.I)
  have hshift : shiftField (-a) = torusShiftField a := by
    funext φ x
    exact congrArg φ (sub_eq_add_neg x a).symm
  have he : z ∘ shiftField (-a) =ᵐ[μ] fun φ => c * z φ := by
    refine (hz a).mono fun φ h => ?_
    change z (torusShiftField a φ) = c * z φ at h
    simpa only [Function.comp_apply, hshift] using h
  have ha : IsFormResolvent μ Set.univ s (z ∘ shiftField (-a))
      (f ∘ shiftField (-a)) (shiftVector (-a) v) := by
    refine ⟨hf.1.comp_measurePreserving (shift_preserving hSym (-a)), Set.mem_univ _,
      weakGrad_shift hSym (-a) hf.2.2.1, ?_⟩
    intro w W _ hw
    rw [shift_pairing hSym, shift_pairing hSym, shift_gradient_pairing hSym]
    exact hf.2.2.2 _ _ (Set.mem_univ _) (weakGrad_shift hSym _ hw)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  let f' (φ : TorusField N) := c⁻¹ * f (shiftField (-a) φ)
  let v' (φ : TorusField N) (i : TorusSite N) := c⁻¹ * shiftVector (-a) v φ i
  have ha' : IsFormResolvent μ Set.univ s z f' v' := by
    refine ⟨hf.1, Set.mem_univ _, S12Exist.weakGrad_const_mul ha.2.2.1 _, ?_⟩
    intro w W _ hw
    have hh := ha.2.2.2 w W (Set.mem_univ _) hw
    rw [scalar_congr_right he, S12Exist.pairing_const_mul] at hh
    change l2InnerField μ W (fun φ i => c⁻¹ * shiftVector (-a) v φ i) +
      (s : ℂ) * l2Inner μ w (fun φ => c⁻¹ * (f ∘ shiftField (-a)) φ) = _
    rw [S12Exist.pairing_const_mul, S12Exist.gradient_pairing_const_mul, mul_left_comm (↑s : ℂ),
      ← mul_add, hh, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hff := (hu f' v' ha').1.symm.trans (hu f v hf).1
  refine hff.mono fun φ hφ => ?_
  change c⁻¹ * f (shiftField (-a) φ) = f φ at hφ
  change f (torusShiftField a φ) = c * f φ
  rw [← hshift]
  rw [← hφ, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The sector form solution has a value of the full generator. The source of
the full resolvent is obtained by adding a multiple of the wave to the datum. -/
public theorem sector_resolvent_generator (hH : Continuous H) (hD : HasGibbsDensity H)
    (hSym : ∀ (a : TorusSite N) φ, H (fun x => φ (x + a)) = H φ) (hs : 0 < s)
    (hY : InSector (gibbsLaw H) k (wave k))
    (hpos : 0 < (sqNorm (gibbsLaw H) (wave k)).toReal)
    (hz : z ∈ sectorPerp (gibbsLaw H) k)
    (hf : IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) k) s z f v)
    (hgrad : IsWeakGrad (gibbsLaw H) (wave k) u) :
    ∃ c : ℂ, IsWeakGenerator (gibbsLaw H) f v ((s : ℂ) • f - (z - c • wave k)) := by
  let μ := gibbsLaw H
  let Y := wave k
  obtain ⟨F, V, hF, _⟩ := full_resolvent hH hD hs hf.1
  obtain ⟨U, W, hU, _⟩ := full_resolvent hH hD hs hgrad.1
  have hFs := full_resolvent_inSector hH hD hSym hs hz.2.2.1 hF
  have hUs := full_resolvent_inSector hH hD hSym hs hY hU
  have hUY : l2Inner μ Y U ≠ 0 := by
    intro hn
    have hUZ : l2Inner μ U Y = 0 := by rw [scalar_symm, hn, map_zero]
    have htest := hU.2.2.2 U W (Set.mem_univ _) hU.2.2.1
    rw [hUZ, scalar_self hU.2.2.1.1, S12Exist.l2InnerField_toLp hU.2.2.1.2.1 hU.2.2.1.2.1] at htest
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum] at htest
    have hre := congrArg Complex.re htest
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    change (∑ i, ‖(hU.2.2.1.2.1 i).toLp (fun φ => W φ i)‖ ^ 2) +
      s * (sqNorm μ U).toReal = 0 at hre
    have hw : 0 ≤ ∑ i, ‖(hU.2.2.1.2.1 i).toLp (fun φ => W φ i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hzero : (sqNorm μ U).toReal ≤ 0 := by
      by_contra! h
      linarith only [hre, hw, mul_pos hs h]
    have hu0 : hU.2.2.1.1.toLp U = 0 := by
      apply norm_eq_zero.mp
      rw [norm_toLp_eq_sqrt_sqNorm hU.2.2.1.1, Real.sqrt_eq_zero_of_nonpos hzero]
    have hW0 (i : TorusSite N) : (hU.2.2.1.2.1 i).toLp (fun φ => W φ i) = 0 := by
      apply norm_eq_zero.mp
      have hsum : ∑ i, ‖(hU.2.2.1.2.1 i).toLp (fun φ => W φ i)‖ ^ 2 ≤ 0 := by
        linarith only [hre, mul_nonneg hs.le (ENNReal.toReal_nonneg (a := sqNorm μ U))]
      have hterm := (Finset.single_le_sum (f := fun i =>
        ‖(hU.2.2.1.2.1 i).toLp (fun φ => W φ i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum
      nlinarith only [hterm]
    have hy := hU.2.2.2 Y u (Set.mem_univ _) hgrad
    rw [← exports_l2Inner_toLp hgrad.1 hU.2.2.1.1, hu0, inner_zero_right,
      S12Exist.l2InnerField_toLp hgrad.2.1 hU.2.2.1.2.1, scalar_self hgrad.1] at hy
    simp only [hW0, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero] at hy
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hy.symm)
  let c := l2Inner μ Y F / l2Inner μ Y U
  let a := F - c • U
  let A := V - c • W
  let datum := z - c • Y
  have ha := weakGrad_sub_smul hF.2.2.1 hU.2.2.1 c
  have haS : a ∈ sectorPerp μ k := by
    refine ⟨hgrad.1, ha.1, ?_, ?_⟩
    · intro t
      filter_upwards [hFs t, hUs t] with φ h₁ h₂
      change F (torusShiftField t φ) - c * U (torusShiftField t φ) =
        Complex.exp (wavePhase k t * Complex.I) * (F φ - c * U φ)
      rw [h₁, h₂]
      ring
    · change l2Inner μ Y (F - c • U) = 0
      rw [scalar_sub hgrad.1 hF.2.2.1.1 (hU.2.2.1.1.const_smul c), scalar_scale,
        div_mul_cancel₀ _ hUY, sub_self]
  have hdm : MemLp datum 2 μ := hf.1.sub (hgrad.1.const_smul c)
  have he (ψ K) (hψ : IsWeakGrad μ ψ K) :
      l2InnerField μ K A + (s : ℂ) * l2Inner μ ψ a = l2Inner μ ψ datum := by
    change l2InnerField μ K (V - c • W) + (s : ℂ) * l2Inner μ ψ (F - c • U) =
      l2Inner μ ψ (z - c • Y)
    rw [field_sub (W := c • W) hψ.2.1 hF.2.2.1.2.1 (fun i => (hU.2.2.1.2.1 i).const_smul c), field_scale,
      scalar_sub hψ.1 hF.2.2.1.1 (hU.2.2.1.1.const_smul c), scalar_scale,
      scalar_sub hψ.1 hf.1 (hgrad.1.const_smul c), scalar_scale,
      ← hF.2.2.2 ψ K (Set.mem_univ _) hψ, ← hU.2.2.2 ψ K (Set.mem_univ _) hψ]
    ring
  have hform : IsFormResolvent μ (sectorPerp μ k) s z a A := by
    refine ⟨hf.1, haS, ha, fun ψ K hψ hK => (he ψ K hK).trans ?_⟩
    have hzero : l2Inner μ ψ Y = 0 := by rw [scalar_symm, hψ.2.2.2, map_zero]
    change l2Inner μ ψ (z - c • Y) = _
    rw [scalar_sub hK.1 hf.1 (hgrad.1.const_smul c), scalar_scale, hzero, mul_zero, sub_zero]
  have huniq := (formResolventExistsUnique N H hH hD k hgrad.1 s hs z hf.1).2 f a v A hf hform
  refine ⟨c, hf.2.2.1, (hf.2.2.1.1.const_smul (s : ℂ)).sub hdm, ?_⟩
  intro ψ K hψ
  rw [field_congr_right huniq.2, scalar_sub hψ.1 (hf.2.2.1.1.const_smul (s : ℂ)) hdm, scalar_scale,
    scalar_congr_right huniq.1]
  linear_combination he ψ K hψ

end Phi44.Proofs.S12Testing
