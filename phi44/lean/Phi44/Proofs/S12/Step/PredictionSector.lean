module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Step.SpinVariance
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S1314.TwoGrad.PosteriorShift
import Phi44.Proofs.S8b.Exports.PredictionMeanMap

/-! A spin observable retains its folded character under conditioning,
as used at lines 4313–4314 and 4385. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

private theorem folded_character {s N : ℕ} [NeZero s] [NeZero N]
    (k : TorusSite (s * N)) (a : TorusSite N) :
    Complex.exp (wavePhase k (levelEmbed s a) * Complex.I) =
      Complex.exp (wavePhase (foldMomentum k) a * Complex.I) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ha (i : Fin 4) : (levelEmbed s a i : ZMod (s * N)).val = s * (a i).val :=
    ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (a i)) (NeZero.pos _))
  have hk (i : Fin 4) : (k i).val = (foldMomentum k i : ZMod N).val + N * ((k i).val / N) := by
    change (k i).val = ((k i).cast : ZMod N).val + N * ((k i).val / N)
    rw [ZMod.cast_eq_val, ZMod.val_natCast]
    exact (Nat.mod_add_div _ _).symm
  let n : ℕ := ∑ i : Fin 4, ((k i).val / N) * (a i).val
  have hsum : (∑ i : Fin 4, ((k i).val * (levelEmbed s a i : ZMod (s * N)).val : ℕ)) =
      s * (∑ i : Fin 4, ((foldMomentum k i : ZMod N).val * (a i).val)) + (s * N) * n := by
    rw [Finset.mul_sum, show (s * N) * n = ∑ i : Fin 4, (s * N) * (((k i).val / N) * (a i).val) from
      Finset.mul_sum .., ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha i]
    conv_lhs => rw [hk i]
    ring
  have hphase : wavePhase k (levelEmbed s a) = wavePhase (foldMomentum k) a + n * (2 * Real.pi) := by
    unfold wavePhase
    simp only [← Nat.cast_sum]
    rw [hsum]
    push_cast
    field_simp
  rw [hphase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, add_mul, Complex.exp_add, mul_assoc,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem folded_character_of_side_eq {L s N : ℕ} [NeZero L] [NeZero s] [NeZero N]
    (h : L = s * N) (k : TorusSite L) (a : TorusSite N) :
    Complex.exp (wavePhase k (levelEmbed s a) * Complex.I) =
      Complex.exp (wavePhase (foldMomentum k) a * Complex.I) := by
  subst L
  exact folded_character k a

theorem spinsTo_inSector (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    (∀ n ≤ M, IsLatticeSymmetric (C.H n)) →
    ∀ (k : TorusSite (C.side 0)) (F : TorusField (C.side 0) → ℂ),
      MemLp F 2 (C.extLaw 0) → InSector (C.extLaw 0) k F →
      InSector (C.extLaw (j + 1)) (foldMomentum k) (C.spinsTo j hj F) := by
  intro C hSym k F hF hsec a
  change TorusSite (C.side j) at a
  let ν := C.extLaw (j + 1)
  let a' : TorusSite (C.side 0) := levelEmbed (b ^ j) a
  let χ := Complex.exp (wavePhase (foldMomentum k : TorusSite (C.side j)) a * Complex.I)
  have hχ : Complex.exp (wavePhase k a' * Complex.I) = χ :=
    folded_character_of_side_eq (exports_spinSide_eq C j hj) k a
  have hpost : ∀ᵐ ψ ∂ν, MemLp F 2 (C.spinsLawGiven j hj ψ) ∧
      C.spinsTo j hj F ψ = ∫ φ, F φ ∂C.spinsLawGiven j hj ψ :=
    spinsTo_ae_posterior hD hCons hg j hj F hF
  have hdens := (hD b Q M mass g hg).2.2.1 j hj
  have hpost' := S12Exist.ae_shift hdens a hpost
  filter_upwards [hpost, hpost'] with ψ hψ hψ'
  change TorusField (C.side j) at ψ
  change C.spinsTo j hj F (torusShiftField a ψ) = χ * C.spinsTo j hj F ψ
  have hL : C.spinsTo j hj F (torusShiftField a ψ) =
      ∫ φ, F φ ∂C.spinsLawGiven j hj (torusShiftField a ψ) := hψ'.2
  have hR : C.spinsTo j hj F ψ = ∫ φ, F φ ∂C.spinsLawGiven j hj ψ := hψ.2
  refine hL.trans ?_
  rw [hR]
  let K := C.spinsLawGiven j hj (torusShiftField a ψ)
  let K' := C.spinsLawGiven j hj ψ
  let S (φ : TorusField (C.side 0)) := fun x => φ (x + a')
  have hS : Measurable S := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : K.map S = K' := by
    have hh : K.map S = C.spinsLawGiven j hj (fun y => torusShiftField a ψ (y + a)) :=
      spinsLawGiven_shift hD hCons b Q M mass g hg j hj hSym a (torusShiftField a ψ)
    have hshift : (fun y => torusShiftField a ψ (y + a)) = ψ := by
      funext y
      rw [torusShiftField, add_sub_cancel_right]
    exact hh.trans (congrArg (C.spinsLawGiven j hj) hshift)
  have haa : K' ≪ C.extLaw 0 := by
    obtain ⟨_, B, _, hB⟩ := hDom b Q M mass g hg 0 j (by omega) (castField (C.extSide_spins j).symm ψ)
    exact Measure.absolutelyContinuous_of_le_smul hB
  have hμ : ∀ᵐ φ ∂K', F (torusShiftField a' φ) = χ * F φ := by
    filter_upwards [haa.ae_le (hsec a')] with φ hφ
    exact hφ.trans (congrArg (· * F φ) hχ)
  have hμ' : ∀ᵐ φ ∂K, F φ = χ * F (S φ) := by
    -- Pull back the sector equality along the translated posterior.
    have hk : ∀ᵐ φ ∂K.map S, F (torusShiftField a' φ) = χ * F φ := hmap.symm ▸ hμ
    filter_upwards [ae_of_ae_map hS.aemeasurable hk] with φ hφ
    have hInv : torusShiftField a' (S φ) = φ := by
      funext x
      simp only [torusShiftField, S, sub_add_cancel]
    rwa [hInv] at hφ
  have hm : AEStronglyMeasurable F (K.map S) := hmap.symm ▸ hψ.1.aestronglyMeasurable
  calc
    (∫ φ, F φ ∂K) = ∫ φ, χ * F (S φ) ∂K := integral_congr_ae hμ'
    _ = χ * (∫ φ, F φ ∂K') := by rw [integral_const_mul, ← integral_map hS.aemeasurable hm, hmap]

end Phi44.Proofs.S12Step
