module

public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Defs.S1011.Spectral
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The centered representatives of the momentum grid and the Riemann limit
for continuous tests of the spectral measures (paper lines 2892–2896). -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- Integer representative in the centered half-open interval. -/
@[expose] public def criticalCenteredIndex {N : ℕ} (a : ZMod N) : ℤ := -ZMod.valMinAbs (-a : ZMod N)

/-- The centered representative casts back to the same residue. -/
public theorem criticalCenteredIndex_cast {N : ℕ} [NeZero N] (a : ZMod N) : (criticalCenteredIndex a : ZMod N) = a := by
  simp only [criticalCenteredIndex, Int.cast_neg, ZMod.coe_valMinAbs, neg_neg]

private theorem criticalCenteredIndex_range {N : ℕ} [NeZero N] (a : ZMod N) :
    -(N : ℤ) ≤ 2 * criticalCenteredIndex a ∧ 2 * criticalCenteredIndex a < (N : ℤ) := by
  have hh := ZMod.valMinAbs_mem_Ioc (-a)
  have hl := hh.1
  have hu := hh.2
  unfold criticalCenteredIndex
  omega

/-- Representative of the momentum in the half-open Brillouin cube. -/
@[expose] public noncomputable def criticalCenteredMomentum {N : ℕ} (j : TorusSite N) : Fin 4 → ℝ :=
  fun k => 2 * Real.pi * (criticalCenteredIndex (j k) : ℝ) / N

/-- Centered momenta lie in the closed Brillouin zone. -/
public theorem criticalCenteredMomentum_mem {N : ℕ} [NeZero N] (j : TorusSite N) :
    criticalCenteredMomentum j ∈ brillouinZone := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hc (k : Fin 4) :
      -(N : ℝ) ≤ 2 * (criticalCenteredIndex (j k) : ℝ) ∧ 2 * (criticalCenteredIndex (j k) : ℝ) ≤ N := by
    obtain ⟨hl, hu⟩ := criticalCenteredIndex_range (j k)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu.le⟩
  refine ⟨fun k => ?_, fun k => ?_⟩
  · change -Real.pi ≤ criticalCenteredMomentum j k
    rw [criticalCenteredMomentum, le_div_iff₀ hN]
    nlinarith only [mul_le_mul_of_nonneg_left (hc k).1 Real.pi_pos.le]
  · change criticalCenteredMomentum j k ≤ Real.pi
    rw [criticalCenteredMomentum, div_le_iff₀ hN]
    nlinarith only [mul_le_mul_of_nonneg_left (hc k).2 Real.pi_pos.le]

/-- Changing representatives of momenta preserves the lattice symbol. -/
public theorem criticalCenteredMomentum_symbol {N : ℕ} [NeZero N] (j : TorusSite N) :
    latticeSymbol (criticalCenteredMomentum j) = omegaSymbol (torusMomentum j) := by
  rw [latticeSymbol, omegaSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eqChar (l : ℤ) :
      Complex.exp (((2 * Real.pi * (l : ℝ) / N : ℝ) : ℂ) * Complex.I) =
        ZMod.stdAddChar (l : ZMod N) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  have he₁ := eqChar (criticalCenteredIndex (j k))
  have he₂ := eqChar ((j k).val : ℤ)
  rw [criticalCenteredIndex_cast] at he₁
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he₂
  have hc := congrArg Complex.re (he₁.trans he₂.symm)
  simp only [Complex.exp_ofReal_mul_I_re] at hc
  change Real.cos (criticalCenteredMomentum j k) = Real.cos (torusMomentum j k) at hc
  rw [hc]

private theorem index_centeredGrid {N : ℕ} [NeZero N] (hN : Even N) (k : Fin N) :
    criticalCenteredIndex (((k : ℕ) : ZMod N) - ((N / 2 : ℕ) : ZMod N)) = (k : ℕ) - ((N / 2 : ℕ) : ℤ) := by
  let z : ℤ := (k : ℕ) - ((N / 2 : ℕ) : ℤ)
  have hn : (N / 2) * 2 = N := by
    obtain ⟨n, hn⟩ := hN
    omega
  have hn' : ((N / 2 : ℕ) : ℤ) * 2 = N := by exact_mod_cast hn
  have hk : ((k : ℕ) : ℤ) < N := by exact_mod_cast k.isLt
  have lo : -(N : ℤ) ≤ 2 * z := by dsimp only [z]; omega
  have hi : 2 * z < N := by dsimp only [z]; omega
  have hc : (z : ZMod N) = (k : ℕ) - ((N / 2 : ℕ) : ZMod N) := by
    simp only [z, Int.cast_sub, Int.cast_natCast]
  rw [← hc, criticalCenteredIndex, neg_eq_iff_eq_neg, ZMod.valMinAbs_spec]
  refine ⟨(Int.cast_neg z).symm, ?_⟩
  exact ⟨by omega, by omega⟩

private theorem centeredGrid_reindex {N : ℕ} [NeZero N] (hN : Even N)
    {E : Type*} [AddCommMonoid E] (F : (Fin 4 → ℝ) → E) :
    (∑ j : TorusSite N, F (criticalCenteredMomentum j)) =
      ∑ j : Fin 4 → Fin N, F (fun k => -Real.pi + (2 * Real.pi / N) * ((j k : ℕ) : ℝ)) := by
  let e : (Fin 4 → Fin N) ≃ TorusSite N :=
    (Equiv.piCongrRight fun _ => (ZMod.finEquiv N).toEquiv.trans
      (Equiv.subRight ((N / 2 : ℕ) : ZMod N)))
  rw [← e.sum_comp (fun j => F (criticalCenteredMomentum j))]
  refine Finset.sum_congr rfl fun j _ => congrArg F (funext fun k => ?_)
  have he : e j k = ((j k : ℕ) : ZMod N) - ((N / 2 : ℕ) : ZMod N) := by
    change ZMod.finEquiv N (j k) - ((N / 2 : ℕ) : ZMod N) = _
    congr 1
    have hv : (ZMod.finEquiv N (j k)).val = (j k : ℕ) := by
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    rw [← hv, ZMod.natCast_zmod_val]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (N / 2) * 2 = N := by
    obtain ⟨n, hn⟩ := hN
    omega
  have hn' : ((N / 2 : ℕ) : ℝ) * 2 = N := by exact_mod_cast hn
  rw [criticalCenteredMomentum, he, index_centeredGrid hN, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  field_simp
  rw [← hn']
  ring

/-- Riemann convergence of continuous tests on the centered momentum grids. -/
public theorem critical_centeredGrid_limit (hR : RiemannSum.ofCellOscillation.Stmt)
    {F : (Fin 4 → ℝ) → ℝ} (hF : ContinuousOn F brillouinZone)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (hEven : ∀ n, Even (L n)) :
    Tendsto (fun n => (L n : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (L n), F (criticalCenteredMomentum j))
      atTop (𝓝 ((2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, F p)) := by
  let a := 2 * Real.pi
  let c : Fin 4 → ℝ := fun _ => -Real.pi
  have ha : 0 < a := Real.two_pi_pos
  have hzone : Icc c (fun k => c k + a) = brillouinZone := by
    have he : (fun k => c k + a) = (fun _ => Real.pi) := by funext k; dsimp [c, a]; ring
    rw [he]
    rfl
  have hcpt : IsCompact brillouinZone := isCompact_Icc
  have hiF : IntegrableOn F brillouinZone := hF.integrableOn_compact hcpt
  have hmesh : Tendsto (fun n => a / (L n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have huni := Metric.uniformContinuousOn_iff.mp (hcpt.uniformContinuousOn_of_continuous hF)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := huni (ε / 2) (by positivity)
  filter_upwards [hmesh.eventually_lt_const hδ] with n hn
  let N := L n
  let mesh := a / (N : ℝ)
  let q (j : Fin 4 → Fin N) : Fin 4 → ℝ := fun k => c k + mesh * ((j k : ℕ) : ℝ)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 ≤ mesh := div_nonneg ha.le hN.le
  have hz (j : Fin 4 → Fin N) (k : Fin 4) : q j k + mesh ≤ c k + a := by
    have hj : (j k : ℕ) + 1 ≤ N := (j k).isLt
    have hj' : ((j k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_left hj' hm
    have he : mesh * N = a := div_mul_cancel₀ _ hN.ne'
    dsimp only [q]
    rw [he, mul_add, mul_one] at hmul
    linarith only [hmul]
  have hq (j : Fin 4 → Fin N) : q j ∈ brillouinZone := by
    rw [← hzone]
    exact ⟨fun k => le_add_of_nonneg_right (by positivity),
      fun k => (le_add_of_nonneg_right hm).trans (hz j k)⟩
  have htest (j : Fin 4 → Fin N) (p : Fin 4 → ℝ)
      (hp : ∀ k, q j k ≤ p k ∧ p k ≤ c k + mesh * (((j k : ℕ) : ℝ) + 1)) :
      ‖F (q j) - F p‖ ≤ ε / 2 := by
    have hupper (k : Fin 4) : p k ≤ q j k + mesh := by
      simpa only [q, mul_add, mul_one, add_assoc] using (hp k).2
    have hpz : p ∈ brillouinZone := by
      rw [← hzone]
      exact ⟨fun k => (le_add_of_nonneg_right (by positivity : 0 ≤ mesh * ((j k : ℕ) : ℝ))).trans (hp k).1,
        fun k => (hupper k).trans (hz j k)⟩
    have hdist : dist (q j) p ≤ mesh := (dist_pi_le_iff hm).2 fun k => by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hupper k], by linarith only [(hp k).1, hm]⟩
    exact (hosc (q j) (hq j) p hpz (hdist.trans_lt hn)).le
  have hsum := hR ℝ c a N F (fun _ => ε / 2) ha (NeZero.pos _) (hzone ▸ hiF) htest
  have hscale : mesh ^ 4 * (N : ℝ) ^ 4 = a ^ 4 := by rw [← mul_pow, div_mul_cancel₀ _ hN.ne']
  have hrhs : mesh ^ 4 * ∑ _ : Fin 4 → Fin N, ε / 2 = a ^ 4 * (ε / 2) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    rw [← mul_assoc, hscale]
  rw [hzone] at hsum
  rw [centeredGrid_reindex (hEven n) F, Real.dist_eq, ← Real.norm_eq_abs]
  have he : (N : ℝ)⁻¹ ^ 4 * (∑ j : Fin 4 → Fin N, F (q j)) -
      a⁻¹ ^ 4 * (∫ p in brillouinZone, F p) =
      a⁻¹ ^ 4 * (mesh ^ 4 * (∑ j : Fin 4 → Fin N, F (q j)) - ∫ p in brillouinZone, F p) := by
    dsimp only [mesh]
    rw [div_eq_mul_inv, mul_pow]
    field_simp [ha.ne', hN.ne']
  change ‖(N : ℝ)⁻¹ ^ 4 * (∑ j : Fin 4 → Fin N, F (q j)) -
    a⁻¹ ^ 4 * (∫ p in brillouinZone, F p)‖ < ε
  rw [he, norm_mul, Real.norm_of_nonneg (by positivity)]
  have hs : ‖mesh ^ 4 * (∑ j : Fin 4 → Fin N, F (q j)) - ∫ p in brillouinZone, F p‖ ≤ a ^ 4 * (ε / 2) := by
    change ‖mesh ^ 4 • (∑ j : Fin 4 → Fin N, F (q j)) - ∫ p in brillouinZone, F p‖ ≤
      mesh ^ 4 * (∑ _ : Fin 4 → Fin N, ε / 2) at hsum
    simpa only [smul_eq_mul, hrhs] using hsum
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt ?_
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
  linarith

end Phi44.Proofs
