module

public import Phi44.Proofs.S1011.Cov.AliasSymbol
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S1011.Cov.AliasGrid
import Phi44.Proofs.S1011.Cov.AliasMass
import Phi44.Proofs.P1.Couple.SpinInfrared
import Phi44.Proofs.P1.Couple.TorusScale
import Phi44.Proofs.P1.Couple.WaveCarry
import Phi44.Proofs.P1.Couple.WaveFormFactor

/-! Wave carry coefficient estimates using the actual level variances,
as in `e.carry` and paper lines 3332–3336. -/

namespace Phi44.Proofs

open MeasureTheory

private theorem aliasF_one {N : ℕ} (j : TorusSite N) (k : Fin 4 → Fin 1) :
    aliasF 1 (torusMomentum j) k = 1 := by
  have hf (p : ℝ) : aliasFactor 1 p = 1 := by
    simp only [aliasFactor, Nat.cast_one, one_mul]
    split_ifs with h
    · have hcos : Real.cos (p / 2) ≠ 0 := by
        intro hz
        have hsq := Real.sin_sq_add_cos_sq (p / 2)
        rw [h, hz] at hsq
        norm_num at hsq
      exact div_self hcos
    · exact div_self h
  simp only [aliasF, hf, Finset.prod_const_one]

/-- At each level, the true variance in the denominator of the carry
formula gives the low-momentum and infrared bounds of Step 3. -/
public theorem coupling_level_carry_coefficient_bounds (hChain : LevelLawChain.Stmt)
    (hPlane : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) (hEven : Even (b ^ m * levelSide Q b M m))
    (j : TorusSite (levelSide Q b M m)) (k : Fin 4 → Fin (b ^ m)) :
    let s := b ^ m
    let N := levelSide Q b M m
    let l := covariance_aliasIndex (s := s) j k
    let ω := omegaSymbol (torusMomentum l)
    let V := ∫ φ, ‖wave j φ‖ ^ 2 ∂levelLaw b Q M mass g m
    let G := ∫ φ, ‖wave l φ‖ ^ 2 ∂torusGibbs (s * N) mass g
    let carry := (1 - ω / 64) * G * |aliasF s (torusMomentum j) k| / ((s : ℝ) * V)
    3 / 256 ≤ V ∧
      (m = 0 ∨ (s : ℝ) * momNorm l ≤ 2 → carry ≤ (64 / 3) * s) ∧
      (l ≠ 0 → carry ≤ (256 / 3) / (s * ω)) := by
  intro s N l ω V G carry
  let G' (a : Fin 4 → Fin s) :=
    ∫ φ, ‖wave (covariance_aliasIndex j a) φ‖ ^ 2 ∂torusGibbs (s * N) mass g
  have hG' (a : Fin 4 → Fin s) : 0 ≤ G' a :=
    integral_nonneg fun _ => sq_nonneg _
  have hmass : ∑ a, aliasF s (torusMomentum j) a ^ 2 ≤ 1 :=
    (covariance_aliasF_sq_sum hPlane ho.pow j).le
  have hangle (a : Fin 4 → Fin s) :
      torusMomentum (covariance_aliasIndex j a) = aliasMomentum s (torusMomentum j) a :=
    covariance_aliasIndex_momentum j a
  obtain ⟨hl, hlo, hhi⟩ := coupling_alias_carry_bounds (b := b) (m := m) j k G' hG' hmass
  dsimp only at hl hlo hhi
  have hV := covariance_level_symbol hChain hPlane hg ho hmom m hm j
  dsimp only at hV
  simp_rw [hangle] at hV
  change V = _ at hV
  refine ⟨hV ▸ hl, ?_, ?_⟩
  · intro hsmall
    have hf : (1 / 16 : ℝ) ≤ |aliasF s (torusMomentum j) k| := by
      rcases hsmall with hm₀ | hsmall
      · have hall (n : ℕ) (hn : n = 1) (k : Fin 4 → Fin n) :
            aliasF n (torusMomentum j) k = 1 := by
          subst n
          exact aliasF_one j k
        rw [hall s (by simp [s, hm₀]) k, abs_one]
        norm_num
      · exact coupling_aliasF_low_momentum j k l (hangle k) hsmall
    have hh := hlo (1 / 16) (by norm_num) hf
    dsimp only [carry, ω, G, l]
    rw [hV, hangle k]
    convert hh using 1
    ring
  · intro hne
    obtain ⟨_, hspin⟩ := covariance_subGaussian_L2 hmom
    have hside : s * N = levelSide Q b M 0 := (covariance_levelSide_split b Q M m hm).symm
    have hL2 : ∀ x : TorusSite (s * N),
        MemLp (fun φ => φ x) 2 (torusGibbs (s * N) mass g) := by
      have aux (L : ℕ) [NeZero L] (hL : L = levelSide Q b M 0) :
          ∀ x : TorusSite L, MemLp (fun φ => φ x) 2 (torusGibbs L mass g) := by
        subst L
        exact hspin
      exact aux _ hside
    have hi := coupling_spin_wave_infrared hIR hg hEven mass hL2 hne
    have hw : 0 < ω := (show 0 < momNorm l ^ 2 / 4 by have := momNorm_pos hne; positivity).trans_le
      (coupling_torus_dispersion l).1
    have hh := hhi ω hw hi
    dsimp only [carry, ω, G, l]
    conv_lhs => rw [hV, hangle k]
    exact hh

end Phi44.Proofs
