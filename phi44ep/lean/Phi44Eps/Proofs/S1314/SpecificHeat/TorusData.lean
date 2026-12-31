module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S18A.Stationary.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.UniformLimit.Uniform
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.Size.Torus

/-!
# The observation on large tori

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5389): "by Lemma 9.9 all moments of the amplitude of `h_R` are bounded". On the torus of side `N` this holds if the sums of the two-point function over balls are at most `C₁ s^α`. For a
mass above the critical one this follows for large `N` from the infrared bound on `ℤ³` with an absolute `C₁` (`eventually_ballMass`). The side after which it holds depends on the mass.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

section

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem two_eq {N : ℕ} [NeZero N] (S : ℝ≥0∞) (x : TorusSite N) : twoPoint (torusFieldLaw N ε g lam S 0) (torusRep x) = twoPoint (torusCutLawTop N ε g lam S 0) x := by
  have h0 : InTorusCube N (0 : Site) := by funext i; simp [torusRep, torusProj]
  have hx : InTorusCube N (torusRep x) := by rw [InTorusCube, FrozenLimit.torusProj_rep]
  have h := Limits.spinMoment_torusFieldLaw (N := N) (ε := ε) (g := g) (lam := lam) (R := S) (univ : Finset (Fin 2)) (x := ![0, torusRep x]) (by intro j _; fin_cases j; exacts [h0, hx])
  simp only [spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, FrozenLimit.torusProj_rep] at h
  rw [twoPoint, h, twoPoint]
  congr 1
  funext φ
  rw [show torusProj N (0 : Site) = 0 from by funext i; simp [torusProj]]

private theorem eventually_l1 (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {S : ℝ≥0∞} (hS : 0 < S) (hχ : chiTop ε g lam S < ⊤) :
    ∀ᶠ n : ℕ in atTop, ∑' x : Site, ENNReal.ofReal |twoPoint (torusFieldLaw (n + 1) ε g lam S 0) x - twoPoint (cutLawTop ε g lam S 0) x| ≤ ENNReal.ofReal 1 := by
  obtain ⟨-, h, -⟩ := uniformTorusLimit ε hε g {(lam, S)} isCompact_singleton fun q hq => by rw [Set.mem_singleton_iff.1 hq]; exact ⟨hg, hS, hχ⟩
  obtain ⟨N₀, h⟩ := h 1 one_pos
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact h (n + 1) (hn.trans (Nat.le_succ n)) (lam, S) (Set.mem_singleton _)

theorem eventually_ballMass : ∃ C₁ : ℝ, ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → criticalMass ε g < lam → chiTop ε g lam ⊤ < ⊤ →
    ∀ᶠ n : ℕ in atTop, HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0)) := by
  obtain ⟨C, hC⟩ := infraredBoundLattice
  refine ⟨1 + max C 0, fun {ε g lam} hε hg hlam hχ => ?_⟩
  obtain ⟨-, -, h⟩ := hC ε hε g lam hg (.inl hlam.le)
  filter_upwards [eventually_l1 hε hg ENNReal.zero_lt_top hχ] with n hn s hs
  have hs1 : 1 ≤ s ^ alphaExp ε := Real.one_le_rpow hs (by rw [alphaExp]; linarith [hε.1])
  let ι : {x : TorusSite (n + 1) // torusNorm x ≤ s} → {x : Site // siteNorm x ≤ s} := fun x => ⟨torusRep x.1, x.2⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    have h1 := congrArg (fun z => torusProj (n + 1) z.1) hxy
    simp only [ι, FrozenLimit.torusProj_rep] at h1
    exact Subtype.ext h1
  calc ∑' x : {x : TorusSite (n + 1) // torusNorm x ≤ s}, ENNReal.ofReal (twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) x)
      = ∑' x, (fun y : {x : Site // siteNorm x ≤ s} => ENNReal.ofReal (twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) y.1)) (ι x) := tsum_congr fun x => by rw [← two_eq ⊤]
    _ ≤ ∑' y : {x : Site // siteNorm x ≤ s}, ENNReal.ofReal (twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) y.1) := ENNReal.tsum_comp_le_tsum_of_injective hι fun y : {x : Site // siteNorm x ≤ s} => ENNReal.ofReal (twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) y.1)
    _ ≤ ∑' y : {x : Site // siteNorm x ≤ s}, (ENNReal.ofReal |twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) y.1 - twoPoint (cutLawTop ε g lam ⊤ 0) y.1| + ENNReal.ofReal (twoPoint (cutLawTop ε g lam ⊤ 0) y.1)) := by
        refine ENNReal.tsum_le_tsum fun y => (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [le_abs_self (twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) y.1 - twoPoint (cutLawTop ε g lam ⊤ 0) y.1)]
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (max C 0 * s ^ alphaExp ε) := by
        rw [ENNReal.tsum_add]
        refine add_le_add ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun x : Site => ENNReal.ofReal |twoPoint (torusFieldLaw (n + 1) ε g lam ⊤ 0) x - twoPoint (cutLawTop ε g lam ⊤ 0) x|).trans hn) ?_
        exact ((h ⊤ s ENNReal.zero_lt_top hs).2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add zero_le_one (mul_nonneg (le_max_right _ _) (by linarith))]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The susceptibility of the torus at a length `S ≤ ∞` is close to that of `ℤ³`. -/
theorem eventually_chi_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {S : ℝ≥0∞} (hS : 0 < S) (hχ : chiTop ε g lam S < ⊤) :
    ∀ᶠ n : ℕ in atTop, ∑ x, twoPoint (torusCutLawTop (n + 1) ε g lam S 0) x ≤ (chiTop ε g lam S).toReal + 1 := by
  filter_upwards [eventually_l1 hε hg hS hχ] with n hn
  have h0 (x : TorusSite (n + 1)) : 0 ≤ twoPoint (torusCutLawTop (n + 1) ε g lam S 0) x := FiniteSet.torus_pairMoment_nonneg hε hg hS 0 x
  have h1 : lawSusceptibility (torusFieldLaw (n + 1) ε g lam S 0) ≤ ENNReal.ofReal 1 + chiTop ε g lam S := by
    rw [chiTop_eq_lawSusceptibility, lawSusceptibility, lawSusceptibility]
    refine le_trans (ENNReal.tsum_le_tsum fun y => (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le (p := |twoPoint (torusFieldLaw (n + 1) ε g lam S 0) y - twoPoint (cutLawTop ε g lam S 0) y|) (q := twoPoint (cutLawTop ε g lam S 0) y))) ?_
    · linarith [le_abs_self (twoPoint (torusFieldLaw (n + 1) ε g lam S 0) y - twoPoint (cutLawTop ε g lam S 0) y)]
    · rw [ENNReal.tsum_add]
      exact add_le_add hn le_rfl
  rw [Limits.lawSusceptibility_torusFieldLaw, ← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, ← ENNReal.ofReal_toReal hχ.ne, ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

end

section

variable {N : ℕ} {ε R : ℝ}

theorem continuous_foldr (L : List (Fin 3)) : Continuous fun h : TorusField N => L.foldr torusDiff h := by
  induction L with
  | nil => exact continuous_id
  | cons k L ih => exact continuous_pi fun x => ((continuous_apply _).comp ih).sub ((continuous_apply _).comp ih)

theorem measurable_torusDifferenceAmplitude [NeZero N] (x : TorusSite N) : Measurable (torusDifferenceAmplitude N ε R x) :=
  Measurable.iSup fun p => ObsSize.measurable_amplitudeFrom.comp (((continuous_foldr (List.ofFn p.2)).const_smul (R ^ (p.1 : ℕ))).measurable)

/-- **The moments of the amplitude of the observation**, with constants that depend on `C₁` only. -/
theorem exists_moment (C₁ : ℝ) : ∃ Cm : ℕ → ℝ, ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → criticalMass ε g < lam →
    HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop N ε g lam ⊤ 0)) → ∀ r : ℝ, 1 ≤ r → r ≤ N → ∀ m : ℕ, 1 ≤ m →
      Integrable (fun h => (1 + torusDifferenceAmplitude N ε r 0 h) ^ m) (torusObsLaw N ε g lam r ⊤ 0) ∧ ∫ h, (1 + torusDifferenceAmplitude N ε r 0 h) ^ m ∂torusObsLaw N ε g lam r ⊤ 0 ≤ Cm m := by
  obtain ⟨_, Cm, h⟩ := observationSizeTorus C₁
  refine ⟨Cm, fun N _ ε g lam hε hε1 hg hlam hG r hr hrN m hm => ?_⟩
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ 0 hε hε1 hg hb
  have hrc : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 (by linarith)
  obtain ⟨h1, h2⟩ := (((h N ε g lam hε hε1 hg hlam hG).2 r hr hrN Ω P φ H hch).2 0 m hm).2
  have hY := hch.measurable_obs r hrc
  have hM : Measurable fun k : TorusField N => (1 + torusDifferenceAmplitude N ε r 0 k) ^ m := ((measurable_torusDifferenceAmplitude 0).const_add 1).pow_const m
  rw [← Fluctuations.chain_map_obs hε hε1 hg hb hch hrc]
  exact ⟨(integrable_map_measure hM.aestronglyMeasurable hY.aemeasurable).2 h1, (integral_map hY.aemeasurable hM.aestronglyMeasurable).trans_le h2⟩

end

end Phi44Eps.Proofs.SpecificHeat
