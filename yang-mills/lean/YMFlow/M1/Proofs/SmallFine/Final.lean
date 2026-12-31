module

public import YMFlow.M1.Proofs.SmallFine.Step
public import YMFlow.M1.Proofs.SmallFine.Noise
public import YMFlow.M1.Proofs.SmallFine.Prob
public import YMFlow.M1.Proofs.SmallFine.Tails
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.Misc20

/-!
# SmallFine, helper: the probability bound of the bad event (note:1507-1509)

`prob_bound`: if `α = β_m` is large (the hypotheses `hx2` … `hgrow`, all inequalities in `x = log α`),
then `P[bad] ≤ exp(-(log α)^{D+1})` under the joint law. The bad event lies in the complement of `𝒢`
(`Step.bad_sub`), and the union bound with (e.tail) for the plaquettes of `Ỹ` and the noise bound for the
links of `Y` gives the claim.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

open MeasureTheory
open scoped ENNReal

/-- `C_d = b + 2b(R₀ + 2) + 1`: `d = 2b(R_Y + R₀ + 2) + 1 ≤ C_d (log α)^D`. -/
def cdConst (b R₀ : ℕ) : ℝ := b + 2 * b * (R₀ + 2) + 1

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem d_le (S : EventSetting F m hm1 c₁ χ₀ D) (hx1 : 1 ≤ Real.log (F.βs m)) (hD0 : 0 ≤ D) :
    ((2 * K.b * (S.RY + K.R₀ + 2) + 1 : ℕ) : ℝ) ≤ cdConst K.b K.R₀ * Real.log (F.βs m) ^ D := by
  have hRY := S.RY_hi
  have hu : 1 ≤ Real.log (F.βs m) ^ D := Real.one_le_rpow hx1 hD0
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  set u := Real.log (F.βs m) ^ D
  unfold cdConst
  push_cast
  have h1 : 0 ≤ (K.b : ℝ) * (u - 2 * S.RY - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (K.b : ℝ) * (K.R₀ + 2) * (u - 1) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

theorem prob_bound (hSU : AbsAx N) (hN : 0 < N) (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : LogRadius N c₁) (hD : 0 ≤ D) (S : EventSetting F m hm1 c₁ χ₀ D) (CG : ℝ)
    (hCGpos : 0 < CG) (hCG : CGBody K CG) (cT CT : ℝ)
    (hTail : ∀ (p : Plaq (Torus (F.side m))) (t : ℝ), 0 < t →
      F.law m hm1.prev {U | t < absSU (hol U p)} ≤ ENNReal.ofReal (F.βs m ^ CT *
        Real.exp (-(cT * F.βs m * min (t ^ 2) (F.tau m hm1.prev * t)))))
    (cH : ℝ) (hcH : 0 < cH)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 2 →
      ENNReal.ofReal (cH * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r})
    (hα : 3 ≤ F.βs m) (hx2 : 2 ≤ Real.log (F.βs m))
    (hLf : 2 * cdConst K.b K.R₀ * Real.log (F.βs m) ^ D < (((F.side m : ℕ+) : ℕ) : ℝ))
    (hCd : CG * cdConst K.b K.R₀ * Real.log (F.βs m) ^ D *
      ((F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (D + 2)) ≤ 1)
    (hK1 : (3 * (8 * (K.b : ℝ) + 1) + CG) * cdConst K.b K.R₀ + 2 ≤ Real.log (F.βs m))
    (hc1 : (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (2 * D + 3) < c₁)
    (htau : Real.log (F.βs m) ^ (D + 2) ≤
      K.c * Real.exp (Real.log (Real.log (F.βs m)) ^ 2))
    (hgrow : (16 * cdConst K.b K.R₀ ^ 4 + 4 * (Real.exp (1 / 2) / cH)) *
      Real.log (F.βs m) ^ (4 * D) *
      Real.exp (max CT (((N ^ 2 - 1 : ℕ) : ℝ) / 2) * Real.log (F.βs m)) *
      Real.exp (-(min cT (1 / 2) * Real.log (F.βs m) ^ (2 * D + 4))) ≤
        Real.exp (-(Real.log (F.βs m) ^ (D + 1)))) :
    F.jointLaw m hm1 S.bad ≤ ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ (D + 1)))) := by
  classical
  have hα0 : 0 < F.βs m := by linarith
  have hα1 : 1 ≤ F.βs m := by linarith
  have hx0 : 0 < Real.log (F.βs m) := by linarith
  have hx1 : 1 ≤ Real.log (F.βs m) := by linarith
  have hs0 : 0 < (F.βs m) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hα0 _
  set d : ℕ := 2 * K.b * (S.RY + K.R₀ + 2) + 1 with hd
  have hdle := d_le S hx1 hD
  have hθpos : 0 < (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (D + 2) := by positivity
  set θ := (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (D + 2) with hθ
  have hdL : 2 * d < (F.side m : ℕ) := by
    have : ((2 * d : ℕ) : ℝ) < (((F.side m : ℕ+) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hCd' : CG * d * θ ≤ 1 := by
    refine le_trans ?_ hCd
    have : CG * (d : ℝ) * θ ≤ CG * (cdConst K.b K.R₀ * Real.log (F.βs m) ^ D) * θ := by
      gcongr
    linarith
  have hB := num_B (b := (K.b : ℝ)) (CG := CG) (Cd := cdConst K.b K.R₀) (x := Real.log (F.βs m))
    (D := D) (s := (F.βs m) ^ (-(1 / 2 : ℝ))) (d := (d : ℝ)) (Nat.cast_nonneg _) hCGpos.le hx2 hD
    hs0.le hdle hK1
  have hfin1 : (8 * K.b + 1) * (3 * d * θ) + (θ + CG * d * θ) +
      (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D < c₁ := lt_of_le_of_lt hB hc1
  have hfin2 : S.s⁻¹ * (Real.pi / 2) * ((8 * K.b + 1) * (3 * d * θ) + (θ + CG * d * θ) +
      (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D) ≤ Real.log (F.βs m) ^ (2 * D + 7) :=
    (mul_le_mul_of_nonneg_left hB (by have := hs0; positivity)).trans (num_fin2 hx2 hs0)
  have hθτ : θ ≤ F.tau m hm1.prev :=
    theta_le_tau hα0 rfl htau (F.adm m hm1.prev).tau_bounds.1
  have hbadm := Lib.Misc.measurableSet_bad hL S
  haveI : IsProbabilityMeasure (F.law m hm1.prev) := by
    have := F.isProbabilityMeasure_chainLaw m hm1.prev
    rw [← F.chainLaw_map_chainU m hm1.prev]
    exact Measure.isProbabilityMeasure_map (F.measurable_chainU m hm1.prev).aemeasurable
  -- the finite sets
  set P : Pt (Torus (F.side m)) → Prop := fun x => ∀ α,
    (x α - cornerPt (F.side_succ hm1) S.o S.RY K.R₀ α).val < d with hP
  set Ps : Finset (Plaq (Torus (F.side m))) := Finset.univ.filter (fun p => PlaqWithin P p) with hPs
  set Es : Finset (Link (Torus (F.side (m + 1)))) :=
    Finset.univ.filter (fun e => LinkOfCubeT S.o S.RY e) with hEs
  have hcardP : Ps.card ≤ d ^ 4 * 16 := by
    refine (Lib.Graphs.card_of_fst P Ps (fun p hp => ?_)).trans (Nat.mul_le_mul_right _ ?_)
    · have := ((Finset.mem_filter.1 hp).2 0).1
      simpa [Plaq.links] using this
    · exact Lib.Graphs.card_corner _ (cornerPt (F.side_succ hm1) S.o S.RY K.R₀) d P (fun x hx => hx)
  have hcardE : Es.card ≤ (2 * S.RY + 1) ^ 4 * 4 := by
    refine (Lib.Graphs.card_of_fst_link (fun y => InCubeT S.o S.RY y) Es (fun e he => ?_)).trans
      (Nat.mul_le_mul_right _ ?_)
    · exact ((Finset.mem_filter.1 he).2).1
    · exact card_cube _ S.o S.RY _ (fun y hy => hy)
  -- the events
  have hPsB : ∀ p ∈ Ps, F.law m hm1.prev {U | θ < absSU (hol U p)} ≤
      ENNReal.ofReal (Real.exp (CT * Real.log (F.βs m)) *
        Real.exp (-(cT * Real.log (F.βs m) ^ (2 * D + 4)))) := fun p _ =>
    (hTail p θ hθpos).trans (le_of_eq (by rw [tail_real hα0 rfl hx0 hθ hθτ]))
  have hsq : Real.sqrt (F.βs m) = Real.exp (Real.log (F.βs m) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hα0]; congr 1; ring
  have hat : F.βs m * θ ^ 2 = Real.log (F.βs m) ^ (2 * D + 4) := by
    rw [hθ]; exact alpha_theta_sq hα0 hx0
  have hNsB : ∀ e ∈ Es, noiseField N (F.side (m + 1)) (F.βs m) {ζ | θ < absSU (ζ e)} ≤
      ENNReal.ofReal (Real.exp (1 / 2) / cH * Real.exp (Real.log (F.βs m) / 2) ^ (N ^ 2 - 1) *
        Real.exp (-(Real.log (F.βs m) ^ (2 * D + 4) / 2))) := fun e _ => by
    have hS : MeasurableSet {V : SU N | θ < absSU V} :=
      measurableSet_lt measurable_const Lib.Gaussian.measurable_absSU
    have h1 := noiseField_eval (N := N) (F.βs m) e hS
    refine le_trans (le_of_eq h1) ((noiseLaw_tail hcH hball (by linarith) hθpos).trans
      (le_of_eq ?_))
    rw [hsq, ← hat]
  have hnu : F.jointLaw m hm1 S.bad ≤ ((F.law m hm1.prev).prod
      ((noiseField N (F.side (m + 1)) (F.βs m)).prod (omegaLaw (F.side (m + 1)))))
      ({q | ∃ p ∈ Ps, θ < absSU (hol q.1 p)} ∪ {q | ∃ e ∈ Es, θ < absSU (q.2.1 e)}) := by
    unfold Flow.jointLaw
    rw [Measure.map_apply (F.measurable_pairMap m hm1) hbadm]
    refine measure_mono (fun q hq => ?_)
    rcases bad_sub hSU hN hexp hL S CG θ hCGpos.le hα1 hCG d hd hdL hθpos.le hCd' hfin1 hfin2 q hq
      with ⟨p, hp, h⟩ | ⟨e, he, h⟩
    · exact Or.inl ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, h⟩
    · exact Or.inr ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, h⟩
  refine hnu.trans ((union_bound _ _ _ Ps Es θ _ _ hPsB hNsB).trans ?_)
  -- the counts
  have hdx : (d : ℝ) ≤ cdConst K.b K.R₀ * Real.log (F.βs m) ^ D := hdle
  have hP : (Ps.card : ℝ) ≤ 16 * cdConst K.b K.R₀ ^ 4 * Real.log (F.βs m) ^ (4 * D) := by
    have h1 : (Ps.card : ℝ) ≤ (d : ℝ) ^ 4 * 16 := by exact_mod_cast hcardP
    have h2 : (d : ℝ) ^ 4 ≤ (cdConst K.b K.R₀ * Real.log (F.βs m) ^ D) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdx 4
    rw [mul_pow, rpow_pow4 D hx0.le] at h2
    linarith
  have hQ : (Es.card : ℝ) ≤ 4 * Real.log (F.βs m) ^ (4 * D) := by
    have h1 : (Es.card : ℝ) ≤ ((2 * S.RY + 1 : ℕ) : ℝ) ^ 4 * 4 := by exact_mod_cast hcardE
    have h2 : ((2 * S.RY + 1 : ℕ) : ℝ) ^ 4 ≤ (Real.log (F.βs m) ^ D) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; exact S.RY_hi) 4
    rw [rpow_pow4 D hx0.le] at h2
    linarith
  have hT0 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 4) := by positivity
  have hreal := real_total (x := Real.log (F.βs m)) (D := D) (CT := CT) (cT := cT)
    (E := Real.exp (1 / 2) / cH) (Cd := cdConst K.b K.R₀) (n := N ^ 2 - 1) hx0.le
    (by positivity) hT0 hP hQ
  have hnn1 : 0 ≤ Real.exp (CT * Real.log (F.βs m)) *
        Real.exp (-(cT * Real.log (F.βs m) ^ (2 * D + 4))) := by positivity
  have hnn2 : 0 ≤ Real.exp (1 / 2) / cH * Real.exp (Real.log (F.βs m) / 2) ^ (N ^ 2 - 1) *
        Real.exp (-(Real.log (F.βs m) ^ (2 * D + 4) / 2)) := by positivity
  calc (Ps.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (CT * Real.log (F.βs m)) *
        Real.exp (-(cT * Real.log (F.βs m) ^ (2 * D + 4)))) +
      (Es.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (1 / 2) / cH *
        Real.exp (Real.log (F.βs m) / 2) ^ (N ^ 2 - 1) *
        Real.exp (-(Real.log (F.βs m) ^ (2 * D + 4) / 2))) =
      ENNReal.ofReal ((Ps.card : ℝ) * (Real.exp (CT * Real.log (F.βs m)) *
        Real.exp (-(cT * Real.log (F.βs m) ^ (2 * D + 4)))) + (Es.card : ℝ) *
        (Real.exp (1 / 2) / cH * Real.exp (Real.log (F.βs m) / 2) ^ (N ^ 2 - 1) *
        Real.exp (-(Real.log (F.βs m) ^ (2 * D + 4) / 2)))) := by
        rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hnn1)
          (mul_nonneg (Nat.cast_nonneg _) hnn2), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hreal.trans hgrow)

end YMFlow.M1.SmallFine
