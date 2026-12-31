module

public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.Data.Tests

/-!
# One law and its image under an orthogonal map

Paper `paper/phi44eps.tex`, Step 3 of the proof of Proposition 10.2 (line 3518) and the proof of Lemma 10.3 (line 3540).

`exists_ray_bound`: `|dW_R(tq)[q] - dW_R(tq∘O)[q∘O]| ≤ D dist_R` for `0 ≤ t ≤ 1`, with a number `D` that depends on `q` only.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedData

open LogZ ScalingMoments KernelNorm

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The forms are multilinear -/

private theorem support_finite (hR : 1 ≤ R) {q : Space → ℝ} (hc : HasCompactSupport q) : (unitSource ε R q).support.Finite := by
  obtain ⟨a, ha⟩ := exists_cube hc
  refine (testBox a R).finite_toSet.subset fun x hx => ?_
  by_contra h
  exact hx (unitSource_eq_zero (supportedInCube ha) hR h)

/-- (From `Phi44Eps/Proofs/S10/LateLaw/JetForms.lean`.) -/
private theorem isSource_unitSource' (hR : 1 ≤ R) {h : Space → ℝ} (hh : IsC2Source h) : IsSource (unitSource ε R h) := by
  have hR0 : 0 < R := by linarith
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, a, ha⟩ := hh
  have h0 (z : Space) : |h z| ≤ a * (1 + ‖z‖) := by simpa only [coordDeriv, iteratedFDeriv_zero_apply] using ha 0 (by norm_num) Fin.elim0 z
  have ha0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (h0 0)
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * a, fun z => ?_⟩
  rw [unitSource, abs_mul, abs_of_pos hν, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ((h0 _).trans (mul_le_mul_of_nonneg_left ?_ ha0)) hν.le
  have h1 : ‖scaledSite R z‖ ≤ siteNorm z := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  linarith

private theorem multilinear_jet {T : SourceJet} (hT : IsSourceJet T) {l : ℕ} (hl : 1 ≤ l) (hR : 1 ≤ R) : IsMultilinearForm (jetForm ε R T l) := by
  intro h hh q hq i u v a b _ hu' _ hv'
  have hw (w : Space → ℝ) : (fun j => unitSource ε R (Function.update q i w j)) = Function.update (fun j => unitSource ε R (q j)) i (unitSource ε R w) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have e : unitSource ε R (a • u + b • v) = a • unitSource ε R u + b • unitSource ε R v := by
    funext x
    simp only [unitSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [jetForm, hw, e]
  exact hT.linear l hl _ (isSource_unitSource' hR hh) _ (fun j => support_finite hR (hq j).2) i _ _ a b (support_finite hR hu') (support_finite hR hv')

variable (O : Space ≃ₗᵢ[ℝ] Space)

/-- (From `Phi44Eps/Proofs/S10/LateLaw/Rotate.lean`.) -/
private theorem source_comp' {h : Space → ℝ} (hh : IsC2Source h) : IsC2Source (h ∘ O) := by
  refine ⟨hh.1.comp O.contDiff, 9 * c2Amplitude h 0, fun k hk i z => ?_⟩
  have h1 : |coordDeriv i (h ∘ O) z| ≤ ‖iteratedFDeriv ℝ k (h ∘ O) z‖ := by
    simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k (h ∘ O) z).le_opNorm fun t => EuclideanSpace.single (i t) 1
  refine h1.trans ?_
  rw [O.norm_iteratedFDeriv_comp_right]
  refine (BackPath.jet_le_c2Amplitude hh 0 hk (O z)).trans_eq ?_
  rw [sub_zero, O.norm_map, mul_assoc]

private theorem multilinear_rotate {l : ℕ} {T : SourceForm l} (hT : IsMultilinearForm T) : IsMultilinearForm (rotateForm O T) := by
  intro h hh q hq i u v a b hu hu' hv hv'
  have hw (w : Space → ℝ) : (fun j => Function.update q i w j ∘ O) = Function.update (fun j => q j ∘ O) i (w ∘ O) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hc {w : Space → ℝ} (hw : HasCompactSupport w) : HasCompactSupport (w ∘ O) := hw.comp_homeomorph O.toHomeomorph
  simp only [rotateForm, hw]
  exact hT _ (source_comp' O hh) _ (fun j => ⟨(hq j).1.comp O.contDiff, hc (hq j).2⟩) i (u ∘ O) (v ∘ O) a b (hu.comp O.contDiff) (hc hu') (hv.comp O.contDiff) (hc hv')

private theorem multilinear_sub {l : ℕ} {T T' : SourceForm l} (hT : IsMultilinearForm T) (hT' : IsMultilinearForm T') : IsMultilinearForm (T - T') := by
  intro h hh q hq i u v a b hu hu' hv hv'
  simp only [Pi.sub_apply, hT h hh q hq i u v a b hu hu' hv hv', hT' h hh q hq i u v a b hu hu' hv hv']
  ring

/-- A form of order one at a linear combination. -/
private theorem form_sum {T : SourceForm 1} (hT : IsMultilinearForm T) {h : Space → ℝ} (hh : IsC2Source h) {ι : Type} (s : Finset ι) (c : ι → ℝ) {u : ι → Space → ℝ}
    (hu : ∀ j, ContDiff ℝ 2 (u j) ∧ HasCompactSupport (u j)) : T h ![∑ j ∈ s, c j • u j] = ∑ j ∈ s, c j * T h ![u j] := by
  classical
  have key {v w : Space → ℝ} (hv : ContDiff ℝ 2 v ∧ HasCompactSupport v) (hw : ContDiff ℝ 2 w ∧ HasCompactSupport w) (a b : ℝ) :
      T h ![a • v + b • w] = a * T h ![v] + b * T h ![w] := by
    have h1 := hT h hh ![v] (fun i => by fin_cases i; exact hv) 0 v w a b hv.1 hv.2 hw.1 hw.2
    have e (r : Space → ℝ) : Function.update ![v] (0 : Fin 1) r = ![r] := by
      funext i
      fin_cases i
      simp
    simpa only [e] using h1
  have hsum (s : Finset ι) : ContDiff ℝ 2 (∑ j ∈ s, c j • u j) ∧ HasCompactSupport (∑ j ∈ s, c j • u j) := by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨contDiff_const, HasCompactSupport.zero⟩
    | insert j s hj ih =>
      rw [sum_insert hj]
      exact ⟨((hu j).1.const_smul (c j)).add ih.1, ((hu j).2.smul_left (f := fun _ => c j)).add ih.2⟩
  induction s using Finset.induction_on with
  | empty =>
    have h0 := key (v := 0) (w := 0) ⟨contDiff_const, HasCompactSupport.zero⟩ ⟨contDiff_const, HasCompactSupport.zero⟩ 0 0
    simpa using h0
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, ← ih]
    have h1 := key (hu j) (hsum s) (c j) 1
    simpa only [one_smul, one_mul] using h1

/-! ### The bound along a ray -/

private theorem amplitude_le {h : Space → ℝ} {A : ℝ} (hA : 0 ≤ A) (hh : ∀ z, HasJet A h z) (a : Space) : c2Amplitude h a ≤ A := by
  refine Real.iSup_le (fun p => Real.iSup_le (fun z => ?_) hA) hA
  have h1 : |coordDeriv p.2 h z| ≤ ‖iteratedFDeriv ℝ (p.1 : ℕ) h z‖ := by
    simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ (p.1 : ℕ) h z).le_opNorm fun t => EuclideanSpace.single (p.2 t) 1
  rw [div_le_iff₀ (by positivity)]
  exact (h1.trans (hh z _ (by omega))).trans (le_mul_of_one_le_right hA (le_add_of_nonneg_right (norm_nonneg _)))

/-- `|dW_R(tq)[q] - dW_R(tq∘O)[q∘O]| ≤ D dist_R` along the ray `tq`, `0 ≤ t ≤ 1`. The number `D` depends on `q` only. -/
theorem exists_ray_bound {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (hc : HasCompactSupport q) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R η : ℝ) (O : Space ≃ₗᵢ[ℝ] Space), ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ → 0 ≤ η →
      lawDistance ε O g lam R g lam R ≤ ENNReal.ofReal η → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |runningWDeriv ε g lam R (t • q) ![q] - runningWDeriv ε g lam R (t • (q ∘ O)) ![q ∘ O]| ≤ D * η := by
  obtain ⟨C, hC, hpoint⟩ := formPointBound 1 le_rfl
  obtain ⟨A, hA, hjet⟩ := exists_jet_bound hq hc
  obtain ⟨ι, s, c, a, u, hu, e⟩ := exists_unitTests hq hc
  refine ⟨(∑ j ∈ s, |c j|) * (C * (1 + A) ^ (40 * 1)), by positivity, fun ε g lam R η O hε hgb hR hχ hη hd t ht => ?_⟩
  have hjets := (logZIsLocalJet ε hε g lam R hgb (one_pos.trans_le hR) hχ).2.1
  set J := jetForm ε R (logZJet ε g lam R) 1 with hJ
  have hJm : IsMultilinearForm J := multilinear_jet hjets le_rfl hR
  have hTm := multilinear_sub hJm (multilinear_rotate O hJm)
  have hnorm : formNorm (J - rotateForm O J) ≤ ENNReal.ofReal η := by
    refine le_trans ?_ hd
    rw [lawDistance]
    refine le_trans ?_ (le_add_right (le_add_right le_rfl))
    refine le_trans ?_ (self_le_add_left _ _)
    exact single_le_sum (f := fun l => formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm O (jetForm ε R (logZJet ε g lam R) l))) (fun _ _ => zero_le)
      (by decide : 1 ∈ Finset.Icc 1 4)
  have htq (z : Space) : HasJet A (t • q) z := fun k hk => by
    rw [iteratedFDeriv_const_smul_apply ((hq.of_le (by exact_mod_cast hk)).contDiffAt), norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hjet z k hk)
  have hsrc : IsC2Source (t • q) := by
    refine ⟨hq.const_smul t, A, fun k hk i z => ?_⟩
    have h1 : |coordDeriv i (t • q) z| ≤ ‖iteratedFDeriv ℝ k (t • q) z‖ := by
      simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ k (t • q) z).le_opNorm fun t => EuclideanSpace.single (i t) 1
    exact (h1.trans (htq z k hk)).trans (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (norm_nonneg _)))
  have hterm (j : ι) : |(J - rotateForm O J) (t • q) ![u j]| ≤ C * (1 + A) ^ (40 * 1) * η := by
    have h1 := hpoint _ hTm (t • q) (fun _ => a j) ![u j] hsrc fun i => by fin_cases i; exact hu j
    have h2 : C / (1 + configDiam fun _ : Fin 1 => a j) ^ 400 * (1 + ⨆ _ : Fin 1, c2Amplitude (t • q) (a j)) ^ (40 * 1) ≤ C * (1 + A) ^ (40 * 1) := by
      have h3 : 1 ≤ (1 + configDiam fun _ : Fin 1 => a j) ^ 400 := one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg)
      rw [ciSup_const]
      have h4 : 0 ≤ c2Amplitude (t • q) (a j) := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
      gcongr
      · exact div_le_self hC.le h3
      · exact amplitude_le hA.le htq (a j)
    have h5 := h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) hnorm)
    rw [← ENNReal.ofReal_mul (by positivity)] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have hval : runningWDeriv ε g lam R (t • q) ![q] - runningWDeriv ε g lam R (t • (q ∘ O)) ![q ∘ O] = (J - rotateForm O J) (t • q) ![q] := by
    have h1 : (fun i => (![q] : Fin 1 → Space → ℝ) i ∘ O) = ![q ∘ O] := by
      funext i
      fin_cases i
      rfl
    simp only [Pi.sub_apply, rotateForm, h1]
    rfl
  have hsum : (J - rotateForm O J) (t • q) ![q] = ∑ j ∈ s, c j * (J - rotateForm O J) (t • q) ![u j] := by
    conv_lhs => rw [show (![q] : Fin 1 → Space → ℝ) = ![∑ j ∈ s, c j • u j] from by rw [← e]]
    exact form_sum hTm hsrc s c fun j => ⟨(hu j).contDiff, unitTest_compact (hu j)⟩
  rw [hval, hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)

end Phi44Eps.Proofs.FixedData
