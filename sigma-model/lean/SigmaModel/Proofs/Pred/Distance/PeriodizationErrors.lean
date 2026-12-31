module

public import SigmaModel.Proofs.Pred.Distance.PeriodImages
public import SigmaModel.Proofs.Pred.Distance.FibreTrace

/-! CutPeriodizationErrors, P2:L3276–3281. -/

public section

namespace SigmaModel.Pred.Distance

open Compact

private theorem row_abs {a B : ℝ} (ha : 0 < a)
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y, |K x y| ≤ B * Real.exp (-a * stepNorm (x-y))) (x : Lattice) :
    Summable (fun y => |K x y|) ∧
      ∑' y, |K x y| ≤ B * ∑' w : Lattice, Real.exp (-a * stepNorm w) := by
  obtain ⟨hs, he⟩ := exp_steps_translate ha x
  have hs' := (hs.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) (hK x)
  refine ⟨hs', (hs'.tsum_le_tsum (hK x) (hs.mul_left B)).trans_eq ?_⟩
  rw [tsum_mul_left, he]

private theorem trace_integrable {a B : ℝ} (ha : 0 < a)
    (W G : Lattice → Lattice → ℝ)
    (hW : ∀ x y, |W x y| ≤ B * Real.exp (-a * stepNorm (x-y)))
    (hG : ∀ x y, |G x y| ≤ B) (x : Lattice) :
    Summable (fun z => W x z * G x z) := by
  have h := ((row_abs ha W hW x).1.mul_right B).of_nonneg_of_le
    (fun z => abs_nonneg (W x z * G x z)) (fun z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hG x z) (abs_nonneg _))
  exact h.of_abs

private theorem trace_rewrite {g : Grid} (W G : Lattice → Lattice → ℝ)
    (hpW : PlanePeriodic g W) (hpG : PlanePeriodic g G) (x : Lattice)
    (hW : Summable (fun z => |W x z|)) (hG : Summable (fun z => |G x z|)) :
    let T := Periods.square g.fine g.fine
    let y := T.proj x
    Summable (fun z => W x z * planeFold g.fine G y (T.proj z)) ∧
      (∑ z, planeFold g.fine W y z * planeFold g.fine G y z) =
        ∑' z, W x z * planeFold g.fine G y (T.proj z) := by
  dsimp only
  simp_rw [planeFold_at W hpW, planeFold_at G hpG]
  exact fibre_trace (Periods.square g.fine g.fine).proj (W x) (G x) hW hG

private theorem small_displacement {R : ℕ} (x z : Lattice)
    (h : (stepNorm (x-z) : ℝ) ≤ (R : ℝ) / 2) :
    ∀ j, 2 * |x j - z j| ≤ (R : ℤ) := by
  have hh : 2 * (stepNorm (x-z) : ℤ) ≤ R := by
    exact_mod_cast (show 2 * (stepNorm (x-z) : ℝ) ≤ R by linarith)
  intro j
  simp only [stepNorm, Nat.cast_add, Int.natCast_natAbs, Pi.sub_apply] at hh
  have h0 := abs_nonneg (x 0-z 0)
  have h1 := abs_nonneg (x 1-z 1)
  fin_cases j
  · change 2 * |x 0-z 0| ≤ (R : ℤ)
    omega
  · change 2 * |x 1-z 1| ≤ (R : ℤ)
    omega

end SigmaModel.Pred.Distance

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Distance

theorem CutPeriodizationErrors.proof : CutPeriodizationErrors.Stmt := by
  intro a ha
  refine ⟨a / 4, by positivity, ?_⟩
  intro L hL B hB
  have hLp : (0 : ℝ) < L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let t := a / L
  have ht : 0 < t := by positivity
  obtain ⟨D, hD, him⟩ := CutPeriodImages.proof t ht
  let S := ∑' v : Lattice, Real.exp (-t * stepNorm v)
  let M := ∑' v : Lattice, Real.exp (-(a/2) * stepNorm v)
  have hS : 0 ≤ S := tsum_nonneg fun _ => Real.exp_nonneg _
  have hM : 0 ≤ M := tsum_nonneg fun _ => Real.exp_nonneg _
  let E := B^2 * (D + S + 1)
  refine ⟨D * B + E * M, by positivity, ?_⟩
  intro g hg hgL W G hpW hpG hW hG x
  dsimp only
  let T := Periods.square g.fine g.fine
  let y := T.proj x
  have hR : 3 ≤ g.fine := by
    have := hg.1
    have := hg.2.1
    have := hg.2.2.1
    nlinarith
  have hG' (u v : Lattice) : |G u v| ≤ B * Real.exp (-t * stepNorm (u-v)) := by
    rw [show -t * (stepNorm (u-v) : ℝ) = -a * stepNorm (u-v) / L by
      unfold t; ring]
    exact hG u v
  have hGsup (u v : Lattice) : |G u v| ≤ B :=
    (hG' u v).trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (Nat.cast_nonneg _))))
  have hw := row_abs ha W hW x
  have hg' := row_abs ht G hG' x
  have hprod := trace_integrable ha W G hW hGsup x
  have htr := trace_rewrite W G hpW hpG x hw.1 hg'.1
  let e := Real.exp (-(a / 4) * g.fine / L)
  have hexp : Real.exp (-t * g.fine / 2) ≤ e := by
    apply Real.exp_le_exp.mpr
    dsimp [e, t]
    rw [show -(a / (L : ℝ)) * g.fine / 2 = (-a * g.fine / 2) / L by ring]
    apply (div_le_div_iff_of_pos_right hLp).mpr
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) g.fine)]
  have hdiag := him g.fine hR B G hB.le hG' hpG x x (by simp)
  refine ⟨hdiag.trans ?_, hprod, ?_⟩
  · change D * B * Real.exp (-t * g.fine / 2) ≤ (D * B + E * M) * e
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ E * M by positivity))
        (Real.exp_nonneg _))
  rw [htr.2, ← htr.1.tsum_sub hprod]
  simp_rw [← mul_sub]
  let f (z : Lattice) := W x z * (planeFold g.fine G y (T.proj z) - G x z)
  have hfold (z : Lattice) : |planeFold g.fine G y (T.proj z)| ≤ B * S := by
    rw [planeFold_at G hpG]
    exact (fibre_abs_bound T.proj (G x) hg'.1 _).trans hg'.2
  have hf (z : Lattice) : |f z| ≤ E * e * Real.exp (-(a/2) * stepNorm (x-z)) := by
    rw [show f z = W x z * (planeFold g.fine G y (T.proj z) - G x z) by rfl, abs_mul]
    by_cases hn : (stepNorm (x-z) : ℝ) ≤ (g.fine : ℝ) / 2
    · have h := him g.fine hR B G hB.le hG' hpG x z (small_displacement x z hn)
      have hsmall := h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      refine (mul_le_mul (hW x z) hsmall (abs_nonneg _) (by positivity)).trans ?_
      have hdec : Real.exp (-a * stepNorm (x-z)) ≤
          Real.exp (-(a/2) * stepNorm (x-z)) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (stepNorm (x-z))])
      calc
        _ ≤ (B * Real.exp (-(a/2) * stepNorm (x-z))) * (D * B * e) := by gcongr
        _ = B^2 * D * e * Real.exp (-(a/2) * stepNorm (x-z)) := by ring
        _ ≤ _ := by unfold E; gcongr; linarith
    · have hfar : |planeFold g.fine G y (T.proj z) - G x z| ≤ B * (S + 1) := by
        calc
          _ ≤ |planeFold g.fine G y (T.proj z)| + |G x z| := abs_sub _ _
          _ ≤ B * S + B := add_le_add (hfold z) (hGsup x z)
          _ = _ := by ring
      have hdec : Real.exp (-a * stepNorm (x-z)) ≤
          e * Real.exp (-(a/2) * stepNorm (x-z)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hh : (g.fine : ℝ) / L ≤ g.fine :=
          div_le_self (by positivity) hL1
        have hdecay : (a/4) * g.fine / L ≤ (a/2) * stepNorm (x-z) := by
          calc
            _ = (a/4) * (g.fine / (L : ℝ)) := by ring
            _ ≤ (a/4) * g.fine := mul_le_mul_of_nonneg_left hh (by positivity)
            _ ≤ _ := by
              have h := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hn)) ha.le
              linarith
        rw [show -(a/4) * g.fine / L = -((a/4) * g.fine / L) by ring]
        linarith
      refine (mul_le_mul (hW x z) hfar (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ (B * (e * Real.exp (-(a/2) * stepNorm (x-z)))) * (B * (S + 1)) := by gcongr
        _ = B^2 * (S+1) * e * Real.exp (-(a/2) * stepNorm (x-z)) := by ring
        _ ≤ _ := by unfold E; gcongr; linarith
  obtain ⟨hs, hsum⟩ := exp_steps_translate (show 0 < a/2 by positivity) x
  have hs' := (hs.mul_left (E * e)).of_nonneg_of_le (fun _ => abs_nonneg _) hf
  change |∑' z, f z| ≤ _
  calc
    _ ≤ ∑' z, |f z| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f)
        (by simpa only [Real.norm_eq_abs] using hs')
    _ ≤ ∑' z, E * e * Real.exp (-(a/2) * stepNorm (x-z)) :=
      hs'.tsum_le_tsum hf (hs.mul_left _)
    _ = E * M * e := by rw [tsum_mul_left, hsum]; unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (show 0 ≤ D * B by positivity))
      (Real.exp_nonneg _)

end SigmaModel
