module

public import YMFlow.M2.Proofs.Polynomials.S2Step
public import YMFlow.M2.Proofs.Polynomials.S2Small
public import YMFlow.M2.Proofs.Polynomials.Domain
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: the expansion (`PartPoly`)

For a local polynomial `f` (x.normequiv: kernels `P` of locality norm at most one at `b𝒴`) and `V ∈ 𝒰`:
`Φ = ⟨f⟩ - Σ_{j≤n} s^j⟨f⟩_j + cov[f, 𝓡] = Φ_n(f) - ⟨𝓜_𝓡 f⟩ + E[𝓜_𝓡 f]` (the vertices `Y_j` are the polynomials of the
vertices on the fields which vanish on `𝒯`, almost surely the Gaussian arguments; x.gaussequation, (e.covformula)).
* `β ≥ A₀(n, p, ε)`: Step 2 (`step2`), with the bound of the covariance (`partCov`);
* `C₀ ≤ β < A₀`: `|Φ| ≤ K` with `K` uniform in the data (`S2Small`), and `K ≤ K A₀^v β^{-v+ε}`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **l.polynomials, the expansion** (`PartPoly`). -/
theorem partPoly (hHS : M2.HSEquation.Stmt N ε K) (hGE : M2.GaussEquation.Stmt N ε K)
    (hGA : M2.GaussAverage.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K) (hJ : M2.JensenP.Stmt N ε K)
    (hPB : M2.PolyBridge.Stmt N) (hNE : M2.NormEquiv.Stmt N) (hV : M2.Vertices.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) : M2.Polynomials.PartPoly N ε K := by
  intro c Cj q u CW CR H c₁ hc₁ χ₀ hχ D hD ν hν d
  by_cases hc : 0 < c
  swap
  · exact ⟨0, fun _ _ _ _ _ => ⟨0, fun W _ F m hm1 _ _ _ _ _ _ _ => absurd (W F m hm1.prev 0).c_pos hc⟩⟩
  by_cases hu : 1 / 2 ≤ u
  swap
  · exact ⟨0, fun _ _ _ _ _ => ⟨0, fun _ hW _ _ _ _ _ _ _ _ _ _ => absurd hW.1 hu⟩⟩
  have hD0 : 0 ≤ D := by linarith
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨Ccv, hcv⟩ := partCov hGE hPB hNE hGA hR hFl c Cj q u CW CR c₁ hc₁ χ₀ hχ D hD ν hν d
  refine ⟨max Ccv (Real.exp 2), fun n p hp ε₁ hε₁ => ?_⟩
  obtain ⟨Cc, hCc⟩ := hcv ε₁ hε₁
  obtain ⟨Cc1, hCc1⟩ := hcv 1 one_pos
  obtain ⟨A₀, C2, h2⟩ := step2 hHS hGE hGA hR hJ hPB hV hFl hc Cj q hu CW CR H hc₁ hχ hD d hν n hp hε₁ Cc
  obtain ⟨Kf, hKf0, hKf⟩ := formalAvg_crude hPB hV hFl hGE hc Cj q u CW CR H d hν n
  set A := max A₀ (Real.exp 2) with hA_def
  set v := min (u + 1 / 2) (((n : ℝ) + 1) / 2) with hv_def
  have hv0 : 0 ≤ v := le_min (by linarith) (by positivity)
  have hA1 : 1 ≤ A := (Real.one_le_exp (by norm_num)).trans (le_max_right _ _)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  set ρA := max 1 (2 * Real.log A ^ (2 * D + 7)) with hρA_def
  have hρA1 : 1 ≤ ρA := le_max_left _ _
  set Ksm := ρA ^ d + (n + 1) * (Kf * ρA ^ (d + n)) + max Cc1 0 * A with hKsm_def
  have hKsm0 : 0 ≤ Ksm := by positivity
  refine ⟨max C2 (Ksm * A ^ v), ?_⟩
  intro W hW F m hm1 S 𝒴 f hβ hadm hdeg hloc Γ J Y R Φ
  obtain ⟨d1, d2, d3, d4⟩ := partPoly_domain hGE hPB hNE hV hR H hc₁ hχ hW F m hm1 S 𝒴 ν d f hdeg hloc n
  refine ⟨d1, d2, d3, d4, ?_⟩
  -- the data
  have hβe : Real.exp 2 ≤ F.βs m := (le_max_right _ _).trans hβ
  have hβC : Ccv ≤ F.βs m := (le_max_left _ _).trans hβ
  have hβ0 : 0 < F.βs m := (Real.exp_pos 2).trans_le hβe
  have hβ1 : 1 ≤ F.βs m := (Real.one_le_exp (by norm_num)).trans hβe
  have hL2 : 2 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  obtain ⟨P, hPd, hPn, hP⟩ :=
    (hNE.2.2.2 K.b (F.side (m + 1)) (F.side m) (F.side_succ hm1) 𝒴 ν d).1 f hdeg hloc
  have hfP : localEval f = M2.PolyBridge.polyFn P d := funext fun A => funext fun B => (hP A B).symm
  set Yset := 𝒴.image (coarsePosT K.b (F.side m)) with hYset
  have hPn1 : polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact hPn
  have hfa : ∀ j B, formalAvgT Γ J Y (localEval f) j B = formalAvgT Γ J
      (fun i => M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
      (M2.PolyBridge.polyFn P d) j B := by
    intro j B
    rw [hfP]
    refine formalAvgT_congr _ _ _ B ?_ j
    filter_upwards [ae_arg_tree F m hS B] with x hx i hi
    exact torusYj_eq_vtx hV H (W F m hm1.prev) (F.side_succ hm1) hi _ B hx
  set G := MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) with hG_def
  have hcovEq : ∀ B, gaussCovT Γ (fun Z => localEval f (applyJT J B + Z) B) (fun Z => R (applyJT J B + Z)) =
      gaussExpT (N := N) Γ (fun Z => G (applyJT J B + Z) B) := fun B => by
    rw [hfP]
    exact (hGE.2.2.1 c Cj (W F m hm1.prev 0) CW hW0 F m hm1 (M2.PolyBridge.polyFn P d) (fun A _ => R A)
      (continuous_polyFn P d).measurable (interpHyp_polyFn F m P d)
      ((continuous_remainderR hR F m hm1.prev (W F m hm1.prev)).comp continuous_fst).measurable
      (interpHyp_remainderR hR F m hm1.prev (W F m hm1.prev)) B).2.2
  have hbase : ∀ x : ℝ, 0 ≤ F.βs m ^ x := fun x => Real.rpow_nonneg hβ0.le x
  by_cases hbig : A ≤ F.βs m
  · -- large `β`: Step 2
    have hβA₀ : A₀ ≤ F.βs m := (le_max_left _ _).trans hbig
    have hYne : Yset.Nonempty := hadm.1.image _
    have hY3 : Yset.card ≤ 3 := Finset.card_image_le.trans hadm.2.1
    have hYo : ∀ y ∈ Yset, (pdist y (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4 := by
      intro y hy
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
      have h1 := pdist_coarsePosT_le (F.side_succ hm1) y0 S.o
      have h2 := (hadm.2.2 y0 hy0).2
      have h1' : (pdist (coarsePosT K.b (F.side m) y0) (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤
          K.b * (pdist y0 S.o : ℝ) := by exact_mod_cast h1
      exact h1'.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hcov : ∀ V ∈ S.𝒰, |gaussExpT (N := N) Γ (fun Z => G (applyJT J (S.Bfld V) + Z) (S.Bfld V))| ≤
        Cc * F.βs m ^ (-u + ε₁) := fun V hV => by
      rw [← hcovEq]
      exact (hCc W hW F m hm1 S 𝒴 f hβC hadm hdeg hloc V hV).2
    have hΦ : ∀ V ∈ S.𝒰, Φ V = halfPhi H W S P d n V - S.avg G V +
        gaussExpT (N := N) Γ (fun Z => G (applyJT J (S.Bfld V) + Z) (S.Bfld V)) := fun V _ => by
      simp only [Φ, halfPhi, hfa, hcovEq]
      rw [hfP]
      ring
    rw [Lib.OneStep.normPU_congr S.𝒰_meas hΦ]
    refine (h2 W hW F m hm1 S Yset hβA₀ hYne hY3 hYo P hPd hPn1 hcov).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase _)
  · -- small `β`: the crude bound
    rw [not_le] at hbig
    have hLA : Real.log (F.βs m) ≤ Real.log A := Real.log_le_log hβ0 hbig.le
    have hρ : 2 * Real.log (F.βs m) ^ (2 * D + 7) ≤ ρA :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0 hLA (by linarith)) (by norm_num)).trans
        (le_max_right _ _)
    have hLD : Real.log (F.βs m) ^ D ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
      have h1 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs m) ^ (2 * D + 7) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg hL0 _
      linarith
    have hBρ : ∀ V f', ‖S.Bfld V f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := fun V f' =>
      (YMFlow.Lib.OneStep.Bfld_le S hL0 V f').trans hLD
    have hPsum : ∑ a ∈ Finset.range (d + 1), ∑ s, |P a s| ≤ 1 :=
      (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
        ((ofReal_sum_abs_le_polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset hν.le P d).trans hPn1)
    have hmρ : max 1 (2 * Real.log (F.βs m) ^ (2 * D + 7)) ≤ ρA := max_le hρA1 hρ
    have hpt : ∀ V ∈ S.𝒰, |Φ V| ≤ Ksm := by
      intro V hV
      have hav : |S.avg (localEval f) V| ≤ ρA ^ d := by
        rw [hfP]
        refine abs_avg_le hc₁ hχ S (by linarith) V (by positivity) fun A' _ hA' => ?_
        refine (abs_polyFn_le P d hA' (hBρ V)).trans ?_
        calc (∑ a ∈ Finset.range (d + 1), ∑ s, |P a s|) * max 1 (2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ d
            ≤ 1 * ρA ^ d := mul_le_mul hPsum (pow_le_pow_left₀ (by positivity) hmρ d) (by positivity)
              zero_le_one
          _ = ρA ^ d := one_mul _
      have hsum : |∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V)| ≤
          (n + 1) * (Kf * ρA ^ (d + n)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range (n + 1),
            |S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V)| ≤ Kf * ρA ^ (d + n) := by
          intro j hj
          rw [abs_mul, hfa, s_pow S hβ0 j, abs_of_nonneg (hbase _)]
          have hs1 : F.βs m ^ (-((j : ℝ) / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
          have hf := hKf W hW F m hm1 Yset P hPd hPn1 (S.Bfld V) (hBρ V) j
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
          calc F.βs m ^ (-((j : ℝ) / 2)) * |formalAvgT Γ J
                (fun i => M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
                (M2.PolyBridge.polyFn P d) j (S.Bfld V)|
              ≤ 1 * (Kf * max 1 (2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ (d + n)) :=
                mul_le_mul hs1 hf (abs_nonneg _) zero_le_one
            _ ≤ Kf * ρA ^ (d + n) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmρ _) hKf0
        refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      have hcv1 : |gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
          (fun Z => R (applyJT J (S.Bfld V) + Z))| ≤ max Cc1 0 * A := by
        refine (hCc1 W hW F m hm1 S 𝒴 f hβC hadm hdeg hloc V hV).2.trans ?_
        calc Cc1 * F.βs m ^ (-u + 1) ≤ max Cc1 0 * F.βs m ^ (1 : ℝ) :=
              mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)) (hbase _)
                (le_max_right _ _)
          _ ≤ max Cc1 0 * A := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hbig.le (le_max_right _ _)
      have e : Φ V = S.avg (localEval f) V -
          ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V) +
          gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
            (fun Z => R (applyJT J (S.Bfld V) + Z)) := rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_sub _ _) hcv1).trans ?_
      rw [hKsm_def]
      linarith
    refine (normPU_le S hp hpt).trans (ENNReal.ofReal_le_ofReal ?_)
    have hAv : 1 ≤ A ^ v * F.βs m ^ (-v) := by
      rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hβ0 _)]
      exact Real.rpow_le_rpow hβ0.le hbig.le hv0
    have hve : F.βs m ^ (-v) ≤ F.βs m ^ (-v + ε₁) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    calc Ksm ≤ Ksm * (A ^ v * F.βs m ^ (-v)) := le_mul_of_one_le_right hKsm0 hAv
      _ ≤ Ksm * A ^ v * F.βs m ^ (-v + ε₁) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hve (mul_nonneg hKsm0 (Real.rpow_nonneg (by linarith) _))
      _ ≤ max C2 (Ksm * A ^ v) * F.βs m ^ (-v + ε₁) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hbase _)

end YMFlow.M2.Proofs.Polynomials
