module

public import YMFlow.M2.Proofs.GaussAverage.PartZ
public import YMFlow.M2.Proofs.GaussAverage.AvgCore2
public import YMFlow.M2.Proofs.GaussAverage.AvgSum
public import YMFlow.M2.Proofs.GaussAverage.AvgPre
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Gaussian.PJ2
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08

/-!
# l.gaussaverage, the order of `B ↦ E[𝓡(JB+Z)]` (09:21, 09:34)

The Gaussian field `Z` with covariance `Γ` exists (`Γ` is positive semidefinite by the variational identities
of Statement 4.9(i)). For `|B| ≤ (log β)^D`, `|JB| ≤ M_0 (log β)^D`; the derivatives of the terms at `JB + Z`
are integrable and the double sums converge absolutely (e.everyfield); the size of the averaged derivative
is at most `Σ_{e'} Π_r |J(e'_r,e_r)| E[|∂𝓡(JB+Z)(e')|]`, and the weighted sums over the coarse tuples are
at most `M_J^{j+1}` times the `L¹` row sums on `ℤ⁴`, which are of order `β^{-u+ε₁}` (`l1_final`, with the
variance `Γ(e,e) ≤ C_F`).
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem const_le {a x : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≤ 3) :
    ENNReal.ofReal a ^ n * ENNReal.ofReal x ≤ ENNReal.ofReal (max 1 a ^ 3 * x) := by
  rcases le_total x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, mul_zero]; exact zero_le
  · rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hx)
    calc a ^ n ≤ max 1 a ^ n := pow_le_pow_left₀ ha (le_max_right _ _) n
      _ ≤ max 1 a ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hn

theorem var_scalar_le {Γ : Kern} {cF CF : ℝ} (hγ : ∀ e e', |Γ e e'| ≤ CF * Real.exp (-(cF * ldist e e')))
    (f : Link ℤ) (a : LieIdx N) : scalarCov Γ (f, a) (f, a) ≤ CF + 1 := by
  have h := hγ f f
  simp only [ldist, Lib.LatticeSym.pdist_self', Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  simp only [scalarCov, if_true]
  linarith [le_abs_self (Γ f f)]

/-- **The order of `B ↦ E[𝓡(JB+Z)]`.** -/
theorem partAvg (hR : Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    GaussAverage.PartAvg N ε K := by
  intro c Cj q u CW CR D hD ε₁ hε₁
  by_cases hc : 0 < c
  swap
  · exact ⟨0, fun W _ F m hm1 => absurd (W F m hm1.prev 0).c_pos hc⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := hR.2.2.2.2.2.2.1 q c Cj
  obtain ⟨cF, CF, hcF, hCF, hfl⟩ := fluct_consts hFl (CW := CW) hc Cj
  obtain ⟨k, hk⟩ := exists_threshold (MJ cF CF 0)
  refine ⟨max 1 (MJ cF CF D) ^ 3 * Cfin N c₀ C₀ u ε₁ D (CF + 1) (max (CR (D + k) (ε₁ / 2)) 0), ?_⟩
  intro W hW F m hm1
  obtain ⟨hV, hγ, hJ⟩ := hfl (W F m hm1.prev 0).toLocalTerms (hW.2.2.1 F m hm1.prev)
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; show 1 ≤ K.b; omega
  have hβ : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hu : 0 ≤ u := hW.2.2.2.1
  have hev' := hev F m hm1.prev (W F m hm1.prev)
  have hT := hR.1
  obtain ⟨X, hX⟩ := Lib.SUChart.exists_lieField (N := N) (Lib.SUChart.gamma_psd hV)
  refine ⟨⟨ℕ → ℝ, inferInstance, _, X, hX⟩, ?_⟩
  intro Ω₀ _ P Z hZ
  have hP := Lib.Gaussian.isProb_of_field hZ
  have hM0 : 0 ≤ MJ cF CF 0 := MJ_nonneg hcF hCF 0
  have hcol := J_col0 hcF hCF hJ
  have hrow := J_row0 hb hcF hCF hJ
  have hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (F.remTerm m hm1.prev q (W F m hm1.prev) i) B es Xs :=
    fun i _ hl es Xs => rem_meas hT q F m hm1.prev (W F m hm1.prev) i hl es Xs
  refine ⟨fun B hB => ?_, ?_⟩
  · obtain ⟨hs, -⟩ := act_bound hM0 hrow hB
    refine ⟨hs, fun i ω => (smoothSlices_mono (hev'.1 i) (by norm_num)).smoothSlicesAt _,
      fun j hj es Xs => ?_⟩
    have hj' : j < 3 := by simpa using hj
    refine ⟨fun i e' => d_integrable hC₀.le (by linarith) hev' hmeas hZ.1 _ hj' i e' Xs, ?_, ?_⟩
    · unfold remGaussTerm; exact avg_summable hev' hmeas hZ.1 _ hcol hj' es Xs
    · unfold RemGaussAbsSummable; exact avg_abs_summable hev' hmeas hZ.1 _ hcol hj' es Xs
  · have hl : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
    unfold normDOf
    refine iSup₂_le fun j hj => iSup₂_le fun B hB => iSup_le fun e₁ => ?_
    have hj' : j < 3 := by simpa using hj
    obtain ⟨-, hJB⟩ := act_bound hM0 hrow hB
    set J := (W F m hm1.prev 0).kernel.jmap K.params
    set C1 := Cfin N c₀ C₀ u ε₁ D (CF + 1) (max (CR (D + k) (ε₁ / 2)) 0)
    have hS : ∀ f₀ : Link ℤ, ∑' rest : Fin j → Link ℤ, wt D f₀ rest *
        ∫⁻ ω, coordDerivMax (fun Ys => ∑' i, dirDeriv (F.remTerm m hm1.prev q (W F m hm1.prev) i)
          (J.act B + Z ω) (Fin.cons f₀ rest : Fin (j + 1) → Link ℤ) Ys) ∂P ≤
        ENNReal.ofReal (C1 * F.βs m ^ (-u + ε₁)) := fun f₀ =>
      l1_final hc₀ hC₀.le hu hε₁ (by linarith) (by linarith) (le_max_right _ _) hβ hev'
        (rem_dep hT q F m hm1.prev (W F m hm1.prev)) (by omega) f₀ (by positivity)
        (by have := hk _ hβ D hD; linarith)
        (good_rem hW (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hε₁ F m hm1.prev hj' f₀)
        P (J.act B) hJB Z (tail_of_var hZ (by linarith) (var_scalar_le hγ))
    calc ∑' es : Fin j → Link ℤ,
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
            coordDerivMax (fun Xs => ∑' p : F.RemIdx m q × (Fin (j + 1) → Link ℤ),
              remGaussTerm F m hm1.prev (W F m hm1.prev) P Z J B
                (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs p.1 p.2)
        ≤ ∑' es : Fin j → Link ℤ, wt D e₁ es * ∑' e' : Fin (j + 1) → Link ℤ,
            (∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)|) *
              ∫⁻ ω, coordDerivMax (fun Ys => ∑' i, dirDeriv (F.remTerm m hm1.prev q (W F m hm1.prev) i)
                (J.act B + Z ω) e' Ys) ∂P := by
          refine ENNReal.tsum_le_tsum fun es => mul_le_mul_right (iSup_le fun as => ?_) _
          unfold remGaussTerm
          exact avg_enorm_le hC₀.le (by linarith) hev' hmeas hZ.1 _ hcol hj' _ as
      _ ≤ ENNReal.ofReal (MJ cF CF D) ^ (j + 1) * ENNReal.ofReal (C1 * F.βs m ^ (-u + ε₁)) :=
          J_tuple_sum hb hcF hCF (by linarith) hJ e₁ _ hS
      _ ≤ ENNReal.ofReal (max 1 (MJ cF CF D) ^ 3 * (C1 * F.βs m ^ (-u + ε₁))) :=
          const_le (MJ_nonneg hcF hCF D) (by omega)
      _ = _ := by rw [mul_assoc]

end YMFlow.M2.Proofs.GaussAverage
