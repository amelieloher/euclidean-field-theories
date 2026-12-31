module

public import YMFlow.M1.Proofs.Forms.Prime
public import YMFlow.M1.Proofs.Forms.Flow
public import YMFlow.M1.Statements.FlowBounds
import YMFlow.Lib.Misc.Misc09

/-!
# Forms: part (iii), by the stability of the sequence `K̃_0, …, K̃_m` (Statement 4.13)
-/

public section

noncomputable section

namespace YMFlow.M1.Forms

open YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem min_mul_le {l X E : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E) :
    min (l * X) E ≤ max l 1 * min X E := by
  have h0 : 0 ≤ min X E := le_min hX hE
  have h1 : min (l * X) E ≤ max l 1 * X :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
  have h2 : min (l * X) E ≤ max l 1 * E :=
    (min_le_right _ _).trans (le_mul_of_one_le_left hE (le_max_right _ _))
  rcases le_total X E with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ (m - 1 - i) ≤ (1 - q)⁻¹ := by
  rw [Finset.sum_range_reflect (fun j => q ^ j) m]
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _

/-- The accumulated error of a flow at a defined level `m` is `≤ C β_m^{-1/2+ε₁}`. -/
theorem accum_le (hW : _root_.YMFlow.Weak.Stmt N ε K) (hQ : _root_.YMFlow.Quadratic.Stmt)
    {η ν cf Cf C Ck0 ε₁ : ℝ} (hcf : 0 < cf) (hC : 0 < C) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 2)
    (hB : ∀ Kf : Kern, InClass η ν Kf → _root_.YMFlow.Fluctuation.Body K.params η ν cf Cf Kf)
    (hKt : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), _root_.YMFlow.Forms.ClassI η ν (F.Kt m hm))
    (hKc : ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (Ck0 * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)))
    (h3 : ∀ (F : Flow K) (m : ℕ), F.Def m → ∀ i < m, (KtF F (i + 1)).SymInv →
      ((KtF F i).prime K.params).SymInv →
      (∃ π : ℝ, (KtF F (i + 1)).HasMaxwell π ∧ ((KtF F i).prime K.params).HasMaxwell π) →
        _root_.YMFlow.Stability.epsI K.params (KtF F) i ≤
          ENNReal.ofReal C * (KtF F (i + 1) - (KtF F i).prime K.params).norm4)
    (F : Flow K) (m : ℕ) (hm : F.Def m) :
    _root_.YMFlow.Stability.accum K.params (KtF F) m ≤ ENNReal.ofReal
      ((1 - ((K.params.b : ℝ)⁻¹) ^ 2)⁻¹ * (C * max Ck0 0 * F.βs m ^ (-(1 / 2 : ℝ) + ε₁))) := by
  have hb : (1 : ℝ) < K.params.b := by
    have := K.three_le_b
    exact_mod_cast (by omega : 1 < K.b)
  have hq0 : 0 ≤ ((K.params.b : ℝ)⁻¹) ^ 2 := by positivity
  have hq1 : ((K.params.b : ℝ)⁻¹) ^ 2 < 1 := by
    have : (K.params.b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have h0 : 0 ≤ (K.params.b : ℝ)⁻¹ := by positivity
    nlinarith
  have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  set Y := C * max Ck0 0 * F.βs m ^ (-(1 / 2 : ℝ) + ε₁) with hY
  have hY0 : 0 ≤ Y := by positivity
  have heps : ∀ i < m, _root_.YMFlow.Stability.epsI K.params (KtF F) i ≤ ENNReal.ofReal Y := by
    intro i hi
    have hdi : F.Def i := def_mono F hm hi.le
    have hdi1 : F.Def (i + 1) := def_mono F hm hi
    have hKi := hKt F i hdi
    have hKi1 := hKt F (i + 1) hdi1
    obtain ⟨-, hsym', hmax'⟩ := prime_facts hQ K.params hcf hB hKi
    have e1 := h3 F m hm i hi (by rw [KtF_eq F hdi1]; exact hKi1.2.2.1)
      (by rw [KtF_eq F hdi]; exact hsym')
      ⟨1, by rw [KtF_eq F hdi1]; exact hKi1.2.2.2, by rw [KtF_eq F hdi]; exact hmax'⟩
    rw [KtF_eq F hdi1, KtF_eq F hdi] at e1
    refine e1.trans ?_
    have e2 := hKc F i hdi1
    have e3 : Ck0 * F.βs i ^ (-(1 / 2 : ℝ) + ε₁) ≤ max Ck0 0 * F.βs m ^ (-(1 / 2 : ℝ) + ε₁) := by
      have hβi : F.βs m ≤ F.βs i := βs_le hW F hm hi.le
      have hp : (-(1 / 2 : ℝ) + ε₁) ≤ 0 := by linarith
      have h1 : F.βs i ^ (-(1 / 2 : ℝ) + ε₁) ≤ F.βs m ^ (-(1 / 2 : ℝ) + ε₁) :=
        Real.rpow_le_rpow_of_nonpos hβ hβi hp
      have h2 : 0 ≤ F.βs i ^ (-(1 / 2 : ℝ) + ε₁) := Real.rpow_nonneg (by linarith) _
      exact mul_le_mul (le_max_left _ _) h1 h2 (le_max_right _ _)
    calc ENNReal.ofReal C * (F.Kt (i + 1) hdi1 - (F.Kt i hdi).prime K.params).norm4
        ≤ ENNReal.ofReal C * ENNReal.ofReal (max Ck0 0 * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) :=
          mul_le_mul_right (e2.trans (ENNReal.ofReal_le_ofReal e3)) _
      _ = ENNReal.ofReal Y := by rw [← ENNReal.ofReal_mul hC.le, hY]; congr 1; ring
  unfold _root_.YMFlow.Stability.accum
  set q : ℝ := ((K.params.b : ℝ)⁻¹) ^ 2 with hq
  calc ∑ i ∈ Finset.range m, ENNReal.ofReal (((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) *
        _root_.YMFlow.Stability.epsI K.params (KtF F) i
      ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (q ^ (m - 1 - i)) * ENNReal.ofReal Y := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul' (le_of_eq ?_) (heps i (Finset.mem_range.1 hi))
        rw [hq, ← pow_mul]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, q ^ (m - 1 - i) * Y) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (ENNReal.ofReal_mul (pow_nonneg hq0 _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geom_le hq0 hq1 m) hY0

/-- Part (iii) of Statement 7.1, with `c₀` the rate of Statement 4.13 and one constant for every
`ε₁ > 0`. -/
theorem part_iii (hW : _root_.YMFlow.Weak.Stmt N ε K) (hQ : _root_.YMFlow.Quadratic.Stmt)
    (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hSt : _root_.YMFlow.Stability.Stmt N ε K)
    (hKc : _root_.YMFlow.Kcompare.Stmt N ε K) {η ν : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν : 0 < ν)
    (hKt : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), _root_.YMFlow.Forms.ClassI η ν (F.Kt m hm)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e e' : Link ℤ),
        |(F.Kt m hm - Kseq K.params m) e e'| ≤
          C * min (F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) (Real.exp (-(c₀ * ldist e e'))) := by
  obtain ⟨cf, Cf, hcf, hB⟩ := hFl η ν hη hη1 hν
  obtain ⟨c₀, C, hc₀, hC, hbody⟩ := hSt η ν hη hη1 hν
  refine ⟨c₀, hc₀, fun ε₁ hε₁ hε₁4 => ?_⟩
  obtain ⟨Ck0, hKc'⟩ := hKc ε₁ hε₁
  have hS : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      _root_.YMFlow.Stability.Body K.params c₀ C m (KtF F) := fun F m hm =>
    hbody m (KtF F) (KtF_zero F) fun i h1 hi => by
      rw [KtF_eq F (def_mono F hm hi)]
      exact (hKt F i _).1
  have h3 : ∀ (F : Flow K) (m : ℕ), F.Def m → ∀ i < m, (KtF F (i + 1)).SymInv →
      ((KtF F i).prime K.params).SymInv →
      (∃ π : ℝ, (KtF F (i + 1)).HasMaxwell π ∧ ((KtF F i).prime K.params).HasMaxwell π) →
        _root_.YMFlow.Stability.epsI K.params (KtF F) i ≤
          ENNReal.ofReal C * (KtF F (i + 1) - (KtF F i).prime K.params).norm4 :=
    fun F m hm i hi => (hS F m hm).2.2 i hi
  have hb : (1 : ℝ) < K.params.b := by
    have := K.three_le_b
    exact_mod_cast (by omega : 1 < K.b)
  have hq1 : 0 ≤ (1 - ((K.params.b : ℝ)⁻¹) ^ 2)⁻¹ := by
    have : (K.params.b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have h0 : 0 ≤ (K.params.b : ℝ)⁻¹ := by positivity
    have : ((K.params.b : ℝ)⁻¹) ^ 2 < 1 := by nlinarith
    exact inv_nonneg.2 (by linarith)
  set G := (1 - ((K.params.b : ℝ)⁻¹) ^ 2)⁻¹ with hG
  set lam := G * C * max Ck0 0 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  refine ⟨C * max lam 1, by positivity, fun F m hm e e' => ?_⟩
  have hacc := accum_le hW hQ hcf hC hε₁ (by linarith) hB hKt hKc' h3 F m hm
  have h2 := (hS F m hm).2.1 m le_rfl e e'
  rw [KtF_eq F hm] at h2
  have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  set X := F.βs m ^ (-(1 / 2 : ℝ) + ε₁) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hβ.le _
  set E := Real.exp (-(c₀ * ldist e e')) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hmin : min (_root_.YMFlow.Stability.accum K.params (KtF F) m) (ENNReal.ofReal E) ≤
      ENNReal.ofReal (min (lam * X) E) := by
    rcases le_total (lam * X) E with h | h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans (hacc.trans (le_of_eq ?_))
      congr 1
      rw [hlam]; ring
    · rw [min_eq_right h]
      exact min_le_right _ _
  have h4 : ENNReal.ofReal |(F.Kt m hm - Kseq K.params m) e e'| ≤
      ENNReal.ofReal (C * min (lam * X) E) := by
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hmin _
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity [hlam0, hX0, hE0])).1 h4
  calc |(F.Kt m hm - Kseq K.params m) e e'| ≤ C * min (lam * X) E := h5
    _ ≤ C * (max lam 1 * min X E) := mul_le_mul_of_nonneg_left (min_mul_le hX0 hE0) hC.le
    _ = C * max lam 1 * min X E := by ring

end YMFlow.M1.Forms
