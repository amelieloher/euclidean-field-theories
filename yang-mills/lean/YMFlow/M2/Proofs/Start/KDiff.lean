module

public import YMFlow.M2.Proofs.Start.KClass
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.OneStep.XM1

/-!
# l.start, Step 2: (e.kdifference) from (e.ktilde) and M1 Stability

If `‖K̃_{i+1} - (K̃_i)'‖_(4) ≤ C_k β_i^{-1/2+δ/2}` whenever `U_{i+1}` is defined (e.ktilde), then M1 Stability
(4.13), applied to `K̃_0 = K_0, …, K̃_m` (in the class by `kclass`), gives
`|K̃_m - K_m|(e,e') ≤ C min(β_m^{-1/2+δ/2}, e^{-c|e-e'|})` (the sum in 4.13 is geometric and `β_i ≥ β_m`),
and with `min(A, x) ≤ A^θ x^{1-θ}`, `θ = (1-2δ)/(1-δ)`, the weighted row sums are at most `C β_m^{-1/2+δ}`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The forms `K̃_0, …, K̃_m`, continued by `K_0`. -/
def ktSeq (F : Flow K) (m : ℕ) (hm : F.Def m) : ℕ → Kern := fun i =>
  if h : i ≤ m then F.Kt i (def_of_le F h hm) else curlKern

theorem ktSeq_of_le (F : Flow K) {m : ℕ} (hm : F.Def m) {i : ℕ} (h : i ≤ m) :
    ktSeq F m hm i = F.Kt i (def_of_le F h hm) := dif_pos h

/-- `min(A, x) ≤ A^θ x^{1-θ}`. -/
theorem min_le_interp {A x θ : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min A x ≤ A ^ θ * x ^ (1 - θ) := by
  have hs : θ + (1 - θ) ≠ 0 := by norm_num
  rcases le_total A x with h | h
  · rw [min_eq_left h]
    calc A = A ^ θ * A ^ (1 - θ) := by rw [← Real.rpow_add' hA hs]; norm_num
      _ ≤ A ^ θ * x ^ (1 - θ) := by
          gcongr
  · rw [min_eq_right h]
    calc x = x ^ θ * x ^ (1 - θ) := by rw [← Real.rpow_add' hx hs]; norm_num
      _ ≤ A ^ θ * x ^ (1 - θ) := by
          gcongr

/-- `Σ_{e'} (1 + |e-e'|)^D e^{-c|e-e'|} ≤ A(c,D) S(c/2)`. -/
theorem wsum_exp_le {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (e : Link ℤ) :
    ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
        ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ)))) ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA c D * YMFlow.Lib.Series.Sρ (c / 2)) := by
  have h1 : ∀ e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
      ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ)))) ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA c D) *
        ENNReal.ofReal (Real.exp (-((c / 2) * (ldist e e' : ℝ)))) := by
    intro e'
    have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
      (YMFlow.Lib.Series.polyA_pos c D).le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans
      (YMFlow.Lib.Series.polyexp hc hd))
    exact Real.rpow_le_rpow (by positivity) (by linarith) hD
  calc _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal (YMFlow.Lib.Series.polyA c D) *
        ENNReal.ofReal (Real.exp (-((c / 2) * (ldist e e' : ℝ)))) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal (YMFlow.Lib.Series.polyA c D) *
        ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (-((c / 2) * (ldist e e' : ℝ)))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (YMFlow.Lib.Series.polyA c D) * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (c / 2)) :=
        mul_le_mul' le_rfl (YMFlow.Lib.Series.tsum_exp_ldist_le (by positivity) e)
    _ = _ := (ENNReal.ofReal_mul (YMFlow.Lib.Series.polyA_pos c D).le).symm

/-- The geometric sum of 4.13: `Σ_{i<m} b^{-2(m-1-i)} ≤ 2`. -/
theorem geom_b_le (b : ℕ) (hb : 3 ≤ b) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) ≤ 2 := by
  set x : ℝ := ((b : ℝ)⁻¹) ^ 2 with hx
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, inv_pow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have e1 : ∑ i ∈ Finset.range m, ((b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) =
      ∑ i ∈ Finset.range m, x ^ (m - 1 - i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, ← pow_mul]
  rw [e1, Finset.sum_range_reflect (fun j => x ^ j) m]
  have hs := summable_geometric_of_lt_one hx0 (by linarith)
  calc ∑ j ∈ Finset.range m, x ^ j ≤ ∑' j : ℕ, x ^ j :=
        hs.sum_le_tsum (Finset.range m) fun j _ => pow_nonneg hx0 j
    _ = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx0 (by linarith)
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- **(e.kdifference)** from (e.ktilde): for `0 < δ < 1/2` and `D ≥ 0`, the weighted row sums of
`K̃_m - K_m` are at most `C β_m^{-1/2+δ}`. -/
theorem kdiff (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hSt : Stability.Stmt N ε K)
    {δ D : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hD : 0 ≤ D) {Ck : ℝ} (hCk : 0 ≤ Ck)
    (hkt : ∀ (F : Flow K) (i : ℕ) (hi : F.Def (i + 1)),
      (F.Kt (i + 1) hi - (F.Kt i hi.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (Ck * F.βs i ^ (-(1 : ℝ) / 2 + δ / 2))) :
    ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link ℤ),
      ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
          ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'| ≤
        ENNReal.ofReal (C * F.βs m ^ (-(1 : ℝ) / 2 + δ)) := by
  obtain ⟨η, ν, hη, hη1, hν, hk⟩ := kclass hNo
  obtain ⟨cS, CS, hcS, hCS, hbody⟩ := hSt η ν hη hη1 hν
  have hkp := kprime hNo hFl
  set θ : ℝ := (1 - 2 * δ) / (1 - δ) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set c' : ℝ := (1 - θ) * cS with hc'
  have hc'0 : 0 < c' := mul_pos (by linarith) hcS
  set A0 : ℝ := 2 * CS * Ck with hA0
  have hA00 : 0 ≤ A0 := by positivity
  refine ⟨CS * A0 ^ θ * (YMFlow.Lib.Series.polyA c' D * YMFlow.Lib.Series.Sρ (c' / 2)), ?_⟩
  intro F m hm e
  have hβ3 : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hβ0 : 0 < F.βs m := by linarith
  set z : ℝ := -(1 : ℝ) / 2 + δ / 2 with hz
  have hz0 : z ≤ 0 := by rw [hz]; linarith
  -- the sequence and the body of Stability
  have h0 : ktSeq F m hm 0 = curlKern := by
    rw [ktSeq_of_le F hm (Nat.zero_le m)]; rfl
  have hcl : ∀ i, 1 ≤ i → i ≤ m → InClass η ν (ktSeq F m hm i) := fun i _ hi => by
    rw [ktSeq_of_le F hm hi]; exact (hk F i _).1
  obtain ⟨-, hB2, hB3⟩ := hbody m (ktSeq F m hm) h0 hcl
  -- the accumulated sum
  have hacc : Stability.accum K.params (ktSeq F m hm) m ≤
      ENNReal.ofReal (A0 * F.βs m ^ z) := by
    have hterm : ∀ i ∈ Finset.range m, ENNReal.ofReal (((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) *
        Stability.epsI K.params (ktSeq F m hm) i ≤
        ENNReal.ofReal (((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (CS * Ck * F.βs m ^ z)) := by
      intro i hi
      have him : i < m := Finset.mem_range.1 hi
      have hi1 : F.Def (i + 1) := def_of_le F him hm
      have e1 : ktSeq F m hm (i + 1) = F.Kt (i + 1) hi1 := ktSeq_of_le F hm him
      have e2 : ktSeq F m hm i = F.Kt i hi1.prev := ktSeq_of_le F hm him.le
      have heps := hB3 i him (by rw [e1]; exact (hk F (i + 1) hi1).2.1)
        (by rw [e2]; exact (hkp F i hi1.prev).1)
        ⟨1, by rw [e1]; exact (hk F (i + 1) hi1).2.2.1, by rw [e2]; exact (hkp F i hi1.prev).2⟩
      rw [e1, e2] at heps
      have hβi : F.βs i ^ z ≤ F.βs m ^ z :=
        Real.rpow_le_rpow_of_nonpos hβ0 (YMFlow.Lib.OneStep.beta_le_of_le F him.le hm) hz0
      have h4 : Stability.epsI K.params (ktSeq F m hm) i ≤ ENNReal.ofReal (CS * Ck * F.βs m ^ z) := by
        refine heps.trans ?_
        rw [mul_assoc, ENNReal.ofReal_mul hCS.le]
        refine mul_le_mul' le_rfl ((hkt F i hi1).trans (ENNReal.ofReal_le_ofReal ?_))
        exact mul_le_mul_of_nonneg_left hβi hCk
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl h4
    unfold Stability.accum
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.sum_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg := geom_b_le K.params.b K.three_le_b m
    have hpos : 0 ≤ CS * Ck * F.βs m ^ z := by positivity
    calc (∑ i ∈ Finset.range m, ((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) * (CS * Ck * F.βs m ^ z)
        ≤ 2 * (CS * Ck * F.βs m ^ z) := mul_le_mul_of_nonneg_right hg hpos
      _ = A0 * F.βs m ^ z := by rw [hA0]; ring
  -- the bound of each entry
  have hent : ∀ e' : Link ℤ, ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'| ≤
      ENNReal.ofReal (CS * A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ)) *
        ENNReal.ofReal (Real.exp (-(c' * (ldist e e' : ℝ)))) := by
    intro e'
    have h := hB2 m le_rfl e e'
    rw [ktSeq_of_le F hm le_rfl] at h
    refine h.trans ?_
    have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    have hmin : min (Stability.accum K.params (ktSeq F m hm) m)
        (ENNReal.ofReal (Real.exp (-(cS * (ldist e e' : ℝ))))) ≤
        ENNReal.ofReal ((A0 * F.βs m ^ z) ^ θ * (Real.exp (-(cS * (ldist e e' : ℝ)))) ^ (1 - θ)) := by
      refine (min_le_min hacc le_rfl).trans ?_
      rw [← ENNReal.ofReal_min]
      exact ENNReal.ofReal_le_ofReal (min_le_interp (by positivity) (Real.exp_pos _).le hθ0.le hθ1.le)
    refine (mul_le_mul' le_rfl hmin).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hCS.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e3 : (A0 * F.βs m ^ z) ^ θ = A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ) := by
      rw [Real.mul_rpow hA00 (by positivity), ← Real.rpow_mul hβ0.le]
      congr 2
      have h1d : (1 - δ) ≠ 0 := by linarith
      rw [hz, hθ, mul_div_assoc', div_eq_iff h1d]
      ring
    have e4 : (Real.exp (-(cS * (ldist e e' : ℝ)))) ^ (1 - θ) = Real.exp (-(c' * (ldist e e' : ℝ))) := by
      rw [← Real.exp_mul, hc']
      ring_nf
    rw [e3, e4]
    ring
  calc ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
          ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'|
      ≤ ∑' e' : Link ℤ, ENNReal.ofReal (CS * A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ)) *
          (ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
            ENNReal.ofReal (Real.exp (-(c' * (ldist e e' : ℝ))))) := by
        refine ENNReal.tsum_le_tsum fun e' => ?_
        calc _ ≤ ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
              (ENNReal.ofReal (CS * A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ)) *
                ENNReal.ofReal (Real.exp (-(c' * (ldist e e' : ℝ))))) := mul_le_mul' le_rfl (hent e')
          _ = _ := by ring
    _ = ENNReal.ofReal (CS * A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ)) *
          ∑' e' : Link ℤ, (ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
            ENNReal.ofReal (Real.exp (-(c' * (ldist e e' : ℝ))))) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (CS * A0 ^ θ * F.βs m ^ (-(1 : ℝ) / 2 + δ)) *
          ENNReal.ofReal (YMFlow.Lib.Series.polyA c' D * YMFlow.Lib.Series.Sρ (c' / 2)) :=
        mul_le_mul' le_rfl (wsum_exp_le hc'0 hD e)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end YMFlow.M2.Proofs.Start
