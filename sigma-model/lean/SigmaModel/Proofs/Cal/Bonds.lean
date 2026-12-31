module

public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Statements.Cal.Assembly

/-!
# CalBonds from CalBondStep, P2:L4850–4872

Iteration of the one-step bound; the noise at most grows by the square root of two.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

noncomputable section

private theorem valid_clock {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    {E : Reference D ref} (h : E.Valid r) : D.ClockBounds r.CL r.C₁ r.cρ r.ρ :=
  h.1.2.2.2.2.2.2.2.2.2.1

private theorem noise_step {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (h : D.ClockBounds r.CL r.C₁ r.cρ r.ρ) (i : Fin s.J) :
    spinNoise (D.b (i.val+1 : ℕ)) ≤ Real.sqrt 2 * spinNoise (D.b i.val) := by
  have h1 := h.1.2.2.1 i.val i.isLt.le
  have h2 := h.1.2.2.1 (i.val+1) i.isLt
  have h3 := (h.1.2.2.2 i.val i.isLt).1
  have h4 : D.b i.val ≤ 2 * D.b (i.val+1 : ℕ) := by
    rw [le_div_iff₀ h1] at h3
    push_cast at h3 ⊢
    linarith
  unfold spinNoise
  have s1 : 0 < Real.sqrt (D.b i.val) := Real.sqrt_pos.mpr h1
  have s2 : 0 < Real.sqrt (D.b (i.val+1 : ℕ)) := Real.sqrt_pos.mpr h2
  have h5 : Real.sqrt (D.b i.val) ≤ Real.sqrt 2 * Real.sqrt (D.b (i.val+1 : ℕ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt h4
  rw [← div_eq_mul_inv, le_div_iff₀ s1, inv_mul_le_iff₀ s2]
  linarith

/-- `CalBonds` follows from its one-step statement. -/
theorem CalBonds.proof_of (h : CalBondStep.Stmt) : CalBonds.Stmt := by
  unfold CalBondStep.Stmt at h
  unfold CalBonds.Stmt
  apply Cal.forLargeRules_mono _ h
  intro r _ ⟨H₀, hH₀, h⟩
  refine ⟨H₀, hH₀, fun p hp => ?_⟩
  obtain ⟨C, hC, h⟩ := h p hp
  refine ⟨5*C, by positivity, ?_⟩
  intro s hs D hH E hE w ν hν μ
  have hstep := h s hs D hH E hE w ν hν
  have hclock := valid_clock hE
  have key : ∀ m : ℕ, ∀ i : Fin (s.J+1), i ≤ w → w.val - i.val = m →
      bondLp true i hs μ p ≤ 5*C*spinNoise (D.b i.val) +
        (1/2 : ℝ)^(w.val-i.val)*bondLp true w hs μ p := by
    intro m
    induction m with
    | zero =>
      intro i hi hm
      have : i = w := Fin.ext (by have := Fin.le_def.mp hi; omega)
      subst this
      have h0 : 0 ≤ spinNoise (D.b i.val) := inv_nonneg.mpr (Real.sqrt_nonneg _)
      simp only [Nat.sub_self, pow_zero, one_mul]
      nlinarith [mul_nonneg hC.le h0]
    | succ m ih =>
      intro i hi hm
      have hlt : i.val < s.J := by have := w.isLt; omega
      let k : Fin s.J := ⟨i.val, hlt⟩
      have hk : i = k.castSucc := Fin.ext rfl
      have hle : k.succ ≤ w := Fin.le_def.mpr (by change i.val+1 ≤ w.val; omega)
      have h1 := (hstep k hle).1
      have h2 := ih k.succ hle (by change w.val - (i.val+1) = m; omega)
      have h3 := noise_step hclock k
      have hp2 : (1/2 : ℝ)^(w.val-i.val) = 1/2*(1/2 : ℝ)^(w.val-k.succ.val) := by
        rw [← pow_succ']
        congr 1
        change w.val - i.val = w.val-(i.val+1)+1
        omega
      rw [hp2]
      have h0 : 0 ≤ spinNoise (D.b i.val) := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hs2 : Real.sqrt 2 ≤ 10/7 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h4 : spinNoise (D.b (i.val+1 : ℕ)) ≤ 10/7 * spinNoise (D.b i.val) :=
        h3.trans (mul_le_mul_of_nonneg_right hs2 h0)
      have h5 := mul_le_mul_of_nonneg_left h4 hC.le
      rw [hk]
      change bondLp true k.succ hs μ p ≤ 5*C*spinNoise (D.b (i.val+1 : ℕ)) + _ at h2
      change bondLp true k.castSucc hs μ p ≤ 5*C*spinNoise (D.b i.val) + _
      change bondLp true k.castSucc hs μ p ≤ bondLp true k.succ hs μ p/2 +
        C*spinNoise (D.b (i.val+1 : ℕ)) at h1
      linarith
  refine ⟨fun i hi => key _ i hi rfl, fun i hi => ?_⟩
  intro g x
  obtain ⟨m1, m2⟩ := (hstep i hi).2 x
  refine ⟨m1, m2.trans ?_⟩
  have h0 : 0 ≤ spinNoise (D.b (i.val+1 : ℕ)) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1 : 0 ≤ bondLp true i.succ hs μ p := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  have h2 : 0 ≤ C * (spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p) := by positivity
  linarith

end
end SigmaModel
