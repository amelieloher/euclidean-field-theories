module

public import YMFlow.M3.Proofs.FieldEnergyS.DecayPi
public import YMFlow.M3.Proofs.FieldEnergyS.KerFL

/-!
# l.fieldenergy, stage A5: the insertion of `Ã^{(1)}` into `Π_𝔨`

`|[tᵏ] Π_𝔨(i,j)| = (k!)⁻¹ |Σ_{e_1..e_k} D^kΠ_𝔨(i,j)(0)[Ã(e_1) at e_1, …]| ≤ Q (1 + |i|)^k e^{-a|i - j|/2}`
(`ins_Pi_le`): the bound `DecayPi.proj_dD` of the derivatives, the sum over the links factorizes
(`hasSum_tuple_prod`), and `Σ_e e^{-a|i - e|} ‖Ã(e)‖ ≤ 3(1 + |i|) S`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- The sum over the links of the weighted field `Ã^{(1)}`. -/
theorem tsum_wt_le {b : ℕ} (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) {a : ℝ} (ha : 0 < a) (y : Pt ℤ) :
    Summable (fun e : Link ℤ => YMFlow.Lib.Critical.wt a y (e, magTildeA1 b X e)) ∧ ∑' e : Link ℤ, YMFlow.Lib.Critical.wt a y (e, magTildeA1 b X e) ≤
      3 * (1 + (pdist y 0 : ℝ)) * (YMFlow.Lib.Series.sumS 1 a * ∑ _d : Dir, (1 : ℝ)) := by
  set A := magTildeA1 b X
  have hy0 : (0 : ℝ) ≤ pdist y 0 := Nat.cast_nonneg _
  have hgle : ∀ e : Link ℤ, YMFlow.Lib.Critical.wt a y (e, A e) ≤ (3 * (1 + (pdist y 0 : ℝ))) *
      ((1 + (pdist y e.1 : ℝ)) ^ 1 * Real.exp (-(a * pdist y e.1))) := by
    intro e
    have hA := norm_magTildeA1_le b hb X hX e
    have ht : (pdist e.1 0 : ℝ) ≤ pdist y e.1 + pdist y 0 := by
      have h := YMFlow.Lib.LatticeSym.pdist_triangle e.1 y 0
      rw [YMFlow.Lib.LatticeSym.pdist_comm' e.1 y] at h
      exact_mod_cast h
    have hd0 : (0 : ℝ) ≤ pdist y e.1 := Nat.cast_nonneg _
    have hE := Real.exp_pos (-(a * pdist y e.1))
    have h2 : ‖A e‖ ≤ 3 * (1 + (pdist y 0 : ℝ)) * (1 + (pdist y e.1 : ℝ)) := by nlinarith
    simp only [YMFlow.Lib.Critical.wt, pow_one]
    calc Real.exp (-(a * (pdist y e.1 : ℝ))) * ‖A e‖ ≤ Real.exp (-(a * (pdist y e.1 : ℝ))) *
          (3 * (1 + (pdist y 0 : ℝ)) * (1 + (pdist y e.1 : ℝ))) := mul_le_mul_of_nonneg_left h2 hE.le
      _ = _ := by ring
  have hφ := YMFlow.Lib.Critical.hasSum_link (fun x => by positivity) (YMFlow.Lib.Series.summable_row ha 1 y)
  rw [YMFlow.Lib.Series.tsum_row] at hφ
  have hgs : Summable fun e : Link ℤ => YMFlow.Lib.Critical.wt a y (e, A e) :=
    (hφ.summable.mul_left (3 * (1 + (pdist y 0 : ℝ)))).of_nonneg_of_le (fun _ => wt_nonneg _ _ _) hgle
  refine ⟨hgs, ?_⟩
  calc ∑' e, YMFlow.Lib.Critical.wt a y (e, A e) ≤ ∑' e : Link ℤ, (3 * (1 + (pdist y 0 : ℝ))) *
        ((1 + (pdist y e.1 : ℝ)) ^ 1 * Real.exp (-(a * pdist y e.1))) :=
        Summable.tsum_le_tsum hgle hgs (hφ.summable.mul_left _)
    _ = _ := by rw [tsum_mul_left, hφ.tsum_eq]

/-- **The coefficient by insertion of `Ã^{(1)}`** of a function whose derivatives are localised at `y`. -/
theorem insertCoef_le {b : ℕ} (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) {a : ℝ} (ha : 0 < a) (y : Pt ℤ) (k : ℕ)
    (f : Field ℤ (SU N) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ es : Fin k → Link ℤ, |dirDeriv (fun B => f (expField B)) 0 es (fun r => magTildeA1 b X (es r))| ≤
      M * ∏ r, YMFlow.Lib.Critical.wt a y (es r, magTildeA1 b X (es r))) :
    |insertCoef f k (magTildeA1 b X)| ≤ (k.factorial : ℝ)⁻¹ *
      (M * (3 * (1 + (pdist y 0 : ℝ)) * (YMFlow.Lib.Series.sumS 1 a * ∑ _d : Dir, (1 : ℝ))) ^ k) := by
  obtain ⟨hgs, hgsum⟩ := tsum_wt_le hb X hX ha y
  have hP := YMFlow.Lib.Critical.hasSum_tuple_prod hgs (fun _ => wt_nonneg _ _ _) k
  have hsF : Summable fun es : Fin k → Link ℤ =>
      ‖dirDeriv (fun B => f (expField B)) 0 es (fun r => magTildeA1 b X (es r))‖ :=
    (hP.summable.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hF
  have hfac : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by positivity
  unfold insertCoef
  rw [abs_mul, abs_inv, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ hfac
  refine (norm_tsum_le_tsum_norm hsF).trans ((Summable.tsum_le_tsum hF hsF (hP.summable.mul_left _)).trans ?_)
  rw [tsum_mul_left, hP.tsum_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => wt_nonneg _ _ _) hgsum k) hM

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- **The coefficients of `Π_𝔨` by insertion of `Ã^{(1)}`.** -/
theorem ins_Pi_le (X : Lie N) (hX : ‖X‖ = 1) (k : ℕ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ i j : FLab N,
    |insertCoef (fun U => gaugeProjZ tg G b U i j) k (magTildeA1 b X)| ≤
      Q * (1 + (pdist i.1.1 0 : ℝ)) ^ k * Real.exp (-(rt c k / 2 * (pdist i.1.1 j.1.1 : ℝ))) := by
  obtain ⟨KP, hKP0, hKP⟩ := proj_dD hb htg hG hN hc H hδ0 k
  have ha : 0 < rt c k := rt_pos hc k
  set S : ℝ := YMFlow.Lib.Series.sumS 1 (rt c k) * ∑ _d : Dir, (1 : ℝ)
  have hS0 : 0 ≤ S := mul_nonneg (YMFlow.Lib.Series.sumS_nonneg 1 _)
    (Finset.sum_nonneg fun _ _ => zero_le_one)
  refine ⟨(k.factorial : ℝ)⁻¹ * KP * (3 * S) ^ k, by positivity, fun i j => ?_⟩
  refine (insertCoef_le hb X hX ha i.1.1 k _
    (M := KP * Real.exp (-(rt c k / 2 * (pdist i.1.1 j.1.1 : ℝ)))) (by positivity) fun es => ?_).trans
    (le_of_eq ?_)
  · rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    have h := hKP i j _ (List.length_ofFn (f := fun r => (es r, magTildeA1 b X (es r))))
    rw [List.map_ofFn, List.prod_ofFn] at h
    exact h
  · change _ * (_ * (3 * (1 + (pdist i.1.1 0 : ℝ)) * S) ^ k) = _
    clear_value S
    rw [mul_pow, mul_pow, mul_pow]; ring

end YMFlow.M3.Proofs.FieldEnergyS
