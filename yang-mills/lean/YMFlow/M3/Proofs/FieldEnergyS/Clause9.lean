module

public import YMFlow.M3.Proofs.FieldEnergyS.DDer

/-!
# l.fieldenergy, stage A3: the ninth clause of `F2AbsConvS`

In a trace term of `logDetDerivZ` with a surjection `σ`, every block `σ⁻¹(k)` is nonempty, so the factor
`Σ_i 𝒩(φ_k,i)𝒟_{σ⁻¹k}(i,φ_{k+1})` has nonzero terms only at the labels `i` of the link of the first label of the
block (`DDer.gaugeDDerivZ_eq_zero_of_ne`), and it vanishes unless `φ_{k+1}` sits at an end of that link
(`DDer.gaugeDDerivZ_eq_zero_of_not_mem`). Hence all these sums are finite, for every field, and the derivatives
along a slice pass through them (the terms are smooth: `NZ.nz_slice`, `DDer.contDiffAt_dder`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- A derivative of a function which vanishes identically. -/
theorem dirDeriv_of_forall_zero {F : Field ℤ (Lie N) → ℝ} (hF : ∀ B, F B = 0) {k : ℕ} (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) : dirDeriv F A es Ys = 0 := by
  have : (fun t : Fin k → ℝ => F (A + ∑ r, t r • atLink (es r) (Ys r))) = fun _ => 0 := funext fun _ => hF _
  rw [dirDeriv, this]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']; rfl

/-- `𝒩` along a slice is smooth at `0`. -/
theorem contDiffAt_nz (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b))
    (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (φ : GLab N) (i : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (fun t => gaugeNZ tg G b (expField (sl es Ys t)) φ i) 0 := by
  have e : (fun t => gaugeNZ tg G b (expField (sl es Ys t)) φ i) =
      if InCoarseZ b φ.1 then (fun _ => 0) else fun t => ∑' τ, nzTerm tg G es Ys φ i τ t :=
    gaugeNZ_slice es Ys φ i
  rw [e]
  by_cases hφ : InCoarseZ b φ.1
  · rw [if_pos hφ]; exact contDiffAt_const
  · rw [if_neg hφ]
    obtain ⟨ρ, hρ, _A', _hA', hnz⟩ := nz_slice hb htg hG hc H hN hδ es Ys n
    exact (hnz φ i).1 0 (Metric.mem_ball_self hρ)

theorem fiber_card_pos {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (kk : Fin m) :
    0 < (Finset.univ.filter fun r => σ r = kk).card := by
  obtain ⟨r, hr⟩ := hσ kk
  exact Finset.card_pos.2 ⟨r, by simp [hr]⟩

/-- The first label of the block `σ⁻¹(kk)`. -/
def rep {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (kk : Fin m) : FLab N :=
  is (fiberEnum σ kk ⟨0, fiber_card_pos hσ kk⟩)

/-- The labels at a link. -/
def linkLabs (e : Link ℤ) : Finset (FLab N) := {e} ×ˢ Finset.univ

theorem ends_congr {i j : FLab N} (h : i.1 = j.1) : ends i = ends j := by
  simp only [ends, h]

/-- The term `i` of a factor vanishes off the link of the block. -/
theorem dder_block_zero {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (kk : Fin m)
    (B : Field ℤ (Lie N)) {i : FLab N} (hi : i ∉ linkLabs (rep is hσ kk).1) (φ : GLab N) :
    gaugeDDerivZ (expField B) (fun r => is (fiberEnum σ kk r)) i φ = 0 := by
  exact gaugeDDerivZ_eq_zero_of_ne _ i φ B (r₀ := ⟨0, fiber_card_pos hσ kk⟩) fun h =>
    hi (Finset.mem_product.2 ⟨Finset.mem_singleton.2 h.symm, Finset.mem_univ _⟩)

/-- The factor as a finite sum. -/
theorem logDetFactor_eq_sum {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (φs : Fin m → GLab N) (kk : Fin m) (B : Field ℤ (Lie N)) :
    logDetFactor tg G b (expField B) is σ φs kk = ∑ i ∈ linkLabs (rep is hσ kk).1,
      gaugeNZ tg G b (expField B) (φs kk) i *
        gaugeDDerivZ (expField B) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk)) := by
  rw [logDetFactor, tsum_eq_sum (s := linkLabs (rep is hσ kk).1) fun i hi => ?_]
  rw [dder_block_zero is hσ kk B hi, mul_zero]

/-- The factor vanishes unless `φ_{k+1}` sits at an end of the link of the block. -/
theorem logDetFactor_eq_zero {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (φs : Fin m → GLab N) (kk : Fin m) (hφ : φs (finRotate m kk) ∉ ends (rep is hσ kk)) (B : Field ℤ (Lie N)) :
    logDetFactor tg G b (expField B) is σ φs kk = 0 := by
  rw [logDetFactor_eq_sum is hσ]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i.1 = (rep is hσ kk).1 := Finset.mem_singleton.1 (Finset.mem_product.1 hi).1
  rw [gaugeDDerivZ_eq_zero_of_not_mem _ i (by rwa [ends_congr hi']), mul_zero]

/-- The gauge labels of the trace terms which can be nonzero. -/
def traceSet {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) :
    Finset (Fin m → GLab N) :=
  Fintype.piFinset fun kk' => ends (rep is hσ ((finRotate m).symm kk'))

theorem logDetTerm_eq_zero {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    {φs : Fin m → GLab N} (hφ : φs ∉ traceSet is hσ) (B : Field ℤ (Lie N)) :
    logDetTerm tg G b (expField B) is σ φs = 0 := by
  simp only [traceSet, Fintype.mem_piFinset, not_forall] at hφ
  obtain ⟨kk', hkk'⟩ := hφ
  have h0 : logDetFactor tg G b (expField B) is σ φs ((finRotate m).symm kk') = 0 :=
    logDetFactor_eq_zero is hσ φs _ (by rwa [Equiv.apply_symm_apply]) B
  unfold logDetTerm
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ _) h0
  · rfl

/-- The factor along a slice is smooth at `0`. -/
theorem contDiffAt_factor (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b))
    (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) {d m : ℕ} (is : Fin d → FLab N) (σ : Fin d → Fin m)
    (φs : Fin m → GLab N) (kk : Fin m) (i : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (fun t => gaugeNZ tg G b (expField (sl es Ys t)) (φs kk) i *
      gaugeDDerivZ (expField (sl es Ys t)) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk))) 0 :=
  (contDiffAt_nz hb htg hG hc H hN hδ es Ys _ i n).mul (contDiffAt_dder es Ys _ i _ n)

/-- **Clause 9 of `F2AbsConvS`**, in any directions `Y_r`. -/
theorem clause9_gen (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b))
    (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (d m : ℕ) (is : Fin d → FLab N) (σ : Fin d → Fin m)
    (hσ : Function.Surjective σ) :
    Summable (fun φs : Fin m → GLab N =>
      |dirDeriv (fun B => logDetTerm tg G b (expField B) is σ φs) 0 es Ys|) ∧
    dirDeriv (fun B => ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs) 0 es Ys =
      ∑' φs : Fin m → GLab N, dirDeriv (fun B => logDetTerm tg G b (expField B) is σ φs) 0 es Ys ∧
    ∀ (φs : Fin m → GLab N) (kk : Fin m),
      let f := fun (i : FLab N) (B : Field ℤ (Lie N)) => gaugeNZ tg G b (expField B) (φs kk) i *
        gaugeDDerivZ (expField B) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk))
      Summable (fun i : FLab N => |dirDeriv (f i) 0 es Ys|) ∧
      dirDeriv (fun B => logDetFactor tg G b (expField B) is σ φs kk) 0 es Ys =
        ∑' i : FLab N, dirDeriv (f i) 0 es Ys := by
  -- the factors
  have hfac : ∀ (φs : Fin m → GLab N) (kk : Fin m),
      let f := fun (i : FLab N) (B : Field ℤ (Lie N)) => gaugeNZ tg G b (expField B) (φs kk) i *
        gaugeDDerivZ (expField B) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk))
      Summable (fun i : FLab N => |dirDeriv (f i) 0 es Ys|) ∧
      dirDeriv (fun B => logDetFactor tg G b (expField B) is σ φs kk) 0 es Ys =
        ∑' i : FLab N, dirDeriv (f i) 0 es Ys := by
    intro φs kk f
    have hz : ∀ i ∉ linkLabs (rep is hσ kk).1, dirDeriv (f i) 0 es Ys = 0 := fun i hi =>
      dirDeriv_of_forall_zero (fun B => by simp only [f, dder_block_zero is hσ kk B hi, mul_zero]) _ _ _
    refine ⟨summable_of_ne_finset_zero (s := linkLabs (rep is hσ kk).1) fun i hi => by rw [hz i hi, abs_zero], ?_⟩
    rw [tsum_eq_sum (s := linkLabs (rep is hσ kk).1) fun i hi => hz i hi]
    have e : (fun B => logDetFactor tg G b (expField B) is σ φs kk) =
        fun B => ∑ i ∈ linkLabs (rep is hσ kk).1, f i B := funext fun B => logDetFactor_eq_sum is hσ φs kk B
    rw [e]
    exact YMFlow.Lib.Critical.dirDeriv_finset_sum _ 0 es Ys fun i _ =>
      contDiffAt_factor hb htg hG hc H hN hδ es Ys is σ φs kk i k
  refine ⟨?_, ?_, hfac⟩
  · refine summable_of_ne_finset_zero (s := traceSet is hσ) fun φs hφ => ?_
    rw [dirDeriv_of_forall_zero (logDetTerm_eq_zero is hσ hφ), abs_zero]
  · have hz : ∀ φs ∉ traceSet is hσ, dirDeriv (fun B => logDetTerm tg G b (expField B) is σ φs) 0 es Ys = 0 :=
      fun φs hφ => dirDeriv_of_forall_zero (logDetTerm_eq_zero is hσ hφ) _ _ _
    rw [tsum_eq_sum (s := traceSet is hσ) hz]
    have e : (fun B => ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs) =
        fun B => ∑ φs ∈ traceSet is hσ, logDetTerm tg G b (expField B) is σ φs :=
      funext fun B => tsum_eq_sum (s := traceSet is hσ) fun φs hφ => logDetTerm_eq_zero is hσ hφ B
    rw [e]
    refine YMFlow.Lib.Critical.dirDeriv_finset_sum _ 0 es Ys fun φs _ => ?_
    unfold logDetTerm
    split_ifs
    · refine contDiffAt_prod fun kk _ => ?_
      have e2 : (fun t : Fin k → ℝ => logDetFactor tg G b (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) is σ φs kk) =
          fun t => ∑ i ∈ linkLabs (rep is hσ kk).1, gaugeNZ tg G b (expField (sl es Ys t)) (φs kk) i *
            gaugeDDerivZ (expField (sl es Ys t)) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk)) :=
        funext fun t => logDetFactor_eq_sum is hσ φs kk _
      rw [e2]
      exact ContDiffAt.sum fun i _ => contDiffAt_factor hb htg hG hc H hN hδ es Ys is σ φs kk i k
    · exact contDiffAt_const

end YMFlow.M3.Proofs.FieldEnergyS
