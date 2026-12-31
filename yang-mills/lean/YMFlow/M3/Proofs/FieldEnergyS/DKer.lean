module

public import YMFlow.M3.Proofs.FieldEnergyS.Clause7
public import YMFlow.M3.Proofs.FieldEnergyS.Local
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05

/-!
# l.fieldenergy, stage A3: `𝒟_U(0)` along a slice and the eighth clause of `F2AbsConvS`

`𝒟_U(0)ψ_e = -ψ(x_e) + Ad(U_e)ψ(x_e + e_i)` (`Lib.SUChart.gaugeDerivD_zero`), so along a finite slice
`t ↦ exp(B(t))` its kernel is `C^∞`, and it vanishes unless the gauge label sits at an end of the link
(`Local.gaugeDKer_eq_zero`). The series of `Π_𝔨 = I - 𝒟(0)𝒩` is a finite sum, which gives clause 8.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- `t ↦ ⟨Y, Ad(exp(L t))Z⟩` is `C^∞` for a linear map `L`. -/
theorem contDiff_inner_adSU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] Lie N)
    (Y Z : Lie N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => inner ℝ Y (adSU (expSU (L t)) Z)) := by
  obtain ⟨π, hπ⟩ := YMFlow.Lib.SUChart.exists_projS N
  have hmat : ∀ t, adSU (expSU (L t)) Z =
      π (NormedSpace.exp ((L t).mat) * Z.mat * NormedSpace.exp (-(L t).mat)) := fun t => by
    rw [← hπ (adSU _ Z)]
    congr 1
    simpa using YMFlow.Lib.SUChart.adSU_expSU_mat_Colour 1 (L t) Z
  simp only [hmat]
  have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (L t).mat) :=
    (YMFlow.Lib.Misc.matL N).contDiff.comp L.contDiff
  have h1 := YMFlow.Lib.SUChart.contDiff_exp_mat.comp hL
  have h2 := YMFlow.Lib.SUChart.contDiff_exp_mat.comp hL.neg
  exact (innerSL ℝ Y).contDiff.comp (π.contDiff.comp ((h1.mul contDiff_const).mul h2))

/-- The value at `e` of the slice. -/
theorem sl_apply {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (t : Fin k → ℝ) (e : Link ℤ) :
    sl es Ys t e = YMFlow.Lib.Critical.slE es Ys e t := by
  rw [YMFlow.Lib.Critical.slE_apply, sl, zero_add]

/-- **`𝒟_U(0)` along a slice is `C^∞`.** -/
theorem contDiff_dker {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (i : FLab N) (φ : GLab N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => gaugeDKer (expField (sl es Ys t)) 0 i φ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Pt ℤ → Lie N, ∀ U : Field ℤ (SU N),
      gaugeDKer U 0 i φ = inner ℝ (lieBasis N i.2) (gaugeDerivD U 0 ψ i.1) := ⟨_, fun _ => rfl⟩
  have h : (fun t => gaugeDKer (expField (sl es Ys t)) 0 i φ) = fun t =>
      -inner ℝ (lieBasis N i.2) (ψ i.1.1) + inner ℝ (lieBasis N i.2) (adSU (expSU (YMFlow.Lib.Critical.slE es Ys i.1 t)) (ψ i.1.tgt)) := by
    funext t
    rw [hψ, YMFlow.Lib.SUChart.gaugeDerivD_zero, inner_add_right, inner_neg_right, expField, sl_apply]
  rw [h]
  exact contDiff_const.add (contDiff_inner_adSU _ _ _)

/-- The gauge labels at the two ends of a link. -/
def ends (i : FLab N) : Finset (GLab N) := ({i.1.1, i.1.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ

theorem dker_eq_zero_of_not_mem (U : Field ℤ (SU N)) (A : Field ℤ (Lie N)) (i : FLab N) {φ : GLab N}
    (hφ : φ ∉ ends i) : gaugeDKer U A i φ = 0 := by
  refine gaugeDKer_eq_zero U A i φ (fun h => hφ ?_) (fun h => hφ ?_) <;> simp [ends, h]

/-- **Clause 8 of `F2AbsConvS`**, in any directions `Y_r`. -/
theorem clause8_gen (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b))
    (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (i j : FLab N) :
    let f := fun (φ : GLab N) (B : Field ℤ (Lie N)) =>
      if InCoarseZ b φ.1 then 0 else gaugeDKer (expField B) 0 i φ * gaugeNZ tg G b (expField B) φ j
    Summable (fun φ : GLab N => |dirDeriv (f φ) 0 es Ys|) ∧
    dirDeriv (fun B => gaugeProjZ tg G b (expField B) i j) 0 es Ys =
      (if k = 0 ∧ i = j then 1 else 0) - ∑' φ : GLab N, dirDeriv (f φ) 0 es Ys := by
  intro f
  have hzero : ∀ φ ∉ ends i, ∀ B, f φ B = 0 := fun φ hφ B => by
    simp only [f, dker_eq_zero_of_not_mem _ _ i hφ, zero_mul, ite_self]
  have hdz : ∀ φ ∉ ends i, dirDeriv (f φ) 0 es Ys = 0 := fun φ hφ => by
    have : (fun t : Fin k → ℝ => f φ (0 + ∑ r, t r • atLink (es r) (Ys r))) = fun _ => 0 :=
      funext fun t => hzero φ hφ _
    rw [dirDeriv, this]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']; rfl
  -- the terms along the slice are `C^k` at `0`
  obtain ⟨ρ, hρ, _A', _hA', hnz⟩ := nz_slice hb htg hG hc H hN hδ es Ys k
  have hcd : ∀ φ, ContDiffAt ℝ k (fun t : Fin k → ℝ => f φ (0 + ∑ r, t r • atLink (es r) (Ys r))) 0 := by
    intro φ
    by_cases hφ : InCoarseZ b φ.1
    · simp only [f, hφ, if_true]; exact contDiffAt_const
    · simp only [f, hφ, if_false]
      have h1 : ContDiffAt ℝ k (fun t => gaugeDKer (expField (sl es Ys t)) 0 i φ) 0 :=
        ((contDiff_dker es Ys i φ).of_le (by exact_mod_cast le_top)).contDiffAt
      have h2 := ((hnz φ j).1 0 (Metric.mem_ball_self hρ))
      have h3 : (fun t => gaugeNZ tg G b (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ j) =
          fun t => ∑' τ, nzTerm tg G es Ys φ j τ t := by
        rw [gaugeNZ_slice es Ys φ j, if_neg hφ]
      refine (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [sl]
      rw [congrFun h3 t]
  refine ⟨summable_of_ne_finset_zero (s := ends i) fun φ hφ => by rw [hdz φ hφ, abs_zero], ?_⟩
  rw [tsum_eq_sum (s := ends i) fun φ hφ => hdz φ hφ]
  have hslice : (fun t : Fin k → ℝ => gaugeProjZ tg G b (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) i j) =
      fun t => (if i = j then (1 : ℝ) else 0) -
        ∑ φ ∈ ends i, f φ (0 + ∑ r, t r • atLink (es r) (Ys r)) := by
    funext t
    rw [gaugeProjZ, tsum_eq_sum (s := ends i) fun φ hφ => hzero φ hφ _]
  unfold dirDeriv
  have hfun : (fun t : Fin k → ℝ => (if i = j then (1 : ℝ) else 0) -
      ∑ φ ∈ ends i, f φ (0 + ∑ r, t r • atLink (es r) (Ys r))) =
      (fun _ => if i = j then (1 : ℝ) else 0) - fun t => ∑ φ ∈ ends i, f φ (0 + ∑ r, t r • atLink (es r) (Ys r)) :=
    rfl
  rw [hslice, hfun, iteratedFDeriv_sub_apply contDiffAt_const (ContDiffAt.sum fun φ _ => hcd φ),
    iteratedFDeriv_fun_sum_apply fun φ _ => hcd φ, sub_apply,
    sum_apply]
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']
    simp [hk.ne']

end YMFlow.M3.Proofs.FieldEnergyS
