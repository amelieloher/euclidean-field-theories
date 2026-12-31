module

public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.M2.Proofs.OnEvent.ChartY
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Majorant.Majorant03
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.SUChart.XR2

/-!
# OnEvent: the derivatives of `S - S̄` and of `H - S` in the group chart (Step 5, 09:372-378)

* `diff_smooth`, `diff_coef`: the omitted terms (x.omission);
* `gap_coef`: the coefficients of the derivatives of `H - S` at `gV` by those at `V` (gauge invariance).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Torus
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {L : ℕ+}

/-- The function `f` in the group chart at `U`. -/
def chF (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) : ℝ :=
  f (expMul A U)

theorem isCk_pull_univ (Θ : Sym (Torus L)) {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk 6 f Finset.univ) :
    IsCk 6 (fun V => f (Θ.pull V)) Finset.univ := by
  have h := YMFlow.Lib.Taylor.isCk_pull' Θ (fun _ _ h => congrArg f (funext fun e => h e (by simp))) hf
  rwa [Finset.image_univ_of_surjective
    (Finite.surjective_of_injective (YMFlow.Lib.Taylor.lkS_injective Θ))] at h

theorem diff_isCk (F : Flow K) (m : ℕ) (hm : F.Def m) :
    IsCk 6 (fun V => F.S m hm V - F.Sbar m hm V) Finset.univ := by
  have h : (fun V => F.S m hm V - F.Sbar m hm V) = YMFlow.Lib.OneStep.Gfun (F.adm m hm) :=
    funext fun V => YMFlow.Lib.OneStep.S_sub_Sbar F m hm V
  rw [h]
  intro U
  refine contDiffAt_const.mul (ContDiffAt.sum fun q _ => ?_)
  exact isCk_pull_univ _ (YMFlow.Lib.Resolvent.isCk_restrict (Finset.subset_univ _) ((F.adm m hm).E_dep q.2)
    ((F.adm m hm).E_smooth q.2)) U

theorem chF_smooth {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk 6 f Finset.univ) (U : Field (Torus L) (SU N)) :
    ContDiffAt ℝ 3 (chF f U) 0 :=
  (YMFlow.Lib.SUChart.contDiffAt_chartF hf U).of_le (by norm_num)

/-- The coefficients of `grpCoef` are those of the chart on all fields. -/
theorem chF_le_grpCoef {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk 6 f Finset.univ) (U : Field (Torus L) (SU N))
    {i : ℕ} (hi : i ≤ 3) (es : Fin i → Link (Torus L)) (Ys : Fin i → Lie N) (hY : ∀ k, ‖Ys k‖ ≤ 1) :
    ENNReal.ofReal |iteratedFDeriv ℝ i (chF f U) 0 fun k => atLink (es k) (Ys k)| ≤ grpCoef f Finset.univ U es := by
  have hc : ContDiffAt ℝ i (chF f U) (0 + ezL Finset.univ 0) := by
    rw [map_zero, zero_add]; exact (chF_smooth hf U).of_le (by exact_mod_cast hi)
  have h := iteratedFDeriv_affine (ezL Finset.univ) 0 hc
  have h1 : derivX f Finset.univ U i (fun k => Pi.single (⟨es k, Finset.mem_univ _⟩ : (Finset.univ : Finset _)) (Ys k)) =
      iteratedFDeriv ℝ i (chF f U) 0 fun k => atLink (es k) (Ys k) := by
    have h2 : chart f Finset.univ U = fun a => chF f U (0 + ezL Finset.univ a) := by
      funext a; rw [zero_add]; rfl
    unfold derivX
    rw [h2, h]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, exL_single, map_zero, zero_add]
  rw [← h1, ← Real.norm_eq_abs, ofReal_norm]
  exact le_iSup₂_of_le (fun k => Finset.mem_univ _) Ys (le_iSup_of_le hY le_rfl)

/-- **The omitted terms.** -/
theorem diff_coef (hO : Omission.Difference N ε K) (u : ℝ) (hu : 0 ≤ u) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) (i : ℕ), 1 ≤ i → i ≤ 3 →
    ∀ (es : Fin i → Link (Torus (F.side m))) (Ys : Fin i → Lie N), (∀ k, ‖Ys k‖ ≤ 1) →
    |iteratedFDeriv ℝ i (chF (fun V => F.S m hm V - F.Sbar m hm V) U) 0 fun k => atLink (es k) (Ys k)| ≤
      C * F.βs m ^ (-u) := by
  obtain ⟨C, hC⟩ := hO 1 le_rfl u hu
  refine ⟨|C|, abs_nonneg _, fun F m hm U i h1 h3 es Ys hY => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hβ : 0 < F.βs m := by linarith [(F.adm m hm).three_le]
  have hp := Real.rpow_nonneg hβ.le (-u)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine (chF_le_grpCoef (diff_isCk F m hm) U h3 es Ys hY).trans ?_
  refine le_trans ?_ ((hC F m hm U (es 0) j (by omega)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C) hp)))
  refine le_trans ?_ (ENNReal.le_tsum (Fin.tail es))
  rw [Fin.cons_self_tail]
  refine le_mul_of_one_le_left zero_le ?_
  rw [Real.rpow_one]
  exact (ENNReal.ofReal_one).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) (tupleDiam es)]))

/-! ## The gauge transformation -/

theorem chF_gauge {f : Field (Torus L) (SU N) → ℝ} (hf : GaugeInv f) (g : Gauge (Torus L) N)
    (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) :
    chF f (gaugeAct g U) A = chF f U (0 + Lib.SUChart.adF g A) := by
  have h : expMul A (gaugeAct g U) = gaugeAct g (expMul (0 + Lib.SUChart.adF g A) U) := by
    funext e
    show expSU (A e) * (g e.1 * U e * (g e.tgt)⁻¹) = g e.1 * (expSU ((0 + Lib.SUChart.adF g A) e) * U e) * (g e.tgt)⁻¹
    rw [zero_add, Lib.SUChart.adF_apply, YMFlow.Lib.SUChart.expSU_adSU, inv_inv]
    group
  rw [chF, h, hf]; rfl

/-- The coefficients in unit directions by those in the directions of the basis. -/
theorem coef_le_basis {i : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin i => Field (Torus L) (Lie N)) ℝ)
    (es : Fin i → Link (Torus L)) (Zs : Fin i → Lie N) (hZ : ∀ k, ‖Zs k‖ ≤ 1) :
    |M fun k => atLink (es k) (Zs k)| ≤ ∑ as : Fin i → LieIdx N, |M fun k => atLink (es k) (lieBasis N (as k))| := by
  rw [show (fun k => (atLink (es k) (Zs k) : Field (Torus L) (Lie N))) =
    fun k => ∑ a, inner ℝ (lieBasis N a) (Zs k) • atLink (es k) (lieBasis N a) from funext fun k => by
      rw [YMFlow.Lib.Taylor.sum_smul_atLink, (lieBasis N).sum_repr'],
    ContinuousMultilinearMap.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun as _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1, one_mul]
  exact hZ k

/-- `H - S` is gauge invariant. -/
theorem gap_inv (hA : CondLaw.PartA N ε K) (hB : CondLaw.PartB N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    GaugeInv (SmoothEnergy.gap F m hm) := fun g U => by
  unfold SmoothEnergy.gap
  rw [YMFlow.Lib.Misc.gaugeInv_energy F hA hB m hm g U, YMFlow.Lib.Majorant.gaugeInv_S F m hm g U]

/-- The sum of the coordinate derivatives of `H - S` at the links of `X`. -/
def gapQ (F : Flow K) (m : ℕ) (hm : F.Def m) (X : Finset (Link (Torus (F.side m)))) (U : Field (Torus (F.side m)) (SU N)) :
    ℝ := ∑ q : (i : Finset.Icc 1 3) × ((Fin i.1 → X) × (Fin i.1 → LieIdx N)),
      |iteratedFDeriv ℝ q.1.1 (fun A : Field (Torus (F.side m)) (Lie N) => SmoothEnergy.gap F m hm (expMul A U)) 0
        fun k => atLink (q.2.1 k).1 (lieBasis N (q.2.2 k))|

/-- **The coefficients of `H - S` at `gV`.** -/
theorem gap_coef (hA : CondLaw.PartA N ε K) (hB : CondLaw.PartB N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (hck : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ) (X : Finset (Link (Torus (F.side m))))
    (g : Gauge (Torus (F.side m)) N) (U : Field (Torus (F.side m)) (SU N)) (i : ℕ) (h1 : 1 ≤ i) (h3 : i ≤ 3)
    (es : Fin i → Link (Torus (F.side m))) (he : ∀ k, es k ∈ X) (Ys : Fin i → Lie N) (hY : ∀ k, ‖Ys k‖ ≤ 1) :
    |iteratedFDeriv ℝ i (chF (SmoothEnergy.gap F m hm) (gaugeAct g U)) 0 fun k => atLink (es k) (Ys k)| ≤
      gapQ F m hm X U := by
  have hc : ContDiffAt ℝ i (chF (SmoothEnergy.gap F m hm) U) (0 + Lib.SUChart.adF g 0) := by
    rw [map_zero, zero_add]; exact (chF_smooth hck U).of_le (by exact_mod_cast h3)
  rw [show chF (SmoothEnergy.gap F m hm) (gaugeAct g U) = fun A => chF (SmoothEnergy.gap F m hm) U (0 + Lib.SUChart.adF g A) from
    funext fun A => chF_gauge (gap_inv hA hB F m hm) g U A, iteratedFDeriv_affine (Lib.SUChart.adF g) 0 hc]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Lib.SUChart.adF_atLink, map_zero, zero_add]
  refine (coef_le_basis _ es _ fun k => ?_).trans ?_
  · rw [YMFlow.Lib.SUChart.norm_adSU]; exact hY k
  · unfold gapQ
    rw [Fintype.sum_sigma]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Finset.Icc 1 3 =>
      ∑ q : (Fin j.1 → X) × (Fin j.1 → LieIdx N),
        |iteratedFDeriv ℝ j.1 (fun A : Field (Torus (F.side m)) (Lie N) => SmoothEnergy.gap F m hm (expMul A U)) 0
          fun k => atLink (q.1 k).1 (lieBasis N (q.2 k))|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨i, Finset.mem_Icc.2 ⟨h1, h3⟩⟩ : Finset.Icc 1 3)))
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun c : Fin i → X => ∑ as : Fin i → LieIdx N,
      |iteratedFDeriv ℝ i (fun A : Field (Torus (F.side m)) (Lie N) => SmoothEnergy.gap F m hm (expMul A U)) 0
          fun k => atLink (c k).1 (lieBasis N (as k))|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ fun k => ⟨es k, he k⟩)

end YMFlow.M2.Proofs.OnEvent
