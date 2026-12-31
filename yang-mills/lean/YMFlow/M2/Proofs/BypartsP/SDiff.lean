module

public import YMFlow.M2.Proofs.BypartsP.Delta
public import YMFlow.M2.Proofs.BypartsP.SliceD
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Torus.Torus08

/-!
# BypartsP, helper: `S_m`, `S̄_m`, `H_m` are `C¹` in all the links of the torus

`E_X` depends on the links of `X` and is `C⁶` there, so its chart in all the links is `C⁶`. A symmetry of the
torus acts on the chart through a linear map (`(exp(a)U)⁻¹ = exp(-Ad_{U⁻¹}a) U⁻¹` at a reversed link), so the
terms `E_X(θ_t U^σ)` of `Ē_m` are `C⁶` in all the links, and so are `S = βW̃ + E`, `S̄ = βW̃ + Ē`, and
`H = (H - S) + S` (Statement 5.10).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-! ## Charts in all the links -/

/-- The restriction `b ↦ (b_e)_{e ∈ X}`. -/
def restrL (L : ℕ+) (X : Finset (Link (Torus L))) : (Lib.Torus.UL L → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b e => b ⟨e.1, Finset.mem_univ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem isCk_univ_of_dep {k : WithTop ℕ∞} {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hd : DependsOn f (X : Set (Link (Torus L)))) (hk : IsCk k f X) : IsCk k f (Lib.Torus.UL L) := by
  intro U
  have e : chart f (Lib.Torus.UL L) U = chart f X U ∘ restrL L X := by
    funext b
    unfold chart
    apply hd
    intro e he
    have he' : e ∈ X := he
    simp only [expMul, extendZero, dif_pos he', dif_pos (Finset.mem_univ _)]
    rfl
  rw [e]
  have h0 : restrL (N := N) L X 0 = 0 := map_zero _
  exact (by rw [h0]; exact hk U : ContDiffAt ℝ k (chart f X U) (restrL L X 0)).comp 0
    (restrL L X).contDiff.contDiffAt

theorem isCk_add {k : WithTop ℕ∞} {f g : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f (Lib.Torus.UL L))
    (hg : IsCk k g (Lib.Torus.UL L)) : IsCk k (fun U => f U + g U) (Lib.Torus.UL L) := fun U =>
  (hf U).add (hg U)

theorem isCk_sub {k : WithTop ℕ∞} {f g : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f (Lib.Torus.UL L))
    (hg : IsCk k g (Lib.Torus.UL L)) : IsCk k (fun U => f U - g U) (Lib.Torus.UL L) := fun U =>
  (hf U).sub (hg U)

theorem isCk_const_mul {k : WithTop ℕ∞} {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f (Lib.Torus.UL L))
    (a : ℝ) : IsCk k (fun U => a * f U) (Lib.Torus.UL L) := fun U =>
  (hf U).const_smul a

theorem isCk_const {k : WithTop ℕ∞} (a : ℝ) : IsCk k (fun _ : Field (Torus L) (SU N) => a) (Lib.Torus.UL L) :=
  fun _ => contDiffAt_const

theorem isCk_sum {k : WithTop ℕ∞} {ι : Type*} (s : Finset ι) {f : ι → Field (Torus L) (SU N) → ℝ}
    (hf : ∀ i ∈ s, IsCk k (f i) (Lib.Torus.UL L)) : IsCk k (fun U => ∑ i ∈ s, f i U) (Lib.Torus.UL L) := by
  intro U
  have e : chart (fun U => ∑ i ∈ s, f i U) (Lib.Torus.UL L) U = fun b => ∑ i ∈ s, chart (f i) (Lib.Torus.UL L) U b := by
    funext b; rfl
  rw [e]
  exact ContDiffAt.sum fun i hi => hf i hi U

/-! ## Translations and symmetries -/

/-- The chart parameters of a translated field. -/
def transL (L : ℕ+) (t : Pt (Torus L)) : (Lib.Torus.UL L → Lie N) →L[ℝ] (Lib.Torus.UL L → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b e => b ⟨(e.1.1 + t, e.1.2), Finset.mem_univ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem isCk_translate {k : WithTop ℕ∞} {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f (Lib.Torus.UL L))
    (t : Pt (Torus L)) : IsCk k (fun U => f (translate t U)) (Lib.Torus.UL L) := by
  intro U
  have e : chart (fun U => f (translate t U)) (Lib.Torus.UL L) U = chart f (Lib.Torus.UL L) (translate t U) ∘ transL L t := by
    funext b
    unfold chart
    simp only [Function.comp]
    congr 1
    funext e
    simp only [translate, expMul, extendZero, dif_pos (Finset.mem_univ _), transL]
    rfl
  rw [e]
  have h0 : transL (N := N) L t 0 = 0 := map_zero _
  exact (by rw [h0]; exact hf _ : ContDiffAt ℝ k (chart f (Lib.Torus.UL L) (translate t U)) (transL L t 0)).comp 0
    (transL L t).contDiff.contDiffAt

/-- The chart parameters of a field pulled back by a symmetry: at a reversed link `-Ad_{U_f⁻¹} a_f`. -/
def pullL (Θ : Sym (Torus L)) (U : Field (Torus L) (SU N)) :
    (Lib.Torus.UL L → Lie N) →L[ℝ] (Lib.Torus.UL L → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b e => if (Θ.applyLink e.1).2 then b ⟨(Θ.applyLink e.1).1, Finset.mem_univ _⟩ else
        -adSU (U (Θ.applyLink e.1).1)⁻¹ (b ⟨(Θ.applyLink e.1).1, Finset.mem_univ _⟩)
      map_add' := fun b b' => by
        funext e
        simp only [Pi.add_apply]
        split_ifs
        · rfl
        · rw [Lib.SUChart.adSU_add, neg_add]
      map_smul' := fun r b => by
        funext e
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rfl
        · rw [Lib.SUChart.adSU_smul, smul_neg] }

theorem expSU_neg_adSU (V : SU N) (X : Lie N) : expSU (-adSU V X) = V * (expSU X)⁻¹ * V⁻¹ := by
  have h1 : expSU (-adSU V X) * expSU (adSU V X) = 1 := Lib.SUChart.expSU_neg_mul _
  rw [Lib.SUChart.expSU_adSU] at h1
  have h2 : expSU (-adSU V X) = (V * expSU X * V⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [h2]; group

theorem pull_expMul (Θ : Sym (Torus L)) (U : Field (Torus L) (SU N)) (b : Lib.Torus.UL L → Lie N) :
    Θ.pull (expMul (extendZero (Lib.Torus.UL L) b) U) =
      expMul (extendZero (Lib.Torus.UL L) (pullL Θ U b)) (Θ.pull U) := by
  funext e
  simp only [Sym.pull, expMul, extendZero, dif_pos (Finset.mem_univ _), pullL]
  change _ = expSU (if (Θ.applyLink e).2 then _ else _) * _
  by_cases h : (Θ.applyLink e).2
  · simp only [h, if_true]
  · simp only [h, if_false, Bool.false_eq_true]
    rw [expSU_neg_adSU, inv_inv]
    group

theorem isCk_pull {k : WithTop ℕ∞} {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f (Lib.Torus.UL L))
    (Θ : Sym (Torus L)) : IsCk k (fun U => f (Θ.pull U)) (Lib.Torus.UL L) := by
  intro U
  have e : chart (fun U => f (Θ.pull U)) (Lib.Torus.UL L) U = chart f (Lib.Torus.UL L) (Θ.pull U) ∘ pullL Θ U := by
    funext b
    unfold chart
    simp only [Function.comp, pull_expMul]
  rw [e]
  have h0 : pullL (N := N) Θ U 0 = 0 := map_zero _
  exact (by rw [h0]; exact hf _ : ContDiffAt ℝ k (chart f (Lib.Torus.UL L) (Θ.pull U)) (pullL Θ U 0)).comp 0
    (pullL Θ U).contDiff.contDiffAt

/-! ## The actions of a flow -/

section Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)

theorem isCk_E (X : Finset (Link (Torus (F.side m)))) :
    IsCk 6 ((F.adm m hm).E X) (Lib.Torus.UL (F.side m)) :=
  isCk_univ_of_dep ((F.adm m hm).E_dep X) ((F.adm m hm).E_smooth X)

theorem isCk_Wt : IsCk 6 (F.Wt m hm) (Lib.Torus.UL (F.side m)) := by
  have h := Lib.Torus.isCk_torusSum (L := F.side m) (F.adm m hm).W
  unfold Flow.Wt
  refine isCk_sub (fun U => ?_) (isCk_const _)
  exact (h U).of_le (Lib.Taylor.le_smooth 6)

theorem isCk_Em : IsCk 6 (F.Em m hm) (Lib.Torus.UL (F.side m)) :=
  isCk_sum Finset.univ fun X _ => isCk_E F m hm X

theorem isCk_S : IsCk 6 (F.S m hm) (Lib.Torus.UL (F.side m)) :=
  isCk_add (isCk_const_mul (isCk_Wt F m hm) _) (isCk_Em F m hm)

theorem isCk_Ebar : IsCk 6 (F.Ebar m hm) (Lib.Torus.UL (F.side m)) := by
  unfold Flow.Ebar
  refine isCk_const_mul ?_ _
  refine isCk_sum Finset.univ fun t _ => isCk_sum Finset.univ fun σ _ =>
    isCk_sum _ fun X _ => ?_
  exact isCk_pull (isCk_translate (isCk_E F m hm X) t) _

theorem isCk_Sbar : IsCk 6 (F.Sbar m hm) (Lib.Torus.UL (F.side m)) :=
  isCk_add (isCk_const_mul (isCk_Wt F m hm) _) (isCk_Ebar F m hm)

end Flow

/-- The derivative of the slice is the derivative of the chart in all the links. -/
theorem fderiv_mslice_eq_derivX {G : Field (Torus L) (SU N) → ℝ} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hG : IsCk k G (Lib.Torus.UL L)) (U : Field (Torus L) (SU N)) (e : Link (Torus L)) (Y : Lie N) :
    fderiv ℝ (Lib.Taylor.mslice G U e) 0 Y = derivX G (Lib.Torus.UL L) U 1 (fun _ => iotaU L e Y) :=
  (fderiv_mslice_apply ((hG U).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))) e Y).2

open ENNReal in
/-- **The gradient of `S - S̄`** is smaller than every power of `β_m` (Omission, `Difference`, `j' = 0`). -/
theorem omission_grad {ε : ℝ} {K : Construction N ε} (hO : M2.Omission.Difference N ε K) (u : ℝ) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
      (e : Link (Torus (F.side m))),
      ‖fderiv ℝ (Lib.Taylor.mslice (fun V => F.S m hm V - F.Sbar m hm V) U e) 0‖ ≤ C * F.βs m ^ (-u) := by
  obtain ⟨C, hC⟩ := hO 1 le_rfl u hu
  refine ⟨max C 0, le_max_right _ _, fun F m hm U e => ?_⟩
  set G := fun V => F.S m hm V - F.Sbar m hm V with hGd
  have hGk : IsCk 6 G (Lib.Torus.UL (F.side m)) := isCk_sub (isCk_S F m hm) (isCk_Sbar F m hm)
  have hb : 0 ≤ max C 0 * F.βs m ^ (-u) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith [(F.adm m hm).three_le]) _)
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun Y => ?_
  by_cases hY : Y = 0
  · simp [hY]
  have hYn : 0 < ‖Y‖ := norm_pos_iff.2 hY
  set Y₁ := ‖Y‖⁻¹ • Y with hY₁
  have hY₁n : ‖Y₁‖ ≤ 1 := by
    rw [hY₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hYn.ne']
  have key : ‖fderiv ℝ (Lib.Taylor.mslice G U e) 0 Y₁‖ ≤ max C 0 * F.βs m ^ (-u) := by
    rw [fderiv_mslice_eq_derivX (by norm_num) hGk U e Y₁]
    have h1 : (‖derivX G (Lib.Torus.UL (F.side m)) U 1 (fun _ => iotaU (F.side m) e Y₁)‖₊ : ℝ≥0∞) ≤
        grpCoef G Finset.univ U (Fin.cons e Fin.elim0 : Fin 1 → Link (Torus (F.side m))) := by
      unfold grpCoef
      refine le_iSup_of_le (fun i => Finset.mem_univ _) (le_iSup_of_le (fun _ => Y₁)
        (le_iSup_of_le (fun _ => hY₁n) (le_of_eq ?_)))
      congr 3
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have h2 := hC F m hm U e 0 (by norm_num)
    have h3 : grpCoef G Finset.univ U (Fin.cons e Fin.elim0 : Fin 1 → Link (Torus (F.side m))) ≤
        ENNReal.ofReal (C * F.βs m ^ (-u)) := by
      refine le_trans ?_ (le_trans (ENNReal.le_tsum (Fin.elim0 : Fin 0 → Link (Torus (F.side m)))) h2)
      refine le_mul_of_one_le_left' ?_
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
    have h4 := (h1.trans h3).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (Real.rpow_nonneg (by linarith [(F.adm m hm).three_le]) (-u))))
    rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs] at h4
    rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hb).1 h4
  have e1 : fderiv ℝ (Lib.Taylor.mslice G U e) 0 Y = ‖Y‖ * fderiv ℝ (Lib.Taylor.mslice G U e) 0 Y₁ := by
    rw [hY₁, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hYn.ne', one_mul]
  rw [e1, norm_mul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right key hYn.le

end YMFlow.M2.Proofs.BypartsP
