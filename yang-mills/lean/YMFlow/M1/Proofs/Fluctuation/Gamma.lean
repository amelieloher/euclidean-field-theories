module

public import YMFlow.M1.Proofs.Fluctuation.Mcoer
public import YMFlow.M1.Proofs.Fluctuation.Op
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# `Γ = M⁻¹` on the free links from the Combes–Thomas bound (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- `e^{ν't} - 1 ≤ (2ν'/ν) e^{νt}` for `2ν' ≤ ν`. -/
theorem exp_sub_one_le_a {ν ν' t : ℝ} (hν : 0 < ν) (hν' : 0 ≤ ν') (h2 : 2 * ν' ≤ ν) (ht : 0 ≤ t) :
    Real.exp (ν' * t) - 1 ≤ 2 * ν' / ν * Real.exp (ν * t) := by
  have h1 : Real.exp (ν' * t) - 1 ≤ ν' * t * Real.exp (ν' * t) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(ν' * t))) (Real.exp_pos (ν' * t)).le
    have hx : Real.exp (-(ν' * t)) * Real.exp (ν' * t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h2' : ν * t / 2 + 1 ≤ Real.exp (ν * t / 2) := Real.add_one_le_exp _
  have h3 : t ≤ 2 / ν * Real.exp (ν * t / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]; nlinarith
  have h4 : Real.exp (ν * t / 2) * Real.exp (ν' * t) ≤ Real.exp (ν * t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h5 : 0 ≤ 2 * ν' / ν := by positivity
  calc Real.exp (ν' * t) - 1 ≤ ν' * t * Real.exp (ν' * t) := h1
    _ ≤ ν' * (2 / ν * Real.exp (ν * t / 2)) * Real.exp (ν' * t) := by gcongr
    _ = 2 * ν' / ν * (Real.exp (ν * t / 2) * Real.exp (ν' * t)) := by ring
    _ ≤ 2 * ν' / ν * Real.exp (ν * t) := mul_le_mul_of_nonneg_left h4 h5

/-- The pointwise bound in the Combes–Thomas hypothesis. -/
theorem ct_point (p : BlockParams) {K : Kern} {ν a c : ℝ} (hν : 0 < ν) (ha : 0 < a) (h2 : 2 * a ≤ ν)
    (hR : a * (2 * Lib.Resolvent.RT p) ≤ 1) (hc : 0 < c) (e e' : Link ℤ) :
    |c⁻¹ * Mker p K e e'| * (Real.exp (a * ldist e e') - 1) ≤
      c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist e e') * |K e e'|) + 4 * Lib.Resolvent.RT p * a * |ttk p e e'|) := by
  set d : ℝ := (ldist e e' : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hE : 0 ≤ Real.exp (a * d) - 1 := by
    have := Real.one_le_exp (mul_nonneg ha.le hd); linarith
  have hK : |K e e'| * (Real.exp (a * d) - 1) ≤ 2 * a / ν * (Real.exp (ν * d) * |K e e'|) := by
    have := exp_sub_one_le_a hν ha.le h2 hd
    have := mul_le_mul_of_nonneg_left this (abs_nonneg (K e e'))
    linarith
  have hT : |ttk p e e'| * (Real.exp (a * d) - 1) ≤ 4 * Lib.Resolvent.RT p * a * |ttk p e e'| := by
    by_cases h0 : ttk p e e' = 0
    · rw [h0]; simp
    · have hr : (ldist e e' : ℝ) ≤ 2 * Lib.Resolvent.RT p := by exact_mod_cast ttk_range p h0
      have had : |a * d| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg ha.le hd)]
        exact (mul_le_mul_of_nonneg_left hr ha.le).trans hR
      have h3 := (le_abs_self _).trans (Real.abs_exp_sub_one_le had)
      rw [abs_of_nonneg (mul_nonneg ha.le hd)] at h3
      have h4 : Real.exp (a * d) - 1 ≤ 4 * Lib.Resolvent.RT p * a := by nlinarith
      have := mul_le_mul_of_nonneg_left h4 (abs_nonneg (ttk p e e'))
      linarith
  rw [abs_mul, abs_of_pos (inv_pos.2 hc), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
  have hM : |Mker p K e e'| ≤ |K e e'| + |ttk p e e'| := by
    rw [Mker_eq]; exact abs_add_le _ _
  calc |Mker p K e e'| * (Real.exp (a * d) - 1) ≤ (|K e e'| + |ttk p e e'|) * (Real.exp (a * d) - 1) :=
        mul_le_mul_of_nonneg_right hM hE
    _ ≤ _ := by rw [add_mul]; exact add_le_add hK hT

/-- The row sum in the Combes–Thomas hypothesis. -/
theorem ct_sum (p : BlockParams) (hb : 1 ≤ p.b) {K : Kern} {ν η a c : ℝ} (hν : 0 < ν) (hη : 0 < η)
    (hK : K.wnorm ν ≤ ENNReal.ofReal η⁻¹) (ha : 0 < a) (hc : 0 < c)
    (had : a ≤ c / (2 * (2 * η⁻¹ / ν + 4 * Lib.Resolvent.RT p * SttB p) + 1)) (e : Link ℤ) :
    Summable (fun e' => c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist e e') * |K e e'|) +
        4 * Lib.Resolvent.RT p * a * |ttk p e e'|)) ∧
    ∑' e', c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist e e') * |K e e'|) +
        4 * Lib.Resolvent.RT p * a * |ttk p e e'|) ≤ 1 / 2 := by
  obtain ⟨hs1, hl1⟩ := Lib.OneStep.wrow (inv_pos.2 hη).le hK e
  obtain ⟨hs2, hl2⟩ := ttk_row p hb e
  have hs := ((hs1.mul_left (2 * a / ν)).add (hs2.mul_left (4 * Lib.Resolvent.RT p * a))).mul_left c⁻¹
  refine ⟨hs, ?_⟩
  rw [tsum_mul_left, Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left,
    tsum_mul_left]
  set D := 2 * η⁻¹ / ν + 4 * Lib.Resolvent.RT p * SttB p
  have hD : 0 ≤ D := by have := SttB_nonneg p; positivity
  have h1 : 2 * a / ν * ∑' e', Real.exp (ν * ldist e e') * |K e e'| +
      4 * Lib.Resolvent.RT p * a * ∑' e', |ttk p e e'| ≤ a * D := by
    have := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ 2 * a / ν)
    have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ 4 * Lib.Resolvent.RT p * a)
    have e1 : a * D = 2 * a / ν * η⁻¹ + 4 * Lib.Resolvent.RT p * a * SttB p := by
      simp only [D]; ring
    linarith
  have h2 : a * D ≤ c / 2 := by
    have h3 := mul_le_mul_of_nonneg_right had hD
    have h4 : c / (2 * D + 1) * D ≤ c / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  calc c⁻¹ * (2 * a / ν * ∑' e', Real.exp (ν * ldist e e') * |K e e'| +
      4 * Lib.Resolvent.RT p * a * ∑' e', |ttk p e e'|) ≤ c⁻¹ * (c / 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.2 hc).le
    _ = 1 / 2 := by field_simp

/-- **`Γ` from Combes–Thomas.** For `0 < η ≤ 1`, `ν > 0` there are `c, a > 0` such that for every `K`
of the class there is a kernel `Γ` vanishing on the tree, symmetric, with
`|Γ(e,e')| ≤ 2c⁻¹e^{-a|e-e'|}`, `MΓ = 1` on the free links, and `M ≥ c` on the free square summable
fields. -/
theorem gamma_ct (p : BlockParams) (hg : TbGrad p) (hcyc : Cycles.For ℝ) (hb : 1 ≤ p.b)
    (hCT : CombesThomas.Stmt) {η ν : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν : 0 < ν) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ K : Kern, InClass η ν K → ∃ Γ : Kern,
      (∀ e e', inTree p.b e ∨ inTree p.b e' → Γ e e' = 0) ∧
      (∀ e e', Γ e e' = Γ e' e) ∧
      (∀ e e', |Γ e e'| ≤ 2 * c⁻¹ * Real.exp (-(a * ldist e e'))) ∧
      (∀ e e'', ¬ inTree p.b e → ¬ inTree p.b e'' →
        ∑' e', Mker p K e e' * Γ e' e'' = if e = e'' then 1 else 0) ∧
      (∀ x : Field ℤ ℝ, Memℓ2 x → (∀ e, inTree p.b e → x e = 0) →
        c * ∑' e, x e ^ 2 ≤ ∑' e, x e * Lib.Misc.kact (Mker p K) x e) := by
  classical
  obtain ⟨C0, hC0, hfin⟩ := M_fin_coercive p hg hcyc hb
  set c := η / C0 with hc_def
  have hc : 0 < c := div_pos hη hC0
  set D := 2 * η⁻¹ / ν + 4 * Lib.Resolvent.RT p * SttB p
  have hD : 0 ≤ D := by have := SttB_nonneg p; positivity
  set a := min (ν / 2) (min (1 / (2 * (Lib.Resolvent.RT p : ℝ) + 1)) (c / (2 * D + 1))) with ha_def
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha1 : 2 * a ≤ ν := by
    have := min_le_left (ν / 2) (min (1 / (2 * (Lib.Resolvent.RT p : ℝ) + 1)) (c / (2 * D + 1))); linarith
  have ha2 : a * (2 * Lib.Resolvent.RT p) ≤ 1 := by
    have h : a ≤ 1 / (2 * (Lib.Resolvent.RT p : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have ha3 : a ≤ c / (2 * D + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, a, hc, ha, fun K hK => ?_⟩
  set I := Free p.b
  set S := η⁻¹ + SttB p
  have hS : 0 ≤ S := by have := SttB_nonneg p; positivity
  have hrow : Lib.Misc.RowB (restr I (Mker p K)) S :=
    rowB_restr I (M_row p hb hν.le (inv_pos.2 hη).le hK.wnorm_le)
  have hcol : Lib.Misc.RowB (Lib.Misc.ktr (restr I (Mker p K))) S :=
    rowB_restr I (M_col p hb hν.le (inv_pos.2 hη).le hK.wnorm_le)
  set Mop := Lib.Misc.kop (restr I (Mker p K)) hS hS hrow hcol
  have hsymX : ∀ i j : I, restr I (Mker p K) i j = restr I (Mker p K) j i := fun i j =>
    M_symm p hK.isSymm i j
  have hcoer : ∀ x : Lib.Misc.L2 I, c * ‖x‖ ^ 2 ≤ inner ℝ x (Mop x) :=
    kop_coercive _ hS hS hrow hcol (hfin η K hη hη1 fun A => (hK.quad_bounds A).1)
  set Y : Lib.Misc.L2 I →L[ℝ] Lib.Misc.L2 I := c⁻¹ • Mop
  have hYs : ∀ x y : Lib.Misc.L2 I, inner ℝ (Y x) y = inner ℝ x (Y y) := fun x y => by
    simp only [Y, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [Lib.Misc.kop_symm _ hS hS hrow hcol hsymX]
  have hY1 : ∀ x : Lib.Misc.L2 I, ‖x‖ ^ 2 ≤ inner ℝ x (Y x) := fun x => by
    simp only [Y, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right]
    rw [le_inv_mul_iff₀ hc]; exact hcoer x
  have hYapp : ∀ (z : Lib.Misc.L2 I) (i : I), (Y z) i = c⁻¹ * ∑' j : I, Mker p K i j * z j := fun z i => by
    simp only [Y, FunLike.coe_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hentry : ∀ e e' : I, CombesThomas.entry Y e e' = c⁻¹ * Mker p K e e' := fun e e' => by
    unfold CombesThomas.entry
    rw [lp.inner_single_left, hYapp, tsum_eq_single e']
    · simp
    · intro j hj; rw [lp.single_apply_ne _ _ _ hj, mul_zero]
  have hsum : ∀ e : I, ∑' e' : I, ENNReal.ofReal (|CombesThomas.entry Y e e'| *
      (Real.exp (a * (ldist (e : Link ℤ) (e' : Link ℤ) : ℝ)) - 1)) ≤ 2⁻¹ := fun e => by
    obtain ⟨hs, hle⟩ := ct_sum p hb hν hη hK.wnorm_le ha hc ha3 e
    have h0 : ∀ e' : Link ℤ, 0 ≤ c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist (e : Link ℤ) e') *
        |K e e'|) + 4 * Lib.Resolvent.RT p * a * |ttk p e e'|) := fun e' => by positivity
    calc _ ≤ ∑' e' : I, ENNReal.ofReal (c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist (e : Link ℤ)
            (e' : Link ℤ)) * |K e e'|) + 4 * Lib.Resolvent.RT p * a * |ttk p e e'|)) :=
          ENNReal.tsum_le_tsum fun e' => ENNReal.ofReal_le_ofReal (by
            rw [hentry]; exact ct_point p hν ha ha1 ha2 hc e e')
      _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal (c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist (e : Link ℤ) e') *
            |K e e'|) + 4 * Lib.Resolvent.RT p * a * |ttk p e e'|)) :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = ENNReal.ofReal (∑' e' : Link ℤ, c⁻¹ * (2 * a / ν * (Real.exp (ν * ldist (e : Link ℤ) e') *
            |K e e'|) + 4 * Lib.Resolvent.RT p * a * |ttk p e e'|)) := (ENNReal.ofReal_tsum_of_nonneg h0 hs).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hle
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  obtain ⟨Z, hYZ, -, hZb⟩ := hCT I Y a hYs hY1 ha hsum
  have hYZx : ∀ x : Lib.Misc.L2 I, Y (Z x) = x := fun x => by
    have := congrArg (fun T : Lib.Misc.L2 I →L[ℝ] Lib.Misc.L2 I => T x) hYZ
    simpa using this
  have hZs : ∀ x y : Lib.Misc.L2 I, inner ℝ (Z x) y = inner ℝ x (Z y) := fun x y => by
    calc inner ℝ (Z x) y = inner ℝ (Z x) (Y (Z y)) := by rw [hYZx]
      _ = inner ℝ (Y (Z x)) (Z y) := (hYs _ _).symm
      _ = inner ℝ x (Z y) := by rw [hYZx]
  have hZe : ∀ i j : I, CombesThomas.entry Z i j = CombesThomas.entry Z j i := fun i j => by
    unfold CombesThomas.entry
    rw [← hZs, real_inner_comm]
  have hZapp : ∀ i j : I, (Z (lp.single 2 j 1)) i = CombesThomas.entry Z i j := fun i j => by
    unfold CombesThomas.entry
    rw [lp.inner_single_left]; simp
  let Γ : Kern := fun e e' => if h : ¬ inTree p.b e ∧ ¬ inTree p.b e' then
      c⁻¹ * CombesThomas.entry Z ⟨e, h.1⟩ ⟨e', h.2⟩ else 0
  have hΓ0 : ∀ e e', inTree p.b e ∨ inTree p.b e' → Γ e e' = 0 := fun e e' h => by
    simp only [Γ]; rw [dif_neg]; tauto
  refine ⟨Γ, hΓ0, ?_, ?_, ?_, ?_⟩
  · intro e e'
    by_cases h : ¬ inTree p.b e ∧ ¬ inTree p.b e'
    · simp only [Γ]; rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, hZe]
    · rw [hΓ0 e e' (by tauto), hΓ0 e' e (by tauto)]
  · intro e e'
    by_cases h : ¬ inTree p.b e ∧ ¬ inTree p.b e'
    · simp only [Γ]; rw [dif_pos h, abs_mul, abs_of_pos (inv_pos.2 hc)]
      have := hZb ⟨e, h.1⟩ ⟨e', h.2⟩
      calc c⁻¹ * |CombesThomas.entry Z ⟨e, h.1⟩ ⟨e', h.2⟩| ≤
          c⁻¹ * (2 * Real.exp (-(a * ldist e e'))) := mul_le_mul_of_nonneg_left this (inv_pos.2 hc).le
        _ = _ := by ring
    · rw [hΓ0 e e' (by tauto), abs_zero]; positivity
  · intro e e'' he he''
    set k : I := ⟨e'', he''⟩
    set i : I := ⟨e, he⟩
    have h2 := congrArg (fun w : Lib.Misc.L2 I => w i) (hYZx (lp.single 2 k 1))
    simp only at h2
    rw [hYapp, lp.single_apply, Pi.single_apply] at h2
    have hsupp : Function.support (fun e' => Mker p K e e' * Γ e' e'') ⊆ I := fun e' h' ht => by
      apply h'; simp only; rw [hΓ0 e' e'' (Or.inl ht), mul_zero]
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have h3 : ∀ j : I, Mker p K e j * Γ j e'' = c⁻¹ * (Mker p K i j * (Z (lp.single 2 k 1)) j) :=
      fun j => by
        simp only [Γ]; rw [dif_pos ⟨j.2, he''⟩, hZapp]; ring
    rw [tsum_congr h3, tsum_mul_left, h2]
    simp only [i, k, Subtype.mk.injEq]
  · intro x hx hfree
    have hxI : Memℓp (fun i : I => x i) 2 := Lib.Misc.memℓp_two_iff.2 (hx.subtype I)
    set xI : Lib.Misc.L2 I := ⟨fun i => x i, hxI⟩
    have hsub : ∀ F : Link ℤ → ℝ, (∀ e, inTree p.b e → F e = 0) → ∑' i : I, F i = ∑' e, F e :=
      fun F hF => tsum_subtype_eq_of_support_subset fun e he ht => he (hF e ht)
    have h1 := hcoer xI
    rw [Lib.Misc.L2.norm_sq, Lib.Misc.inner_kop] at h1
    have hk : ∀ i : I, Lib.Misc.kact (restr I (Mker p K)) xI i = Lib.Misc.kact (Mker p K) x i := fun i =>
      hsub (fun e => Mker p K i e * x e) fun e he => by rw [hfree e he, mul_zero]
    have e1 : ∑' i : I, xI i ^ 2 = ∑' e, x e ^ 2 :=
      hsub (fun e => x e ^ 2) fun e he => by rw [hfree e he]; ring
    have e2 : ∑' i : I, xI i * Lib.Misc.kact (restr I (Mker p K)) xI i = ∑' e, x e * Lib.Misc.kact (Mker p K) x e := by
      rw [← hsub (fun e => x e * Lib.Misc.kact (Mker p K) x e) fun e he => by rw [hfree e he, zero_mul]]
      exact tsum_congr fun i => by rw [hk]
    rw [e1, e2] at h1
    exact h1

end YMFlow.M1.Fluctuation
