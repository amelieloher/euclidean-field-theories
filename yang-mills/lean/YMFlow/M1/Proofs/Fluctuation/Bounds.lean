module

public import YMFlow.M1.Proofs.Fluctuation.Prime
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart11

/-!
# The bounds of 4.9(i): `c ≤ Γ ≤ C`, decay of `Γ`, `J`, and `‖K'‖` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## The weighted norm from a pointwise bound -/

theorem wsum_of_decay {Y : Link ℤ → ℝ} {e : Link ℤ} {A B a ν : ℝ} (hB : 0 ≤ B)
    (ha : 0 < a) (hνa : ν ≤ a / 2)
    (h : ∀ e', |Y e'| ≤ A * (if e = e' then 1 else 0) + B * Real.exp (-a * ldist e e')) :
    Summable (fun e' => Real.exp (ν * ldist e e') * |Y e'|) ∧
      ∑' e', Real.exp (ν * ldist e e') * |Y e'| ≤ A + B * (4 * Lib.SUChart.expSum (a / 2)) := by
  classical
  have hd : (fun e' : Link ℤ => if e = e' then (1 : ℝ) else 0) = Pi.single e 1 := by
    funext e'; rw [Pi.single_apply]
    by_cases h' : e' = e
    · subst h'; simp
    · rw [if_neg (Ne.symm h'), if_neg h']
  have hδ : HasSum (fun e' : Link ℤ => if e = e' then (1 : ℝ) else 0) 1 := by
    rw [hd]; exact hasSum_pi_single e 1
  obtain ⟨hs, he⟩ := Lib.SUChart.link_exp_sum (a / 2) (by positivity) e
  have hpt : ∀ e', Real.exp (ν * ldist e e') * |Y e'| ≤
      A * (if e = e' then 1 else 0) + B * Real.exp (-(a / 2) * ldist e e') := fun e' => by
    have hd0 : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (h e') (Real.exp_pos (ν * ldist e e')).le
    refine h1.trans (le_of_eq_of_le (mul_add _ _ _) (add_le_add ?_ ?_))
    · by_cases h' : e = e'
      · subst h'; simp [Lib.Misc.ldist_self']
      · simp [h']
    · rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
      nlinarith
  have hsum : HasSum (fun e' => A * (if e = e' then 1 else 0) + B * Real.exp (-(a / 2) * ldist e e'))
      (A * 1 + B * (4 * Lib.SUChart.expSum (a / 2))) := by
    rw [← he]; exact (hδ.mul_left A).add (hs.hasSum.mul_left B)
  have h1 : Summable (fun e' => Real.exp (ν * ldist e e') * |Y e'|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hsum.summable
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hsum.summable).trans (le_of_eq ?_)⟩
  rw [hsum.tsum_eq, mul_one]

/-- A kernel bounded by `A δ + B e^{-a|e-e'|}` has `‖X‖_ν ≤ A + 4B S(a/2)` for `ν ≤ a/2`. -/
theorem wnorm_of_decay {X : Kern} {A B a ν : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hνa : ν ≤ a / 2)
    (h : ∀ e e', |X e e'| ≤ A * (if e = e' then 1 else 0) + B * Real.exp (-a * ldist e e')) :
    X.wnorm ν ≤ ENNReal.ofReal (A + B * (4 * Lib.SUChart.expSum (a / 2))) := by
  refine Lib.Misc.wnorm_le_of (fun e => wsum_of_decay hB ha hνa (h e)) fun e => ?_
  have h' : ∀ e', |X e' e| ≤ A * (if e = e' then 1 else 0) + B * Real.exp (-a * ldist e e') :=
    fun e' => by
      have := h e' e
      rw [ldist_comm] at this
      by_cases hh : e = e'
      · subst hh; exact this
      · rwa [if_neg (Ne.symm hh), if_neg hh] at *
  have := wsum_of_decay hB ha hνa h'
  simp only [ldist_comm e] at this
  exact this

/-! ## The bounds for one step -/

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem kop_norm_le {ι : Type} (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hX : Lib.Misc.RowB X S) (hX' : Lib.Misc.RowB (Lib.Misc.ktr X) S') (x : Lib.Misc.L2 ι) :
    ‖Lib.Misc.kop X hS hS' hX hX' x‖ ≤ Real.sqrt (S * S') * ‖x‖ :=
  (Lib.Misc.kop X hS hS' hX hX').le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) x

theorem Mop_norm_le (x : Lib.Misc.LL) : ‖D.Mop x‖ ≤ D.SM * ‖x‖ := by
  have := kop_norm_le (Mker p K) D.SM_nonneg D.SM_nonneg D.Mrow D.Mcol x
  rwa [Real.sqrt_mul_self D.SM_nonneg] at this

/-- `c ≤ Γ ≤ C` on the free fields (in `ℓ²`). -/
theorem gamma_bounds (g : Lib.Misc.LL) (hg : IsFree p g) :
    D.c / D.SM ^ 2 * ‖g‖ ^ 2 ≤ inner ℝ g (D.Γop g) ∧ inner ℝ g (D.Γop g) ≤ D.c⁻¹ * ‖g‖ ^ 2 := by
  set h := D.Γop g
  have hhf : IsFree p h := D.Γop_free g
  have e1 : inner ℝ h (D.Mop h) = inner ℝ g h := by
    rw [D.inner_MΓ h g hhf, real_inner_comm]
  have hco := D.coerLL h hhf
  rw [e1] at hco
  have hgg : ‖g‖ ^ 2 = inner ℝ g (D.Mop h) := by
    rw [D.inner_MΓ g g hg, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ inner ℝ g h := (mul_nonneg D.hc.le (sq_nonneg _)).trans hco
  -- `‖g‖ ≤ SM ‖h‖`
  have hg1 : ‖g‖ ≤ D.SM * ‖h‖ := by
    have h1 : ‖g‖ ^ 2 ≤ ‖g‖ * (D.SM * ‖h‖) := by
      rw [hgg]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (D.Mop_norm_le h) (norm_nonneg _))
    by_cases h0 : ‖g‖ = 0
    · rw [h0]; exact mul_nonneg D.SM_nonneg (norm_nonneg _)
    · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- `‖h‖ ≤ ‖g‖ / c`
  have hgh : inner ℝ g h ≤ ‖g‖ * ‖h‖ := real_inner_le_norm _ _
  have hh1 : D.c * ‖h‖ ≤ ‖g‖ := by
    by_cases h0 : ‖h‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  constructor
  · by_cases hS : D.SM = 0
    · rw [hS]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        zero_mul]; exact hnn
    · have hSp : 0 < D.SM := lt_of_le_of_ne D.SM_nonneg (Ne.symm hS)
      have h2 : ‖g‖ ^ 2 ≤ D.SM ^ 2 * ‖h‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hg1 2
        rwa [mul_pow] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 D.hc.le
      have h4 := mul_le_mul_of_nonneg_left hco (sq_nonneg D.SM)
      nlinarith
  · have hc := D.hc
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    nlinarith [norm_nonneg g, norm_nonneg h]

/-- `J(e,f) = Σ_{e' ∈ readSet f} Γ(e,e') T̄(f,e')`. -/
theorem jmap_sum (e f : Link ℤ) :
    K.jmap p e f = ∑ e' ∈ Lib.Resolvent.readSet p f, D.Γ e e' * p.TbKern f e' := by
  rw [D.jmap_eq]
  unfold kmul Lib.Misc.ktr
  rw [tsum_eq_sum]
  intro e' he'
  rw [Lib.Resolvent.TbKern_eq_zero p he', mul_zero]

/-- The constant of the decay of `J`. -/
def CJ : ℝ := readCard p * (2 * D.c⁻¹ * Lib.Resolvent.Ct p * Real.exp (D.a * Lib.Resolvent.RT p))

theorem CJ_nonneg : 0 ≤ D.CJ := by
  unfold CJ; have := D.hc; have := Lib.Resolvent.Ct_nonneg p; positivity

theorem exp_shift {a : ℝ} (ha : 0 ≤ a) {d d' R : ℕ} (h : d' ≤ d + R) :
    Real.exp (-(a * d)) ≤ Real.exp (a * R) * Real.exp (-(a * d')) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (d' : ℝ) ≤ d + R := by exact_mod_cast h
  nlinarith

theorem jmap_decay (e f : Link ℤ) :
    |K.jmap p e f| ≤ D.CJ * Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1))) := by
  rw [D.jmap_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ e' ∈ Lib.Resolvent.readSet p f, |D.Γ e e' * p.TbKern f e'| ≤
      2 * D.c⁻¹ * Lib.Resolvent.Ct p * Real.exp (D.a * Lib.Resolvent.RT p) * Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1))) :=
    fun e' he' => by
      rw [abs_mul]
      have h1 := D.Γdecay e e'
      have h2 := Lib.Resolvent.abs_TbKern_le p f e'
      have h3 : pdist e.1 (coarseZ p.b f.1) ≤ ldist e e' + Lib.Resolvent.RT p :=
        (pdist_triangle _ _ _).trans (add_le_add le_rfl (Lib.Resolvent.readSet_dist p he'))
      have h4 := exp_shift D.ha.le h3
      have hc := D.hc
      have hct := Lib.Resolvent.Ct_nonneg p
      calc |D.Γ e e'| * |p.TbKern f e'| ≤ (2 * D.c⁻¹ * Real.exp (-(D.a * ldist e e'))) * Lib.Resolvent.Ct p :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ (2 * D.c⁻¹ * (Real.exp (D.a * Lib.Resolvent.RT p) *
              Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1))))) * Lib.Resolvent.Ct p := by
            gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, CJ]
  have hc := D.hc
  have : ((Lib.Resolvent.readSet p f).card : ℝ) ≤ readCard p := by exact_mod_cast card_readSet_le p f
  have h0 : 0 ≤ 2 * D.c⁻¹ * Lib.Resolvent.Ct p * Real.exp (D.a * Lib.Resolvent.RT p) *
      Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1))) := by have := Lib.Resolvent.Ct_nonneg p; positivity
  calc ((Lib.Resolvent.readSet p f).card : ℝ) * (2 * D.c⁻¹ * Lib.Resolvent.Ct p * Real.exp (D.a * Lib.Resolvent.RT p) *
        Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1)))) ≤ readCard p * (2 * D.c⁻¹ * Lib.Resolvent.Ct p *
        Real.exp (D.a * Lib.Resolvent.RT p) * Real.exp (-(D.a * pdist e.1 (coarseZ p.b f.1)))) :=
        mul_le_mul_of_nonneg_right this h0
    _ = _ := by ring

/-- The constant of the decay of `K' - 1`. -/
def CP : ℝ := readCard p * Lib.Resolvent.Ct p * D.CJ * Real.exp (D.a * Lib.Resolvent.RT p)

theorem CP_nonneg : 0 ≤ D.CP := by
  unfold CP; have := D.CJ_nonneg; have := Lib.Resolvent.Ct_nonneg p; positivity

theorem prime_decay (f f' : Link ℤ) :
    |K.prime p f f'| ≤ 1 * (if f = f' then 1 else 0) + D.CP * Real.exp (-D.a * ldist f f') := by
  rw [D.prime_eq]
  simp only
  have hsum : ∑' e, p.TbKern f e * K.jmap p e f' = ∑ e ∈ Lib.Resolvent.readSet p f, p.TbKern f e * K.jmap p e f' := by
    rw [tsum_eq_sum]; intro e he; rw [Lib.Resolvent.TbKern_eq_zero p he, zero_mul]
  rw [hsum]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold Kern.idK; split_ifs <;> simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ e ∈ Lib.Resolvent.readSet p f, |p.TbKern f e * K.jmap p e f'| ≤
      Lib.Resolvent.Ct p * (D.CJ * (Real.exp (D.a * Lib.Resolvent.RT p) * Real.exp (-(D.a * ldist f f')))) := fun e he => by
    rw [abs_mul]
    refine mul_le_mul (Lib.Resolvent.abs_TbKern_le p f e) ((D.jmap_decay e f').trans ?_) (abs_nonneg _)
      (Lib.Resolvent.Ct_nonneg p)
    refine mul_le_mul_of_nonneg_left (exp_shift D.ha.le ?_) D.CJ_nonneg
    have h1 := Lib.LatticeSym.pdist_le_coarse D.hb f.1 f'.1
    have h2 : pdist (coarseZ p.b f.1) (coarseZ p.b f'.1) ≤ pdist e.1 (coarseZ p.b f'.1) + Lib.Resolvent.RT p := by
      refine (pdist_triangle _ e.1 _).trans ?_
      rw [Lib.LatticeSym.pdist_comm' (coarseZ p.b f.1) e.1, add_comm]
      exact add_le_add le_rfl (Lib.Resolvent.readSet_dist p he)
    exact h1.trans h2
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, CP]
  have : ((Lib.Resolvent.readSet p f).card : ℝ) ≤ readCard p := by exact_mod_cast card_readSet_le p f
  have h0 : 0 ≤ Lib.Resolvent.Ct p * (D.CJ * (Real.exp (D.a * Lib.Resolvent.RT p) * Real.exp (-(D.a * ldist f f')))) := by
    have := Lib.Resolvent.Ct_nonneg p; have := D.CJ_nonneg; positivity
  calc ((Lib.Resolvent.readSet p f).card : ℝ) * (Lib.Resolvent.Ct p * (D.CJ * (Real.exp (D.a * Lib.Resolvent.RT p) *
        Real.exp (-(D.a * ldist f f'))))) ≤ readCard p * (Lib.Resolvent.Ct p * (D.CJ * (Real.exp (D.a * Lib.Resolvent.RT p) *
        Real.exp (-(D.a * ldist f f'))))) := mul_le_mul_of_nonneg_right this h0
    _ = _ := by rw [neg_mul]; ring

theorem prime_wnorm {ν : ℝ} (hνa : ν ≤ D.a / 2) :
    (K.prime p).wnorm ν ≤ ENNReal.ofReal (1 + D.CP * (4 * Lib.SUChart.expSum (D.a / 2))) :=
  wnorm_of_decay D.CP_nonneg D.ha hνa D.prime_decay

end Setup

end YMFlow.M1.Fluctuation
