module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Laplace.Laplace08
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Ward.PK1
public import YMFlow.Lib.Series.PK1
public import YMFlow.Lib.Torus.Torus09
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Ward.RL2
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.OneStep.OneStep07
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Ward.PK4
public import YMFlow.Lib.Taylor.Taylor14

/-!
# YMFlow.Lib.Resolvent.RX1

Library subject `Resolvent`: declarations used by other proofs (`Joint.Gap7.k_xi`, `Joint.KfQ_mul_fineD`)
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Alg`
- `YMFlow.M3.Proofs.Joint.Block`
- `YMFlow.M3.Proofs.Joint.Cls`
- `YMFlow.M3.Proofs.Joint.Fr`
- `YMFlow.M3.Proofs.Joint.HessSep`
- `YMFlow.M3.Proofs.Joint.QD`
- `YMFlow.M3.Proofs.Joint.Clause2`
- `YMFlow.M3.Proofs.Joint.Restr`
- `YMFlow.M3.Proofs.Joint.Djoint`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Joint.Alg`
section

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' S'' S''' : Type}

theorem mx_mul3_le (M M' M'' : LieEnd N) : YMFlow.Lib.Taylor.mx (M * M' * M'') ≤ YMFlow.Lib.Taylor.mx M * YMFlow.Lib.Taylor.mx M' * YMFlow.Lib.Taylor.mx M'' :=
  (YMFlow.Lib.Taylor.mx_mul_le _ _).trans (mul_le_mul_of_nonneg_right (YMFlow.Lib.Taylor.mx_mul_le _ _) (YMFlow.Lib.Taylor.mx_nonneg _))

/-- A family of matrices is summable when its entries are. -/
theorem summable_of_entries {ι : Type} {f : ι → LieEnd N} (h : ∀ α β, Summable fun i => f i α β) :
    Summable f :=
  Pi.summable.2 fun α => Pi.summable.2 fun β => h α β

/-- A family of matrices is summable when the sums of the absolute values of its entries are. -/
theorem summable_of_mx {ι : Type} {f : ι → LieEnd N} {g : ι → ℝ} (hg : Summable g)
    (hfg : ∀ i, YMFlow.Lib.Taylor.mx (f i) ≤ g i) : Summable f :=
  summable_of_entries fun α β =>
    Summable.of_norm_bounded hg fun i => (Real.norm_eq_abs _).le.trans ((YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (hfg i))

/-- **The triple sums of a product of three kernels converge absolutely**, at all orders and all outer sites. -/
def AbsTriple (A : TKer N S S') (B : TKer N S' S'') (C : TKer N S'' S''') : Prop :=
  ∀ (a b c : Fin 3) (s : S) (s''' : S'''),
    Summable fun p : S' × S'' => YMFlow.Lib.Taylor.mx (A a s p.1) * YMFlow.Lib.Taylor.mx (B b p.1 p.2) * YMFlow.Lib.Taylor.mx (C c p.2 s''')

theorem summable_mat_of_mulSummable {A : TKer N S S'} {B : TKer N S' S''} (h : A.MulSummable B) (a b : Fin 3)
    (s : S) (s'' : S'') : Summable fun s' => A a s s' * B b s' s'' :=
  summable_of_entries fun α β => h a b s s'' α β

section Triple

variable {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''}

private theorem triple_summable (hT : AbsTriple A B C) (a b c : Fin 3) (s : S) (s''' : S''') :
    Summable fun p : S' × S'' => A a s p.1 * B b p.1 p.2 * C c p.2 s''' :=
  summable_of_mx (hT a b c s s''') fun _ => mx_mul3_le _ _ _

/-- The two orders of summation of a triple product. -/
theorem tsum_triple (hAB : A.MulSummable B) (hBC : B.MulSummable C) (hT : AbsTriple A B C) (a b c : Fin 3)
    (s : S) (s''' : S''') :
    ∑' s'', (∑' s', A a s s' * B b s' s'') * C c s'' s''' =
      ∑' s', A a s s' * ∑' s'', B b s' s'' * C c s'' s''' := by
  have hs := triple_summable hT a b c s s'''
  have h1 : ∀ s'', (∑' s', A a s s' * B b s' s'') * C c s'' s''' =
      ∑' s', A a s s' * B b s' s'' * C c s'' s''' := fun s'' =>
    ((summable_mat_of_mulSummable hAB a b s s'').tsum_mul_right _).symm
  have h2 : ∀ s', A a s s' * ∑' s'', B b s' s'' * C c s'' s''' =
      ∑' s'', A a s s' * B b s' s'' * C c s'' s''' := fun s' => by
    rw [← (summable_mat_of_mulSummable hBC b c s' s''').tsum_mul_left]
    exact tsum_congr fun _ => (mul_assoc _ _ _).symm
  simp_rw [h1, h2]
  exact Summable.tsum_comm' (f := fun s' s'' => A a s s' * B b s' s'' * C c s'' s''') hs
    (fun s' => hs.prod_factor s') (fun s'' => hs.prod_symm.prod_factor s'')

/-- The left product summed against the third kernel is summable. -/
theorem summable_left_triple (hAB : A.MulSummable B) (hT : AbsTriple A B C) (a b c : Fin 3) (s : S)
    (s''' : S''') : Summable fun s'' => (∑' s', A a s s' * B b s' s'') * C c s'' s''' := by
  have hs := (triple_summable hT a b c s s''').prod_symm.prod
  refine hs.congr fun s'' => ?_
  rw [← (summable_mat_of_mulSummable hAB a b s s'').tsum_mul_right]
  rfl

/-- The right product, multiplied by the first kernel, is summable. -/
theorem summable_right_triple (hBC : B.MulSummable C) (hT : AbsTriple A B C) (a b c : Fin 3) (s : S)
    (s''' : S''') : Summable fun s' => A a s s' * ∑' s'', B b s' s'' * C c s'' s''' := by
  have hs := (triple_summable hT a b c s s''').prod
  refine hs.congr fun s' => ?_
  rw [← (summable_mat_of_mulSummable hBC b c s' s''').tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc _ _ _

end Triple

/-- Regrouping the orders `a + b + c = n` of a triple product. -/
private theorem fin3_regroup_left {M : Type} [AddCommMonoid M] (T : Fin 3 → Fin 3 → Fin 3 → M) (n : Fin 3) :
    (∑ k : Fin 3, ∑ c : Fin 3,
      if (k : ℕ) + c = n then ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = k then T a b c else 0 else 0) =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, if (a : ℕ) + b + c = n then T a b c else 0 := by
  fin_cases n <;> simp [Fin.sum_univ_three] <;> abel

private theorem fin3_regroup_right {M : Type} [AddCommMonoid M] (T : Fin 3 → Fin 3 → Fin 3 → M) (n : Fin 3) :
    (∑ a : Fin 3, ∑ l : Fin 3,
      if (a : ℕ) + l = n then ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then T a b c else 0 else 0) =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, if (a : ℕ) + b + c = n then T a b c else 0 := by
  fin_cases n <;> simp [Fin.sum_univ_three]

/-- **Associativity of the product of kernels** when the two inner products converge and the triple sums
converge absolutely. -/
theorem mul_assoc_of (A : TKer N S S') (B : TKer N S' S'') (C : TKer N S'' S''') (hAB : A.MulSummable B)
    (hBC : B.MulSummable C) (hT : AbsTriple A B C) : (A.mul B).mul C = A.mul (B.mul C) := by
  funext n s s'''
  have hL : (A.mul B).mul C n s s''' = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      if (a : ℕ) + b + c = n then ∑' s'', (∑' s', A a s s' * B b s' s'') * C c s'' s''' else 0 := by
    rw [← fin3_regroup_left]
    unfold TKer.mul
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hk
    · simp_rw [Finset.sum_mul]
      rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => ?_]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Summable.tsum_finsetSum fun b _ => ?_]
        · refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
        · split_ifs
          · exact summable_left_triple hAB hT a b c s s'''
          · simp only [zero_mul]; exact summable_zero
      · split_ifs
        · exact summable_left_triple hAB hT a b c s s'''
        · simp only [zero_mul]; exact summable_zero
    · rfl
  have hR : A.mul (B.mul C) n s s''' = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      if (a : ℕ) + b + c = n then ∑' s', A a s s' * ∑' s'', B b s' s'' * C c s'' s''' else 0 := by
    rw [← fin3_regroup_right]
    unfold TKer.mul
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => ?_]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Summable.tsum_finsetSum fun c _ => ?_]
        · refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
        · split_ifs
          · exact summable_right_triple hBC hT a b c s s'''
          · simp only [mul_zero]; exact summable_zero
      · split_ifs
        · exact summable_right_triple hBC hT a b c s s'''
        · simp only [mul_zero]; exact summable_zero
    · rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · exact tsum_triple hAB hBC hT a b c s s'''
  · rfl

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Block`
section

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S'' : Type}

/-- **A product over the joint links splits into the fine and the coarse parts**, entry by entry. -/
theorem mul_jlink_apply (F : TKer N S JLink) (G : TKer N JLink S'') (n : Fin 3) (s : S) (s'' : S'')
    (h1 : ∀ a b : Fin 3, Summable fun e : Link ℤ => F a s (.inl e) * G b (.inl e) s'')
    (h2 : ∀ a b : Fin 3, Summable fun e : Link ℤ => F a s (.inr e) * G b (.inr e) s'') :
    F.mul G n s s'' =
      TKer.mul (fun n s e => F n s (.inl e)) (fun n e s'' => G n (.inl e) s'') n s s'' +
        TKer.mul (fun n s e => F n s (.inr e)) (fun n e s'' => G n (.inr e) s'') n s s'' := by
  simp only [TKer.mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact Summable.tsum_sum (f := fun e : JLink => F a s e * G b e s'') (h1 a b) (h2 a b)
  · rw [add_zero]

/-- **`(a, b; c, d)(A; B) = (aA + bB; cA + dB)`.** -/
theorem jblock_mul_jcol (a b c d : TKer N (Link ℤ) (Link ℤ)) (A B : TKer N (Link ℤ) S'')
    (ha : a.MulSummable A) (hb : b.MulSummable B) (hc : c.MulSummable A) (hd : d.MulSummable B) :
    (TKer.jblock a b c d).mul (TKer.jcol A B) = TKer.jcol (a.mul A + b.mul B) (c.mul A + d.mul B) := by
  funext n e s''
  rcases e with e | e
  · exact mul_jlink_apply (TKer.jblock a b c d) (TKer.jcol A B) n (.inl e) s'' (summable_mat_of_mulSummable ha · · e s'')
      (summable_mat_of_mulSummable hb · · e s'')
  · exact mul_jlink_apply (TKer.jblock a b c d) (TKer.jcol A B) n (.inr e) s'' (summable_mat_of_mulSummable hc · · e s'')
      (summable_mat_of_mulSummable hd · · e s'')

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Cls`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

theorem one_le_cast {b : ℕ} (hb : 0 < b) : (1 : ℝ) ≤ b := by exact_mod_cast hb

/-- `1 + |x| ≤ b(1 + |b⁻¹x|)`. -/
theorem one_add_enorm4_le {b : ℕ} (hb : 0 < b) (v : Dir → ℝ) :
    1 + enorm4 v ≤ (b : ℝ) * (1 + enorm4 ((b : ℝ)⁻¹ • v)) := by
  have h1 := one_le_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [YMFlow.Lib.Misc.enorm4_smul (by positivity), mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  linarith

theorem isWt_finePt {b : ℕ} (hb : 0 < b) : IsWt (wS (N := N) (finePtSites b)) := by
  refine isWt_of (T := Unit) (x := id) (τ := fun _ => ()) (fun x y h => congrArg Prod.fst h) (C := b) fun x => ?_
  exact one_add_enorm4_le hb (ptR x)

theorem isWt_fineLink {b : ℕ} (hb : 0 < b) : IsWt (wS (N := N) (fineLinkSites b)) := by
  refine isWt_of (T := Dir) (x := fun e : Link ℤ => e.1) (τ := fun e => e.2) (fun e f h => h) (C := 2 * b)
    fun e => ?_
  have h1 := ptR_le_midpt e
  have h2 := one_add_enorm4_le hb (midpt e)
  have h3 : 0 ≤ enorm4 ((b : ℝ)⁻¹ • midpt e) := YMFlow.Lib.Misc.enorm4_nonneg _
  have h4 := one_le_cast hb
  show 1 + enorm4 (ptR e.1) ≤ 2 * (b : ℝ) * (1 + enorm4 ((b : ℝ)⁻¹ • midpt e))
  nlinarith

/-! ## Exponential decay in transport frames -/

theorem rapid_of_exp {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') : F.RapidDecay X dS dS' := by
  obtain ⟨C, c, hc, hF⟩ := h
  intro k
  refine ⟨|C| * YMFlow.Lib.Series.powA k c, fun j s s' α β => ?_⟩
  set r := enorm4 (dS.pos s - dS'.pos s')
  have hr : 0 ≤ r := YMFlow.Lib.Misc.enorm4_nonneg _
  have h1 := YMFlow.Lib.Series.pow_exp_le k hc hr
  have h2 : Real.exp (-(c / 2 * r)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hpos : 0 < (1 + r) ^ k := by positivity
  have he := Real.exp_pos (-(c * r))
  have hpA : 0 ≤ YMFlow.Lib.Series.powA k c := by
    by_contra hn
    have := mul_pos hpos he
    nlinarith [Real.exp_pos (-(c / 2 * r))]
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  calc |taylorCoeff j fun t => F.frame X dS dS' t s s' α β| ≤ C * Real.exp (-(c * r)) := hF j s s' α β
    _ ≤ |C| * Real.exp (-(c * r)) := mul_le_mul_of_nonneg_right (le_abs_self C) he.le
    _ = |C| * ((1 + r) ^ k * Real.exp (-(c * r))) * ((1 + r) ^ k)⁻¹ := by field_simp
    _ ≤ |C| * (YMFlow.Lib.Series.powA k c * 1) * ((1 + r) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hpA))
          (abs_nonneg C)) (inv_nonneg.2 hpos.le)
    _ = _ := by ring

/-- **A kernel decaying exponentially in transport frames is local.** -/
theorem ll_of_exp {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') : LL (wS dS) (wS dS') (tl F.lab) :=
  ll_of_rapid (rapid_of_exp h)

/-! ## `𝒟` on the fine lattice in coarse units -/

theorem tl_lab_apply {S S' : Type} (F : TKer N S S') (p : S × LieIdx N) (q : S' × LieIdx N) (n : Fin 3) :
    tl F.lab p q n = F n p.1 q.1 p.2 q.2 := rfl

/-- The ends of a link are at distance at most one from its midpoint. -/
theorem enorm4_end_le {e : Link ℤ} {x : Pt ℤ} (hx : x = e.1 ∨ x = e.tgt) : enorm4 (ptR x - midpt e) ≤ 1 := by
  rcases hx with rfl | rfl
  · have : ptR e.1 - midpt e = -((1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ)) := by
      funext k; simp [midpt]
    rw [this, YMFlow.Lib.Taylor.enorm4_neg]
    exact enorm4_half e.2
  · have : ptR e.tgt - midpt e = (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
      funext k
      simp only [ptR, midpt, Link.tgt, unit, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> push_cast <;> ring
    rw [this]
    exact enorm4_half e.2

theorem sg_eq_zero {e : Link ℤ} {x : Pt ℤ} (h : ¬ (x = e.1 ∨ x = e.tgt)) : YMFlow.Lib.Taylor.sg e x = 0 := by
  unfold YMFlow.Lib.Taylor.sg
  rw [not_or] at h
  rw [if_neg h.2, if_neg h.1, sub_zero]

theorem tl_Dker0_eq (X : Lie N) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    tl (Dker0 X).lab (e, α) (x, β) = YMFlow.Lib.Taylor.sg e x •
      tT fun t => YMFlow.Lib.SUChart.ex (adMat X) ((((x 1 : ℝ) - midpt e 1) * midpt e 0) * t) α β := by
  refine T3.ext fun n => ?_
  rw [tl_lab_apply, YMFlow.Lib.Taylor.Dker0_eq, T3.smul_apply, tT_apply]
  show taylorCoeff n (fun t => YMFlow.Lib.Taylor.Dm X t e x α β) = _
  simp only [YMFlow.Lib.Taylor.Dm_sg, Matrix.smul_apply, smul_eq_mul]
  exact YMFlow.Lib.Taylor.taylorCoeff_const_mul _ _ n

/-- **The entries of `𝒟`**: zero away from the ends of the link, and at most `3(1 + |m_e|)²c_A` there. -/
theorem n3_Dker0_le (X : Lie N) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    n3 (tl (Dker0 X).lab (e, α) (x, β)) ≤
      if x = e.1 ∨ x = e.tgt then 3 * (1 + enorm4 (midpt e)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) else 0 := by
  have hA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  rw [tl_Dker0_eq, n3_smul]
  split_ifs with hx
  · have hk : |((x 1 : ℝ) - midpt e 1) * midpt e 0| ≤ enorm4 (midpt e) := by
      rw [abs_mul]
      have h1 : |(x 1 : ℝ) - midpt e 1| ≤ 1 := by
        have := YMFlow.Lib.Misc.abs_le_enorm4 (ptR x - midpt e) 1
        simp only [Pi.sub_apply, ptR] at this
        exact this.trans (enorm4_end_le hx)
      have h2 := YMFlow.Lib.Misc.abs_le_enorm4 (midpt e) 0
      nlinarith [abs_nonneg ((x 1 : ℝ) - midpt e 1), abs_nonneg (midpt e 0)]
    refine (mul_le_mul (YMFlow.Lib.Laplace.abs_sg_le e x) (n3_tT_ex _ _ _ _) (n3_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    gcongr
  · rw [sg_eq_zero hx, abs_zero, zero_mul]

/-- **`𝒟` is local** on sites with the positions `b⁻¹m_e`, `b⁻¹x`. -/
theorem ll_Dker0 {b : ℕ} (hb : 0 < b) (X : Lie N) {dS : SiteData (Link ℤ)} {dS' : SiteData (Pt ℤ)}
    (h1 : ∀ e, dS.pos e = (b : ℝ)⁻¹ • midpt e) (h2 : ∀ x, dS'.pos x = (b : ℝ)⁻¹ • ptR x) :
    LL (wS dS) (wS dS') (tl (Dker0 X).lab) := by
  have hA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hb1 := one_le_cast hb
  refine ll_of_dist (m := 2) fun k => ⟨2 ^ k * (3 * (b : ℝ) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)), by positivity,
    fun p q => ?_⟩
  obtain ⟨e, α⟩ := p
  obtain ⟨x, β⟩ := q
  have hp : 1 ≤ wS dS (e, α) := wS_one_le dS _
  have hq : 1 ≤ wS dS' (x, β) := wS_one_le dS' _
  have hd := one_le_dd (dS.pos e) (dS'.pos x)
  have hn := n3_Dker0_le X e x α β
  split_ifs at hn with hx
  · have hdd : dd (dS.pos e) (dS'.pos x) ≤ 2 := by
      unfold dd
      rw [h1, h2, ← smul_sub, YMFlow.Lib.Misc.enorm4_smul (by positivity), ← YMFlow.Lib.Taylor.enorm4_neg,
        neg_sub]
      have := enorm4_end_le hx
      have hi : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
      have h0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR x - midpt e)
      nlinarith
    have hm : 1 + enorm4 (midpt e) ≤ b * wS dS (e, α) := by
      unfold wS; rw [h1]; exact one_add_enorm4_le hb _
    have hw : wS dS (e, α) ^ 2 ≤ (wS dS (e, α) * wS dS' (x, β)) ^ 2 := by
      gcongr; nlinarith
    calc n3 (tl (Dker0 X).lab (e, α) (x, β)) * dd (dS.pos e) (dS'.pos x) ^ k
        ≤ 3 * (1 + enorm4 (midpt e)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * 2 ^ k :=
          mul_le_mul hn (pow_le_pow_left₀ (by linarith) hdd k) (by positivity) (by positivity)
      _ ≤ 3 * (b * wS dS (e, α)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * 2 ^ k := by
          gcongr; linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
      _ = 2 ^ k * (3 * (b : ℝ) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)) * wS dS (e, α) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  · have h0 : n3 (tl (Dker0 X).lab (e, α) (x, β)) = 0 := le_antisymm hn (n3_nonneg _)
    rw [h0, zero_mul]
    positivity

/-- `GD` is monotone in the entries. -/
theorem GD.of_le {α β : Type} {w : α → ℝ} {v : β → ℝ} {A B : α → β → T3} (hB : GD w v B)
    (h : ∀ a b, n3 (A a b) ≤ n3 (B a b)) (hv : ∀ b, 0 ≤ v b) : GD w v A := fun K => by
  obtain ⟨m, C, hC, h1⟩ := hB K
  exact ⟨m, C, hC, fun a b => (mul_le_mul_of_nonneg_right (h a b) (pow_nonneg (hv b) K)).trans (h1 a b)⟩

/-- `LL` is monotone in the entries. -/
theorem LL.of_le {α β : Type} {w : α → ℝ} {v : β → ℝ} {A B : α → β → T3} (hB : LL w v B)
    (h : ∀ a b, n3 (A a b) ≤ n3 (B a b)) (hw : ∀ a, 0 ≤ w a) (hv : ∀ b, 0 ≤ v b) : LL w v A :=
  ⟨GD.of_le hB.1 h hv, GD.of_le hB.2 (fun b a => h a b) hw⟩

theorem wS_nonneg {S : Type} (dS : SiteData S) (p : S × LieIdx N) : 0 ≤ wS dS p :=
  zero_le_one.trans (wS_one_le dS p)

/-- **`𝒟∘` is local.** -/
theorem ll_fineD {b : ℕ} (hb : 0 < b) (X : Lie N) :
    LL (wS (fineLinkSites b)) (wS (finePtSites b)) (tl (fineD b X).lab) := by
  refine LL.of_le (ll_Dker0 hb (fineX b X) (fun _ => rfl) fun _ => rfl) (fun p q => ?_) (wS_nonneg _)
    (wS_nonneg _)
  by_cases hx : InCoarseZ b q.1
  · have : tl (fineD b X).lab p q = 0 := T3.ext fun n => by
      rw [tl_lab_apply]; simp [fineD, hx]
    rw [this, n3_zero]; exact n3_nonneg _
  · have : tl (fineD b X).lab p q = tl (Dker0 (fineX b X)).lab p q := T3.ext fun n => by
      rw [tl_lab_apply, tl_lab_apply]; simp [fineD, hx]
    rw [this]

/-! ## Products through the label matrices -/

theorem ext_lab {S S' : Type} {F G : TKer N S S'} (h : tl F.lab = tl G.lab) : F = G := by
  funext n s s'
  ext α β
  exact congrArg (fun A => A (s, α) (s', β) n) h

/-- **Associativity**, from the convergence of the four products and the exchange of the two sums. -/
theorem assoc_of {S S' S'' S''' : Type} {F : TKer N S S'} {G : TKer N S' S''} {H : TKer N S'' S'''}
    (h1 : NN F G) (h2 : NN G H) (h3 : NN (F.mul G) H) (h4 : NN F (G.mul H))
    (ht : ∀ p q, Trip (tl F.lab p) (tl G.lab) fun r => tl H.lab r q) : (F.mul G).mul H = F.mul (G.mul H) := by
  refine ext_lab ?_
  rw [NN.mul_lab h3, NN.mul_lab h1, NN.mul_lab h4, NN.mul_lab h2]
  exact mm_assoc_of ht

/-- A vector of finite support decays faster than every power. -/
theorem vd_of_fin {α : Type} {w : α → ℝ} {u : α → T3} (h : {a | u a ≠ 0}.Finite) (hw : ∀ a, 0 ≤ w a) :
    Vd w u := fun K => by
  refine ⟨∑ a ∈ h.toFinset, n3 (u a) * w a ^ K, Finset.sum_nonneg fun a _ =>
    mul_nonneg (n3_nonneg _) (pow_nonneg (hw a) K), fun a => ?_⟩
  by_cases ha : u a = 0
  · rw [ha, n3_zero, zero_mul]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (n3_nonneg _) (pow_nonneg (hw a) K)
  · exact Finset.single_le_sum (f := fun a => n3 (u a) * w a ^ K)
      (fun a _ => mul_nonneg (n3_nonneg _) (pow_nonneg (hw a) K)) (h.mem_toFinset.2 ha)

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Fr`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

section Decay

variable {S S' S'' : Type}

end Decay

/-! ## The class -/

/-- Covariant and exponentially decaying kernels between two spaces of labels. -/
structure Gd (X : Lie N) (b : ℕ) (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Prop where
  mag : F.CommMagnetic X (κ.sites b) (κ'.sites b)
  col : F.CommColourX X
  dec : F.ExpDecay X (κ.sites b) (κ'.sites b)

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.HessSep`
section

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

theorem iteratedFDeriv_sep {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {a : ℝ → E} {c : ℝ → F} (ha : ContDiffAt ℝ 2 a 0)
    (hc : ContDiffAt ℝ 2 c 0) :
    ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => B (a (τ 0)) (c (τ 1))) 0 ∧
    iteratedFDeriv ℝ 2 (fun τ : Fin 2 → ℝ => B (a (τ 0)) (c (τ 1))) 0 (fun i => Pi.single i 1) =
      B (deriv a 0) (deriv c 0) := by
  set Gf : (Fin 2 → ℝ) → ℝ := fun τ => B (a (τ 0)) (c (τ 1)) with hGf
  have ha' : ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => a (τ 0)) 0 :=
    ContDiffAt.comp (g := a) (f := fun τ : Fin 2 → ℝ => τ 0) 0 ha (contDiff_apply ℝ ℝ 0).contDiffAt
  have hc' : ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => c (τ 1)) 0 :=
    ContDiffAt.comp (g := c) (f := fun τ : Fin 2 → ℝ => τ 1) 0 hc (contDiff_apply ℝ ℝ 1).contDiffAt
  have hG : ContDiffAt ℝ 2 Gf 0 :=
    (B.contDiff.contDiffAt.comp (0 : Fin 2 → ℝ) ha').clm_apply hc'
  refine ⟨hG, ?_⟩
  set e0 : Fin 2 → ℝ := Pi.single 0 1
  set e1 : Fin 2 → ℝ := Pi.single 1 1
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ Gf) 0 e0 e1 = _
  have hD : DifferentiableAt ℝ (fderiv ℝ Gf) 0 :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fderiv ℝ Gf) 0 e0 e1 = fderiv ℝ (fun τ => fderiv ℝ Gf τ e1) 0 e0 := by
    rw [fderiv_clm_apply hD (differentiableAt_const e1)]
    simp
  rw [h1]
  -- near `0`, the derivative along `e1`
  have hGev := hG.eventually (by simp)
  have hcev : ∀ᶠ τ in 𝓝 (0 : Fin 2 → ℝ), ContDiffAt ℝ 2 c (τ 1) :=
    ((continuous_apply 1).tendsto (0 : Fin 2 → ℝ)).eventually (hc.eventually (by simp))
  have hev : (fun τ => fderiv ℝ Gf τ e1) =ᶠ[𝓝 (0 : Fin 2 → ℝ)] fun τ => B (a (τ 0)) (deriv c (τ 1)) := by
    filter_upwards [hGev, hcev] with τ hτ hcτ
    have hl : HasDerivAt (fun s : ℝ => τ + s • e1) e1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add τ
    have h2 : HasFDerivAt Gf (fderiv ℝ Gf τ) (τ + (0 : ℝ) • e1) := by
      rw [zero_smul, add_zero]; exact (hτ.differentiableAt (by norm_num)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) hl
    have hcd : HasDerivAt c (deriv c (τ 1)) (τ 1 + 0) := by
      rw [add_zero]; exact (hcτ.differentiableAt (by norm_num)).hasDerivAt
    have h4 : HasDerivAt (fun s : ℝ => B (a (τ 0)) (c (τ 1 + s))) (B (a (τ 0)) (deriv c (τ 1))) 0 :=
      (B (a (τ 0))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.comp_const_add (τ 1) 0 hcd)
    have e2 : (Gf ∘ fun s : ℝ => τ + s • e1) = fun s : ℝ => B (a (τ 0)) (c (τ 1 + s)) := by
      funext s
      simp [hGf, e1]
    rw [e2] at h3
    exact h3.unique h4
  rw [hev.fderiv_eq]
  -- now along `e0`
  set h : (Fin 2 → ℝ) → ℝ := fun τ => fderiv ℝ Gf τ e1
  have hDh : DifferentiableAt ℝ (fun τ : Fin 2 → ℝ => B (a (τ 0)) (deriv c (τ 1))) 0 := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    exact hD.clm_apply (differentiableAt_const e1)
  have hl0 : HasDerivAt (fun s : ℝ => s • e0) e0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have h5 : HasFDerivAt (fun τ : Fin 2 → ℝ => B (a (τ 0)) (deriv c (τ 1)))
      (fderiv ℝ (fun τ : Fin 2 → ℝ => B (a (τ 0)) (deriv c (τ 1))) 0) ((0 : ℝ) • e0) := by
    rw [zero_smul]; exact hDh.hasFDerivAt
  have h6 := h5.comp_hasDerivAt (0 : ℝ) hl0
  have h7 : HasDerivAt (fun s : ℝ => B (a s) (deriv c 0)) (B (deriv a 0) (deriv c 0)) 0 :=
    (B.flip (deriv c 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (ha.differentiableAt (by norm_num)).hasDerivAt
  have e3 : ((fun τ : Fin 2 → ℝ => B (a (τ 0)) (deriv c (τ 1))) ∘ fun s : ℝ => s • e0) = fun s => B (a s) (deriv c 0) := by
    funext s
    simp [e0]
  rw [e3] at h6
  exact h6.unique h7

theorem iteratedFDeriv_only0 {h : ℝ → ℝ} (hh : ContDiffAt ℝ 2 h 0) :
    ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => h (τ 0)) 0 ∧
    iteratedFDeriv ℝ 2 (fun τ : Fin 2 → ℝ => h (τ 0)) 0 (fun i => Pi.single i 1) = 0 := by
  have H := iteratedFDeriv_sep (ContinuousLinearMap.mul ℝ ℝ) hh (contDiffAt_const (c := (1 : ℝ)))
  have e : (fun τ : Fin 2 → ℝ => ContinuousLinearMap.mul ℝ ℝ (h (τ 0)) ((fun _ : ℝ => (1 : ℝ)) (τ 1))) =
      fun τ => h (τ 0) := by
    funext τ; simp
  rw [e] at H
  refine ⟨H.1, H.2.trans ?_⟩
  simp

theorem iteratedFDeriv_only1 {h : ℝ → ℝ} (hh : ContDiffAt ℝ 2 h 0) :
    ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => h (τ 1)) 0 ∧
    iteratedFDeriv ℝ 2 (fun τ : Fin 2 → ℝ => h (τ 1)) 0 (fun i => Pi.single i 1) = 0 := by
  have H := iteratedFDeriv_sep (ContinuousLinearMap.mul ℝ ℝ) (contDiffAt_const (c := (1 : ℝ))) hh
  have e : (fun τ : Fin 2 → ℝ => ContinuousLinearMap.mul ℝ ℝ ((fun _ : ℝ => (1 : ℝ)) (τ 0)) (h (τ 1))) =
      fun τ => h (τ 1) := by
    funext τ; simp
  rw [e] at H
  refine ⟨H.1, H.2.trans ?_⟩
  simp

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.QD`
section

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QSp qPt)

variable {N : ℕ} {ε : ℝ}

/-- The curve `log(e^{-sφ(x_e)} e^{s Ad(U_e)φ(x_e+e_i)})`. -/
def gCurve (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (s : ℝ) : Field ℤ (Lie N) := fun e =>
  logSU (expSU ((-s) • φ e.1) * expSU (s • adSU (U e) (φ e.tgt)))

/-- The gauge transformation `e^{-sφ}`. -/
def gG (φ : Pt ℤ → Lie N) (s : ℝ) : Gauge ℤ N := fun y => expSU ((-s) • φ y)

theorem gCurve_zero (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) : gCurve U φ 0 = 0 := by
  funext e
  simp only [gCurve, neg_zero, zero_smul, YMFlow.Lib.SUChart.expSU_zero', mul_one, YMFlow.Lib.SUChart.logSU_one]
  rfl

theorem hasDerivAt_rB_gCurve (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (p : Pt ℤ) :
    HasDerivAt (fun s => rB S p (gCurve U φ s)) (rB S p (YMFlow.Lib.Laplace.Dphi U φ)) 0 :=
  hasDerivAt_pi.2 fun _ => hasDerivAt_logSU_curve _ _

theorem gCurve_mul (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (s : ℝ) (e : Link ℤ) :
    expSU ((-s) • φ e.1) * expSU (s • adSU (U e) (φ e.tgt)) * U e = gaugeAct (gG φ s) U e := by
  simp only [gaugeAct, gG]
  rw [← YMFlow.Lib.SUChart.adSU_smul, YMFlow.Lib.SUChart.expSU_adSU, YMFlow.Lib.SUChart.expSU_inv, neg_neg]
  group

theorem tendsto_gCurve_arg (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    Tendsto (fun s : ℝ => expSU ((-s) • φ e.1) * expSU (s • adSU (U e) (φ e.tgt))) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun s : ℝ => expSU ((-s) • φ e.1) * expSU (s • adSU (U e) (φ e.tgt))) :=
    (YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_neg.smul continuous_const)).mul
      (YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_id.smul continuous_const))
  have h := hc.tendsto 0
  simp only [neg_zero, zero_smul, YMFlow.Lib.SUChart.expSU_zero', mul_one] at h
  exact h

/-- **`exp(gCurve s)U = e^{-sφ}·U`** at a link, for `s` near `0`. -/
theorem expMul_gCurve_eq (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), expMul (gCurve U φ s) U e = gaugeAct (gG φ s) U e := by
  filter_upwards [(tendsto_gCurve_arg U φ e).eventually YMFlow.Lib.Ward.eventually_expSU_logSU'] with s hs
  simp only [expMul, gCurve]
  rw [hs, gCurve_mul]

theorem coarseZ_tgt (b : ℕ) (f : Link ℤ) : coarseZ b (unit f.2) + coarseZ b f.1 = coarseZ b f.tgt := by
  funext k
  simp only [coarseZ, Pi.add_apply, Link.tgt]
  ring

/-- **`Lq` along the gauge curve**, by the gauge covariance of `q` and `Q(U^{(t/b²)}) = U^{(t)}`. -/
theorem Lq_gCurve_eq (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) (φ : Pt ℤ → Lie N)
    (hU : ∀ p, absSU (hol (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) p) ≤ K.δ₀)
    (hq : K.q f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) = magField X t f) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Lq K f.2 (magA1 X f)
        (t, (rB (XB K) (coarseZ K.b f.1) (gCurve (magField (fineX K.b X) t) φ s), (qPt K X f t).2.2)) =
      logSU (expSU ((-s) • φ (coarseZ K.b f.1)) * expSU (s • adSU (magField X t f) (φ (coarseZ K.b f.tgt)))) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ l ∈ XB K,
      expMul (gCurve (magField (fineX K.b X) t) φ s) (magField (fineX K.b X) t) (l.1 + coarseZ K.b f.1, l.2) =
        gaugeAct (gG φ s) (magField (fineX K.b X) t) (l.1 + coarseZ K.b f.1, l.2) :=
    (Filter.eventually_all_finset _).2 fun l _ => expMul_gCurve_eq _ φ _
  filter_upwards [hev] with s hs
  have h1 : Lq K f.2 (magA1 X f)
      (t, (rB (XB K) (coarseZ K.b f.1) (gCurve (magField (fineX K.b X) t) φ s), (qPt K X f t).2.2)) =
      logSU (K.q f.2 (translate (coarseZ K.b f.1) (expMul (gCurve (magField (fineX K.b X) t) φ s)
        (magField (fineX K.b X) t))) * (magField X t f)⁻¹) := by
    rw [YMFlow.Lib.Taylor.magField_eq (fineX K.b X) t, q_translate, magField_eq_expMul, rB_smul]
    unfold Lq qPt
    rfl
  have h2 : K.q f.2 (translate (coarseZ K.b f.1) (expMul (gCurve (magField (fineX K.b X) t) φ s)
      (magField (fineX K.b X) t))) =
      K.q f.2 (translate (coarseZ K.b f.1) (gaugeAct (gG φ s) (magField (fineX K.b X) t))) :=
    dep_q K f.2 _ _ fun l hl => hs l hl
  have hgU : ∀ p, absSU (hol (gaugeAct (fun y => gG φ s (y + coarseZ K.b f.1))
      (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.Haar.absSU_hol_gauge]; exact hU p
  rw [h1, h2, YMFlow.Lib.Misc.translate_gaugeAct, YMFlow.Lib.Torus.q_gauge K _ _ f.2 hU hgU, hq, zero_add,
    coarseZ_tgt]
  congr 1
  simp only [gG]
  rw [YMFlow.Lib.SUChart.expSU_inv, neg_neg, ← YMFlow.Lib.SUChart.adSU_smul, YMFlow.Lib.SUChart.expSU_adSU]
  group

/-- **`Q'` of a covariant gradient** at `t`: `DLq(qPt t)(0, YMFlow.Lib.Laplace.Dphi U φ, 0) = Ad(U^{(t)}_f)φ(b f.tgt) - φ(b f.1)`. -/
theorem fderiv_Lq_gD (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) (φ : Pt ℤ → Lie N)
    (hU : ∀ p, absSU (hol (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) p) ≤ K.δ₀)
    (hq : K.q f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) = magField X t f)
    (hD : DifferentiableAt ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)) :
    fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)
        (0, (rB (XB K) (coarseZ K.b f.1) (YMFlow.Lib.Laplace.Dphi (magField (fineX K.b X) t) φ), 0)) =
      adSU (magField X t f) (φ (coarseZ K.b f.tgt)) - φ (coarseZ K.b f.1) := by
  have hc : HasDerivAt (fun s => ((t, (rB (XB K) (coarseZ K.b f.1) (gCurve (magField (fineX K.b X) t) φ s),
      (qPt K X f t).2.2)) : QSp K))
      ((0 : ℝ), (rB (XB K) (coarseZ K.b f.1) (YMFlow.Lib.Laplace.Dphi (magField (fineX K.b X) t) φ), (0 : XB K → Lie N))) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_rB_gCurve _ φ _ _).prodMk (hasDerivAt_const _ _))
  have hpt : ((t, (rB (XB K) (coarseZ K.b f.1) (gCurve (magField (fineX K.b X) t) φ 0), (qPt K X f t).2.2)) :
      QSp K) = qPt K X f t := by
    rw [gCurve_zero]; rfl
  have hD' : HasFDerivAt (Lq K f.2 (magA1 X f)) (fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t))
      ((t, (rB (XB K) (coarseZ K.b f.1) (gCurve (magField (fineX K.b X) t) φ 0), (qPt K X f t).2.2)) : QSp K) := by
    rw [hpt]; exact hD.hasFDerivAt
  have h1 := hD'.comp_hasDerivAt (0 : ℝ) hc
  have h2 := (hasDerivAt_logSU_curve (φ (coarseZ K.b f.1)) (adSU (magField X t f) (φ (coarseZ K.b f.tgt)))).congr_of_eventuallyEq
    (Lq_gCurve_eq K X f t φ hU hq)
  exact h1.unique h2

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Clause2`
section

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QSp contDiffAt_qEntry eventually_differentiableAt_Lq eventually_hq mul_eq_tcM_at qDir qMat qMat_tcM qPt)

variable {N : ℕ} {ε : ℝ}

theorem transDA_gD (X : Lie N) (t : ℝ) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    matAct (Upsilon X t (ptR e.1) (midpt e)) (transDA X t 0 φ e) = YMFlow.Lib.Laplace.Dphi (magField X t) φ e := by
  unfold transDA
  rw [matAct_zero_field, matAct_Upsilon_cancel', gaugeDerivD_zero]
  rfl

theorem sum_Dm_smul (X : Lie N) (t : ℝ) (e : Link ℤ) (x : Pt ℤ) (β : LieIdx N) :
    ∑ γ, Dm X t e x γ β • lieBasis N γ = transDA X t 0 (Pi.single x (lieBasis N β)) e := by
  simp only [← Dm_entry]
  exact (lieBasis N).sum_repr' _

theorem gD_single_eq_zero (U : Field ℤ (SU N)) (x : Pt ℤ) (Y : Lie N) {e : Link ℤ}
    (he : e ∉ YMFlow.Lib.Misc.sL x) : YMFlow.Lib.Laplace.Dphi U (Pi.single x Y) e = 0 := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, not_or] at he
  simp [YMFlow.Lib.Laplace.Dphi, he.1, he.2, YMFlow.Lib.SUChart.adSU_zero]

theorem matAct_sum_smul (M : LieEnd N) (c : LieIdx N → ℝ) (Y : LieIdx N → Lie N) :
    ∑ γ, c γ • matAct M (Y γ) = matAct M (∑ γ, c γ • Y γ) := by
  have h := map_sum (YMFlow.Lib.SUChart.matActLin M) (fun γ => c γ • Y γ) Finset.univ
  simp only [map_smul] at h
  exact h.symm

theorem atLink_sum_smul (e : Link ℤ) (c : LieIdx N → ℝ) (Y : LieIdx N → Lie N) :
    ∑ γ, c γ • atLink e (Y γ) = atLink e (∑ γ, c γ • Y γ) := by
  funext e'
  simp only [atLink, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The directions of `Q'(t)𝒟_f(t)`: the covariant gradient of `1_x u_β`. -/
theorem sum_qDir_Dm (K : Construction N ε) (X : Lie N) (f : Link ℤ) (x : Pt ℤ) (t : ℝ) (β : LieIdx N) :
    ∑ e ∈ YMFlow.Lib.Misc.sL x, ∑ γ, Dm (fineX K.b X) t e x γ β • qDir K X f e t (lieBasis N γ) =
      ((0 : ℝ), (rB (XB K) (coarseZ K.b f.1) (YMFlow.Lib.Laplace.Dphi (magField (fineX K.b X) t) (Pi.single x (lieBasis N β))),
        (0 : XB K → Lie N))) := by
  have h1 : ∀ e, ∑ γ, Dm (fineX K.b X) t e x γ β • qDir K X f e t (lieBasis N γ) =
      ((0 : ℝ), (rB (XB K) (coarseZ K.b f.1) (atLink e (YMFlow.Lib.Laplace.Dphi (magField (fineX K.b X) t)
        (Pi.single x (lieBasis N β)) e)), (0 : XB K → Lie N))) := by
    intro e
    rw [← transDA_gD, ← sum_Dm_smul, ← matAct_sum_smul, ← atLink_sum_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [qDir, Prod.fst_sum, Prod.snd_sum, YMFlow.Lib.OneStep.rB_sum, rB_smul]
  rw [Finset.sum_congr rfl fun e _ => h1 e]
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext ?_ (by simp [Prod.snd_sum]))
  simp only [Prod.snd_sum, Prod.fst_sum, ← YMFlow.Lib.OneStep.rB_sum]
  congr 1
  funext e'
  simp only [atLink, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (gD_single_eq_zero _ x _ h).symm

/-- The plaquettes of `U^{(t/b²)}` are small for `t` near `0`. -/
theorem eventually_hU (K : Construction N ε) (X : Lie N) (v : Pt ℤ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p, absSU (hol (translate v (magField (fineX K.b X) t)) p) ≤ K.δ₀ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨η, hη, h⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN K.δ₀_pos
  have hc : Tendsto (fun t : ℝ => t • fineX K.b X) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun t : ℝ => t • fineX K.b X := continuous_id.smul continuous_const
    have := hc'.tendsto 0
    simp only [zero_smul] at this
    exact this
  filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 hη)] with t ht p
  exact hol_translate_magField hN _ t K.δ₀ K.δ₀_pos.le (h _ (by simpa using ht)).le v p

/-- **`Q'(t)𝒟_f(t)` at `t`**: the transported coarse covariant gradient of the restriction. -/
theorem sum_qMat_Dm (K : Construction N ε) (X : Lie N) (f : Link ℤ) (x : Pt ℤ) (t : ℝ)
    (hU : ∀ p, absSU (hol (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) p) ≤ K.δ₀)
    (hq : K.q f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) = magField X t f)
    (hD : DifferentiableAt ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)) :
    ∑ e ∈ YMFlow.Lib.Misc.sL x, qMat K X f e t * Dm (fineX K.b X) t e x =
      fun α β => inner ℝ (lieBasis N α)
        (transDA X t 0 (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ K.b y)) f) := by
  ext α β
  set L : QSp K →L[ℝ] ℝ := (innerSL ℝ (lieBasis N α)).comp
    ((YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt f) (ptR f.1))).comp
      (fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t))) with hL
  have hE : ∀ e γ, qMat K X f e t α γ = L (qDir K X f e t (lieBasis N γ)) := fun _ _ => rfl
  have h1 : (∑ e ∈ YMFlow.Lib.Misc.sL x, qMat K X f e t * Dm (fineX K.b X) t e x) α β =
      L (∑ e ∈ YMFlow.Lib.Misc.sL x, ∑ γ, Dm (fineX K.b X) t e x γ β • qDir K X f e t (lieBasis N γ)) := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, map_sum, map_smul, smul_eq_mul, hE]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [h1, sum_qDir_Dm]
  have h2 := fderiv_Lq_gD K X f t (Pi.single x (lieBasis N β)) hU hq hD
  simp only [hL, ContinuousLinearMap.comp_apply, h2, innerSL_apply_apply]
  rw [YMFlow.Lib.Ward.transDA_zero_eq]
  rfl

theorem tcM_congr {F G : ℝ → LieEnd N} (h : F =ᶠ[𝓝 0] G) (n : ℕ) : tcM n F = tcM n G := by
  ext α β
  exact YMFlow.Lib.Misc.taylorCoeff_congr (h.mono fun t ht => by rw [ht]) n

/-- **Clause (2)**, the identity: `Q'𝒟_f = 𝒟_c(·|_{ℤ⁴})`. -/
theorem clause2_eq (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) :
    (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (M3.Joint.restrZ K.b) := by
  funext n f x
  have hL : (QprimeKer K X).mul (Dker0 (fineX K.b X)) n f x =
      tcM n (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL x, qMat K X f e t * Dm (fineX K.b X) t e x) :=
    mul_eq_tcM_at _ _ f x (fun t e => qMat K X f e t) (fun t e => Dm (fineX K.b X) t e x) _
      (fun n e => qMat_tcM K X n f e) (fun n e => YMFlow.Lib.Taylor.Dker0_eq _ n e x)
      (fun e α β => contDiffAt_qEntry K X f e _ _ 2)
      (fun e α β => (YMFlow.Lib.Taylor.smoothM_Dm _ e x α β).contDiffAt)
      (fun b e he => by
        rw [YMFlow.Lib.Taylor.Dker0_eq,
          show (fun t => Dm (fineX K.b X) t e x) = fun _ => 0 from
            funext fun t => YMFlow.Lib.Taylor.Dm_eq_zero _ t he,
          YMFlow.Lib.Taylor.tcM_zero_fun]) n
  have hev : (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL x, qMat K X f e t * Dm (fineX K.b X) t e x) =ᶠ[𝓝 0]
      fun t α β => inner ℝ (lieBasis N α)
        (transDA X t 0 (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ K.b y)) f) := by
    filter_upwards [eventually_hU K X (coarseZ K.b f.1), eventually_hq K X hX f,
      eventually_differentiableAt_Lq K X f] with t h1 h2 h3
    exact sum_qMat_Dm K X f x t h1 h2 h3
  rw [hL, tcM_congr hev, YMFlow.Lib.Ward.Dc_mul_restrZ_eq]

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Restr`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ}

theorem inCoarseZ_coarseZ (b : ℕ) (y : Pt ℤ) : InCoarseZ b (coarseZ b y) := fun i => ⟨y i, rfl⟩

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Djoint`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ}

/-- A product with a right factor whose column vanishes. -/
theorem mul_col_zero {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s'' : S'')
    (h : ∀ b s', G b s' s'' = 0) (n : Fin 3) (s : S) : F.mul G n s s'' = 0 := by
  unfold TKer.mul
  simp [h]

/-- A product depends only on the column of the right factor. -/
theorem mul_col_congr {S S' : Type} (F : TKer N S S') {G G' : TKer N S' (Pt ℤ)} {x : Pt ℤ}
    (h : ∀ b s', G b s' x = G' b s' x) (n : Fin 3) (s : S) : F.mul G n s x = F.mul G' n s x := by
  unfold TKer.mul
  simp only [h]

open scoped Classical in
/-- `F𝒟∘` is `F𝒟_f` with the columns of `bℤ⁴` set to `0`. -/
theorem mul_fineD {S : Type} (F : TKer N S (Link ℤ)) (b : ℕ) (X : Lie N) (n : Fin 3) (s : S) (x : Pt ℤ) :
    F.mul (fineD b X) n s x = if InCoarseZ b x then 0 else F.mul (Dker0 (fineX b X)) n s x := by
  split_ifs with hx
  · exact mul_col_zero _ _ _ (fun c e => by simp [fineD, hx]) n s
  · exact mul_col_congr F (fun c e => by simp [fineD, hx]) n s

/-- **`Q'𝒟∘ = 0`**: by clause (2), since `restrZ` vanishes on the internal columns. -/
theorem Q_mul_fineD {ε : ℝ} (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) :
    (QprimeKer K X).mul (fineD K.b X) = 0 := by
  funext n f x
  rw [mul_fineD, clause2_eq K X hX]
  split_ifs with hx
  · rfl
  · refine YMFlow.Lib.Ward.mul_zero_col _ _ _ (fun c y => ?_) n f
    simp only [M3.Joint.restrZ]
    rw [if_neg]
    rintro ⟨-, rfl⟩
    exact hx (inCoarseZ_coarseZ _ y)

/-- **`𝒦_f𝒟∘ = 0`** from `𝒦_f𝒟_f = 0` (x.spin at `X/b²`). -/
theorem Kf_mul_fineD {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (b : ℕ) (X : Lie N)
    (hKD : (Kker W (fineX b X)).mul (Dker0 (fineX b X)) = 0) : (Kker W (fineX b X)).mul (fineD b X) = 0 := by
  funext n e x
  rw [mul_fineD, hKD]
  split_ifs <;> rfl

end YMFlow.Lib.Resolvent

end
