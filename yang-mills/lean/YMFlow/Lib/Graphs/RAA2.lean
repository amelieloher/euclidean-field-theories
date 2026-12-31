module

public import YMFlow.Lib.Graphs.RAA1

/-!
# YMFlow.Lib.Graphs.RAA2

Library subject `Graphs`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Graphs.Walk`
- `YMFlow.M3.Proofs.Graphs.Cell`
- `YMFlow.M3.Proofs.Graphs.Loc`
- `YMFlow.M3.Proofs.Graphs.Clauses`
- `YMFlow.M3.Proofs.Graphs.WalkLoc`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Graphs.Walk`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped ContDiff ENNReal

variable {N : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Type} [CommRing R]

omit [CommRing R] in
theorem exp_lp_apply [Nontrivial V] [CompleteSpace V] (E : EF R V) (e : Link R) :
    (NormedSpace.exp E : EF R V).at e = NormedSpace.exp (E.at e) := by
  let ev : EF R V →+* (V →L[ℝ] V) :=
    { toFun := fun f => f.at e
      map_one' := EF.at_one e
      map_mul' := fun f g => EF.at_mul f g e
      map_zero' := EF.at_zero e
      map_add' := fun f g => EF.at_add f g e }
  have hc : Continuous ev := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact (f - g).norm_at_le e
  letI : NormedAlgebra ℚ (EF R V) := NormedAlgebra.restrictScalars ℚ ℝ (EF R V)
  letI : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  exact NormedSpace.map_exp ev hc E

/-- The weights of a walk which is killed: `w±_μ(x)` for the step from `x` to `x ± e_μ`, with total at most `q < 1`. -/
structure WalkW (R : Type) [CommRing R] where
  wp : Dir → Pt R → ℝ
  wm : Dir → Pt R → ℝ
  q : ℝ
  hq0 : 0 < q
  hq1 : q < 1
  hp : ∀ μ x, 0 ≤ wp μ x
  hm : ∀ μ x, 0 ≤ wm μ x
  hsum : ∀ x, ∑ μ, (wp μ x + wm μ x) ≤ q

theorem WalkW.p_le (W : WalkW R) (μ : Dir) (x : Pt R) : |W.wp μ x| ≤ 1 := by
  rw [abs_of_nonneg (W.hp μ x)]
  refine le_trans ?_ ((W.hsum x).trans W.hq1.le)
  refine le_trans ?_ (Finset.single_le_sum (fun ν _ => add_nonneg (W.hp ν x) (W.hm ν x)) (Finset.mem_univ μ))
  exact le_add_of_nonneg_right (W.hm μ x)

theorem WalkW.m_le (W : WalkW R) (μ : Dir) (x : Pt R) : |W.wm μ x| ≤ 1 := by
  rw [abs_of_nonneg (W.hm μ x)]
  refine le_trans ?_ ((W.hsum x).trans W.hq1.le)
  refine le_trans ?_ (Finset.single_le_sum (fun ν _ => add_nonneg (W.hp ν x) (W.hm ν x)) (Finset.mem_univ μ))
  exact le_add_of_nonneg_left (W.hp μ x)

/-- The step of the walk with the transports of the field `U` in the representation `ρ`. -/
def stepF (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (φ : Pt R → V) (x : Pt R) : V :=
  ∑ μ, (W.wp μ x • ρ.Ad (U (x, μ)) (φ (x + unit μ)) +
    W.wm μ x • ρ.Ad (U (x - unit μ, μ))⁻¹ (φ (x - unit μ)))

theorem norm_stepF_le (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) {φ : Pt R → V} {C : ℝ} (h : ∀ y, ‖φ y‖ ≤ C)
    (x : Pt R) : ‖stepF W ρ U φ x‖ ≤ W.q * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h x)
  have hA : ∀ g y, ‖ρ.Ad g (φ y)‖ ≤ C := fun g y =>
    ((ρ.Ad g).le_of_opNorm_le (ρ.norm_le g) _).trans ((one_mul _).le.trans (h y))
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ μ ∈ Finset.univ, ‖W.wp μ x • ρ.Ad (U (x, μ)) (φ (x + unit μ)) +
      W.wm μ x • ρ.Ad (U (x - unit μ, μ))⁻¹ (φ (x - unit μ))‖ ≤ (W.wp μ x + W.wm μ x) * C := by
    intro μ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (W.hp μ x), Real.norm_of_nonneg (W.hm μ x), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA _ _) (W.hp μ x)) (mul_le_mul_of_nonneg_left (hA _ _) (W.hm μ x))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (W.hsum x) hC

/-- The forward bricks. -/
def brP (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (μ : Dir) : Brick R V where
  w := W.wp μ
  P _ := 1
  Q x := ρ.Ad (U (x, μ))
  e x := (x, μ)
  s x := x + unit μ
  hw := W.p_le μ
  hP _ := ContinuousLinearMap.norm_id_le
  hQ _ := ρ.norm_le _

/-- The backward bricks. -/
def brM (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (μ : Dir) : Brick R V where
  w := W.wm μ
  P x := ρ.Ad (U (x - unit μ, μ))⁻¹
  Q _ := 1
  e x := (x - unit μ, μ)
  s x := x - unit μ
  hw := W.m_le μ
  hP _ := ρ.norm_le _
  hQ _ := ContinuousLinearMap.norm_id_le

variable [Nontrivial V] [CompleteSpace V]

/-- The step operator at `exp(A)U` on the bounded functions. -/
noncomputable def TA (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) : XF R V →L[ℝ] XF R V :=
  ∑ μ, ((brP W ρ U μ).op (NormedSpace.exp (adF ρ A)) + (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A)))

theorem TA_apply (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) (φ : XF R V) (x : Pt R) :
    TA W ρ U A φ x = stepF W ρ (expMul (fun e => A e) U) φ x := by
  have h1 : TA W ρ U A φ x = ∑ μ, ((brP W ρ U μ).op (NormedSpace.exp (adF ρ A)) φ x +
      (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A)) φ x) := by
    simp only [TA, _root_.sum_apply, _root_.add_apply, lp.coeFn_sum, lp.coeFn_add, Finset.sum_apply, Pi.add_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Brick.op_apply, Brick.op_apply, exp_lp_apply, exp_lp_apply]
  have e2 : ((-adF ρ) A : EF R V).at (x - unit μ, μ) = ρ.ad (-A (x - unit μ, μ)) := by
    rw [map_neg, _root_.neg_apply, EF.at_neg, adF_apply]
  congr 2
  · show NormedSpace.exp ((adF ρ A).at (x, μ)) (ρ.Ad (U (x, μ)) (φ (x + unit μ))) = _
    rw [adF_apply, ρ.exp_ad]
    simp only [expMul, ρ.mul]
    rfl
  · show ρ.Ad (U (x - unit μ, μ))⁻¹ (NormedSpace.exp (((-adF ρ) A : EF R V).at (x - unit μ, μ)) (φ (x - unit μ))) = _
    rw [e2, ρ.exp_ad, YMFlow.Lib.SUChart.expSU_neg]
    simp only [expMul, mul_inv_rev, ρ.mul]
    rfl

theorem norm_TA_le (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) : ‖TA W ρ U A‖ ≤ W.q :=
  ContinuousLinearMap.opNorm_le_bound _ W.hq0.le fun φ => lp.norm_le_of_forall_le (by have := W.hq0; positivity)
    fun x => by rw [TA_apply]; exact norm_stepF_le W ρ _ (le_infNorm φ) x

theorem contDiff_TA (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) : ContDiff ℝ ω (TA W ρ U) := by
  unfold TA
  refine ContDiff.sum fun μ _ => ContDiff.add ?_ ?_
  · exact (ContinuousLinearMap.contDiff _).comp (contDiff_expA.comp (ContinuousLinearMap.contDiff _))
  · exact (ContinuousLinearMap.contDiff _).comp (contDiff_expA.comp (ContinuousLinearMap.contDiff _))

theorem norm_iter_brick_le (B : Brick R V) (L : AF R N →L[ℝ] EF R V) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun A => B.op (NormedSpace.exp (L A))) 0‖ ≤ ‖L‖ ^ i := by
  have h1 : (fun A => B.op (NormedSpace.exp (L A))) = B.op ∘ ((NormedSpace.exp : EF R V → EF R V) ∘ L) := rfl
  have hc : ContDiff ℝ ω ((NormedSpace.exp : EF R V → EF R V) ∘ L) := contDiff_expA.comp L.contDiff
  rw [h1, B.op.iteratedFDeriv_comp_left hc.contDiffAt le_top, L.iteratedFDeriv_comp_right contDiff_expA _ le_top, map_zero]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) B.norm_op_le).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_left (by positivity) (norm_iter_exp_le i)

/-- The growth constant of the derivatives of the step operator. -/
noncomputable def WalkW.a (W : WalkW R) (ρ : Rep N V) : ℝ := 8 / W.q * (1 + ‖ρ.ad‖)

omit [Nontrivial V] [CompleteSpace V] in
theorem WalkW.a_nonneg (W : WalkW R) (ρ : Rep N V) : 0 ≤ W.a ρ := by
  have := W.hq0
  unfold WalkW.a; positivity

theorem norm_iter_TA_le (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (TA W ρ U) 0‖ ≤ W.q * W.a ρ ^ i := by
  have hq := W.hq0
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using norm_TA_le W ρ U 0
  have hcP : ∀ μ, ContDiff ℝ ω fun A => (brP W ρ U μ).op (NormedSpace.exp (adF ρ A)) := fun μ =>
    (ContinuousLinearMap.contDiff _).comp (contDiff_expA.comp (ContinuousLinearMap.contDiff _))
  have hcM : ∀ μ, ContDiff ℝ ω fun A => (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A)) := fun μ =>
    (ContinuousLinearMap.contDiff _).comp (contDiff_expA.comp (ContinuousLinearMap.contDiff _))
  have e : TA W ρ U = fun A => ∑ μ, ((fun A => (brP W ρ U μ).op (NormedSpace.exp (adF ρ A))) +
      fun A => (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A))) A := by
    funext A; rfl
  have hk : ‖(adF ρ : AF R N →L[ℝ] EF R V)‖ ^ i ≤ (1 + ‖ρ.ad‖) ^ i :=
    pow_le_pow_left₀ (adF ρ).opNorm_nonneg ((norm_adF_le ρ).trans (by linarith [ρ.ad.opNorm_nonneg])) i
  have hcc : ∀ μ, ContDiff ℝ ω ((fun A => (brP W ρ U μ).op (NormedSpace.exp (adF ρ A))) +
      fun A => (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A))) := fun μ => (hcP μ).add (hcM μ)
  rw [e, iteratedFDeriv_fun_sum_apply fun μ _ => ((hcc μ).of_le le_top).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ μ ∈ (Finset.univ : Finset Dir), ‖iteratedFDeriv ℝ i ((fun A => (brP W ρ U μ).op (NormedSpace.exp (adF ρ A))) +
      fun A => (brM W ρ U μ).op (NormedSpace.exp ((-adF ρ) A))) 0‖ ≤ 2 * (1 + ‖ρ.ad‖) ^ i := by
    intro μ _
    rw [iteratedFDeriv_add_apply ((hcP μ).of_le le_top).contDiffAt ((hcM μ).of_le le_top).contDiffAt, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_iter_brick_le _ _ i).trans hk) ((norm_iter_brick_le _ _ i).trans ?_))
    refine le_trans (le_of_eq ?_) hk
    congr 1
    exact ContinuousLinearMap.opNorm_neg _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Dir = 4 from rfl, WalkW.a, mul_pow, ← mul_assoc, nsmul_eq_mul,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h8 : (1 : ℝ) ≤ 8 / W.q := by rw [le_div_iff₀ hq]; linarith [W.hq1]
  calc ((4 : ℕ) : ℝ) * 2 = W.q * (8 / W.q) ^ 1 := by field_simp; norm_num
    _ ≤ W.q * (8 / W.q) ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h8 hi) hq.le

/-! ## The resolvent -/

/-- The resolvent `(1 - T)⁻¹` at `exp(A)U`. -/
noncomputable def RA (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) : XF R V →L[ℝ] XF R V :=
  Ring.inverse (1 - TA W ρ U A)

theorem isUnit_one_sub_TA (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) : IsUnit (1 - TA W ρ U A) :=
  isUnit_one_sub_of_norm_lt_one ((norm_TA_le W ρ U A).trans_lt W.hq1)

theorem RA_eq_left (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) :
    RA W ρ U A = 1 + TA W ρ U A * RA W ρ U A := by
  have h := Ring.mul_inverse_cancel _ (isUnit_one_sub_TA W ρ U A)
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
  exact h

theorem contDiff_RA (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) : ContDiff ℝ ω (RA W ρ U) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  have h := contDiffAt_ringInverse ℝ (isUnit_one_sub_TA W ρ U A).unit (n := ω)
  exact ContDiffAt.comp A h (contDiff_const.sub (contDiff_TA W ρ U)).contDiffAt

/-- The resolvent as a series up to the order `n`. -/
theorem RA_eq_sum (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) (n : ℕ) :
    RA W ρ U A = ∑ k ∈ Finset.range n, TA W ρ U A ^ k + TA W ρ U A ^ n * RA W ρ U A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, add_assoc]
    conv_lhs => rw [ih, RA_eq_left]
    rw [mul_add, mul_one, mul_assoc]

omit [CommRing R] [Nontrivial V] [CompleteSpace V] in
theorem norm_one_XF_le : ‖(1 : XF R V →L[ℝ] XF R V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem norm_iter_tailA_le (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (n l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun A => TA W ρ U A ^ n * RA W ρ U A) 0‖ ≤
      tailM W.q (W.a ρ) l * (1 + (n : ℝ)) ^ l * W.q ^ n :=
  norm_iter_tail_le norm_one_XF_le (contDiff_TA W ρ U) (contDiff_RA W ρ U) (RA_eq_left W ρ U) W.hq0.le W.hq1
    (W.a_nonneg ρ) (norm_iter_TA_le W ρ U) n l

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Cell`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical

variable {N : ℕ}

theorem ite_cg {α : Type} {p q : Prop} {dp : Decidable p} {dq : Decidable q} {x y z : α} (h : p ↔ q) (hx : x = y) :
    @ite α p dp x z = @ite α q dq y z := by
  subst hx
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun hq => hp (h.2 hq)]

/-- The geometry of the cells which is used: the coarse points, the tree and a depth of at most `D`. -/
structure Cel (R : Type) [CommRing R] (coarse : Pt R → Prop) (tree : Link R → Prop) (D : ℕ) where
  /-- The depth. -/
  d : Pt R → ℕ
  le : ∀ x, d x ≤ D
  tgt : ∀ x i, tree (x, i) → ¬ coarse (x + unit i)
  par : ∀ y, ¬ coarse y → ∃! i, tree (y - unit i, i)
  dep : ∀ x i, tree (x, i) → d (x + unit i) = d x + 1

/-! ## The depth on `ℤ⁴` and on the tori -/

/-- The depth on `ℤ⁴`. -/
def depZ (b : ℕ) (x : Pt ℤ) : ℕ := ∑ i, (x i % (b : ℤ)).toNat

theorem depZ_le {b : ℕ} (hb : 0 < b) (x : Pt ℤ) : depZ b x ≤ 4 * b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine (Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans (by simp)
  have := Int.emod_lt_of_pos (x i) hb'
  omega

theorem depZ_tree {b : ℕ} (hb : 0 < b) {x : Pt ℤ} {i : Dir} (h : inTree b (x, i)) : depZ b (x + unit i) = depZ b x + 1 := by
  have h1 : x i % (b : ℤ) + 1 < b := h.1
  unfold depZ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have e1 : ∀ k ∈ Finset.univ.erase i, ((x + unit i : Pt ℤ) k % (b : ℤ)).toNat = (x k % (b : ℤ)).toNat := fun k hk => by
    rw [Pi.add_apply, unit, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
  rw [Finset.sum_congr rfl e1]
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h0 := Int.emod_nonneg (x i) hb'.ne'
  have e2 : (x + unit i : Pt ℤ) i % (b : ℤ) = x i % b + 1 := by
    have e := Int.emod_add_mul_ediv (x i) b
    rw [Pi.add_apply, unit, Pi.single_eq_same, show x i + 1 = (x i % b + 1) + b * (x i / b) by omega,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) h1
  rw [e2]
  omega

/-- The cells of `ℤ⁴`. -/
def celZ {b : ℕ} (hb : 0 < b) : Cel ℤ (InCoarseZ b) (inTree b) (4 * b) where
  d := depZ b
  le := depZ_le hb
  tgt _ _ h := tree_tgt_not_coarse h
  par _ h := tree_parent hb h
  dep _ _ h := depZ_tree hb h

/-! ## The weights -/

section Weights

variable {R : Type} [CommRing R] {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-- The weight function of the orthogonal gauge. -/
noncomputable def Cel.h (x : Pt R) : ℝ := 2 - (1 / 16 : ℝ) ^ c.d x

theorem Cel.h_ge (x : Pt R) : 1 ≤ c.h x := by
  have : (1 / 16 : ℝ) ^ c.d x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold Cel.h; linarith

theorem Cel.h_le (x : Pt R) : c.h x ≤ 2 := by
  have : (0 : ℝ) < (1 / 16 : ℝ) ^ c.d x := by positivity
  unfold Cel.h; linarith

theorem Cel.h_pos (x : Pt R) : 0 < c.h x := zero_lt_one.trans_le (c.h_ge x)

/-- The rate of the orthogonal gauge. -/
noncomputable def rateO (D : ℕ) : ℝ := 1 - (1 / 16 : ℝ) ^ D / 2

theorem rateO_pos (D : ℕ) : 0 < rateO D := by
  have : (1 / 16 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold rateO; linarith

theorem rateO_lt (D : ℕ) : rateO D < 1 := by
  have : (0 : ℝ) < (1 / 16 : ℝ) ^ D := by positivity
  unfold rateO; linarith

/-- A weight between internal points. -/
noncomputable def Cel.wt (x y : Pt R) : ℝ := if ¬ coarse x ∧ ¬ coarse y then c.h y / (8 * c.h x) else 0

theorem Cel.wt_nonneg (x y : Pt R) : 0 ≤ c.wt x y := by
  have h1 := c.h_pos x
  have h2 := c.h_pos y
  unfold Cel.wt
  split_ifs <;> positivity

theorem Cel.wt_le (x y : Pt R) : c.wt x y ≤ c.h y / (8 * c.h x) := by
  have h1 := c.h_pos x
  have h2 := c.h_pos y
  unfold Cel.wt
  split_ifs
  · exact le_rfl
  · positivity

/-- The walk of the orthogonal gauge. -/
noncomputable def Cel.walkO : WalkW R where
  wp μ x := c.wt x (x + unit μ)
  wm μ x := c.wt x (x - unit μ)
  q := rateO D
  hq0 := rateO_pos D
  hq1 := rateO_lt D
  hp _ _ := c.wt_nonneg _ _
  hm _ _ := c.wt_nonneg _ _
  hsum x := by
    by_cases hx : coarse x
    · have h0 : ∀ y, c.wt x y = 0 := fun y => if_neg fun h => h.1 hx
      simpa [h0] using (rateO_pos D).le
    obtain ⟨i, hi, -⟩ := c.par x hx
    have hd := c.dep _ _ hi
    rw [sub_add_cancel] at hd
    set e := (1 / 16 : ℝ) ^ c.d x with he
    have he0 : 0 < e := by positivity
    have he' : (1 / 16 : ℝ) ^ c.d (x - unit i) = 16 * e := by rw [he, hd, pow_succ]; ring
    have hD : (1 / 16 : ℝ) ^ D ≤ e := pow_le_pow_of_le_one (by norm_num) (by norm_num) (c.le x)
    have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hh : c.h x = 2 - e := rfl
    have h8 : 0 < 8 * c.h x := by have := c.h_pos x; positivity
    have hb : ∀ μ ∈ (Finset.univ : Finset Dir), c.wt x (x + unit μ) + c.wt x (x - unit μ) ≤
        4 / (8 * c.h x) - if μ = i then 16 * e / (8 * c.h x) else 0 := by
      intro μ _
      have t1 : c.wt x (x + unit μ) ≤ 2 / (8 * c.h x) :=
        (c.wt_le _ _).trans (div_le_div_of_nonneg_right (c.h_le _) h8.le)
      have t2 : c.wt x (x - unit μ) ≤ 2 / (8 * c.h x) - if μ = i then 16 * e / (8 * c.h x) else 0 := by
        refine (c.wt_le _ _).trans ?_
        split_ifs with hμ
        · rw [hμ, ← sub_div]
          refine le_of_eq ?_
          rw [show c.h (x - unit i) = 2 - 16 * e from by rw [← he']; rfl]
        · rw [sub_zero]
          exact div_le_div_of_nonneg_right (c.h_le _) h8.le
      calc _ ≤ 2 / (8 * c.h x) + (2 / (8 * c.h x) - if μ = i then 16 * e / (8 * c.h x) else 0) := add_le_add t1 t2
        _ = _ := by ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, show Fintype.card Dir = 4 from rfl, nsmul_eq_mul, ← mul_div_assoc, ← sub_div, div_le_iff₀ h8, hh,
      rateO]
    push_cast
    nlinarith

include c in
theorem Cel.tree_sum (r : ℝ) (x : Pt R) : ∑ μ, (if tree (x - unit μ, μ) then r else 0) = if coarse x then 0 else r := by
  split_ifs with hx
  · refine Finset.sum_eq_zero fun μ _ => if_neg fun h => c.tgt _ _ h ?_
    rwa [sub_add_cancel]
  · obtain ⟨i, hi, hu⟩ := c.par x hx
    rw [Finset.sum_eq_single i fun μ _ hμ => if_neg fun h => hμ (hu μ h)]
    · exact if_pos hi
    · exact fun h => absurd (Finset.mem_univ i) h

/-- The walk of the tree gauge. -/
noncomputable def Cel.walkT : WalkW R where
  wp _ _ := 0
  wm μ x := if tree (x - unit μ, μ) then 1 / 2 else 0
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num
  hp _ _ := le_rfl
  hm _ _ := by split_ifs <;> norm_num
  hsum x := by
    simp only [zero_add]
    rw [c.tree_sum]
    split_ifs <;> norm_num

end Weights

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Loc`
section

namespace YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R]

/-- Geometric approximation by local functions; the local parts vanish for `n = 0` and for `n < |x - y|`. -/
def Loc (q : ℝ) (M : ℕ → ℝ) (x y : Pt R) (f : AF R N → ℝ) : Prop :=
  ∀ n : ℕ, ∃ g h : AF R N → ℝ, ContDiff ℝ ω g ∧ ContDiff ℝ ω h ∧ (∀ A, f A = g A + h A) ∧
    (∀ A A' : AF R N, (∀ e, pdist x e.1 ≤ n → A e = A' e) → g A = g A') ∧
    (n = 0 ∨ n < pdist x y → ∀ A, g A = 0) ∧
    ∀ l, ‖iteratedFDeriv ℝ l h 0‖ ≤ M l * (1 + (n : ℝ)) ^ l * q ^ n

theorem Loc.contDiff {q : ℝ} {M : ℕ → ℝ} {x y : Pt R} {f : AF R N → ℝ} (h : Loc q M x y f) : ContDiff ℝ ω f := by
  obtain ⟨g, h, hg, hh, he, -⟩ := h 0
  rw [show f = fun A => g A + h A from funext he]
  exact hg.add hh

/-! ## Coordinate fields and truncation -/

open scoped Classical in
/-- The field `a` at the link `e`. -/
noncomputable def sgl (e : Link R) (a : Lie N) : AF R N := lp.single ∞ e a

omit [CommRing R] [CoordAbs R] in
open scoped Classical in
theorem sgl_apply (e e' : Link R) (a : Lie N) : sgl e a e' = if e' = e then a else 0 := by
  unfold sgl
  rw [lp.single_apply, Pi.single_apply]

omit [CommRing R] [CoordAbs R] in
theorem norm_sgl (e : Link R) (a : Lie N) : ‖sgl e a‖ = ‖a‖ := by
  classical
  unfold sgl
  convert lp.norm_single (E := fun _ : Link R => Lie N) (p := ∞) ENNReal.zero_lt_top e a

open scoped Classical in
/-- The restriction of a field to a set of links. -/
noncomputable def trunc (S : Set (Link R)) : AF R N →L[ℝ] AF R N :=
  LinearMap.mkContinuous
    { toFun := fun A => ⟨fun e => if e ∈ S then A e else 0, memInf ‖A‖ fun e => by
        split_ifs
        · exact le_infNorm A e
        · simp⟩
      map_add' := fun A B => by apply lp.ext; funext e; by_cases h : e ∈ S <;> simp [h]
      map_smul' := fun r A => by apply lp.ext; funext e; by_cases h : e ∈ S <;> simp [h] } 1 fun A =>
    lp.norm_le_of_forall_le (by positivity) fun e => by
      rw [one_mul]
      show ‖if e ∈ S then A e else 0‖ ≤ ‖A‖
      split_ifs
      · exact le_infNorm A e
      · simp

omit [CommRing R] [CoordAbs R] in
open scoped Classical in
theorem trunc_apply (S : Set (Link R)) (A : AF R N) (e : Link R) : trunc S A e = if e ∈ S then A e else 0 := by rfl

/-! ## The derivatives of a function with a geometric approximation -/

theorem deriv_local {x : Pt R} {g : AF R N → ℝ} (hg : ContDiff ℝ ω g) {n : ℕ}
    (hl : ∀ A A' : AF R N, (∀ e, pdist x e.1 ≤ n → A e = A' e) → g A = g A') {l : ℕ} (v : Fin l → AF R N) :
    iteratedFDeriv ℝ l g 0 v = iteratedFDeriv ℝ l g 0 (fun i => trunc {e | pdist x e.1 ≤ n} (v i)) := by
  have e : g = g ∘ trunc {e | pdist x e.1 ≤ n} := by
    funext A
    refine hl A _ fun e he => ?_
    rw [trunc_apply, if_pos (by exact he)]
  conv_lhs => rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ le_top, map_zero]
  rfl

theorem Loc.single_bound [YMFlow.M2.CoordAbsLaws R] {q : ℝ} {M : ℕ → ℝ} {x y : Pt R} {f : AF R N → ℝ}
    (h : Loc q M x y f) {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) {m : ℕ}
    (hm : m = pdist x y ∨ ∃ r, m = pdist x (es r).1) :
    |iteratedFDeriv ℝ l f 0 fun r => sgl (es r) (v r)| ≤ M l * (1 + ((m - 1 : ℕ) : ℝ)) ^ l * q ^ (m - 1) * ∏ r, ‖v r‖ := by
  classical
  obtain ⟨g, h', hg, hh, he, hl, hz, hb⟩ := h (m - 1)
  have hf : iteratedFDeriv ℝ l f 0 = iteratedFDeriv ℝ l g 0 + iteratedFDeriv ℝ l h' 0 := by
    rw [show f = g + h' from funext he]
    exact iteratedFDeriv_add_apply (hg.of_le le_top).contDiffAt (hh.of_le le_top).contDiffAt
  have hg0 : iteratedFDeriv ℝ l g 0 (fun r => sgl (es r) (v r)) = 0 := by
    by_cases h0 : m - 1 = 0 ∨ m - 1 < pdist x y
    · have : g = fun _ => 0 := funext (hz h0)
      rw [this, iteratedFDeriv_fun_zero]; rfl
    · push Not at h0
      obtain ⟨r, hr⟩ : ∃ r, m = pdist x (es r).1 := by
        rcases hm with hm | hm
        · omega
        · exact hm
      rw [deriv_local hg hl]
      refine ContinuousMultilinearMap.map_coord_zero _ r ?_
      apply lp.ext
      funext e
      rw [trunc_apply, sgl_apply]
      split_ifs with h1 h2
      · exfalso
        rw [h2, Set.mem_setOf_eq] at h1
        omega
      · rfl
      · rfl
  rw [hf, _root_.add_apply, hg0, zero_add, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [norm_sgl]
  exact mul_le_mul_of_nonneg_right (hb l) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The absorbed constants. -/
theorem exists_absorb {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (1 + ((m - 1 : ℕ) : ℝ)) ^ l * q ^ (m - 1) ≤ C * Real.exp (-(-Real.log q / 2 * (m : ℝ))) := by
  have hk : 0 < -Real.log q / 2 := by have := Real.log_neg hq hq1; linarith
  set k := -Real.log q / 2
  have hqe : q = Real.exp (-(2 * k)) := by
    rw [show -(2 * k) = Real.log q by simp only [k]; ring, Real.exp_log hq]
  refine ⟨l.factorial * (1 / k) ^ l * Real.exp k * Real.exp k, by positivity, fun m => ?_⟩
  set j := m - 1
  have hj : (m : ℝ) ≤ j + 1 := by
    have : m ≤ j + 1 := by omega
    exact_mod_cast this
  have h1 : (1 + (j : ℝ)) ^ l ≤ l.factorial * (1 / k) ^ l * Real.exp (k * (1 + j)) := by
    have h := Real.pow_div_factorial_le_exp (x := k * (1 + j)) (by positivity) l
    rw [div_le_iff₀ (by positivity)] at h
    calc (1 + (j : ℝ)) ^ l = (1 / k) ^ l * (k * (1 + j)) ^ l := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (1 / k) ^ l * (Real.exp (k * (1 + j)) * l.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have h2 : q ^ j = Real.exp (-(2 * k * j)) := by
    rw [hqe, ← Real.exp_nat_mul]; congr 1; ring
  calc (1 + (j : ℝ)) ^ l * q ^ j ≤ l.factorial * (1 / k) ^ l * Real.exp (k * (1 + j)) * Real.exp (-(2 * k * j)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = l.factorial * (1 / k) ^ l * (Real.exp k * Real.exp (-(k * j))) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ l.factorial * (1 / k) ^ l * (Real.exp k * (Real.exp k * Real.exp (-(k * m)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) (by positivity)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by ring

/-! ## The coordinate derivatives -/

omit [CommRing R] [CoordAbs R] in
theorem dirDeriv_eq_iter [DecidableEq R] {f : AF R N → ℝ} (hf : ContDiff ℝ ω f) {F : Field R (Lie N) → ℝ}
    (hF : ∀ A : AF R N, f A = F (fun e => A e)) {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) :
    dirDeriv F 0 es v = iteratedFDeriv ℝ l f 0 fun r => sgl (es r) (v r) := by
  let L : (Fin l → ℝ) →L[ℝ] AF R N := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) i).smulRight
    (sgl (es i) (v i))
  have hL : ∀ t, L t = ∑ i, t i • sgl (es i) (v i) := fun t => by simp [L]
  have e1 : (fun t : Fin l → ℝ => F (0 + ∑ i, t i • atLink (es i) (v i))) = f ∘ L := by
    funext t
    rw [Function.comp_apply, hF, zero_add]
    congr 1
    funext e
    rw [hL, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, sgl_apply, atLink, Pi.single_apply]
    congr
  unfold dirDeriv
  rw [e1, L.iteratedFDeriv_comp_right hf _ le_top, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  rw [hL, Finset.sum_eq_single r]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Clauses`
section

namespace YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]

open scoped Classical in
/-- The constant of `exists_absorb`. -/
noncomputable def absC (q : ℝ) (l : ℕ) : ℝ := if h : 0 < q ∧ q < 1 then (exists_absorb h.1 h.2 l).choose else 0

theorem absC_nonneg (q : ℝ) (l : ℕ) : 0 ≤ absC q l := by
  unfold absC
  split_ifs with h
  · exact (exists_absorb h.1 h.2 l).choose_spec.1
  · exact le_rfl

theorem absC_spec {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (l m : ℕ) :
    (1 + ((m - 1 : ℕ) : ℝ)) ^ l * q ^ (m - 1) ≤ absC q l * Real.exp (-(-Real.log q / 2 * (m : ℝ))) := by
  unfold absC
  rw [dif_pos ⟨hq, hq1⟩]
  exact (exists_absorb hq hq1 l).choose_spec.2 m

/-- The rate of the decay in the diameter. -/
noncomputable def ratC (q : ℝ) : ℝ := -Real.log q / 4

theorem ratC_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < ratC q := by
  have := Real.log_neg hq hq1
  unfold ratC; linarith

theorem tupleDiam_le_two {l : ℕ} {x : Pt R} {m : ℕ} (T : Fin l → Link R) (h : ∀ s, pdist x (T s).1 ≤ m) :
    tupleDiam T ≤ 2 * m := by
  refine Finset.sup_le fun st _ => ?_
  refine (YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps _ x _).trans ?_
  have h1 := h st.1
  have h2 := h st.2
  rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps] at h1
  omega

omit [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] in
theorem Loc.dirDeriv_eq [DecidableEq R] {F : Field R (Lie N) → ℝ}
    (hF : ContDiff ℝ ω fun A : AF R N => F fun e => A e) {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) :
    dirDeriv F 0 es v = iteratedFDeriv ℝ l (fun A : AF R N => F fun e => A e) 0 fun r => sgl (es r) (v r) :=
  dirDeriv_eq_iter hF (fun _ => rfl) es v

theorem Loc.decay [DecidableEq R] {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {M : ℕ → ℝ} (hM : ∀ l, 0 ≤ M l)
    {x y : Pt R} {F : Field R (Lie N) → ℝ} (h : Loc q M x y fun A : AF R N => F fun e => A e) {l l' : ℕ}
    (es : Fin l → Link R) (α : Fin l → LieIdx N) (T : Fin l' → Link R)
    (hT : ∀ s, (T s).1 = x ∨ (T s).1 = y ∨ ∃ r, T s = es r) :
    |dirDeriv F 0 es fun r => lieBasis N (α r)| ≤
      M l * absC q l * Real.exp (-(ratC q * (tupleDiam T : ℝ))) := by
  obtain ⟨m, hm, hy, he⟩ : ∃ m, (m = pdist x y ∨ ∃ r, m = pdist x (es r).1) ∧ pdist x y ≤ m ∧
      ∀ r, pdist x (es r).1 ≤ m := by
    rcases isEmpty_or_nonempty (Fin l) with h0 | h0
    · exact ⟨_, Or.inl rfl, le_rfl, fun r => h0.elim r⟩
    obtain ⟨r, hr⟩ := Finite.exists_max fun r => pdist x (es r).1
    rcases le_total (pdist x y) (pdist x (es r).1) with h1 | h1
    · exact ⟨_, Or.inr ⟨r, rfl⟩, h1, hr⟩
    · exact ⟨_, Or.inl rfl, le_rfl, fun r' => (hr r').trans h1⟩
  rw [Loc.dirDeriv_eq h.contDiff]
  refine (h.single_bound es _ hm).trans ?_
  have h1 : ∏ r, ‖lieBasis N (α r)‖ = 1 := Finset.prod_eq_one fun r _ => (lieBasis N).norm_eq_one _
  rw [h1, mul_one, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((absC_spec hq hq1 l m).trans ?_) (hM l)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (absC_nonneg q l)
  have hd : tupleDiam T ≤ 2 * m := tupleDiam_le_two (x := x) T fun s => by
    rcases hT s with h2 | h2 | ⟨r, h2⟩
    · rw [h2, YMFlow.Lib.Poly.pdist_self']; exact Nat.zero_le _
    · rw [h2]; exact hy
    · rw [h2]; exact he r
  have hd' : (tupleDiam T : ℝ) ≤ 2 * m := by exact_mod_cast hd
  calc ratC q * (tupleDiam T : ℝ) ≤ ratC q * (2 * m) := mul_le_mul_of_nonneg_left hd' (ratC_pos hq hq1).le
    _ = _ := by unfold ratC; ring

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.WalkLoc`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped ContDiff ENNReal

variable {N : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Type} [CommRing R] [CoordAbs R]
  [YMFlow.M2.CoordAbsLaws R]

/-! ## Distances -/

theorem pdist_add_unit_le (h1 : CoordAbs.cabs (1 : R) ≤ 1) (x : Pt R) (μ : Dir) : pdist x (x + unit μ) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i = μ
  · subst hi
    simp only [Pi.add_apply, unit, Pi.single_eq_same, sub_add_cancel_left]
    rw [YMFlow.M2.CoordAbsLaws.neg]; exact h1
  · simp [unit, hi, YMFlow.M2.CoordAbsLaws.zero]

theorem pdist_sub_unit_le (h1 : CoordAbs.cabs (1 : R) ≤ 1) (x : Pt R) (μ : Dir) : pdist x (x - unit μ) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i = μ
  · subst hi
    simpa [unit] using h1
  · simp [unit, hi, YMFlow.M2.CoordAbsLaws.zero]

theorem stepF_local (h1 : CoordAbs.cabs (1 : R) ≤ 1) (W : WalkW R) (ρ : Rep N V) {U U' : Field R (SU N)}
    {φ φ' : Pt R → V} {x : Pt R} (hU : ∀ e : Link R, pdist x e.1 ≤ 1 → U e = U' e)
    (hφ : ∀ z, pdist x z ≤ 1 → φ z = φ' z) : stepF W ρ U φ x = stepF W ρ U' φ' x := by
  unfold stepF
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hU (x, μ) (by rw [YMFlow.Lib.Poly.pdist_self']; exact Nat.zero_le _),
    hU (x - unit μ, μ) (pdist_sub_unit_le h1 x μ), hφ _ (pdist_add_unit_le h1 x μ), hφ _ (pdist_sub_unit_le h1 x μ)]

theorem stepF_iter_local (h1 : CoordAbs.cabs (1 : R) ≤ 1) (W : WalkW R) (ρ : Rep N V) {U U' : Field R (SU N)} (n : ℕ) :
    ∀ {φ φ' : Pt R → V} {x : Pt R}, (∀ e : Link R, pdist x e.1 ≤ n → U e = U' e) →
      (∀ z, pdist x z ≤ n → φ z = φ' z) → (stepF W ρ U)^[n] φ x = (stepF W ρ U')^[n] φ' x := by
  induction n with
  | zero =>
    intro φ φ' x _ hφ
    exact hφ x (by rw [YMFlow.Lib.Poly.pdist_self'])
  | succ n ih =>
    intro φ φ' x hU hφ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine stepF_local h1 W ρ (fun e he => hU e (he.trans (by omega))) fun z hz => ?_
    refine ih (fun e he => hU e ?_) fun w hw => hφ w ?_
    · exact (YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x z e.1).trans (by omega)
    · exact (YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x z w).trans (by omega)

variable [Nontrivial V] [CompleteSpace V]

omit [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] in
theorem TA_pow_apply (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) (n : ℕ) (φ : XF R V) (x : Pt R) :
    (TA W ρ U A ^ n) φ x = (stepF W ρ (expMul (fun e => A e) U))^[n] (fun y => φ y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, TA_apply, Function.iterate_succ_apply']
    congr 1
    funext y
    exact ih y

/-! ## Evaluation -/

/-- The evaluation at a point followed by a functional. -/
noncomputable def evX (u : V →L[ℝ] ℝ) (x : Pt R) : XF R V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ => u (φ x)
      map_add' := fun φ φ' => by simp
      map_smul' := fun r φ => by simp } ‖u‖ fun φ =>
    (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_infNorm φ x) (norm_nonneg _))

omit [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] [Nontrivial V] [CompleteSpace V] in
theorem evX_apply (u : V →L[ℝ] ℝ) (x : Pt R) (φ : XF R V) : evX u x φ = u (φ x) := by rfl

omit [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] [Nontrivial V] [CompleteSpace V] in
theorem norm_evX_le (u : V →L[ℝ] ℝ) (x : Pt R) : ‖(evX u x : XF R V →L[ℝ] ℝ)‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- A source near the point `y` which depends on the field at the links at `y`, with bounds `S` of its derivatives. -/
structure Src (S : ℕ → ℝ) (y : Pt R) (ξ : AF R N → XF R V) : Prop where
  smooth : ContDiff ℝ ω ξ
  supp : ∀ A z, 1 < pdist z y → ξ A z = 0
  dep : ∀ A A' : AF R N, (∀ e : Link R, e.1 = y → A e = A' e) → ξ A = ξ A'
  bound : ∀ i, ‖iteratedFDeriv ℝ i ξ 0‖ ≤ S i

/-- The constants of the entries of the resolvent. -/
noncomputable def walkM (q a K : ℝ) (S : ℕ → ℝ) (l : ℕ) : ℝ :=
  K * ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * tailM q a i * S (l - i)

theorem walkM_nonneg {q a K : ℝ} {S : ℕ → ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hK : 0 ≤ K) (hS : ∀ i, 0 ≤ S i)
    (l : ℕ) : 0 ≤ walkM q a K S l :=
  mul_nonneg hK (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tailM_nonneg hq hq1 ha i))
    (hS _))

omit [YMFlow.M2.CoordAbsLaws R] in
theorem walk_tail (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) {S : ℕ → ℝ} {y : Pt R} {ξ : AF R N → XF R V}
    (hξ : Src S y ξ) (u : V →L[ℝ] ℝ) {K : ℝ} (hu : ‖u‖ ≤ K) (x : Pt R) (n l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun A => evX u x ((TA W ρ U A ^ n * RA W ρ U A) (ξ A))) 0‖ ≤
      walkM W.q (W.a ρ) K S l * (1 + (n : ℝ)) ^ l * W.q ^ n := by
  have hq := W.hq0
  have hcT := contDiff_TA W ρ U
  have hcR := contDiff_RA W ρ U
  have hct : ContDiff ℝ ω fun A => (TA W ρ U A ^ n * RA W ρ U A) (ξ A) :=
    ((hcT.pow n).mul hcR).clm_apply hξ.smooth
  have e1 : (fun A => evX u x ((TA W ρ U A ^ n * RA W ρ U A) (ξ A))) =
      evX u x ∘ fun A => (TA W ρ U A ^ n * RA W ρ U A) (ξ A) := rfl
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  rw [e1, (evX u x).iteratedFDeriv_comp_left hct.contDiffAt le_top]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [walkM, mul_assoc, mul_assoc]
  refine mul_le_mul ((norm_evX_le u x).trans hu) ?_ (norm_nonneg _) hK
  have hb := (ContinuousLinearMap.apply ℝ (XF R V)).flip.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    ((hcT.pow n).mul hcR) hξ.smooth (0 : AF R N) (n := l) le_top ?_
  · refine hb.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have ht := tailM_nonneg hq.le W.hq1 (W.a_nonneg ρ) i
    calc (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun A => TA W ρ U A ^ n * RA W ρ U A) 0‖ *
          ‖iteratedFDeriv ℝ (l - i) ξ 0‖
        ≤ (l.choose i : ℝ) * (tailM W.q (W.a ρ) i * (1 + (n : ℝ)) ^ l * W.q ^ n) * S (l - i) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((norm_iter_tailA_le W ρ U n i).trans ?_) (Nat.cast_nonneg _))
            (hξ.bound _) (norm_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht) (by positivity)
          exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hil
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
    rw [one_mul]
    exact T.le_opNorm φ

theorem walk_loc (h1 : CoordAbs.cabs (1 : R) ≤ 1) (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) {S : ℕ → ℝ}
    {y : Pt R} {ξ : AF R N → XF R V} (hξ : Src S y ξ) (u : V →L[ℝ] ℝ) {K : ℝ} (hu : ‖u‖ ≤ K)
    (x : Pt R) :
    Loc W.q (walkM W.q (W.a ρ) K S) x y (fun A => u (RA W ρ U A (ξ A) x)) := by
  have hq := W.hq0
  intro n
  have hcT := contDiff_TA W ρ U
  have hcR := contDiff_RA W ρ U
  have hcg : ContDiff ℝ ω fun A => ∑ k ∈ Finset.range n, (TA W ρ U A ^ k) (ξ A) :=
    ContDiff.sum fun k _ => (hcT.pow k).clm_apply hξ.smooth
  have hct : ContDiff ℝ ω fun A => (TA W ρ U A ^ n * RA W ρ U A) (ξ A) :=
    ((hcT.pow n).mul hcR).clm_apply hξ.smooth
  refine ⟨fun A => evX u x (∑ k ∈ Finset.range n, (TA W ρ U A ^ k) (ξ A)),
    fun A => evX u x ((TA W ρ U A ^ n * RA W ρ U A) (ξ A)), (evX u x).contDiff.comp hcg, (evX u x).contDiff.comp hct,
    fun A => ?_, fun A A' hA => ?_, fun hn A => ?_, fun l => ?_⟩
  · rw [← map_add]
    change evX u x (RA W ρ U A (ξ A)) = _
    congr 1
    conv_lhs => rw [RA_eq_sum W ρ U A n]
    rw [_root_.add_apply, _root_.sum_apply]
  · beta_reduce
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [evX_apply, evX_apply, TA_pow_apply, TA_pow_apply]
    congr 1
    refine stepF_iter_local h1 W ρ k (fun e he => ?_) fun z hz => ?_
    · simp only [expMul, hA e (by omega)]
    · by_cases hzy : 1 < pdist z y
      · rw [hξ.supp A z hzy, hξ.supp A' z hzy]
      · refine congrArg (fun φ : XF R V => φ z) (hξ.dep A A' fun e he => hA e ?_)
        rw [he]
        exact (YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x z y).trans (by omega)
  · beta_reduce
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hn' : n < pdist x y := by omega
    have h0 : (stepF W ρ (expMul (fun e => A e) U))^[k] (fun z => ξ A z) x =
        (stepF W ρ (expMul (fun e => A e) U))^[k] (fun z => (0 : XF R V) z) x := by
      refine stepF_iter_local h1 W ρ k (fun _ _ => rfl) fun z hz => ?_
      refine hξ.supp A z ?_
      have := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x z y
      omega
    rw [evX_apply, TA_pow_apply, h0, ← TA_pow_apply, map_zero]
    simp
  · exact walk_tail W ρ U hξ u hu x n l

end YMFlow.Lib.Graphs

end
