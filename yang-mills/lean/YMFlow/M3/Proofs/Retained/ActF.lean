module

public import YMFlow.M3.Proofs.Retained.TrZ
public import YMFlow.Lib.Critical.RY5
public import YMFlow.Lib.Taylor.PI1
public import YMFlow.Lib.Taylor.PJ1
public import YMFlow.Lib.Taylor.XO1
public import YMFlow.Lib.Misc.XT2

/-!
# x.retained, stage E12: the vertices of an action at the coarse field `U^{(t)}`

`act_F1`: the limit of the vertices of an action along the lines `sA^{(1)}` is the vertex at `U^{(t)}`. `act_rot`: in the coordinates
`exp(A)U^{(t)}` these are the vertices `phiVert` with every slot rotated. `act_flat`: at the flat field they are the cover forms.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## One term along `U^{(t)}` -/

/-- The term of the action at `exp(A)U^{(t)}`. -/
def trmF (W : LocalTerms N c Cj) (X : Lie N) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ) : ℝ :=
  dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A (magField X t)))) 0 es Ys

variable (W : LocalTerms N c Cj) (X : Lie N) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)

/-- Near `t₀` the term is a function along a line. -/
theorem trmF_line {δ : ℝ} (hδ : 0 < δ) (hJ : WJ N d δ) (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) : trmF W X es Ys q =ᶠ[𝓝 t₀]
    fun t => phiT (W.a q.2) q.2 (translate q.1 (magField X t₀)) (βd q.2 q.1 es Ys) ((t - t₀) • rB q.2 q.1 (magA1 X)) := by
  have h0 : ContinuousAt (fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (magA1 X)‖) t₀ := by fun_prop
  have h1 : ∀ᶠ t in 𝓝 t₀, ‖(t - t₀) • rB q.2 q.1 (magA1 X)‖ < δ := h0.eventually (gt_mem_nhds (by
    show ‖(t₀ - t₀) • rB q.2 q.1 (magA1 X)‖ < δ
    rwa [sub_self, zero_smul, norm_zero]))
  refine h1.mono fun t ht => ?_
  unfold trmF
  rw [YMFlow.Lib.Taylor.magField_shift X t t₀]
  refine (dterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ (hJ q.2 _ (W.dep q.2) (W.smooth q.2) _ _ ?_)).trans ?_
  · rwa [rB_smul]
  · rw [rB_smul]

/-- The growth of `A^{(1)}` on the links of a term. -/
theorem rB_magA1 (hX : ‖X‖ = 1) (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (he : ((e.1 - p, e.2) : Link ℤ) ∈ S) :
    ‖rB S p (magA1 X)‖ ≤ (3 * (pdist e.1 0 : ℝ) + 3) * (1 + (dOrigin S : ℝ)) := by
  have p1 : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  refine norm_rB_le S p _ (by positivity) fun l hl => (norm_magA1_le X hX.le _).trans ?_
  have g1 : pdist e.1 (l.1 + p) ≤ dOrigin S := pdist_le_of_mem_CriticalField (p := p) (f := ((l.1 + p, l.2) : Link ℤ)) he (by simpa using hl)
  have g2 := YMFlow.Lib.LatticeSym.pdist_triangle (l.1 + p) e.1 0
  rw [YMFlow.Lib.LatticeSym.pdist_comm'] at g1
  have g3 : (pdist (l.1 + p) 0 : ℝ) ≤ dOrigin S + pdist e.1 0 := by exact_mod_cast g2.trans (Nat.add_le_add_right g1 _)
  show (pdist (l.1 + p) 0 : ℝ) ≤ _
  nlinarith [mul_nonneg p1 p2]

/-- The derivatives in `t` of one term. -/
theorem trmF_bd (hX : ‖X‖ = 1) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hW : WTB W d 2 δ C) (hJ : WJ N d δ) (r₀ : Fin d) {i : ℕ} (hi : i ≤ 2)
    (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) : ContDiffAt ℝ (2 : ℕ) (trmF W X es Ys q) t₀ ∧ |iteratedDeriv i (trmF W X es Ys q) t₀| ≤
      C * (∏ r, ‖Ys r‖) * (3 * (pdist (es r₀).1 0 : ℝ) + 3) ^ i * wtd W (d + 2) (4 * (d + 2) + i) es q := by
  have h1 := trmF_line W X es Ys hδ hJ q t₀
  have h2 := fun j hj => hW q.2 (translate q.1 (magField X t₀)) (βd q.2 q.1 es Ys) 0 (by rwa [norm_zero]) j hj
  refine ⟨(contDiffAt_line (h2 2 le_rfl).1 _ t₀).congr_of_eventuallyEq h1, ?_⟩
  rw [h1.iteratedDeriv_eq i]
  refine (abs_iteratedDeriv_line_le (h2 2 le_rfl).1 _ t₀ hi).trans ?_
  have h3 := (h2 i hi).2
  have p3 : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases he : ∀ r, (((es r).1 - q.1, (es r).2) : Link ℤ) ∈ q.2
  · refine (dterm_arith hC (Nat.cast_nonneg _) ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _) h3
      (prod_norm_βd_le q.2 q.1 es Ys) (rB_magA1 X hX q.2 q.1 (es r₀) (he r₀))).trans (le_of_eq ?_)
    unfold wtd
    rw [if_pos he]
  · obtain ⟨r, hr⟩ := not_forall.1 he
    rw [prod_norm_βd_eq_zero q.2 q.1 es Ys hr, mul_zero] at h3
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg _) i)).trans ?_
    rw [zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC p3) (by positivity)) (wtd_nonneg W (d + 2) (4 * (d + 2) + i) es q)

/-! ## The vertices at `U^{(t)}` -/

/-- **The limit along the lines `sA^{(1)}`.** -/
theorem act_F1 (hX : ‖X‖ = 1) [NeZero d] (is : Fin d → FLab N) {n : ℕ} (hn : n ≤ 2) :
    ∑' q : Pt ℤ × Finset (Link ℤ), wZ W (fun _ => True) (uA (magA1 X)) n is q.1 q.2 =
      taylorCoeff n fun t => actionDerivZ W (magField X t) (lk is) (bs is) := by
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := act_consts (N := N) (c := c) (Cj := Cj) d
  have r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hT := YMFlow.Lib.Taylor.taylorCoeff_tsum (f := trmF W X (lk is) (bs is)) (n := n) (by norm_num : (-1 : ℝ) < 0) one_pos
    (fun q t₀ _ => (((trmF_bd W X (lk is) (bs is) hX hδ hC (hW W) hJ r₀ le_rfl q t₀).1).of_le (by exact_mod_cast hn)).contDiffWithinAt) _
    (fun i _ => (wtd_sum W (d + 2) (4 * (d + 2) + i) (lk is) r₀).1.mul_left _)
    fun i hi q t₀ _ => (trmF_bd W X (lk is) (bs is) hX hδ hC (hW W) hJ r₀ (hi.trans hn) q t₀).2
  refine Eq.trans (tsum_congr fun q => ?_) hT.symm
  have h1 := trmF_line W X (lk is) (bs is) hδ hJ q 0
  simp only [sub_zero, Lib.Laplace.magField_zero, YMFlow.Lib.Laplace.translate_one] at h1
  unfold wZ
  rw [if_pos trivial, YMFlow.Lib.Misc.taylorCoeff_congr h1 n]
  refine chJ_line (hW W q.2 1 _ 0 (by rwa [norm_zero]) 2 le_rfl).1 ?_ ?_ hn
  · rw [pZ_uA, if_pos rfl]
  · rw [pZ_uA, if_neg (by norm_num)]; rfl

/-- The vertices in the two coordinates. -/
theorem act_tr [NeZero d] (t : ℝ) : actionDerivZ W (magField X t) es Ys =
    transDerivW W X t es fun r => matAct (Upsilon X t (midpt (es r)) (ptR (es r).1)) (Ys r) := by
  unfold actionDerivZ transDerivW
  refine tsum_congr fun p => ?_
  unfold dirDeriv
  refine congrArg (fun F : (Fin d → ℝ) → ℝ => iteratedFDeriv ℝ d F 0 fun r => Pi.single r 1) (funext fun s => ?_)
  refine congrArg (fun U => W.a p.2 (translate p.1 U)) (funext fun e => ?_)
  rw [YMFlow.Lib.Taylor.transField_eq]
  show expSU _ * _ = expSU (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR e.1) (midpt e)) _) * _
  rw [zero_add, zero_add, Finset.sum_apply, Finset.sum_apply, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, map_smul]
  congr 1
  unfold atLink
  by_cases h : e = es r
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact (YMFlow.Lib.Taylor.matAct_Upsilon_cancel' X t _ _).symm
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **The vertices at `exp(A)U^{(t)}` are rotated vertices.** -/
theorem act_rot {ε : ℝ} (K : Construction N ε) {d : ℕ} (is : Fin (d + 1) → FLab N) :
    (tT fun t => actionDerivZ W (magField X t) (lk is) (bs is)) =
      ∑ β : Fin (d + 1) → LieIdx N, (∏ r, tT fun t => rJ K X t (.inr (is r).1) (β r) (is r).2) * T3.mk (phiVert W X fun r => ((is r).1, β r)) := by
  have e : (fun t => actionDerivZ W (magField X t) (lk is) (bs is)) = fun t => ∑ β : Fin (d + 1) → LieIdx N,
      (∏ r, rJ K X t (.inr (is r).1) (β r) (is r).2) * transDerivW W X t (fun r => (is r).1) fun r => lieBasis N (β r) := funext fun t => by
    rw [act_tr]
    exact YMFlow.Lib.Taylor.transDerivW_matAct W X t (lk is) (fun r => Upsilon X t (midpt (is r).1) (ptR (is r).1.1)) fun r => (is r).2
  have hp : ∀ β : Fin (d + 1) → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, rJ K X t (.inr (is r).1) (β r) (is r).2 := fun β =>
    contDiff_prod fun r _ => rJ_smooth K X _ _ _
  have hv : ∀ β : Fin (d + 1) → LieIdx N, ContDiff ℝ 2 fun t => transDerivW W X t (fun r => (is r).1) fun r => lieBasis N (β r) := fun β => by
    exact_mod_cast contDiff_transDerivW W X (fun r => (is r).1) (fun r => lieBasis N (β r)) 2
  rw [e, tT_sum _ _ fun β => (hp β).contDiffAt.mul (hv β).contDiffAt]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (hp β).contDiffAt (hv β).contDiffAt, tT_prod _ fun r => rJ_smooth K X _ _ _]
  rfl

/-! ## The flat field -/

/-- **The vertices at the flat field are the cover forms.** -/
theorem act_flat [NeZero d] (hd : 1 ≤ d) : actionDerivZ W 1 es Ys = coverForm W.a d hd es Ys := by
  rw [YMFlow.Lib.OneStep.coverForm_apply hd (YMFlow.Lib.OneStep.coverFormSummable W d hd es)]
  unfold actionDerivZ
  refine tsum_congr fun p => ?_
  have e1 : (fun A => W.a p.2 (translate p.1 (expMul A 1))) = tTerm W (0 : Lie N) 0 p := funext fun A => by
    unfold tTerm; rw [Lib.Misc.transField_zero]
  rw [e1, dirDeriv_tTerm, YMFlow.Lib.Taylor.derivForm_apply_LocalFn]
  have e2 : chartT W (0 : Lie N) 0 p = chart (fun U => W.a p.2 (translate p.1 U)) (shiftLinks p.1 p.2) 1 := by
    unfold chartT; rw [Lib.Laplace.magField_zero]
  have e3 : ∀ i, restr (0 : Lie N) 0 (shiftLinks p.1 p.2) (atLink (es i) (Ys i)) = fun l => atLink (es i) (Ys i) l.1 := fun i => by
    unfold restr; rw [YMFlow.Lib.Taylor.trA_zero_t]
  rw [e2]
  simp only [e3]
  split_ifs with h
  · congr 1
    funext i l
    unfold atLink
    by_cases hl : l.1 = es i
    · obtain rfl : l = ⟨es i, h i⟩ := Subtype.ext hl
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne fun h' => hl (congrArg Subtype.val h')]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ContinuousMultilinearMap.map_coord_zero _ i (funext fun l => Pi.single_eq_of_ne (fun h' => hi (by rw [← h']; exact l.2)) _)

end YMFlow.M3.Proofs.Retained
