module

public import YMFlow.M3.Proofs.Joint.KfD
public import YMFlow.M3.Proofs.Joint.Gal3
public import YMFlow.M3.Proofs.Joint.Gal4
public import YMFlow.Lib.Ward.RJ1
public import YMFlow.Lib.LatticeSym.XP1
public import YMFlow.Lib.Resolvent.XQ1

/-!
# x.joint, helper: the basic kernels in the class

Closure of the inversion symmetry under products, sums and adjoints; a covariant kernel of finite range decays
exponentially (finitely many values up to translations); the kernels `1`, `1∘`, `𝒟_c`, `𝒟_f`, `𝒟∘`, `𝓘`, `𝓘₀` and the
restriction to `ℤ⁴` are in `YMFlow.Lib.Resolvent.Gd`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace}

/-! ## The inversion -/

theorem inv_link_inv (e : Link ℤ) : linkSites.inv (linkSites.inv e) = e := YMFlow.Lib.Resolvent.linkInv_linkInv e

theorem inv_inv_sites (κ : JSpace) (s : κ.Ty) : (κ.sites b).inv ((κ.sites b).inv s) = s := by
  cases κ with
  | joint => rcases s with e | e <;> exact congrArg _ (inv_link_inv e)
  | fineL => exact inv_link_inv s
  | coarseL => exact inv_link_inv s
  | fineP => exact neg_neg (s : Pt ℤ)
  | coarseP => exact neg_neg (s : Pt ℤ)

/-- The inversion of the labels. -/
def invE (κ : JSpace) (b : ℕ) : κ.Ty ≃ κ.Ty :=
  ⟨(κ.sites b).inv, (κ.sites b).inv, inv_inv_sites κ, inv_inv_sites κ⟩

theorem invSign_sq (κ : JSpace) (s : κ.Ty) : (κ.sites b).invSign s * (κ.sites b).invSign s = 1 := by
  have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
  have h2 : (1 : ℝ) * 1 = 1 := by norm_num
  cases κ with
  | joint => exact h1
  | fineL => exact h1
  | coarseL => exact h1
  | fineP => exact h2
  | coarseP => exact h2

theorem ci_mul {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : F.CommInversion (κ.sites b) (κ₀.sites b))
    (hG : G.CommInversion (κ₀.sites b) (κ'.sites b)) : (F.mul G).CommInversion (κ.sites b) (κ'.sites b) := by
  intro n s s''
  unfold TKer.mul
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [← (invE κ₀ b).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun s' => ?_
  show _ • (F a _ ((κ₀.sites b).inv s') * G c ((κ₀.sites b).inv s') _) = _
  rw [← hF a s s', ← hG c s' s'', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := invSign_sq (b := b) κ₀ s'
  linear_combination (-(κ.sites b).invSign s * (κ'.sites b).invSign s'') * this

theorem ci_one {S : Type} [DecidableEq S] {dS : SiteData S} (hi : ∀ s, dS.inv (dS.inv s) = s)
    (hs : ∀ s, dS.invSign s * dS.invSign s = 1) : (TKer.one : TKer N S S).CommInversion dS dS := fun n s s' => by
  have h1 : (dS.inv s = dS.inv s') ↔ s = s' := (Function.LeftInverse.injective hi).eq_iff
  unfold TKer.one
  by_cases h : s = s'
  · subst h; rw [hs, one_smul]; simp
  · simp [h, h1]

/-! ## Finite range -/

theorem finite_ball (hb : 1 ≤ b) (κ : JSpace) (x : Dir → ℝ) (r : ℝ) :
    {s : κ.Ty | ‖x - (κ.sites b).pos s‖ ≤ r}.Finite := by
  obtain ⟨Z, hZ⟩ := YMFlow.Lib.Series.count_space κ hb one_pos
  have h := (hZ x).1.tendsto_cofinite_zero
  have h2 := h.eventually (Iio_mem_nhds (Real.exp_pos (-(r + 1))))
  refine Set.Finite.subset h2 fun s (hs : ‖x - (κ.sites b).pos s‖ ≤ r) => ?_
  show ¬ Real.exp (-(1 * ‖x - (κ.sites b).pos s‖)) < Real.exp (-(r + 1))
  rw [not_lt]
  exact Real.exp_le_exp.2 (by linarith)

theorem fc_zero_of {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} {s : S} {s' : S'}
    (h : ∀ n, F n s s' = 0) (j : ℕ) : fc X dS dS' F j s s' = 0 := by
  have e : ∀ t, F.frame X dS dS' t s s' = 0 := fun t => by simp [TKer.frame, TKer.eval, h]
  ext α β
  show taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) = 0
  simp only [e, Matrix.zero_apply]
  exact taylorCoeff_zero_fun j

/-- **A covariant kernel of finite range decays exponentially in transport frames.** -/
theorem expDecay_of_range (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (hM : F.CommMagnetic X (κ.sites b) (κ'.sites b))
    (hC : F.CommColourX X) {r : ℝ}
    (hr : ∀ n s s', r < enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s') → F n s s' = 0) :
    F.ExpDecay X (κ.sites b) (κ'.sites b) := by
  classical
  set A := (finite_ball hb κ 0 1).toFinset
  set B := (finite_ball hb κ' 0 (1 + r)).toFinset
  set M := ∑ j : Fin 3, ∑ s ∈ A, ∑ s' ∈ B, YMFlow.Lib.Taylor.mx (fc X (κ.sites b) (κ'.sites b) F j s s')
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    YMFlow.Lib.Taylor.mx_nonneg _
  refine expDecay_iff.2 ⟨M * Real.exp r, 1, by positivity, one_pos, fun j s s' => ?_⟩
  by_cases hd : r < enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s')
  · rw [fc_zero_of fun n => hr n s s' hd, YMFlow.Lib.Taylor.mx_zero]; positivity
  rw [not_lt] at hd
  set u : Pt ℤ := fun i => -⌊(κ.sites b).pos s i⌋ with hu
  have p1 := YMFlow.Lib.Resolvent.pos_shift (b := b) κ hb u s
  have p2 := YMFlow.Lib.Resolvent.pos_shift (b := b) κ' hb u s'
  have hs : ‖(κ.sites b).pos ((κ.sites b).shift u s)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [p1]
    show ‖(κ.sites b).pos s i + ((-⌊(κ.sites b).pos s i⌋ : ℤ) : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    push_cast
    constructor
    · linarith [Int.floor_le ((κ.sites b).pos s i)]
    · linarith [Int.lt_floor_add_one ((κ.sites b).pos s i)]
  have hA : (κ.sites b).shift u s ∈ A := by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, zero_sub, norm_neg]; exact hs
  have hB : (κ'.sites b).shift u s' ∈ B := by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, zero_sub, norm_neg]
    have e1 : (κ'.sites b).pos ((κ'.sites b).shift u s') = (κ.sites b).pos ((κ.sites b).shift u s) -
        ((κ.sites b).pos s - (κ'.sites b).pos s') := by rw [p1, p2]; abel
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add hs ((Lib.Poly.norm_le_enorm4 _).trans hd))
  rw [← YMFlow.Lib.Resolvent.fc_shift (YMFlow.Lib.Resolvent.pos_shift κ hb) (YMFlow.Lib.Resolvent.pos_shift κ' hb)
    hM hC u s s' j]
  have h1 : YMFlow.Lib.Taylor.mx (fc X (κ.sites b) (κ'.sites b) F j ((κ.sites b).shift u s) ((κ'.sites b).shift u s')) ≤ M := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin 3 => ∑ s ∈ A, ∑ s' ∈ B,
      YMFlow.Lib.Taylor.mx (fc X (κ.sites b) (κ'.sites b) F j s s'))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => YMFlow.Lib.Taylor.mx_nonneg _) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ s' ∈ B,
      YMFlow.Lib.Taylor.mx (fc X (κ.sites b) (κ'.sites b) F j s s')) (fun _ _ => Finset.sum_nonneg fun _ _ => YMFlow.Lib.Taylor.mx_nonneg _) hA)
    exact Finset.single_le_sum (f := fun s' =>
      YMFlow.Lib.Taylor.mx (fc X (κ.sites b) (κ'.sites b) F j ((κ.sites b).shift u s) s')) (fun _ _ => YMFlow.Lib.Taylor.mx_nonneg _) hB
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right hM0 (Real.one_le_exp (by linarith))

/-! ## Kernels which are `1` in transport frames -/

open scoped Classical in
/-- `[j = 0 ∧ R(s,s')]`. -/
def lamR (R : κ.Ty → κ'.Ty → Prop) : TKer N κ.Ty κ'.Ty := fun j s s' => if j = 0 ∧ R s s' then 1 else 0

theorem gd_leadR (hb : 1 ≤ b) {R : κ.Ty → κ'.Ty → Prop}
    (hR : ∀ u s s', R ((κ.sites b).shift u s) ((κ'.sites b).shift u s') ↔ R s s') {r : ℝ}
    (hr : ∀ s s', R s s' → enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s') ≤ r) :
    YMFlow.Lib.Resolvent.Gd X b κ κ' (YMFlow.Lib.Resolvent.leadK X b κ κ' (lamR R)) := by
  classical
  have hc : ∀ j s s', Commute (lamR (N := N) R j s s') (adMat X) := fun j s s' => by
    unfold lamR; split_ifs
    · exact Commute.one_left _
    · exact Commute.zero_left _
  have h1 := YMFlow.Lib.Resolvent.commColourX_leadK (b := b) (lamR R) hc
  have h2 := YMFlow.Lib.Resolvent.commMagnetic_leadK hb (lamR R) hc fun j u s s' => by
    unfold lamR; simp only [hR]
  refine ⟨h2, h1, expDecay_of_range hb h2 h1 (r := r) fun n s s' h => ?_⟩
  have h0 : ¬ R s s' := fun h' => absurd (hr s s' h') (not_le.2 h)
  ext α β
  show taylorCoeff n _ = 0
  have e : ∀ t, (Upsilon X t ((κ.sites b).pos s) ((κ'.sites b).pos s') *
      ∑ j : Fin 3, t ^ (j : ℕ) • lamR (N := N) R j s s') = 0 := fun t => by simp [lamR, h0]
  simp only [e, Matrix.zero_apply]
  exact taylorCoeff_zero_fun n

theorem leadR_eq {R : κ.Ty → κ'.Ty → Prop} (hp : ∀ s s', R s s' → (κ.sites b).pos s = (κ'.sites b).pos s') :
    YMFlow.Lib.Resolvent.leadK X b κ κ' (lamR R) = lamR R := by
  classical
  funext n s s'
  have key : ∀ t, Upsilon X t ((κ.sites b).pos s) ((κ'.sites b).pos s') *
      (lamR (N := N) R).eval t s s' = (lamR (N := N) R).eval t s s' := fun t => by
    by_cases h : R s s'
    · rw [hp s s' h, Upsilon_self, Matrix.one_mul]
    · have : (lamR (N := N) R).eval t s s' = 0 := by simp [TKer.eval, lamR, h]
      rw [this, Matrix.mul_zero]
  rw [YMFlow.Lib.Resolvent.leadK_eq]
  ext α β
  show taylorCoeff n (fun t => (Upsilon X t ((κ.sites b).pos s) ((κ'.sites b).pos s') *
      (lamR (N := N) R).eval t s s') α β) = _
  simp only [key]
  exact congrFun (congrFun (tcM_eval_Scaling (lamR (N := N) R) s s' n) α) β

theorem pos_eq_le {x y : Dir → ℝ} (h : x = y) : enorm4 (x - y) ≤ 0 := by
  rw [h, sub_self, show (0 : Dir → ℝ) = (0 : ℝ) • (0 : Dir → ℝ) from (zero_smul _ _).symm,
    YMFlow.Lib.Misc.enorm4_smul le_rfl, zero_mul]

/-- A kernel `[n = 0 ∧ R(s,s')]` with `s`, `s'` at the same position. -/
theorem gd_lamR (hb : 1 ≤ b) {R : κ.Ty → κ'.Ty → Prop}
    (hR : ∀ u s s', R ((κ.sites b).shift u s) ((κ'.sites b).shift u s') ↔ R s s')
    (hp : ∀ s s', R s s' → (κ.sites b).pos s = (κ'.sites b).pos s') : YMFlow.Lib.Resolvent.Gd X b κ κ' (lamR R) := by
  rw [← leadR_eq (X := X) hp]
  exact gd_leadR hb hR fun s s' h => pos_eq_le (hp s s' h)

theorem shift_inj (κ : JSpace) (u : Pt ℤ) {s s' : κ.Ty} :
    (κ.sites b).shift u s = (κ.sites b).shift u s' ↔ s = s' :=
  (YMFlow.Lib.Resolvent.shiftEquiv κ b u).injective.eq_iff

theorem gd_one (hb : 1 ≤ b) (κ : JSpace) [DecidableEq κ.Ty] : YMFlow.Lib.Resolvent.Gd X b κ κ (TKer.one : TKer N κ.Ty κ.Ty) := by
  have e : (TKer.one : TKer N κ.Ty κ.Ty) = lamR (fun s s' => s = s') := by
    funext n s s'
    unfold TKer.one lamR
    split_ifs <;> rfl
  rw [e]
  exact gd_lamR hb (fun u s s' => shift_inj κ u) fun s s' h => by rw [h]

theorem gd_intOne (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .fineP .fineP (intOne b : TKer N (Pt ℤ) (Pt ℤ)) := by
  have e : (intOne b : TKer N (Pt ℤ) (Pt ℤ)) =
      lamR (κ := .fineP) (κ' := .fineP) (fun x x' => x = x' ∧ ¬ InCoarseZ b x) := by
    funext n s s'
    unfold intOne lamR
    split_ifs <;> rfl
  rw [e]
  refine gd_lamR (X := X) (κ := .fineP) (κ' := .fineP) hb (fun u s s' => ?_) fun s s' h => by rw [h.1]
  show (s + coarseZ b u = s' + coarseZ b u ∧ ¬ InCoarseZ b (s + coarseZ b u)) ↔ _
  rw [YMFlow.Lib.LatticeSym.inCoarseZ_shift, add_left_inj]

theorem gd_restrZ (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .coarseP .fineP (M3.Joint.restrZ b : TKer N (Pt ℤ) (Pt ℤ)) := by
  have hb0 : b ≠ 0 := by omega
  have e : (M3.Joint.restrZ b : TKer N (Pt ℤ) (Pt ℤ)) =
      lamR (κ := .coarseP) (κ' := .fineP) (fun y x => x = coarseZ b y) := by
    funext n s s'
    unfold M3.Joint.restrZ lamR
    split_ifs <;> rfl
  rw [e]
  refine gd_lamR (X := X) (κ := .coarseP) (κ' := .fineP) hb (fun u s s' => ?_) fun s s' h => ?_
  · show s' + coarseZ b u = coarseZ b (s + u) ↔ _
    have : coarseZ b (s + u) = coarseZ b s + coarseZ b u := by funext i; simp [coarseZ, mul_add]
    rw [this, add_left_inj]
  · rw [h]; exact (finePtSites_pos_coarseZ hb0 s).symm

theorem cellBaseZ_add (hb : b ≠ 0) (x u : Pt ℤ) : cellBaseZ b (x + coarseZ b u) = cellBaseZ b x + coarseZ b u := by
  funext i
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb
  simp only [cellBaseZ, coarseZ, Pi.add_apply]
  rw [Int.add_mul_ediv_left _ _ hb']
  ring

theorem gd_I0 {ε : ℝ} (K : Construction N ε) : YMFlow.Lib.Resolvent.Gd X K.b .fineP .coarseP (IzeroKer K X) := by
  have hb0 : K.b ≠ 0 := by have := K.three_le_b; omega
  have hb : 1 ≤ K.b := by omega
  have hb1 : (0 : ℝ) < K.b := by exact_mod_cast hb
  have hbz : (0 : ℤ) < K.b := by exact_mod_cast hb
  have e : IzeroKer K X = YMFlow.Lib.Resolvent.leadK X K.b .fineP .coarseP
      (lamR (κ := .fineP) (κ' := .coarseP) fun x y => cellBaseZ K.b x = coarseZ K.b y) := by
    funext n x y
    ext α β
    have r : YMFlow.Lib.Resolvent.leadK X K.b .fineP .coarseP (lamR (κ := .fineP) (κ' := .coarseP)
        fun x y => cellBaseZ K.b x = coarseZ K.b y) n x y α β = taylorCoeff n
        (fun t => (Upsilon X t ((finePtSites K.b).pos x) (ptR y) *
          ∑ j : Fin 3, t ^ (j : ℕ) • lamR (N := N) (κ := .fineP) (κ' := .coarseP)
            (fun x y => cellBaseZ K.b x = coarseZ K.b y) j x y) α β) := rfl
    rw [r]
    unfold IzeroKer
    by_cases h : cellBaseZ K.b x = coarseZ K.b y
    · simp [h, lamR]
    · simp only [h, lamR, and_false, if_false, smul_zero, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_apply]
      exact (taylorCoeff_zero_fun n).symm
  rw [e]
  refine gd_leadR (κ := .fineP) (κ' := .coarseP) (r := 4) hb (fun u x y => ?_) fun x y h => ?_
  · show cellBaseZ K.b (x + coarseZ K.b u) = coarseZ K.b (y + u) ↔ _
    have : coarseZ K.b (y + u) = coarseZ K.b y + coarseZ K.b u := by funext i; simp [coarseZ, mul_add]
    rw [this, cellBaseZ_add hb0, add_left_inj]
  · refine (YMFlow.Lib.Poly.enorm4_le _).trans ?_
    have h1 : ‖(finePtSites K.b).pos x - ptR y‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      have hi := congrFun h i
      simp only [cellBaseZ, coarseZ] at hi
      have hy : x i / (K.b : ℤ) = y i := mul_left_cancel₀ hbz.ne' hi
      have h2 := Int.emod_add_mul_ediv (x i) K.b
      have h3 := Int.emod_nonneg (x i) hbz.ne'
      have h4 := Int.emod_lt_of_pos (x i) hbz
      rw [hy] at h2
      have h5 : (x i : ℝ) = ((x i % (K.b : ℤ) : ℤ) : ℝ) + K.b * y i := by exact_mod_cast h2.symm
      have h6 : (0 : ℝ) ≤ ((x i % (K.b : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3
      have h7 : ((x i % (K.b : ℤ) : ℤ) : ℝ) ≤ K.b := by exact_mod_cast h4.le
      show ‖(K.b : ℝ)⁻¹ * (x i : ℝ) - (y i : ℝ)‖ ≤ 1
      have h8 : (K.b : ℝ)⁻¹ * (x i : ℝ) - (y i : ℝ) = ((x i % (K.b : ℤ) : ℤ) : ℝ) / K.b := by
        rw [h5]; field_simp; ring
      rw [h8, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one hb1).2 h7
    show 2 * ‖(finePtSites K.b).pos x - ptR y‖ ≤ 4
    linarith

/-! ## The gauge derivatives -/

theorem gd_Dc (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .coarseL .coarseP (Dker0 X) := by
  refine ⟨Lib.Resolvent.D_mag X, Lib.Resolvent.D_col X, expDecay_of_range (κ := .coarseL) (κ' := .coarseP) (r := 1) hb (Lib.Resolvent.D_mag X)
    (Lib.Resolvent.D_col X) fun n e x h => ?_⟩
  have h0 : ¬ (x = e.1 ∨ x = e.tgt) := fun h' => by
    have h1 := YMFlow.Lib.Resolvent.enorm4_end_le h'
    rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub] at h1
    exact absurd h1 (not_le.2 h)
  rw [not_or] at h0
  exact YMFlow.Lib.SUChart.Dker0_eq_zero X n e (Ne.symm h0.1) (Ne.symm h0.2)

theorem gd_Df (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .fineL .fineP (Dker0 (fineX b X)) := by
  rw [YMFlow.Lib.Gaussian.Dker0_fineX]
  have hl := YMFlow.Lib.Resolvent.isFine_link b
  have hp := YMFlow.Lib.Resolvent.isFine_pt b
  exact ⟨YMFlow.Lib.Resolvent.commMagnetic_fine hb hl hp (Lib.Resolvent.D_mag X),
    YMFlow.Lib.Resolvent.commColourX_fluxScale (Lib.Resolvent.D_col X) b, expDecay_fine hb hl hp (gd_Dc (b := b) hb).dec⟩

theorem gd_fineD (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .fineL .fineP (fineD b X) := by
  rw [Lib.Resolvent.fineD_eq]
  exact (Gd.mul (hF := (gd_Df hb))) hb (gd_intOne hb)

theorem gd_interp {ε : ℝ} (K : Construction N ε) {I : TKer N (Link ℤ) (Link ℤ)} (hI : IsInterp K X I) :
    YMFlow.Lib.Resolvent.Gd X K.b .fineL .coarseL I := by
  obtain ⟨⟨r, hr⟩, hM, hC, -, -⟩ := hI
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  exact ⟨hM, hC, expDecay_of_range (κ := .fineL) (κ' := .coarseL) hb hM hC hr⟩

/-! ## The inversion of the basic kernels -/

theorem Df_inv (b : ℕ) (X : Lie N) : (Dker0 (fineX b X)).CommInversion (fineLinkSites b) (finePtSites b) :=
  Lib.Resolvent.D_inv (fineX b X)

theorem inCoarseZ_neg (b : ℕ) (x : Pt ℤ) : InCoarseZ b (-x) ↔ InCoarseZ b x :=
  forall_congr' fun _ => dvd_neg

theorem fineD_inv (b : ℕ) (X : Lie N) : (fineD b X).CommInversion (fineLinkSites b) (finePtSites b) :=
  fun n e x => by
    have h := Df_inv b X n e x
    show _ • fineD b X n _ (-x) = _
    unfold fineD
    rw [inCoarseZ_neg]
    by_cases hx : InCoarseZ b x
    · simp [hx]
    · simp only [hx, if_false]; exact h

end YMFlow.M3.Proofs.Joint
