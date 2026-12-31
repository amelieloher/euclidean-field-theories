module

public import YMFlow.M3.Proofs.Ends.FlatHess
public import YMFlow.M3.Proofs.Ends.TreeGauge
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Torus.RL1
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Ward.RL2
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Laplace.Laplace08

/-!
# l.ends, helper: the inverse `G0` in the tree gauge exists

x.joint (6) bounds the form of `𝒦_f + Q'*Q'` at `t = 0` from below on the range of `Π`. A field `A` of finite support which
vanishes on the tree has `ΠA = A - ∇φ` with `φ = 0` on `bℤ⁴`; the form does not see `∇φ`, and `tree_gauge_bound` bounds `A` by `ΠA`.
So the second derivative at the flat field in the tree gauge is bounded from below (`form_lower`), its symbols are
invertible, and `G0` (`IsTreeInv0`) exists (`exists_G0`).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Graphs YMFlow.Lib.Ward YMFlow.Lib.Torus YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

private theorem colFin_D (X : Lie N) : YMFlow.Lib.Resolvent.ColFin (Dker0 X) := fun x =>
  ⟨YMFlow.Lib.Misc.sL x, fun n e he => by
    rw [Dker0_eq, show (fun t => Dm X t e x) = fun _ => 0 from funext fun t => Dm_eq_zero X t he, tcM_zero_fun]⟩

/-- `(𝒦_f + Q'*Q')𝒟∘ = 0`: `𝒦_f𝒟_f = 0` since `U^{(t/b²)}` is stationary, and `Q'𝒟_f = 𝒟_c(·|_{ℤ⁴})` vanishes on internal
functions. -/
theorem gaugeNull (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N}
    (hX : ‖X‖ = 1) : ∀ n e x, (KfQ K (Fd.Winf 0) X).mul (fineD K.b X) n e x = 0 := by
  have hI : M2.Image.Stmt N ε K := by
    obtain ⟨t₀, ht₀, h⟩ := YMFlow.Lib.Torus.part_one K
    exact ⟨t₀, ht₀, fun X hX t ht => ⟨h X hX t ht, fun _ _ W e Y => YMFlow.Lib.Torus.part_two W X t e Y⟩⟩
  have hKD := YMFlow.Lib.Laplace.KD_zero hI (Fd.Winf 0) (norm_fineX_le K X hX)
  obtain ⟨cg, -, h⟩ := hJ q hq Fd
  have hQD := (h X hX).2.1.2.2
  intro n e x
  by_cases hx : InCoarseZ K.b x
  · simp [TKer.mul, fineD, hx]
  obtain ⟨U, hU⟩ := colFin_D (fineX K.b X) x
  have hU' : ∀ (F : TKer N (Link ℤ) (Link ℤ)) (a b : Fin 3) (u : Link ℤ), u ∉ U →
      F a e u * Dker0 (fineX K.b X) b u x = 0 := fun F a b u hu => by rw [hU b u hu, Matrix.mul_zero]
  have e1 : (KfQ K (Fd.Winf 0) X).mul (fineD K.b X) n e x =
      (KfQ K (Fd.Winf 0) X).mul (Dker0 (fineX K.b X)) n e x := by
    simp only [TKer.mul, fineD, if_neg hx]
  have e2 : (KfQ K (Fd.Winf 0) X).mul (Dker0 (fineX K.b X)) n e x =
      (Kker (Fd.Winf 0).toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) n e x +
        ((QprimeKer K X).adj.mul (QprimeKer K X)).mul (Dker0 (fineX K.b X)) n e x := by
    rw [YMFlow.Lib.Resolvent.mul_fin U (hU' _), YMFlow.Lib.Resolvent.mul_fin U (hU' _),
      YMFlow.Lib.Resolvent.mul_fin U (hU' _)]
    simp only [KfQ, Pi.add_apply, Matrix.add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : (a : ℕ) + b = n
    · simp only [if_pos hab, Finset.sum_add_distrib]
    · simp only [if_neg hab, add_zero]
  have hr : YMFlow.Lib.Resolvent.RowFin (QprimeKer K X).adj := fun e =>
    ⟨(finite_qWin K e).toFinset, fun c f hf => by
      have : e ∉ qWin K f := fun h => hf (by simpa using h)
      show (QprimeKer K X c f e).transpose = 0
      rw [QprimeKer_eq_zero K X c f e this, Matrix.transpose_zero]⟩
  have e4 : ∀ b f, (Dker0 X).mul (Joint.restrZ (N := N) K.b) b f x = 0 := fun b f => by
    have h0 : ∀ (c : Fin 3) (y : Pt ℤ), Joint.restrZ (N := N) K.b c y x = 0 := fun c y => by
      unfold Joint.restrZ
      refine if_neg fun h => hx ?_
      rw [h.2]
      exact fun i => ⟨y i, rfl⟩
    simp [TKer.mul, h0]
  rw [e1, e2, hKD, YMFlow.Lib.Resolvent.assoc_of_row hr (colFin_D _), hQD]
  have e5 : ∀ G : TKer N (Link ℤ) (Pt ℤ), (∀ b f, G b f x = 0) → (QprimeKer K X).adj.mul G n e x = 0 := fun G hG => by
    simp [TKer.mul, hG]
  rw [e5 _ e4]
  exact add_zero _

/-- **The gap in the tree gauge**: the form of `𝒦_f + Q'*Q'` at `t = 0` on the fields of finite support which vanish on the
tree is at least `c₀‖A‖²`. -/
private theorem form_lower (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N}
    (hX : ‖X‖ = 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (A : Link ℤ → Lie N) (s : Finset (Link ℤ)), (∀ e ∉ s, A e = 0) →
      (∀ e, inTree K.b e → A e = 0) →
        c₀ * ∑ e ∈ s, ‖A e‖ ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, inner ℝ (A e) (matAct (KfQ K (Fd.Winf 0) X 0 e e') (A e')) := by
  have hKD : (KfQ K (Fd.Winf 0) X).mul (fineD K.b X) = 0 := by
    funext n e x; exact gaugeNull hJ hq Fd hX n e x
  obtain ⟨cg, hcg, h⟩ := hJ q hq Fd
  obtain ⟨-, -, ⟨So, hS⟩, -, -, h6, -⟩ := h X hX
  obtain ⟨C, hC, hT⟩ := tree_gauge_bound (V := Lie N) (YMFlow.Lib.Misc.K_b_pos K)
  refine ⟨cg / C, div_pos hcg hC, fun A s hA hA0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h6 So hS A s hA
  set φ := YMFlow.Lib.Ward.phiA K.b X So A with hφ
  have hP : ∀ e, (PiCirc K X So).apply 0 A e = A e - (φ e.tgt - φ e.1) := PiCirc_apply K X So hS A s hA
  have hφ0 : ∀ x, InCoarseZ K.b x → φ x = 0 := phiA_coarse K X So hS A
  have hφs : Summable fun x => ‖φ x‖ := phiA_summable K X So hS A s hA
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M := ⟨∑' x, ‖φ x‖, fun x => hφs.le_tsum x fun _ _ => norm_nonneg _⟩
  simp only [hP] at h1 h2 h3 h4
  set Kf := KfQ K (Fd.Winf 0) X 0 with hKf
  have hgrad : ∀ e, ∑' e', matAct (Kf e e') (φ e'.tgt - φ e'.1) = 0 := fun e => KfQ0_grad K _ X hX hKD e φ hφ0 M hM
  have hrow : ∀ e, Summable fun e' => matAct (Kf e e') (φ e'.tgt - φ e'.1) := fun e =>
    Summable.of_norm_bounded ((KfQ0_row K (Fd.Winf 0) X hX e).mul_right (M + M)) fun e' =>
      (YMFlow.Lib.Ward.norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) (mx_nonneg _))
  have hKA : ∀ e, (KfQ K (Fd.Winf 0) X).apply 0 ((PiCirc K X So).apply 0 A) e = ∑ e' ∈ s, matAct (Kf e e') (A e') := by
    intro e
    have hfin : HasSum (fun e' => matAct (Kf e e') (A e')) (∑ e' ∈ s, matAct (Kf e e') (A e')) :=
      hasSum_sum_of_ne_finset_zero fun e' he' => by rw [hA e' he']; simp [matAct]
    have h5 := hfin.sub (hrow e).hasSum
    rw [hgrad, sub_zero] at h5
    unfold TKer.apply
    rw [← h5.tsum_eq]
    refine tsum_congr fun e' => ?_
    have e7 : ∀ (M : LieEnd N) (Y Y' : Lie N), matAct M (Y - Y') = matAct M Y - matAct M Y' := fun M Y Y' => by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ Y', YMFlow.Lib.SUChart.matAct_add, YMFlow.Lib.SUChart.matAct_smul,
        neg_one_smul, sub_eq_add_neg]
    rw [← e7]
    exact congrArg _ (hP e')
  simp only [hKA] at h3 h4
  have hcol : ∀ e' : Link ℤ, HasSum (fun e => inner ℝ (φ e.tgt - φ e.1) (matAct (Kf e e') (A e'))) 0 := by
    intro e'
    have h5 : HasSum (fun e => matAct (Kf e' e) (φ e.tgt - φ e.1)) 0 := by
      have := (hrow e').hasSum; rwa [hgrad] at this
    have h6 := h5.mapL (innerSL ℝ (A e'))
    rw [map_zero] at h6
    refine h6.congr_fun fun e => ?_
    have e8 : Kf e e' = (Kf e' e).transpose := KfQ0_symm K (Fd.Winf 0) X hX e' e
    rw [innerSL_apply_apply, e8, ← inner_matAct_left, real_inner_comm]
  have hsum : HasSum (fun e => inner ℝ (A e - (φ e.tgt - φ e.1)) (∑ e' ∈ s, matAct (Kf e e') (A e')))
      (∑ e ∈ s, ∑ e' ∈ s, inner ℝ (A e) (matAct (Kf e e') (A e'))) := by
    have a1 : HasSum (fun e => inner ℝ (A e) (∑ e' ∈ s, matAct (Kf e e') (A e')))
        (∑ e ∈ s, inner ℝ (A e) (∑ e' ∈ s, matAct (Kf e e') (A e'))) :=
      hasSum_sum_of_ne_finset_zero fun e he => by rw [hA e he, inner_zero_left]
    have a2 := a1.sub (hasSum_sum (s := s) fun e' _ => hcol e')
    simp only [Finset.sum_const_zero, sub_zero] at a2
    simp only [inner_sum] at a2 ⊢
    refine a2.congr_fun fun e => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e' _ => inner_sub_left _ _ _
  rw [hsum.tsum_eq] at h4
  refine le_trans ?_ h4
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (hT A φ s hA0 hφ0 h2) hcg.le

/-- The second derivative at the flat field on the free links, read from `𝒦_f + Q'*Q'`. -/
private theorem crit_eq_KfQ {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1)
    (p p' : FreeLinkZ K.b N) : critHessZ K W0 1 1 p p' = KfQ K W0 X 0 p.1.1 p'.1.1 p.1.2 p'.1.2 := by
  rw [KfQ0_eq_hess K W0 X hX]
  unfold critHessZ hessExpZ
  rw [expField_zero_Z]
  simp only [YMFlow.Lib.Taylor.expField_eq_expMul]

/-- The sums over the free coordinates of finitely many cells are sums over links and colours. -/
private theorem exists_coord (S : Finset (Pt ℤ)) (v : Pt ℤ → FreeIdx K.b N → ℝ) :
    ∃ (T : Finset (Link ℤ)) (u : Link ℤ → LieIdx N → ℝ), (∀ e ∉ T, ∀ l, u e l = 0) ∧ (∀ e, inTree K.b e → ∀ l, u e l = 0) ∧
      (∀ x ∈ S, ∀ i : FreeIdx K.b N, v x i = u (i.1.link x) i.1.2.2) ∧
      ∀ F : Link ℤ → LieIdx N → ℝ, ∑ x ∈ S, ∑ i : FreeIdx K.b N, v x i * F (i.1.link x) i.1.2.2 =
        ∑ e ∈ T, ∑ l, u e l * F e l := by
  classical
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set T := (S ×ˢ (Finset.univ : Finset ((Dir → Fin K.b) × Dir))).map (YMFlow.Lib.SUChart.linkE K.b hb).toEmbedding with hT
  set u : Link ℤ → LieIdx N → ℝ := fun e l => if h : ¬ inTree K.b e ∧ e ∈ T then
    v ((freeEquiv (N := N) K.b hb).symm ⟨(e, l), h.1⟩).1 ((freeEquiv (N := N) K.b hb).symm ⟨(e, l), h.1⟩).2 else 0 with hu
  have hv : ∀ x ∈ S, ∀ i : FreeIdx K.b N, v x i = u (i.1.link x) i.1.2.2 := by
    intro x hx i
    have h1 : ¬ inTree K.b (i.1.link x) := (freeOf K.b x i).2
    have h2 : i.1.link x ∈ T := Finset.mem_map.2 ⟨(x, i.1.1, i.1.2.1), by simp [hx], rfl⟩
    have h3 : (freeEquiv (N := N) K.b hb).symm ⟨(i.1.link x, i.1.2.2), h1⟩ = (x, i) :=
      (freeEquiv (N := N) K.b hb).symm_apply_apply (x, i)
    simp only [hu, dif_pos (And.intro h1 h2), h3]
  have h0 : ∀ e, inTree K.b e → ∀ l, u e l = 0 := fun e he l => dif_neg fun h => h.1 he
  refine ⟨T, u, fun e he l => dif_neg fun h => he h.2, h0, hv, fun F => ?_⟩
  rw [← YMFlow.Lib.SUChart.sum_cells K.b hb S fun e l => u e l * F e l]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← YMFlow.Lib.SUChart.sum_free K.b (fun j : CellIdx K.b N => u (j.link x) j.2.2 * F (j.link x) j.2.2) fun j hj => by
    rw [h0 _ ((YMFlow.Lib.Graphs.inTree_link K.b x j).2 hj), zero_mul]]
  exact Finset.sum_congr rfl fun i _ => by rw [hv x hx i]

/-- **The symbols of the second derivative at the flat field are invertible.** -/
private theorem symbol_unit (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N}
    (hX : ‖X‖ = 1) (k : Dir → ℝ) :
    IsUnit (YMFlow.Lib.Series.sym (fun z => (cellKer (critHessZ K (Fd.Winf 0) 1 1)).toC 0 0 z) k) := by
  classical
  obtain ⟨c₀, hc₀, hlow⟩ := form_lower hJ hq Fd hX
  set H := critHessZ K (Fd.Winf 0) 1 1 with hH
  set P₁ : Pt ℤ → Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ := fun z i j => H (freeOf K.b 0 i) (freeOf K.b z j) with hP₁
  set P₂ : Pt ℤ → Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ := fun z i j => if z = 0 ∧ i = j then c₀ else 0 with hP₂
  have hs₁ : ∀ i j, Summable fun z => |P₁ z i j| := fun i j => by
    obtain ⟨c', C', hc', -, hb⟩ := critHess_decay K (Fd.Winf 0)
    exact ((summable_exp_pdist hc' 0).mul_left C').of_nonneg_of_le (fun _ => abs_nonneg _) fun z => hb z i j
  have hs₂ : ∀ i j, Summable fun z => |P₂ z i j| := fun i j =>
    summable_of_ne_finset_zero (s := {0}) fun z hz => by
      simp only [Finset.mem_singleton] at hz
      simp [hP₂, hz]
  have hsym : ∀ p p', H p p' = H p' p := fun p p' => by
    rw [hH, crit_eq_KfQ _ hX, crit_eq_KfQ _ hX, KfQ0_symm K _ X hX p'.1.1 p.1.1]
    rfl
  have hPs : ∀ z i j, (P₁ - P₂) (-z) i j = (P₁ - P₂) z j i := fun z i j => by
    have h1 : P₁ (-z) i j = P₁ z j i := by
      have := critHess_shift K (Fd.Winf 0) z (-z) i j
      rw [add_neg_cancel, ← hH] at this
      show H _ _ = H _ _
      rw [← this, hsym]
    have h2 : P₂ (-z) i j = P₂ z j i := by simp only [hP₂, neg_eq_zero, eq_comm (a := i)]
    simp only [Pi.sub_apply, Matrix.sub_apply, h1, h2]
  have hpos : ∀ S v, 0 ≤ frm (P₁ - P₂) S v v := by
    intro S v
    obtain ⟨T, u, hu0, hut, huv, hsum⟩ := exists_coord (K := K) S v
    set Kf := KfQ K (Fd.Winf 0) X 0 with hKf
    set A : Link ℤ → Lie N := fun e => ∑ l, u e l • lieBasis N l with hA
    have hAb : ∀ e l, inner ℝ (lieBasis N l) (A e) = u e l := fun e l => by
      rw [hA, (lieBasis N).orthonormal.inner_right_fintype]
    set W : Link ℤ → LieIdx N → ℝ := fun e l => ∑ x' ∈ S, ∑ j : FreeIdx K.b N, v x' j * Kf e (j.1.link x') l j.1.2.2 with hW
    have hWT : ∀ e l, W e l = ∑ e' ∈ T, ∑ l', u e' l' * Kf e e' l l' := fun e l => hsum fun e' l' => Kf e e' l l'
    have e1 : ∀ x x' i j, P₁ (x' - x) i j = Kf (i.1.link x) (j.1.link x') i.1.2.2 j.1.2.2 := fun x x' i j => by
      have := critHess_shift K (Fd.Winf 0) x (x' - x) i j
      rw [add_sub_cancel] at this
      show H _ _ = _
      rw [hH, ← this, crit_eq_KfQ _ hX]
      rfl
    have e2 : frm (P₁ - P₂) S v v = ∑ x ∈ S, ∑ i : FreeIdx K.b N, v x i * W (i.1.link x) i.1.2.2 -
        c₀ * ∑ x ∈ S, ∑ i : FreeIdx K.b N, v x i * u (i.1.link x) i.1.2.2 := by
      have e3 : ∀ x ∈ S, ∑ x' ∈ S, ∑ i, ∑ j, v x i * (P₁ - P₂) (x' - x) i j * v x' j =
          ∑ i, v x i * W (i.1.link x) i.1.2.2 - c₀ * ∑ i, v x i * u (i.1.link x) i.1.2.2 := by
        intro x hx
        have e4 : ∀ x' i j, v x i * (P₁ - P₂) (x' - x) i j * v x' j =
            v x i * (v x' j * Kf (i.1.link x) (j.1.link x') i.1.2.2 j.1.2.2) -
              (if x' = x then (if i = j then c₀ * (v x i * v x j) else 0) else 0) := fun x' i j => by
          simp only [Pi.sub_apply, Matrix.sub_apply, e1, hP₂, sub_eq_zero]
          by_cases h1 : x' = x
          · by_cases h2 : i = j
            · subst h1; subst h2; simp only [and_self, if_true]; ring
            · simp only [h2, and_false, if_false, ite_self]; ring
          · simp only [h1, false_and, if_false]; ring
        simp only [e4, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hW, Finset.mul_sum]
        · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem x hx fun x' _ hx' => by simp [hx']]
          simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ]
          exact Finset.sum_congr rfl fun i _ => by rw [← huv x hx i]
      unfold frm
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, Finset.mul_sum]
    have e5 := hlow A T (fun e he => by simp [hA, hu0 e he]) (fun e he => by simp [hA, hut e he])
    have e6 : ∀ e, ‖A e‖ ^ 2 = ∑ l, u e l * u e l := fun e => by
      rw [norm_sq_basis]; exact Finset.sum_congr rfl fun l _ => by rw [hAb]; ring
    have e7 : ∑ e ∈ T, ∑ e' ∈ T, inner ℝ (A e) (matAct (Kf e e') (A e')) = ∑ e ∈ T, ∑ l, u e l * W e l := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [inner_matAct_basis, hAb, hWT, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l' _ => by ring
    rw [e2, hsum, hsum, ← e7]
    simp only [e6] at e5
    linarith
  have hpsd := symbol_psd (P₁ - P₂) (fun i j => ((hs₁ i j).add (hs₂ i j)).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun z => by simpa using abs_sub (P₁ z i j) (P₂ z i j)) hPs hpos k
  refine isUnit_of_lower _ hc₀ ?_
  convert hpsd using 1
  ext i j
  have hc : ∀ i j, Summable fun z => ((P₁ z i j : ℝ) : ℂ) * ewave k z := fun i j =>
    Summable.of_norm ((hs₁ i j).congr fun z => by
      rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hc₂ : ∀ i j, HasSum (fun z => ((P₂ z i j : ℝ) : ℂ) * ewave k z) (if i = j then (c₀ : ℂ) else 0) := fun i j => by
    have h0 : ewave k 0 = 1 := by simp [ewave, kdot]
    have := hasSum_ite_eq (0 : Pt ℤ) (if i = j then (c₀ : ℂ) else 0)
    refine this.congr_fun fun z => ?_
    by_cases hz : z = 0
    · subst hz; rw [h0]; by_cases hij : i = j <;> simp [hP₂, hij]
    · simp [hP₂, hz]
  have hd := ((hc i j).hasSum.sub (hc₂ i j)).tsum_eq
  have e8 : symP (P₁ - P₂) k i j = ∑' z, (((P₁ z i j : ℝ) : ℂ) * ewave k z - ((P₂ z i j : ℝ) : ℂ) * ewave k z) :=
    tsum_congr fun z => by simp only [Pi.sub_apply, Matrix.sub_apply, Complex.ofReal_sub, sub_mul]
  rw [e8, hd, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

/-- **The inverse `G0` in the tree gauge at `t = 0` exists.** -/
theorem exists_G0 (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1) :
    ∃ G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ, IsTreeInv0 K (Fd.Winf 0) X G0 :=
  exists_treeInv0 K (Fd.Winf 0) X (symbol_unit hJ hq Fd hX)

end YMFlow.M3.Proofs.Ends
