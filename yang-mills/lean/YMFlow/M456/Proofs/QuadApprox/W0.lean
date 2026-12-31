module

public import YMFlow.M456.Proofs.QuadApprox.Grad
public import YMFlow.Lib.OneStep.OneStep01

/-!
# l.quadapprox, helper: the coefficients of `𝒲₀`

`W0Kern e e' = Σ_{(f,b) ∈ loop(e)} ±[f = e']` (`W0Kern_eq`, from Lib `loopHol_eq_lval`): the row at `e` sums a
field along the closed loop of `e` (`hasSum_W0`), which kills gradients (`W0_grad`, telescoping), has absolute
sum at most the length of the loop (`summable_abs_W0`, `tsum_abs_W0_le`), and lives on the links of the loop,
which stay in the box `Y_R` when `e` does (`inBox_of_W0`). The column at `x` is `δ_x - ∇φ_x` with
`|φ_x(z)| ≤ Σ_α |z_α|` (`W0Kern_col`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow YMFlow.Lib.OneStep

/-- The signed sum of `A` along a list of signed links. -/
def wsum (L : List (Link ℤ × Bool)) (A : Link ℤ → ℝ) : ℝ := (L.map fun a => if a.2 then A a.1 else -A a.1).sum

theorem wsum_nil (A : Link ℤ → ℝ) : wsum [] A = 0 := rfl

theorem wsum_cons (a : Link ℤ × Bool) (L : List (Link ℤ × Bool)) (A : Link ℤ → ℝ) :
    wsum (a :: L) A = (if a.2 then A a.1 else -A a.1) + wsum L A := by
  simp [wsum]

theorem wsum_append (L L' : List (Link ℤ × Bool)) (A : Link ℤ → ℝ) : wsum (L ++ L') A = wsum L A + wsum L' A := by
  simp [wsum]

theorem wsum_invL (L : List (Link ℤ × Bool)) (A : Link ℤ → ℝ) : wsum (invL L) A = -wsum L A := by
  induction L with
  | nil => simp [invL, wsum]
  | cons a L ih =>
    have : invL (a :: L) = invL L ++ [(a.1, !a.2)] := by simp [invL]
    rw [this, wsum_append, ih, wsum_cons]
    obtain ⟨f, b⟩ := a
    cases b <;> simp [wsum]

theorem toAdd_lval (A : Link ℤ → ℝ) (L : List (Link ℤ × Bool)) :
    Multiplicative.toAdd (lval (fun f => Multiplicative.ofAdd (A f)) L) = wsum L A := by
  induction L with
  | nil => simp [lval, wsum]
  | cons a L ih =>
    have h : lval (fun f => Multiplicative.ofAdd (A f)) (a :: L) =
        (if a.2 then Multiplicative.ofAdd (A a.1) else (Multiplicative.ofAdd (A a.1))⁻¹) *
          lval (fun f => Multiplicative.ofAdd (A f)) L := by simp [lval]
    rw [h, toAdd_mul, ih, wsum_cons]
    split_ifs <;> simp

theorem W0Kern_eq (e e' : Link ℤ) : W0Kern e e' = wsum (loopL e.1 e.2) (unitField e') := by
  unfold W0Kern
  rw [loopHol_eq_lval, toAdd_lval]

theorem unitField_apply (e f : Link ℤ) : unitField e f = if f = e then 1 else 0 := by
  simp [unitField, Pi.single_apply]

/-- The row of a list sums a field along the list. -/
theorem hasSum_wsum (L : List (Link ℤ × Bool)) (A : Link ℤ → ℝ) :
    HasSum (fun e' => wsum L (unitField e') * A e') (wsum L A) := by
  induction L with
  | nil => simp [wsum_nil, hasSum_zero]
  | cons a L ih =>
    simp only [wsum_cons, add_mul]
    refine HasSum.add ?_ ih
    have h : (fun e' => (if a.2 then unitField e' a.1 else -unitField e' a.1) * A e') =
        fun e' => if e' = a.1 then (if a.2 then A a.1 else -A a.1) else 0 := by
      funext e'
      by_cases he : e' = a.1
      · subst he; simp [unitField_apply]
      · simp [unitField_apply, Ne.symm he, he]
    rw [h]
    exact hasSum_ite_eq _ _

theorem hasSum_W0 (e : Link ℤ) (A : Link ℤ → ℝ) :
    HasSum (fun e' => W0Kern e e' * A e') (wsum (loopL e.1 e.2) A) := by
  simp_rw [W0Kern_eq]
  exact hasSum_wsum _ A

/-! ## Gradients telescope -/

theorem wsum_segL_grad (ψ : Pt ℤ → ℝ) (w0 : Pt ℤ) (k : Dir) (t : ℤ) :
    wsum (segL w0 k t) (grad ψ) = ψ (w0 + t • unit k) - ψ w0 := by
  have hpos : ∀ n : ℕ, wsum ((List.range n).map fun j : ℕ => ((w0 + (j : ℤ) • unit k, k), true)) (grad ψ) =
      ψ (w0 + (n : ℤ) • unit k) - ψ w0 := by
    intro n
    induction n with
    | zero => simp [wsum]
    | succ n ih =>
      rw [List.range_succ, List.map_append, wsum_append, ih]
      simp only [List.map_cons, List.map_nil, wsum_cons, wsum_nil, if_true, grad, Link.tgt, add_zero]
      have : w0 + (n : ℤ) • unit k + unit k = w0 + ((n + 1 : ℕ) : ℤ) • unit k := by
        funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Pi.single_apply]; push_cast; ring
      rw [this]; ring
  have hneg : ∀ n : ℕ, wsum ((List.range n).map fun j : ℕ =>
      ((w0 + (-((j : ℤ) + 1)) • unit k, k), false)) (grad ψ) = ψ (w0 + (-(n : ℤ)) • unit k) - ψ w0 := by
    intro n
    induction n with
    | zero => simp [wsum]
    | succ n ih =>
      rw [List.range_succ, List.map_append, wsum_append, ih]
      simp only [List.map_cons, List.map_nil, wsum_cons, wsum_nil, Bool.false_eq_true, if_false, grad,
        Link.tgt, add_zero]
      have h1 : w0 + (-((n : ℤ) + 1)) • unit k + unit k = w0 + (-(n : ℤ)) • unit k := by
        funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Pi.single_apply]; ring
      have h2 : (-(((n + 1 : ℕ) : ℤ))) = -((n : ℤ) + 1) := by push_cast; ring
      rw [h1, h2]; ring
  unfold segL
  split_ifs with ht
  · rw [hpos, Int.toNat_of_nonneg ht]
  · rw [hneg, Int.toNat_of_nonneg (by omega)]
    congr 3
    ring

theorem wsum_pathL_grad (ψ : Pt ℤ → ℝ) (z : Pt ℤ) : wsum (pathL z) (grad ψ) = ψ z - ψ 0 := by
  unfold pathL
  simp only [wsum_append, wsum_segL_grad]
  have h0 : YMFlow.Lib.Graphs.offPt z 0 + z 0 • unit 0 = YMFlow.Lib.Graphs.offPt z 1 := by
    funext a; fin_cases a <;> simp [YMFlow.Lib.Graphs.offPt, unit]
  have h1 : YMFlow.Lib.Graphs.offPt z 1 + z 1 • unit 1 = YMFlow.Lib.Graphs.offPt z 2 := by
    funext a; fin_cases a <;> simp [YMFlow.Lib.Graphs.offPt, unit]
  have h2 : YMFlow.Lib.Graphs.offPt z 2 + z 2 • unit 2 = YMFlow.Lib.Graphs.offPt z 3 := by
    funext a; fin_cases a <;> simp [YMFlow.Lib.Graphs.offPt, unit]
  have h3 : YMFlow.Lib.Graphs.offPt z 3 + z 3 • unit 3 = z := by
    funext a; fin_cases a <;> simp [YMFlow.Lib.Graphs.offPt, unit]
  have e0 : YMFlow.Lib.Graphs.offPt z 0 = 0 := by funext a; simp [YMFlow.Lib.Graphs.offPt]
  rw [h0, h1, h2, h3, e0]
  ring

theorem wsum_loopL_grad (ψ : Pt ℤ → ℝ) (z : Pt ℤ) (i : Dir) : wsum (loopL z i) (grad ψ) = 0 := by
  unfold loopL
  rw [wsum_append, wsum_append, wsum_invL, wsum_pathL_grad, wsum_pathL_grad]
  simp [wsum, grad, Link.tgt]

/-- `𝒲₀` kills gradients. -/
theorem W0_grad (e : Link ℤ) (ψ : Pt ℤ → ℝ) : ∑' e', W0Kern e e' * grad ψ e' = 0 := by
  rw [(hasSum_W0 e (grad ψ)).tsum_eq, wsum_loopL_grad]

/-! ## Absolute sums and supports -/

theorem abs_wsum_unit_le (L : List (Link ℤ × Bool)) (e' : Link ℤ) :
    |wsum L (unitField e')| ≤ wsum (L.map fun a => (a.1, true)) (unitField e') := by
  induction L with
  | nil => simp [wsum]
  | cons a L ih =>
    rw [List.map_cons, wsum_cons, wsum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    simp only [unitField_apply]
    split_ifs <;> simp

theorem hasSum_abs_W0_bound (e : Link ℤ) :
    HasSum (fun e' => wsum ((loopL e.1 e.2).map fun a => (a.1, true)) (unitField e'))
      ((loopL e.1 e.2).length : ℝ) := by
  have h := hasSum_wsum ((loopL e.1 e.2).map fun a => (a.1, true)) (fun _ => 1)
  simp only [mul_one] at h
  convert h using 1
  have : ∀ L : List (Link ℤ × Bool), wsum (L.map fun a => (a.1, true)) (fun _ => 1) = L.length := by
    intro L
    induction L with
    | nil => simp [wsum]
    | cons a L ih => rw [List.map_cons, wsum_cons, ih]; simp; ring
  rw [this]

theorem summable_abs_W0 (e : Link ℤ) : Summable fun e' => |W0Kern e e'| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => by rw [W0Kern_eq]; exact abs_wsum_unit_le _ _)
    (hasSum_abs_W0_bound e).summable

theorem tsum_abs_W0_le (e : Link ℤ) : ∑' e', |W0Kern e e'| ≤ (loopL e.1 e.2).length :=
  (Summable.tsum_le_tsum (fun e' => by rw [W0Kern_eq]; exact abs_wsum_unit_le _ _) (summable_abs_W0 e)
    (hasSum_abs_W0_bound e).summable).trans (hasSum_abs_W0_bound e).tsum_eq.le

theorem wsum_unit_eq_zero {L : List (Link ℤ × Bool)} {e' : Link ℤ} (h : ∀ a ∈ L, a.1 ≠ e') :
    wsum L (unitField e') = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [wsum_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp [unitField_apply, h a List.mem_cons_self]

theorem mem_of_W0_ne {e e' : Link ℤ} (h : W0Kern e e' ≠ 0) : ∃ a ∈ loopL e.1 e.2, a.1 = e' := by
  by_contra hc
  push Not at hc
  exact h (by rw [W0Kern_eq]; exact wsum_unit_eq_zero hc)

theorem length_segL (w0 : Pt ℤ) (k : Dir) (t : ℤ) : (segL w0 k t).length = t.natAbs := by
  unfold segL
  split_ifs with h <;> simp <;> omega

theorem length_pathL (z : Pt ℤ) : (pathL z).length = ∑ a : Dir, (z a).natAbs := by
  simp [pathL, length_segL, Fin.sum_univ_four, add_assoc]

theorem length_loopL_le (z : Pt ℤ) (i : Dir) :
    (loopL z i).length ≤ 2 * ∑ a : Dir, (z a).natAbs + 2 := by
  have h : (loopL z i).length = (pathL z).length + 1 + (pathL (z + unit i)).length := by
    simp [loopL, invL]; ring
  rw [h, length_pathL, length_pathL]
  have h2 : ∑ a : Dir, ((z + unit i : Pt ℤ) a).natAbs ≤ ∑ a : Dir, (z a).natAbs + 1 := by
    have : ∀ a : Dir, ((z + unit i : Pt ℤ) a).natAbs ≤ (z a).natAbs + (if a = i then 1 else 0) := by
      intro a
      simp only [Pi.add_apply, unit, Pi.single_apply]
      split_ifs <;> omega
    refine (Finset.sum_le_sum fun a _ => this a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  omega

/-! ## Links of the paths -/

/-- `|w_a| ≤ |z_a|` for every coordinate. -/
def Below (z w : Pt ℤ) : Prop := ∀ a, (w a).natAbs ≤ (z a).natAbs

theorem below_segL {z : Pt ℤ} (k : Dir) {a : Link ℤ × Bool}
    (ha : a ∈ segL (YMFlow.Lib.Graphs.offPt z k) k (z k)) : Below z a.1.1 ∧ Below z a.1.tgt := by
  unfold segL at ha
  split_ifs at ha with ht
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    have hj' : (j : ℤ) < z k := by omega
    refine ⟨fun b => ?_, fun b => ?_⟩ <;>
    · simp only [Link.tgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Pi.single_apply,
        YMFlow.Lib.Graphs.offPt]
      split_ifs <;> subst_vars <;> (simp_all; try omega)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    have hj' : (j : ℤ) < -z k := by omega
    refine ⟨fun b => ?_, fun b => ?_⟩ <;>
    · simp only [Link.tgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Pi.single_apply,
        YMFlow.Lib.Graphs.offPt]
      split_ifs <;> subst_vars <;> (simp_all; try omega)

theorem below_pathL {z : Pt ℤ} {a : Link ℤ × Bool} (ha : a ∈ pathL z) : Below z a.1.1 ∧ Below z a.1.tgt := by
  unfold pathL at ha
  simp only [List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact below_segL 0 ha
  · exact below_segL 1 ha
  · exact below_segL 2 ha
  · exact below_segL 3 ha

theorem inCube_of_below {R : ℕ} {z w : Pt ℤ} (hz : InCube 0 R z) (h : Below z w) : InCube 0 R w := fun a => by
  have h1 := hz a
  have h2 := h a
  simp only [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs] at h1 ⊢
  omega

/-- The links of the loop of a link of `Y_R` are links of `Y_R`. -/
theorem inBox_of_mem_loopL {R : ℕ} {e : Link ℤ} (he : InBox R e) {a : Link ℤ × Bool} (ha : a ∈ loopL e.1 e.2) :
    InBox R a.1 := by
  unfold loopL invL at ha
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at ha
  rcases ha with (ha | rfl) | ⟨b, hb, rfl⟩
  · obtain ⟨h1, h2⟩ := below_pathL ha
    exact ⟨inCube_of_below he.1 h1, inCube_of_below he.1 h2⟩
  · exact he
  · obtain ⟨h1, h2⟩ := below_pathL hb
    exact ⟨inCube_of_below he.2 h1, inCube_of_below he.2 h2⟩

theorem inBox_of_W0 {R : ℕ} {e e' : Link ℤ} (he : InBox R e) (h : W0Kern e e' ≠ 0) : InBox R e' := by
  obtain ⟨a, ha, rfl⟩ := mem_of_W0_ne h
  exact inBox_of_mem_loopL he ha

/-! ## Columns -/

/-- `φ_x(z)`, the signed number of passages of the path from `0` to `z` through `x`. -/
def phiCol (x : Link ℤ) (z : Pt ℤ) : ℝ := wsum (pathL z) (unitField x)

/-- The column of `𝒲₀` at `x` is `δ_x - ∇φ_x`. -/
theorem W0Kern_col (e x : Link ℤ) : W0Kern e x = unitField x e - grad (phiCol x) e := by
  rw [W0Kern_eq]
  unfold loopL
  rw [wsum_append, wsum_append, wsum_invL]
  simp [wsum, phiCol, grad, Link.tgt]
  ring

theorem abs_phiCol_le (x : Link ℤ) (z : Pt ℤ) : |phiCol x z| ≤ ∑ a : Dir, |(z a : ℝ)| := by
  unfold phiCol
  refine (abs_wsum_unit_le _ _).trans ?_
  have hle : ∀ L : List (Link ℤ × Bool), wsum (L.map fun a => (a.1, true)) (unitField x) ≤ L.length := by
    intro L
    induction L with
    | nil => simp [wsum]
    | cons a L ih =>
      rw [List.map_cons, wsum_cons, List.length_cons]
      simp only [unitField_apply, if_true]
      push_cast
      split_ifs <;> linarith
  refine (hle _).trans ?_
  rw [length_pathL]
  push_cast
  exact Finset.sum_le_sum fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]

end YMFlow.M456.Proofs.QuadApprox
