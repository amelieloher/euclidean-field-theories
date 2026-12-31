module

public import YMFlow.Lib.Ward.RV7
public import YMFlow.Lib.Resolvent.PK3

/-!
# YMFlow.Lib.Ward.RV8

Library subject `Ward`: kernels as vertices with two slots, and the composition of a vertex with kernels.

* `kSlots j j' D`: a function of two labels as a function of two slots, for injections `j`, `j'` of the sites into the sites of the slots.
* `vok_kernel`: a family of kernels which commute with the magnetic translations and with `ad_X` and decay exponentially in transport
  frames, uniformly in the index, has the properties `VOk`.
* `VOk.comp`: the composition of a vertex with a kernel in the first slot; the new slot is the last one. `VOk.comp_iter`: in the first
  `k` slots; for `k` the number of the slots their order is the old one. `ctr_kSlots`: the composition as a sum over the sites of the kernel.
* `vok_kernel_coarse`, `vok_kernel_fine`: kernels from the joint links to the coarse and to the fine links, in the slots of the joint space.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.SUChart (Ex)
variable {N : ℕ}

/-! ## Two slots -/

section Slots

variable {S S' T : Type} {R : Type*} [Zero R]

open Classical in
/-- A function of two labels as a function of two slots; zero at the other sites. -/
def kSlots (j : S → T) (j' : S' → T) (D : S × LieIdx N → S' × LieIdx N → R) (cfg : Fin 2 → T × LieIdx N) : R :=
  if h : (∃ s, j s = (cfg 0).1) ∧ ∃ s', j' s' = (cfg 1).1 then D (h.1.choose, (cfg 0).2) (h.2.choose, (cfg 1).2) else 0

theorem kSlots_mk {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    (D : S × LieIdx N → S' × LieIdx N → R) {cfg : Fin 2 → T × LieIdx N} {s : S} {s' : S'} (h0 : (cfg 0).1 = j s) (h1 : (cfg 1).1 = j' s') :
    kSlots j j' D cfg = D (s, (cfg 0).2) (s', (cfg 1).2) := by
  have h : (∃ s, j s = (cfg 0).1) ∧ ∃ s', j' s' = (cfg 1).1 := ⟨⟨s, h0.symm⟩, s', h1.symm⟩
  unfold kSlots
  rw [dif_pos h]
  have e1 : h.1.choose = s := hj (h.1.choose_spec.trans h0)
  have e2 : h.2.choose = s' := hj' (h.2.choose_spec.trans h1)
  rw [e1, e2]

theorem kSlots_off {j : S → T} {j' : S' → T} (D : S × LieIdx N → S' × LieIdx N → R) {cfg : Fin 2 → T × LieIdx N}
    (h : ¬((∃ s, j s = (cfg 0).1) ∧ ∃ s', j' s' = (cfg 1).1)) : kSlots j j' D cfg = 0 := by
  unfold kSlots
  rw [dif_neg h]

theorem sum_fin2 {I M : Type*} [Fintype I] [AddCommMonoid M] (f : (Fin 2 → I) → M) : ∑ β, f β = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end Slots

/-! ## Kernels -/

section Kernel

variable {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'}

/-- The covariance of a kernel, entry by entry. -/
theorem mag_entry {F : TKer N S S'} (hF : F.CommMagnetic X dS dS') (u : Pt ℤ) (s : S) (s' : S') (α β : LieIdx N) :
    tl F.lab (dS.shift u s, α) (dS'.shift u s', β) =
      ∑ a, ∑ b, (eM X u (dS.pos s) a α * eM X u (dS'.pos s') b β) * tl F.lab (s, a) (s', b) := by
  have h1 : ∀ y : Dir → ℝ, (eM X u y).transpose * eM X u y = 1 := fun y => mul_eq_one_comm.1 (eM_mul_transpose X u y)
  have h : blk (tl F.lab) (dS.shift u s) (dS'.shift u s') =
      (eM X u (dS.pos s)).transpose * blk (tl F.lab) s s' * eM X u (dS'.pos s') := by
    rw [mag_blk X hF (u := u) trivial s s']
    calc _ = 1 * blk (tl F.lab) (dS.shift u s) (dS'.shift u s') * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (eM X u (dS.pos s)).transpose * eM X u (dS.pos s) * blk (tl F.lab) (dS.shift u s) (dS'.shift u s') *
          ((eM X u (dS'.pos s')).transpose * eM X u (dS'.pos s')) := by rw [h1, h1]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 := congrFun (congrFun h α) β
  refine h2.trans ?_
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_apply]
  show eM X u (dS.pos s) a α * tl F.lab (s, a) (s', b) * _ = _
  ring

/-- The invariance of a kernel under `exp(x ad_X)`, entry by entry. -/
theorem rot_entry {F : TKer N S S'} (hF : F.CommColourX X) (x : ℝ) (s : S) (s' : S') (α β : LieIdx N) :
    ∑ a, ∑ b, (Ex X x a α * Ex X x b β) • tl F.lab (s, a) (s', b) = tl F.lab (s, α) (s', β) := by
  refine T3.ext fun n => ?_
  have hc : Commute (F n s s') (Ex X x) := by
    have h1 : Commute (F n s s') (adMat X) := ((commute_iff_eq _ _).2 (hF n s s')).symm
    exact (h1.smul_right x).exp_right
  have h1 : (Ex X x).transpose * F n s s' * Ex X x = F n s s' := by
    rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc, YMFlow.Lib.SUChart.Ex_transpose, ← YMFlow.Lib.SUChart.Ex_add, neg_add_cancel,
      YMFlow.Lib.SUChart.Ex_zero, Matrix.one_mul]
  have h2 := congrFun (congrFun h1 α) β
  refine Eq.trans ?_ h2
  simp only [T3.finset_sum_apply, T3.smul_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_apply]
  show Ex X x a α * Ex X x b β * F n s s' a b = _
  ring

/-- The exponent of the transports. -/
theorem kU_le (x y : Dir → ℝ) : 1 + |YMFlow.Lib.Misc.kU x y| ≤ (1 + enorm4 x) * (1 + enorm4 (x - y)) ^ 2 := by
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have hd := YMFlow.Lib.Misc.enorm4_nonneg (x - y)
  have h0 := YMFlow.Lib.Misc.abs_le_enorm4 x 0
  have h1 := YMFlow.Lib.Misc.abs_le_enorm4 (x - y) 0
  have h2 := YMFlow.Lib.Misc.abs_le_enorm4 (x - y) 1
  simp only [Pi.sub_apply] at h1 h2
  have e : YMFlow.Lib.Misc.kU x y = -(x 0 * (x 1 - y 1)) + 1 / 2 * ((x 0 - y 0) * (x 1 - y 1)) := by
    unfold YMFlow.Lib.Misc.kU; ring
  have h3 : |YMFlow.Lib.Misc.kU x y| ≤ enorm4 x * enorm4 (x - y) + 1 / 2 * (enorm4 (x - y) * enorm4 (x - y)) := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul]; exact mul_le_mul h0 h2 (abs_nonneg _) hx
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hd) (by norm_num)
  nlinarith [mul_nonneg hx hd, mul_nonneg hd hd, mul_nonneg hx (mul_nonneg hd hd)]

/-- The coefficients of a family of kernels which decays exponentially in transport frames: exponential decay, with a constant which grows
polynomially in the position of one of the two sites. -/
theorem n3_kernel_le {ι : Type*} {F : ι → TKer N S S'} (hD : ∃ C c : ℝ, 0 < c ∧ ∀ i (n : Fin 3) (s : S) (s' : S') (α β : LieIdx N),
      |taylorCoeff n (fun t => (F i).frame X dS dS' t s s' α β)| ≤ C * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s')))) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ i s s' α β, ∀ p : Dir → ℝ, p = dS.pos s ∨ p = dS'.pos s' →
      n3 (tl (F i).lab (s, α) (s', β)) ≤ B * (1 + enorm4 p) ^ 2 * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s'))) := by
  obtain ⟨C, c, hc, h⟩ := hD
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) 4
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  set a : ℝ := 3 * YMFlow.Lib.Taylor.cA (adMat X) with ha
  refine ⟨c / 2, half_pos hc, (Fintype.card (LieIdx N) : ℝ) * (a * A * (3 * |C|)), by positivity, fun i s s' α β p hp => ?_⟩
  set d : ℝ := enorm4 (dS.pos s - dS'.pos s') with hd
  have hd0 : 0 ≤ d := YMFlow.Lib.Misc.enorm4_nonneg _
  have hp0 := YMFlow.Lib.Misc.enorm4_nonneg p
  have hk : 1 + |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')| ≤ (1 + enorm4 p) * (1 + d) ^ 2 := by
    rcases hp with rfl | rfl
    · exact kU_le _ _
    · have h1 := kU_le (dS'.pos s') (dS.pos s)
      have e1 : |YMFlow.Lib.Misc.kU (dS'.pos s') (dS.pos s)| = |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')| := by
        rw [← abs_neg]; congr 1; unfold YMFlow.Lib.Misc.kU; ring
      have e2 : enorm4 (dS'.pos s' - dS.pos s) = d := by rw [hd, ← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
      rwa [e1, e2] at h1
  have hU : ∀ γ, n3 (tT fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) ≤ a * (1 + enorm4 p) ^ 2 * (A * Real.exp (c / 2 * d)) := fun γ => by
    have e : (fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) =
        fun t => YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s') * t) α γ :=
      funext fun t => by rw [YMFlow.Lib.SUChart.Upsilon_eq]
    rw [e]
    refine (n3_tT_ex _ _ _ _).trans ?_
    have h2 := pow_le_pow_left₀ (by positivity) hk 2
    calc 3 * (1 + |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
        ≤ 3 * ((1 + enorm4 p) * (1 + d) ^ 2) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
      _ = a * (1 + enorm4 p) ^ 2 * (1 + d) ^ 4 := by rw [ha]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA d hd0) (by positivity)
  have hfr : ∀ γ, n3 (tT fun t => (F i).frame X dS dS' t s s' γ β) ≤ 3 * |C| * Real.exp (-(c * d)) := fun γ => by
    refine (n3_le_of _ (|C| * Real.exp (-(c * d))) fun n => ?_).trans (le_of_eq (by ring))
    rw [tT_apply]
    exact (h i n s s' γ β).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have sfr : ∀ γ, ContDiffAt ℝ 2 (fun t => (F i).frame X dS dS' t s s' γ β) 0 := fun γ => by
    simp only [TKer.frame, Matrix.mul_apply]
    exact (ContDiff.sum fun δ _ => (contDiff_Ups X _ _ _ _).mul (contDiff_eval (F i) s s' δ β)).contDiffAt
  have e : tl (F i).lab (s, α) (s', β) = ∑ γ, (tT fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) *
      tT fun t => (F i).frame X dS dS' t s s' γ β := by
    have e1 : tl (F i).lab (s, α) (s', β) = tT fun t => (F i).eval t s s' α β := (tT_eval (F i) s s' α β).symm
    have e2 : (fun t => (F i).eval t s s' α β) =
        fun t => ∑ γ, Upsilon X t (dS.pos s) (dS'.pos s') α γ * (F i).frame X dS dS' t s s' γ β := by
      funext t
      conv_lhs => rw [YMFlow.Lib.SUChart.eval_eq_frame X dS dS' (F i) t s s']
      rw [Matrix.mul_apply]
    rw [e1, e2, tT_sum _ _ fun γ => (contDiff_Ups X _ _ _ _).contDiffAt.mul (sfr γ)]
    exact Finset.sum_congr rfl fun γ _ => tT_mul (contDiff_Ups X _ _ _ _).contDiffAt (sfr γ)
  rw [e]
  refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ => (n3_mul_le _ _).trans
    (mul_le_mul (hU γ) (hfr γ) (n3_nonneg _) (by positivity))).trans (le_of_eq ?_))
  have e2 : Real.exp (c / 2 * d) * Real.exp (-(c * d)) = Real.exp (-(c / 2 * d)) := by rw [← Real.exp_add]; congr 1; ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← e2]
  ring

variable {T : Type} {dT : SiteData T}

/-- A kernel of a covariant pair as a function of two slots: covariance. -/
theorem kSlots_cv (hT : SOk dT) {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    (pj : ∀ s, dT.pos (j s) = dS.pos s) (pj' : ∀ s, dT.pos (j' s) = dS'.pos s) (sj : ∀ u s, dT.shift u (j s) = j (dS.shift u s))
    (sj' : ∀ u s, dT.shift u (j' s) = j' (dS'.shift u s)) {F : TKer N S S'} (hM : F.CommMagnetic X dS dS') (u : Pt ℤ) (s : Fin 2 → T)
    (α : Fin 2 → LieIdx N) : kSlots j j' (tl F.lab) (fun r => (dT.shift u (s r), α r)) =
      ∑ β : Fin 2 → LieIdx N, (∏ r, tT fun t => phT X t u (dT.pos (s r)) (β r) (α r)) * kSlots j j' (tl F.lab) fun r => (s r, β r) := by
  by_cases q : (∃ x, j x = s 0) ∧ ∃ y, j' y = s 1
  · obtain ⟨⟨x, hx⟩, y, hy⟩ := q
    rw [kSlots_mk hj hj' (tl F.lab) (s := dS.shift u x) (s' := dS'.shift u y) (by rw [← sj, hx]) (by rw [← sj', hy]),
      mag_entry hM u x y, sum_fin2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [kSlots_mk hj hj' (tl F.lab) (s := x) (s' := y) hx.symm hy.symm, Fin.prod_univ_two, ← hx, ← hy, pj, pj']
    rfl
  · have q' : ¬((∃ x, j x = dT.shift u (s 0)) ∧ ∃ y, j' y = dT.shift u (s 1)) := fun ⟨⟨x, hx⟩, y, hy⟩ => q
      ⟨⟨dS.shift (-u) x, by rw [← sj, hx, hT.neg]⟩, dS'.shift (-u) y, by rw [← sj', hy, hT.neg]⟩
    rw [kSlots_off _ q']
    exact (Finset.sum_eq_zero fun β _ => by rw [kSlots_off _ q, mul_zero]).symm

/-- A kernel of a covariant pair as a function of two slots: invariance under `exp(x ad_X)`. -/
theorem kSlots_rot {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    {F : TKer N S S'} (hC : F.CommColourX X) (x : ℝ) (s : Fin 2 → T) (α : Fin 2 → LieIdx N) :
    ∑ β : Fin 2 → LieIdx N, (∏ r, Ex X x (β r) (α r)) • kSlots j j' (tl F.lab) (fun r => (s r, β r)) =
      kSlots j j' (tl F.lab) fun r => (s r, α r) := by
  by_cases q : (∃ x, j x = s 0) ∧ ∃ y, j' y = s 1
  · obtain ⟨⟨z, hz⟩, y, hy⟩ := q
    rw [kSlots_mk hj hj' (tl F.lab) (s := z) (s' := y) hz.symm hy.symm, ← rot_entry hC x z y, sum_fin2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [kSlots_mk hj hj' (tl F.lab) (s := z) (s' := y) hz.symm hy.symm, Fin.prod_univ_two]
    rfl
  · rw [kSlots_off _ q]
    exact Finset.sum_eq_zero fun β _ => by rw [kSlots_off _ q, smul_zero]

/-- **Kernels are vertices with two slots**: a family of kernels which commute with the magnetic translations and with `ad_X` and decay
exponentially in transport frames, uniformly in the index. -/
theorem vok_kernel {ι : Type*} (hT : SOk dT) {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    (pj : ∀ s, dT.pos (j s) = dS.pos s) (pj' : ∀ s, dT.pos (j' s) = dS'.pos s) (sj : ∀ u s, dT.shift u (j s) = j (dS.shift u s))
    (sj' : ∀ u s, dT.shift u (j' s) = j' (dS'.shift u s)) {F : ι → TKer N S S'} (hM : ∀ i, (F i).CommMagnetic X dS dS')
    (hC : ∀ i, (F i).CommColourX X) (hD : ∃ C c : ℝ, 0 < c ∧ ∀ i (n : Fin 3) (s : S) (s' : S') (α β : LieIdx N),
      |taylorCoeff n (fun t => (F i).frame X dS dS' t s s' α β)| ≤ C * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s')))) :
    VOk X dT fun i => kSlots j j' (tl (F i).lab) where
  cv i := kSlots_cv hT hj hj' pj pj' sj sj' (hM i)
  rot i := kSlots_rot hj hj' (hC i)
  dec := by
    obtain ⟨c, hc, B, hB0, hB⟩ := n3_kernel_le hD
    refine ⟨c, hc, fun r₀ s₀ => ⟨B * (1 + enorm4 (dT.pos s₀)) ^ 2, fun i s α hs r => ?_⟩⟩
    have e0 := YMFlow.Lib.Misc.enorm4_nonneg (dT.pos s₀)
    by_cases q : (∃ x, j x = s 0) ∧ ∃ y, j' y = s 1
    · obtain ⟨⟨x, hx⟩, y, hy⟩ := q
      rw [kSlots_mk hj hj' (tl (F i).lab) (s := x) (s' := y) hx.symm hy.symm]
      have hp : dT.pos s₀ = dS.pos x ∨ dT.pos s₀ = dS'.pos y := by
        rw [← hs]
        revert r₀
        rw [Fin.forall_fin_two]
        exact ⟨fun _ => .inl (by rw [← hx, pj]), fun _ => .inr (by rw [← hy, pj'])⟩
      refine (hB i x y _ _ _ hp).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ hc.le))) (by positivity))
      have hr : dT.pos (s r) = dS.pos x ∨ dT.pos (s r) = dS'.pos y := by
        revert r
        rw [Fin.forall_fin_two]
        exact ⟨.inl (by rw [← hx, pj]), .inr (by rw [← hy, pj'])⟩
      have hd := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos x - dS'.pos y)
      rcases hp with hp | hp <;> rcases hr with hr | hr <;> rw [hp, hr]
      · rw [sub_self, YMFlow.Lib.Misc.enorm4_zero]; exact hd
      · rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
      · rw [sub_self, YMFlow.Lib.Misc.enorm4_zero]; exact hd
    · rw [kSlots_off _ q, n3_zero]
      positivity

end Kernel

/-! ## Composition -/

section Comp

variable {ι : Type*} {S : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : ι → (Fin (m + 1) → S × LieIdx N) → T3}
  {W : ι → (Fin 2 → S × LieIdx N) → T3}

/-- The composition as a sum over the sites of the kernel. -/
theorem ctr_kSlots {S₁ S₂ : Type} {j : S₁ → S} (hj : Function.Injective j) {j' : S₂ → S} (hj' : Function.Injective j')
    (U : (Fin (m + 1) → S × LieIdx N) → T3) (D : S₁ × LieIdx N → S₂ × LieIdx N → T3) (cfg : Fin (m + 1) → S × LieIdx N) {y : S₂}
    (hy : (cfg (Fin.last m)).1 = j' y) : ctr (n := 1) U (kSlots j j' D) cfg =
      ∑' x : S₁, ∑ γ, U (Fin.cons (j x, γ) fun r => cfg r.castSucc) * D (x, γ) (y, (cfg (Fin.last m)).2) := by
  unfold ctr
  rw [← hj.tsum_eq fun s hs => ?_]
  · refine tsum_congr fun x => Finset.sum_congr rfl fun γ _ => ?_
    rw [kSlots_mk hj hj' D (s := x) (s' := y) rfl hy]
    rfl
  · by_contra q
    refine hs (Finset.sum_eq_zero fun γ _ => ?_)
    rw [kSlots_off _ fun h => q ⟨h.1.choose, h.1.choose_spec⟩, mul_zero]

end Comp

/-! ## The joint space -/

section Joint

variable {ι : Type*} {b : ℕ} {X : Lie N} {F : ι → TKer N JLink (Link ℤ)}

end Joint

end YMFlow.Lib.Ward
