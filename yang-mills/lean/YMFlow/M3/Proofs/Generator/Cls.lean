module

public import YMFlow.M3.Proofs.Generator.Mn
public import YMFlow.M3.Proofs.Generator.Star
public import YMFlow.Lib.Resolvent.PK4

/-!
# l.generator, helper: the families of the class `O_a` are given by symbols; products with local kernels
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Taylor

variable {N b : ℕ} {X : Lie N} {κ κ' κ₀ : JSpace} {a : ℤ}

/-- The symbols of a family: the extensions of the library at representatives of the types. -/
def symOf (b : ℕ) (κ κ' : JSpace) (g : Fin 3 → Rg → κ.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (j : Fin 3) (R : Rg) (τ τ' : TyJ) (α β : LieIdx N) (x : Dir → ℝ) : ℝ :=
  open Classical in
  if h : (∃ s, κ.typ b s = τ) ∧ ∃ s', κ'.typ b s' = τ' then g j R h.1.choose h.2.choose α β x else 0

/-- **The families of the class `O_a` are given by symbols.** -/
theorem Rep.ofClass (hb : 1 ≤ b) {F : ℝ → TKer N κ.Ty κ'.Ty}
    (h : IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a F) : Rep X b κ κ' a F := by
  obtain ⟨C, Cq, Fn, hC, hCq, hd⟩ := YMFlow.Lib.Resolvent.isClassO_data h
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Resolvent.chi_bound
  have hE := fun R : Rg => YMFlow.Lib.Resolvent.extG_spec X hb κ κ' a F hC hCq hd hA0 hA R.2
  set g : Fin 3 → Rg → κ.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ := fun j R s s' =>
    YMFlow.Lib.Resolvent.extG X b κ κ' F Fn R.1 j s s'
  refine ⟨h.1, ⌈C⌉₊, symOf b κ κ' g, fun j => ⟨fun p => ?_, ?_⟩, fun j R s s' α β => ?_⟩
  · show ContDiff ℝ ∞ fun x => symOf b κ κ' g j p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x
    unfold symOf
    split_ifs with h1
    · exact ((hE p.1).1 j _ _ _ _).1
    · exact contDiff_const
  · refine ⟨_, fun q => YMFlow.Lib.Resolvent.extK_nonneg hA0 hCq ((a : ℝ) - 4 + 2 * (j : ℕ)) (C := C) (zero_le_one.trans hC) q, fun p q x => ?_⟩
    have hL : (1 : ℝ) ≤ Lg (lr p.1) ‖x‖ := one_le_Lg (lr_half p.1) (norm_nonneg x)
    have h0 := YMFlow.Lib.Resolvent.extK_nonneg hA0 hCq ((a : ℝ) - 4 + 2 * (j : ℕ)) (C := C) (zero_le_one.trans hC) q
    have hx : (0 : ℝ) < (1 + ‖x‖) ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) := Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) _
    show ‖iteratedFDeriv ℝ q (fun x => symOf b κ κ' g j p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) x‖ ≤ _
    unfold symOf
    split_ifs with h1
    · refine (((hE p.1).1 j _ _ _ _).2 q x).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0 hx.le))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil C)
    · have h2 : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 := by
        have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)
        exact congrFun this x
      rw [h2, norm_zero]
      exact mul_nonneg (mul_nonneg h0 hx.le) (pow_nonneg (zero_le_one.trans hL) _)
  · have hh : (∃ t, κ.typ b t = κ.typ b s) ∧ ∃ t', κ'.typ b t' = κ'.typ b s' := ⟨⟨s, rfl⟩, ⟨s', rfl⟩⟩
    obtain ⟨s₁, e1, e2, e3⟩ := YMFlow.Lib.Resolvent.fc_rep hb (h.1 R.1 R.2).1 (h.1 R.1 R.2).2 hh.1.choose_spec.symm s'
    unfold symOf
    rw [dif_pos hh, e3 j, ← e2]
    exact (hE R).2 j _ s₁ _ (e1.trans hh.2.choose_spec.symm) α β

theorem shiftPos (hb : 1 ≤ b) (κ : JSpace) : YMFlow.Lib.Torus.ShiftPos (κ.sites b) := YMFlow.Lib.Resolvent.pos_shift κ hb

theorem Rep.adj (hb : 1 ≤ b) {F : ℝ → TKer N κ.Ty κ'.Ty} (h : Rep X b κ κ' a F) : Rep X b κ' κ a fun R => (F R).adj :=
  Rep.ofClass hb (YMFlow.Lib.Resolvent.isClassO_adj (shiftPos hb κ) (shiftPos hb κ') h.toClass)

/-- A local covariant kernel (the kernels `J` of l.compositions). -/
structure Jk (X : Lie N) (b : ℕ) (κ κ₀ : JSpace) (J : TKer N κ.Ty κ₀.Ty) : Prop where
  exp : J.ExpDecay X (κ.sites b) (κ₀.sites b)
  mag : J.CommMagnetic X (κ.sites b) (κ₀.sites b)
  col : J.CommColourX X

theorem exp_adj {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (hC : F.CommColourX X)
    (h : F.ExpDecay X dS dS') : F.adj.ExpDecay X dS' dS := by
  obtain ⟨C, c, hc, hb⟩ := h
  refine ⟨C, c, hc, fun j s' s α β => ?_⟩
  have e1 := congrFun (congrFun (YMFlow.Lib.Resolvent.fc_adj dS dS' hC j s s') α) β
  have e2 : enorm4 (dS'.pos s' - dS.pos s) = enorm4 (dS.pos s - dS'.pos s') := by
    unfold enorm4 esq
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => by rw [Pi.sub_apply, Pi.sub_apply]; ring)
  rw [e2]
  exact (le_of_eq (congrArg abs e1)).trans (hb j s s' β α)

theorem Jk.adj (hb : 1 ≤ b) {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) : Jk X b κ₀ κ J.adj :=
  ⟨exp_adj h.col h.exp, YMFlow.Lib.Resolvent.commMagnetic_adj (shiftPos hb κ) (shiftPos hb κ₀) h.mag h.col,
    YMFlow.Lib.Resolvent.commColourX_adj h.col⟩

open Classical in
/-- The kernel of a map which keeps the positions is in every class. -/
theorem rep_em (f : κ'.Ty → κ.Ty) (hf : ∀ s, (κ.sites b).pos (f s) = (κ'.sites b).pos s)
    (hs : ∀ u s, f ((κ'.sites b).shift u s) = (κ.sites b).shift u (f s)) (hb : 1 ≤ b) :
    Rep X b κ κ' a fun _ => (em f : TKer N κ.Ty κ'.Ty) := by
  have hc : (em f : TKer N κ.Ty κ'.Ty).CommColourX X := fun n s s' => by
    unfold em; split_ifs <;> simp
  have h1 : ∀ (t : ℝ) s s', (em f : TKer N κ.Ty κ'.Ty).eval t s s' = if s = f s' then 1 else 0 := fun t s s' => by
    unfold TKer.eval em
    rw [Fin.sum_univ_three]
    by_cases h : s = f s' <;> simp [h]
  have h2 : ∀ (j : Fin 3) s s', fc X (κ.sites b) (κ'.sites b) (em f : TKer N κ.Ty κ'.Ty) j s s' =
      if (j : ℕ) = 0 ∧ s = f s' then 1 else 0 := fun j s s' => by
    have h3 : (fun t => (em f : TKer N κ.Ty κ'.Ty).frame X (κ.sites b) (κ'.sites b) t s s') =
        fun _ => if s = f s' then (1 : LieEnd N) else 0 := by
      funext t
      show Upsilon X t _ _ * (em f : TKer N κ.Ty κ'.Ty).eval t s s' = _
      rw [h1]
      split_ifs with h
      · rw [h, hf, YMFlow.Lib.SUChart.Upsilon_eq_Ex, sub_self, mul_zero, zero_mul, YMFlow.Lib.SUChart.Ex_zero, mul_one]
      · rw [mul_zero]
    show tcM_Scaling j (fun t => _) = _
    rw [h3]
    by_cases hj : (j : ℕ) = 0
    · rw [hj, tcM_zero_const]; simp
    · funext α β
      simp only [tcM_Scaling, taylorCoeff]
      rw [iteratedDeriv_const, if_neg hj, zero_div, if_neg fun h => hj h.1]; rfl
  have hM : (em f : TKer N κ.Ty κ'.Ty).CommMagnetic X (κ.sites b) (κ'.sites b) :=
    YMFlow.Lib.Resolvent.commMagnetic_of_fc (shiftPos hb κ) (shiftPos hb κ') hc fun j u s s' => by
      rw [h2, h2, hs]
      have : (κ.sites b).shift u s = (κ.sites b).shift u (f s') ↔ s = f s' :=
        (YMFlow.Lib.Resolvent.shiftEquiv κ b u).injective.eq_iff
      simp only [this]
  refine Rep.ofClass hb ⟨fun _ _ => ⟨hM, hc⟩, 1, fun _ => 0, fun _ _ _ _ _ _ _ => 0, fun R hR j => ⟨fun s s' α β _ => ?_,
    fun s s' α β h => ?_, fun _ _ _ _ => ⟨contDiff_const, fun q x _ => ?_⟩⟩⟩
  · refine (le_of_eq (congrArg abs (congrFun (congrFun (h2 j s s') α) β))).trans ?_
    have := Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)
    rw [Real.rpow_one, one_mul]
    split_ifs
    · rw [Matrix.one_apply]; split_ifs <;> norm_num <;> linarith
    · rw [Matrix.zero_apply, abs_zero]; linarith
  · refine (congrFun (congrFun (h2 j s s') α) β).trans ?_
    rw [if_neg]
    · rfl
    · rintro ⟨-, rfl⟩
      rw [hf, sub_self] at h
      have : enorm4 0 = 0 := by simp [enorm4, esq]
      linarith
  · have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)
    rw [congrFun this x, Pi.zero_apply, norm_zero, zero_mul, zero_mul]

variable (hC : Compositions.Stmt N)
include hC

theorem Jk.mul_l {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) (hX : ‖X‖ = 1) (hb : 1 ≤ b) {F : ℝ → TKer N κ₀.Ty κ'.Ty}
    (hF : Rep X b κ₀ κ' a F) : Rep X b κ κ' a fun R => J.mul (F R) :=
  Rep.ofClass hb ((hC b hb X hX κ κ₀ κ' a J h.exp h.mag h.col).1 F hF.toClass).2

theorem Jk.mul_r {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) (hX : ‖X‖ = 1) (hb : 1 ≤ b) {F : ℝ → TKer N κ'.Ty κ₀.Ty}
    (hF : Rep X b κ' κ₀ a F) : Rep X b κ' κ a fun R => (F R).mul J.adj :=
  Rep.ofClass hb ((hC b hb X hX κ κ₀ κ' a J h.exp h.mag h.col).2.1 F hF.toClass).2

/-- **A local kernel is in every class.** -/
theorem Jk.rep {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) (hX : ‖X‖ = 1) (hb : 1 ≤ b) (a : ℤ) : Rep X b κ κ₀ a fun _ => J := by
  have h1 := h.mul_l hC hX hb (rep_em (N := N) (X := X) (a := a) (κ := κ₀) (κ' := κ₀) (b := b) id (fun _ => rfl) (fun _ _ => rfl) hb)
  refine h1.congr fun R _ => ?_
  rw [mul_em]; rfl

end YMFlow.M3.Proofs.Generator
