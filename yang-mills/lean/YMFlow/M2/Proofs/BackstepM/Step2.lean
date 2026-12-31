module

public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.M2.Proofs.BackstepM.Expand
public import YMFlow.M2.Proofs.BackstepM.Setting
public import YMFlow.M2.Proofs.BackstepM.Torus

/-!
# BackstepM, helper: `P(B_{m'})` as a polynomial in the fine field (Step 2)

Where `χ ≠ 0`, `B_{m'}` is the field `1_Y 𝒲^s(A)` of l.treepoly (ii) for the fine field `A` of Section 9 read on
`ℤ⁴`, so `|P(B_{m'}) - Σ_{k≤n} s^k f̃_k(A)| ≤ β_m^{-(n+1)/2+ε}` with `f̃_k` the part of `(P∘𝒲)_k` on the free links
of `bY` ((e.ptof), 12:153-162).
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2 YMFlow.Lib.Misc

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The product of a list of signed links of size at most `a` has size at most `a` times its length. -/
theorem absSU_signed_le (hN : 0 < N) {V : Field ℤ (SU N)} {a : ℝ} (hV : ∀ e, absSU (V e) ≤ a) :
    ∀ l : List (Link ℤ × Bool),
      absSU ((l.map fun f => if f.2 then V f.1 else (V f.1)⁻¹).prod) ≤ l.length * a
  | [] => by simp [YMFlow.Lib.SUChart.absSU_one' hN]
  | f :: l => by
    have ih := absSU_signed_le hN hV l
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (YMFlow.Lib.Resolvent.absSU_mul hN _ _).trans ?_
    have h1 : absSU (if f.2 then V f.1 else (V f.1)⁻¹) ≤ a := by
      split_ifs
      · exact hV _
      · rw [YMFlow.Lib.Resolvent.absSU_inv]; exact hV _
    push_cast
    linarith

section

variable {F : Flow K} {m m' : ℕ} {hm1 : F.Def (m' + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}

theorem Az_norm_le {S : EventSetting F m' hm1 c₁ χ₀ 10} (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m')) (U : Field (Torus (F.side m')) (SU N))
    (V : Field (Torus (F.side (m' + 1))) (SU N)) (h : S.chi U V ≠ 0) (e : Link ℤ) :
    ‖Az S U V e‖ ≤ 2 * Real.log (F.βs m') ^ (2 * (10 : ℝ) + 7) := by
  unfold Az
  split_ifs
  · exact (YMFlow.Lib.Graphs.norm_Afld_lt S hχ hL U V h _).le
  · rw [norm_zero]
    have := Real.rpow_nonneg hL.le (2 * (10 : ℝ) + 7)
    linarith

/-- **Step 2**: `B_{m'} = 1_Y 𝒲^s(A)` where `χ ≠ 0`. -/
theorem Bfield_eq_Wfill (hTG : TreeGauge.Stmt N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    {X₀ : Lie N} {cB : ℝ} {S : EventSetting F m' hm1 c₁ χ₀ 10} (hS : IsGood F m X₀ cB S)
    (hα : 0 < F.βs m') (hL : 0 < Real.log (F.βs m')) (U : Field (Torus (F.side m')) (SU N))
    (V : Field (Torus (F.side (m' + 1))) (SU N)) (h : S.chi U V ≠ 0) :
    Bfield (F.βs m') c₁ X₀ S.RY U = boxRestrict S.RY (Wfill S.s (Az S U V)) := by
  have hN : 0 < N := lt_of_lt_of_le two_pos K.two_le_N
  have hs : 0 < S.s := Real.rpow_pos_of_pos hα _
  set a := S.s * (2 * Real.log (F.βs m') ^ (2 * (10 : ℝ) + 7))
  have hlink : ∀ e, absSU (expField (S.s • Az S U V) e) ≤ a := fun e => by
    refine (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (Az_norm_le hχ hL U V h e) hs.le
  have ha : 0 ≤ a := (YMFlow.Lib.Misc.absSU_nonneg' _).trans (hlink (0, 0))
  have hsq : S.s * Real.sqrt (F.βs m') = 1 := by
    rw [← sinv_eq_sqrt hα]; exact mul_inv_cancel₀ hs.ne'
  have hsmall : ∀ g, InBox S.RY g → absSU (loopHol (expField (S.s • Az S U V)) 0 g.1 g.2) < c₁ := by
    intro g hg
    obtain ⟨l, hl, -, -, hprod⟩ := hTG.2.2.2.1 0 S.RY S.RY_pos g.1 g.2 hg.1 hg.2
    rw [hprod]
    refine (absSU_signed_le hN hlink l).trans_lt ?_
    have h1 : (l.length : ℝ) ≤ 8 * S.RY + 1 := by exact_mod_cast hl
    calc (l.length : ℝ) * a ≤ (8 * S.RY + 1) * a := mul_le_mul_of_nonneg_right h1 ha
      _ = S.s * ((8 * (S.RY : ℝ) + 1) * (2 * Real.log (F.βs m') ^ (2 * (10 : ℝ) + 7))) := by ring
      _ < S.s * (c₁ * Real.sqrt (F.βs m')) := mul_lt_mul_of_pos_left hS.small hs
      _ = c₁ := by rw [mul_left_comm, hsq, mul_one]
  have hside : 4 * S.RY < (F.side m' : ℕ) := by
    refine hS.side_lt.trans_le ?_
    rw [F.side_succ hm1]
    exact Nat.le_mul_of_pos_left _ K.b_pos
  rw [Bfield_eq_Wlog S hTG.2.1 hTG.2.2.1 hc hχ hS.o_eq hS.g_eq hside hα hL hS.big U V h X₀ hsmall]
  funext g
  unfold boxRestrict
  split_ifs with hg
  · simp only [Wlog, Wfill, if_pos (hsmall g hg), if_neg hs.ne']
  · rfl

/-- The fine field on `ℤ⁴` and its periodic extension agree on the free links of `bY`. -/
theorem Az_eq_periodic (S : EventSetting F m' hm1 c₁ χ₀ 10) (U : Field (Torus (F.side m')) (SU N))
    (V : Field (Torus (F.side (m' + 1))) (SU N)) {e : Link ℤ} (he : e ∈ freeHat K.b S.RY) :
    Az S U V e = periodic (F.side m') (S.Afld U V) e := by
  unfold Az
  rw [if_pos (mem_freeHat.1 he).1]
  rfl

theorem Az_off (hc : LogRadius N c₁) (S : EventSetting F m' hm1 c₁ χ₀ 10)
    (U : Field (Torus (F.side m')) (SU N)) (V : Field (Torus (F.side (m' + 1))) (SU N)) {e : Link ℤ}
    (he : e ∉ freeHat K.b S.RY) : Az S U V e = 0 :=
  Az_of_not_X S hc (lt_of_lt_of_le two_pos K.two_le_N) U V fun h => he (mem_freeHat.2 h)

end

/-- **(e.ptof) with the fine field of the torus** (12:155-162). -/
theorem step2 (hTP : TreePolyN.Stmt N) (hTG : TreeGauge.Stmt N) {c₁ : ℝ} (hc : LogRadius N c₁)
    {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) {ν : ℝ} (hν : 0 < ν) (d n : ℕ) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ A₀ : ℝ, ∀ (F : Flow K) (m m' : ℕ) (hm1 : F.Def (m' + 1)) (X₀ : Lie N) (cB : ℝ)
      (S : EventSetting F m' hm1 c₁ χ₀ 10), IsGood F m X₀ cB S → A₀ ≤ F.βs m → 10 ≤ Real.log (F.βs m) →
      0 < F.βs m → F.βs m / 2 ≤ F.βs m' → F.βs m' ≤ F.βs m →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      ∀ U V, S.chi U V ≠ 0 →
        |P.eval (Bfield (F.βs m') c₁ X₀ S.RY U) - ∑ k ∈ Finset.range (n + 1), S.s ^ k *
          (zres (freeHat K.b S.RY) (compWPoly P k)).eval (periodic (F.side m') (S.Afld U V))| ≤
          F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁) := by
  obtain ⟨A₀, hA₀⟩ := expand_le hTP K.two_le_N hν d n hε
  refine ⟨A₀, fun F m m' hm1 X₀ cB S hS hA hL10 hx hα1 hα2 P hd hPS hP U V h => ?_⟩
  set x := F.βs m
  set α := F.βs m'
  have hα : 0 < α := by linarith
  obtain ⟨la1, la2⟩ := log_between (by linarith) hα1 hα2 hx
  have hla : 0 < Real.log α := by linarith
  rw [Bfield_eq_Wfill hTG hc hχ hS hα hla U V h]
  have hfin : {e | Az S U V e ≠ 0}.Finite := by
    refine (freeHat K.b S.RY).finite_toSet.subset fun e he => ?_
    by_contra h1
    exact he (Az_off hc S U V h1)
  have e27 : Real.log α ^ (2 * (10 : ℝ) + 7) = Real.log α ^ 27 := by
    rw [show 2 * (10 : ℝ) + 7 = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbd : ∀ e, ‖Az S U V e‖ ≤ 2 * Real.log x ^ 27 := fun e => by
    refine (Az_norm_le hχ hla U V h e).trans ?_
    rw [e27]
    have := pow_le_pow_left₀ hla.le la2 27
    linarith
  have hs0 : 0 < S.s := Real.rpow_pos_of_pos hα _
  have hs : S.s ≤ Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) := by
    have h1 : S.s ≤ (x / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hα1 (by norm_num)
    refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]
  have h1 := hA₀ x hA S.s hs0 hs P hd hPS hP _ hfin hbd
  have hPt : ZPoly.wnorm ν P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hR : (⌈Real.log x ^ 6⌉₊ : ℕ) = S.RY := hS.RY_eq.symm
  rw [hR] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨C, -, hC⟩ := (hTP K.two_le_N).1 ν hν d k
  rw [((hC P hd hPS hPt).1 _ hfin).2, ← eval_zres (freeHat K.b S.RY) (compWPoly P k)
    fun e he => Az_off hc S U V he]
  rw [eval_zres_congr _ _ fun e he => Az_eq_periodic S U V he]

end YMFlow.M2.Proofs.BackstepM
