module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Ward.Ward04

/-!
# YMFlow.Lib.Laplace.Laplace08

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Sym0`
- `YMFlow.M3.Proofs.Spin.Ord0`
- `YMFlow.M3.Proofs.Spin.Ord1a`
- `YMFlow.M3.Proofs.Spin.Ord1c`
- `YMFlow.M3.Proofs.Spin.Sym`
- `YMFlow.M3.Proofs.Spin.Frame`
- `YMFlow.M3.Proofs.Spin.Order1`
- `YMFlow.M3.Proofs.Spin.Ord1b`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Spin.TK`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **`|κ̂(k) - K̂₀(k)| ≤ C|k|³`**. -/
theorem kappa_hat (Fd : M2.PertFlow K q) [Nonempty (LieIdx N)] : ∃ C2 : ℝ, ∀ (α : LieIdx N) (i i' : Dir)
    (k : Dir → ℝ), ‖(∑' z : Pt ℤ, (HS (Fd.Winf 0).toLocalTerms ((0 : Pt ℤ), i) (z, i') (lieBasis N α)
      (lieBasis N α) : ℂ) * Ez k z) - symbolK0 k i i'‖ ≤ C2 * ‖k‖ ^ 3 := by
  obtain ⟨C2, hC2⟩ := Fd.isFlow.2.2.2.2.2.1
  obtain ⟨c', C, hc', hb⟩ := kseq_limit Fd
  refine ⟨C2, fun α i i' k => le_of_exp (A := C) hc' fun m => ?_⟩
  let W0 := (Fd.Winf 0).toLocalTerms
  let a : Pt ℤ → ℝ := fun z => HS W0 ((0 : Pt ℤ), i) (z, i') (lieBasis N α) (lieBasis N α)
  let b : Pt ℤ → ℝ := fun z => Kseq K.params m ((0 : Pt ℤ), i) (z, i')
  obtain ⟨hs, hle⟩ := hb m ((0 : Pt ℤ), i) α α
  rw [if_pos rfl] at hs hle
  simp only [mul_one] at hs hle
  have hs' : Summable fun z => |b z - a z| := hs.comp_injective (inj_link i')
  have ha : Summable a := (summable_HS W0 _ α α).comp_injective (inj_link i')
  have hb' : Summable b := (ha.add (hs'.of_abs)).congr fun z => by ring
  have h1 : ‖(∑' z, (a z : ℂ) * Ez k z) - ∑' z, (b z : ℂ) * Ez k z‖ ≤ C * Real.exp (-(c' * m)) := by
    refine (norm_tsum_sub_le ha hb' k).trans ?_
    have h2 : ∑' z, |a z - b z| ≤ ∑' e', |Kseq K.params m ((0 : Pt ℤ), i) e' -
        HS W0 ((0 : Pt ℤ), i) e' (lieBasis N α) (lieBasis N α)| := by
      have := tsum_comp_le_tsum_of_inj hs (fun _ => abs_nonneg _) (inj_link i')
      refine le_trans (le_of_eq ?_) this
      exact tsum_congr fun z => abs_sub_comm _ _
    exact h2.trans hle
  have h3 : ‖(∑' z, (b z : ℂ) * Ez k z) - symbolK0 k i i'‖ ≤ C2 * ‖k‖ ^ 3 := by
    have h4 := (hC2 m).2 k
    refine le_trans (le_of_eq ?_) ((YMFlow.Lib.Misc.norm_entry_le_mnorm _ i i').trans h4)
    rw [Matrix.sub_apply]
    congr 2
    simp only [LocalTerms.symbol, Matrix.of_apply, kernel_eq Fd m, b, Ez]
  calc _ = ‖((∑' z, (a z : ℂ) * Ez k z) - ∑' z, (b z : ℂ) * Ez k z) +
        ((∑' z, (b z : ℂ) * Ez k z) - symbolK0 k i i')‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * Real.exp (-(c' * m)) + C2 * ‖k‖ ^ 3 := add_le_add h1 h3
    _ = _ := add_comm _ _

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sg_eO_fst (i : Dir) : YMFlow.Lib.Taylor.sg (eO i) (eO i).1 = -1 := by
  have : (eO i).1 ≠ (eO i).tgt := (YMFlow.Lib.Torus.tgt_ne _).symm
  simp [YMFlow.Lib.Taylor.sg, this]

theorem sg_eO_tgt (i : Dir) : YMFlow.Lib.Taylor.sg (eO i) (eO i).tgt = 1 := by
  simp [YMFlow.Lib.Taylor.sg, YMFlow.Lib.Torus.tgt_ne]

/-- **The `𝒟𝒟*` part of `g₀`** is `e^{-i(k_i-k_{i'})/2}h_i\overline{h_{i'}}`. -/
theorem tsum_DDs (i i' : Dir) (k : Dir → ℝ) :
    ∑' e', Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) * ((YMFlow.Lib.OneStep.wv i' e' * DDs (eO i) e' : ℝ) : ℂ) =
      phs k i i' * (hvec k i * star (hvec k i')) := by
  have hs : ∀ x, Summable fun e' => Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) *
      ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x : ℝ) : ℂ) := fun x =>
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL x) fun e' he' => by rw [YMFlow.Lib.Taylor.sg_eq_zero he']; simp
  have h1 : ∀ e', Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) * ((YMFlow.Lib.OneStep.wv i' e' * DDs (eO i) e' : ℝ) : ℂ) =
      ∑ x ∈ ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)), (YMFlow.Lib.Taylor.sg (eO i) x : ℂ) *
        (Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) * ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x : ℝ) : ℂ)) := by
    intro e'
    rw [DDs]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 := Summable.tsum_finsetSum (s := ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)))
    (f := fun x e' => (YMFlow.Lib.Taylor.sg (eO i) x : ℂ) *
      (Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) * ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x : ℝ) : ℂ)))
    (fun x _ => (hs x).mul_left (YMFlow.Lib.Taylor.sg (eO i) x : ℂ))
  rw [tsum_congr h1, h2]
  simp only [tsum_mul_left, tsum_sg]
  rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne (eO i)).symm, sg_eO_fst, sg_eO_tgt]
  have hE : ∀ y : Pt ℤ, Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) (y, i')) k : ℂ))) = phs k i i' * Ez k y :=
    fun y => exp_Ld_dv i i' y k
  simp only [hE]
  rw [star_hvec, hvec]
  have e1 : Ez k ((eO i).1 - unit i') = Complex.exp (-(Complex.I * (k i' : ℂ))) := by
    rw [Ez_eq]; congr 1
    simp only [eO, zero_sub, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_unit]
    push_cast; ring
  have e2 : Ez k (eO i).1 = 1 := by simp [Ez, eO]
  have e3 : Ez k ((eO i).tgt - unit i') =
      Complex.exp (Complex.I * (k i : ℂ)) * Complex.exp (-(Complex.I * (k i' : ℂ))) := by
    rw [Ez_eq, ← Complex.exp_add]; congr 1
    simp only [eO, Link.tgt, zero_add, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, sum_unit]
    push_cast; ring
  have e4 : Ez k (eO i).tgt = Complex.exp (Complex.I * (k i : ℂ)) := by
    rw [Ez_eq]; congr 1
    simp only [eO, Link.tgt, zero_add, sum_unit]
  rw [e1, e2, e3, e4]
  push_cast
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem summable_exp_DDs (i i' : Dir) (k : Dir → ℝ) :
    Summable fun e' => Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) *
      ((YMFlow.Lib.OneStep.wv i' e' * DDs (eO i) e' : ℝ) : ℂ) := by
  refine summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL (eO i).1 ∪ YMFlow.Lib.Misc.sL (eO i).tgt) fun e' he' => ?_
  rw [Finset.mem_union, not_or] at he'
  have h : DDs (eO i) e' = 0 := by
    rw [DDs, Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne (eO i)).symm, YMFlow.Lib.Taylor.sg_eq_zero he'.1, YMFlow.Lib.Taylor.sg_eq_zero he'.2]
    ring
  rw [h]
  simp

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tsum_swap_ends (T : Pt ℤ → Link ℤ → ℝ) (g : Link ℤ → ℝ) (hg : Summable g) (hg0 : ∀ e', 0 ≤ g e')
    (hT : ∀ x e', |T x e'| ≤ if e' ∈ YMFlow.Lib.Misc.sL x then g e' else 0) :
    ∑' x, ∑ e' ∈ YMFlow.Lib.Misc.sL x, T x e' = ∑' e', ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), T x e' := by
  have hz : ∀ x e', e' ∉ YMFlow.Lib.Misc.sL x → T x e' = 0 := fun x e' h => by
    have := hT x e'; rw [if_neg h] at this; exact abs_nonpos_iff.1 this
  let U : Link ℤ × Pt ℤ → ℝ := fun p => if p.1 ∈ YMFlow.Lib.Misc.sL p.2 then g p.1 else 0
  have hU0 : 0 ≤ U := fun p => by simp only [U]; split_ifs; exacts [hg0 _, le_rfl]
  have hUsec : ∀ e', Summable fun x => U (e', x) := fun e' =>
    summable_of_ne_finset_zero (s := {e'.1, e'.tgt}) fun x hx => by
      simp only [U]; rw [if_neg (fun h => hx (mem_pair_iff.2 h))]
  have hUm : Summable fun e' => ∑' x, U (e', x) := by
    refine Summable.of_nonneg_of_le (fun e' => tsum_nonneg fun x => hU0 _) (fun e' => ?_) (hg.mul_left 2)
    rw [tsum_eq_sum (s := {e'.1, e'.tgt}) fun x hx => by
      simp only [U]; rw [if_neg (fun h => hx (mem_pair_iff.2 h))]]
    rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e').symm]
    simp only [U, if_pos (YMFlow.Lib.Taylor.mem_Sx (Or.inl rfl) : e' ∈ YMFlow.Lib.Misc.sL e'.1), if_pos (YMFlow.Lib.Taylor.mem_Sx (Or.inr rfl) : e' ∈ YMFlow.Lib.Misc.sL e'.tgt)]
    linarith
  have hU : Summable U := (summable_prod_of_nonneg hU0).2 ⟨hUsec, hUm⟩
  have hf : Summable (Function.uncurry fun (e' : Link ℤ) (x : Pt ℤ) => T x e') :=
    Summable.of_norm_bounded hU fun p => by rw [Real.norm_eq_abs]; exact hT p.2 p.1
  have hc := hf.tsum_comm
  have h1 : ∀ x, ∑' e', T x e' = ∑ e' ∈ YMFlow.Lib.Misc.sL x, T x e' := fun x => tsum_eq_sum fun e' h => hz x e' h
  have h2 : ∀ e', ∑' x, T x e' = ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), T x e' := fun e' =>
    tsum_eq_sum fun x h => hz x e' (fun h' => h (mem_pair_iff.2 h'))
  simp only [h1, h2] at hc
  exact hc

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem sg_fst (f : Link ℤ) : YMFlow.Lib.Taylor.sg f f.1 = -1 := by
  have : f.1 ≠ f.tgt := (YMFlow.Lib.Torus.tgt_ne f).symm
  simp [YMFlow.Lib.Taylor.sg, this]

theorem sg_tgt (f : Link ℤ) : YMFlow.Lib.Taylor.sg f f.tgt = 1 := by simp [YMFlow.Lib.Taylor.sg, YMFlow.Lib.Torus.tgt_ne]

theorem abs_sg_le (f : Link ℤ) (x : Pt ℤ) : |YMFlow.Lib.Taylor.sg f x| ≤ 1 := by
  unfold YMFlow.Lib.Taylor.sg
  by_cases h1 : x = f.tgt
  · simp [h1, YMFlow.Lib.Torus.tgt_ne f]
  · split_ifs <;> norm_num

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem Sx2_eq (i j : Dir) (G : Pt ℤ → Link ℤ → ℝ) :
    Sx2 i j G = -(G 0 (0 - unit j, j) - G 0 (0, j)) + (G (unit i) (unit i - unit j, j) - G (unit i) (unit i, j)) := by
  rw [Sx2, Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne _).symm, sg_eO_fst, sg_eO_tgt]
  simp only [eO, Link.tgt, zero_add]
  ring

theorem fin_id (i i' : Dir) :
    2 * ((if i = 1 then 1 else 0) * (if (0 : Dir) = i' then 1 else 0)) - Sx2 i i' (fun _ f => YMFlow.Lib.Taylor.aE (eO i) f) +
      Sx2 i 1 (fun _ f => (f.1 0 : ℝ) * (f.tgt i' : ℝ)) + Sx2 i i' (fun x f => YMFlow.Lib.Taylor.bx (eO i) f x) =
      -2 * OmegaM i i' := by
  simp only [Sx2_eq, YMFlow.Lib.Taylor.aE, YMFlow.Lib.Taylor.rho, YMFlow.Lib.Taylor.bx, YMFlow.Lib.Taylor.theta, YMFlow.Lib.Laplace.th1, midpt, eO, Link.tgt, unit, OmegaM]
  fin_cases i <;> fin_cases i' <;> (simp [ptR]; try norm_num)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Dm_eq_rx (X : Lie N) (t : ℝ) (f : Link ℤ) (x : Pt ℤ) : YMFlow.Lib.Taylor.Dm X t f x = YMFlow.Lib.Taylor.sg f x • YMFlow.Lib.SUChart.Ex X (rx f x * t) :=
  YMFlow.Lib.Taylor.Dm_sg X t f x

theorem tcM_Dm0 (X : Lie N) (f : Link ℤ) (x : Pt ℤ) : YMFlow.Lib.Taylor.tcM 0 (fun t => YMFlow.Lib.Taylor.Dm X t f x) = YMFlow.Lib.Taylor.sg f x • (1 : LieEnd N) := by
  simp only [Dm_eq_rx]
  rw [YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Taylor.smoothM_Ex X _) (by norm_num), tcM_Ex0]

theorem tcM_Dm1 (X : Lie N) (f : Link ℤ) (x : Pt ℤ) :
    YMFlow.Lib.Taylor.tcM 1 (fun t => YMFlow.Lib.Taylor.Dm X t f x) = YMFlow.Lib.Taylor.sg f x • (rx f x • adMat X) := by
  simp only [Dm_eq_rx]
  rw [YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Taylor.smoothM_Ex X _) (by norm_num), tcM_Ex1]

theorem cf_zero (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (α β : LieIdx N) :
    cf W X 0 e e' α β = HS W e e' (lieBasis N α) (lieBasis N β) + DDs e e' * (1 : LieEnd N) α β := by
  unfold cf
  rw [show YMFlow.Lib.Taylor.tcM 0 (fun t => YMFlow.Lib.Taylor.Phi W X t e e') α β = YMFlow.Lib.Taylor.Phi W X 0 e e' α β from YMFlow.Lib.Taylor.taylorCoeff_zero_eq _, YMFlow.Lib.Taylor.Phi_nf W hX]
  simp only [mul_zero, YMFlow.Lib.SUChart.Ex_zero, Matrix.mul_one, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, HH_zero, DDs, Finset.sum_mul]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **`|g₀(k) - δ_{ii'}|k|²| ≤ C|k|³`** for `|k| ≤ 1`, uniformly. -/
theorem g0_bound (Fd : M2.PertFlow K q) [Nonempty (LieIdx N)] : ∃ C0 : ℝ, ∀ (X : Lie N), ‖X‖ ≤ 1 →
    ∀ (α : LieIdx N) (i i' : Dir) (k : Dir → ℝ), ‖k‖ ≤ 1 →
      ‖YMFlow.Lib.Torus.gS (cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α α) (YMFlow.Lib.Misc.dv (eO i)) k -
        (((if i = i' then 1 else 0) * esq k : ℝ) : ℂ)‖ ≤ C0 * ‖k‖ ^ 3 := by
  obtain ⟨C2, hC2⟩ := kappa_hat Fd
  refine ⟨C2 + 1, fun X hX α i i' k hk => ?_⟩
  let W0 := (Fd.Winf 0).toLocalTerms
  have hsplit : YMFlow.Lib.Torus.gS (cc W0 X i' 0 (eO i) α α) (YMFlow.Lib.Misc.dv (eO i)) k =
      phs k i i' * (∑' z, (HS W0 (eO i) (z, i') (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) +
        phs k i i' * (hvec k i * star (hvec k i')) := by
    rw [← tsum_wv i i' k (fun e' => HS W0 (eO i) e' (lieBasis N α) (lieBasis N α)), ← tsum_DDs i i' k,
      ← (summable_exp_HS W0 i i' k α).tsum_add (summable_exp_DDs i i' k)]
    refine tsum_congr fun e' => ?_
    rw [YMFlow.Lib.Torus.ph, cc, cf_zero W0 hX, Matrix.one_apply_eq, mul_one]
    push_cast
    ring
  have hK : ‖(∑' z, (HS W0 (eO i) (z, i') (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) - symbolK0 k i i'‖ ≤
      C2 * ‖k‖ ^ 3 := hC2 α i i' k
  have hK0 : symbolK0 k i i' = (hsq k : ℂ) * (if i = i' then 1 else 0) - hvec k i * star (hvec k i') := by
    simp [symbolK0, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  rw [hK0] at hK
  have h3 := norm_nonneg k
  have hk3 : 0 ≤ ‖k‖ ^ 3 := by positivity
  rw [hsplit]
  by_cases hii : i = i'
  · subst hii
    have hp : phs k i i = 1 := by simp [phs]
    rw [hp, if_pos rfl]
    rw [if_pos rfl] at hK
    have e : (1 : ℂ) * (∑' z, (HS W0 (eO i) (z, i) (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) +
        1 * (hvec k i * star (hvec k i)) - ((1 * esq k : ℝ) : ℂ) =
        ((∑' z, (HS W0 (eO i) (z, i) (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) -
          ((hsq k : ℂ) * 1 - hvec k i * star (hvec k i))) + ((hsq k - esq k : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_hsq_sub_esq hk]
  · rw [if_neg hii] at hK ⊢
    have e : phs k i i' * (∑' z, (HS W0 (eO i) (z, i') (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) +
        phs k i i' * (hvec k i * star (hvec k i')) - ((0 * esq k : ℝ) : ℂ) =
        phs k i i' * ((∑' z, (HS W0 (eO i) (z, i') (lieBasis N α) (lieBasis N α) : ℂ) * Ez k z) -
          ((hsq k : ℂ) * 0 - hvec k i * star (hvec k i'))) := by
      push_cast; ring
    rw [e, norm_mul, phs, show -(Complex.I * (((k i - k i') / 2 : ℝ) : ℂ)) =
      Complex.I * ((-((k i - k i') / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul]
    linarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem cc_offdiag (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (e : Link ℤ) {α β : LieIdx N}
    (h : α ≠ β) (e' : Link ℤ) : cc (Fd.Winf 0).toLocalTerms X i' 0 e α β e' = 0 := by
  rw [cc, cf_zero _ hX, HS_offdiag Fd e e' h, Matrix.one_apply_ne h]
  simp

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cf_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (j : ℕ) (e e'' : Link ℤ) :
    cf W X j e (YMFlow.Lib.Misc.tl e.1 e'') = cf W X j (eO e.2) e'' := by
  have hf : (fun t => YMFlow.Lib.Taylor.Phi W X t e (YMFlow.Lib.Misc.tl e.1 e'')) = fun t => YMFlow.Lib.Taylor.Phi W X t (eO e.2) e'' := by
    funext t
    have h := YMFlow.Lib.Taylor.Phi_shift W hX t e.1 (eO e.2) e''
    rwa [shL_eO] at h
  unfold cf
  rw [hf]

/-- **The frame symbol is the series at `(0, e.2)`**. -/
theorem frameSymbol_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (j : Fin 3)
    (k : Dir → ℝ) (e : Link ℤ) (α β : LieIdx N) :
    YMFlow.M3.frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj) (YMFlow.Lib.OneStep.wv i') j k e α β =
      YMFlow.Lib.Torus.gS (cc W X i' j (eO e.2) α β) (YMFlow.Lib.Misc.dv (eO e.2)) k := by
  unfold YMFlow.M3.frameSymbol YMFlow.Lib.Torus.gS
  rw [← (shEquiv e.1).tsum_eq]
  refine tsum_congr fun e'' => ?_
  show _ * _ * ((taylorCoeff j fun t => _) : ℂ) = _
  rw [cf_eq_tc W hX, YMFlow.Lib.Torus.ph, YMFlow.Lib.Torus.Ld_apply, cc]
  simp only [shEquiv, Equiv.coe_fn_mk]
  rw [cf_shift W hX, ← dv_shift e e'']
  have hw : YMFlow.Lib.OneStep.wv i' (YMFlow.Lib.Misc.tl e.1 e'') = YMFlow.Lib.OneStep.wv i' e'' := rfl
  rw [hw]
  simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, linkSites]
  push_cast
  ring

theorem cf_sig (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (j : ℕ) (i : Dir) (f : Link ℤ) :
    cf W.toLocalTerms X j (eO i) (sig i f) = cf W.toLocalTerms X j (eO i) f := by
  have hf : (fun t => YMFlow.Lib.Taylor.Phi W.toLocalTerms X t (eO i) (sig i f)) = fun t => YMFlow.Lib.Taylor.Phi W.toLocalTerms X t (eO i) f := by
    funext t
    have h := YMFlow.Lib.Taylor.Phi_shift W.toLocalTerms hX t (unit i) (YMFlow.Lib.Torus.flipLink (eO i)) (YMFlow.Lib.Torus.flipLink f)
    have h2 := YMFlow.Lib.Taylor.Phi_inv W hX t (eO i) f
    rw [show YMFlow.Lib.Misc.tl (unit i) (YMFlow.Lib.Torus.flipLink (eO i)) = eO i from eO_sig i] at h
    rw [sig_apply, sigF, h, h2]
  unfold cf
  rw [hf]

theorem cc_sig (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (j : ℕ) (i : Dir)
    (α β : LieIdx N) (f : Link ℤ) :
    cc W.toLocalTerms X i' j (eO i) α β (sig i f) = cc W.toLocalTerms X i' j (eO i) α β f := by
  rw [cc, cc, wv_sig, cf_sig W hX]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `[t]Φ(e₀,e')`, entry `αβ`. -/
theorem cf_one (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (α β : LieIdx N) :
    cf (Fd.Winf 0).toLocalTerms X 1 e e' α β =
      (cf (Fd.Winf 0).toLocalTerms X 0 e e' α α * YMFlow.Lib.Taylor.aE e e' -
        ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg e x * YMFlow.Lib.Taylor.sg e' x * YMFlow.Lib.Taylor.aE e e' +
        ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg e x * YMFlow.Lib.Taylor.sg e' x * YMFlow.Lib.Taylor.bx e e' x) * adMat X α β +
      YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH (Fd.Winf 0).toLocalTerms X e e') α β := by
  have hd : ∀ γ, γ ≠ α → YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH (Fd.Winf 0).toLocalTerms X e e') α γ = 0 := fun γ hγ => by
    rw [tcM0_HH]; exact HS_offdiag Fd _ _ (Ne.symm hγ)
  rw [cf_zero _ hX, Matrix.one_apply_eq, mul_one, cf, YMFlow.Lib.Taylor.tcM_Phi _ hX e e' (by norm_num), Finset.sum_range_succ,
    Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, tcM_Ex0, tcM_Ex1]
  simp only [tcM_Ex1, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.mul_one, mul_diag hd, tcM0_HH, DDs, ← Finset.sum_mul, ← mul_assoc]
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_cc_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) {j : ℕ} (hj : j ≤ 2)
    (e : Link ℤ) (α β : LieIdx N) (e' : Link ℤ) : ‖cc W X i' j e α β e'‖ ≤ YMFlow.Lib.Taylor.dom W e e' := by
  rw [cc, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |YMFlow.Lib.OneStep.wv i' e'| * |cf W X j e e' α β| ≤ 1 * YMFlow.Lib.Taylor.dom W e e' :=
        mul_le_mul (YMFlow.Lib.OneStep.abs_wv_le i' e') (YMFlow.Lib.Taylor.abs_tcM_Phi_le W hX e e' hj α β) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem hc_cc (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) {j : ℕ} (hj : j ≤ 2)
    (e : Link ℤ) (α β : LieIdx N) (M : ℕ) :
    Summable fun e' => ‖cc W X i' j e α β e'‖ * ‖YMFlow.Lib.Misc.dv e e'‖ ^ M := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e' => ?_) (YMFlow.Lib.Taylor.summable_dom_weight W e M)
  exact mul_le_mul (norm_cc_le W hX i' hj e α β e')
    (pow_le_pow_left₀ (norm_nonneg _) (show ‖YMFlow.Lib.Misc.dv e e'‖ ≤ 1 + ‖YMFlow.Lib.Misc.dv e e'‖ by linarith [norm_nonneg (YMFlow.Lib.Misc.dv e e')]) M)
    (by positivity) (YMFlow.Lib.Taylor.dom_nonneg W e e')

theorem tsum_cc_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) {j : ℕ} (hj : j ≤ 2)
    (e : Link ℤ) (α β : LieIdx N) (M : ℕ) :
    ∑' e', ‖cc W X i' j e α β e'‖ * (4 * ‖YMFlow.Lib.Misc.dv e e'‖) ^ M ≤ Bd W e M := by
  refine Summable.tsum_le_tsum (fun e' => ?_) (YMFlow.Lib.Torus.summable_w _ _ (hc_cc W hX i' hj e α β) M) (summable_Bd W e M)
  rw [mul_pow, mul_comm (4 ^ M : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (norm_cc_le W hX i' hj e α β e')
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (YMFlow.Lib.Misc.dv e e')]) M) (by positivity)
    (YMFlow.Lib.Taylor.dom_nonneg W e e')) (by positivity)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **The moments of the order zero.** -/
theorem moments0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (α : LieIdx N) (i i' : Dir) :
    (∑' e', cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α α e' = 0) ∧ ∀ v w : Dir → ℝ,
      ∑' e', cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α α e' * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') v : ℂ) *
        (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') w : ℂ) = ((-2 * (if i = i' then 1 else 0) * ∑ a, v a * w a : ℝ) : ℂ) := by
  haveI : Nonempty (LieIdx N) := ⟨α⟩
  obtain ⟨C0, hC0⟩ := g0_bound Fd
  exact mom_extract _ _ (hc_cc _ hX i' (by norm_num) (eO i) α α) (sig i) (cc_sig (Fd.Winf 0) hX i' 0 i α α)
    (dv_sig i) _ C0 (hC0 X hX α i i')

/-- **Order zero**: `|D^m(g₀ - [i = i' ∧ α = β]|k|²)| ≤ B|k|^{4-m}`. -/
theorem sym0_bound (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir) (α β : LieIdx N) (m : ℕ)
    (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => YMFlow.Lib.Torus.gS (cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α β) (YMFlow.Lib.Misc.dv (eO i)) k -
      if i = i' ∧ α = β then (esq k : ℂ) else 0) k‖ ≤
        Bd (Fd.Winf 0).toLocalTerms (eO i) (max m 4) * enorm4 k ^ (4 - m) := by
  have hB0 := Bd_nonneg (Fd.Winf 0).toLocalTerms (eO i) (max m 4)
  have he := norm_nonneg k
  by_cases hab : α = β
  · subst hab
    obtain ⟨h0, hB⟩ := moments0 Fd hX α i i'
    have hf : (fun k => YMFlow.Lib.Torus.gS (cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α α) (YMFlow.Lib.Misc.dv (eO i)) k -
        if i = i' ∧ α = α then (esq k : ℂ) else 0) = fun k => YMFlow.Lib.Torus.gS (cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α α)
          (YMFlow.Lib.Misc.dv (eO i)) k - (((if i = i' then 1 else 0) * esq k : ℝ) : ℂ) := by
      funext k; split_ifs <;> simp_all
    rw [hf]
    refine (YMFlow.Lib.Torus.symbol_bound0 _ _ (hc_cc _ hX i' (by norm_num) (eO i) α α) (sig i)
      (cc_sig (Fd.Winf 0) hX i' 0 i α α) (dv_sig i) _ h0 hB m k).trans ?_
    exact mul_le_mul (tsum_cc_le _ hX i' (by norm_num) _ α α _) (norm_pow_le_enorm4 k _) (by positivity) hB0
  · have hz : (fun k => YMFlow.Lib.Torus.gS (cc (Fd.Winf 0).toLocalTerms X i' 0 (eO i) α β) (YMFlow.Lib.Misc.dv (eO i)) k -
        if i = i' ∧ α = β then (esq k : ℂ) else 0) = fun _ => 0 := by
      funext k
      rw [if_neg (fun h => hab h.2), sub_zero, YMFlow.Lib.Torus.gS]
      simp [cc_offdiag Fd hX i' (eO i) hab, YMFlow.Lib.Torus.ph]
    rw [hz, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hB0 (pow_nonneg (le_trans he (YMFlow.Lib.Poly.norm_le_enorm4 k)) _)

/-- **Order two**: `|D^m g₂| ≤ B`. -/
theorem sym2_bound (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir) (α β : LieIdx N) (m : ℕ)
    (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => YMFlow.Lib.Torus.gS (cc W X i' 2 (eO i) α β) (YMFlow.Lib.Misc.dv (eO i)) k) k‖ ≤ Bd W (eO i) m :=
  (YMFlow.Lib.Torus.norm_iteratedFDeriv_gS_le _ _ (hc_cc W hX i' (by norm_num) (eO i) α β) m k).trans
    (tsum_cc_le W hX i' (by norm_num) _ α β m)

/-- **Order one**, given the sum of the coefficients. -/
theorem sym1_bound (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir) (α β : LieIdx N) (A : ℂ)
    (hA : ∑' e', cc W.toLocalTerms X i' 1 (eO i) α β e' = A) (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => YMFlow.Lib.Torus.gS (cc W.toLocalTerms X i' 1 (eO i) α β) (YMFlow.Lib.Misc.dv (eO i)) k - A) k‖ ≤
      Bd W.toLocalTerms (eO i) (max m 2) * enorm4 k ^ (2 - m) :=
  (YMFlow.Lib.Torus.symbol_bound1 _ _ (hc_cc _ hX i' (by norm_num) (eO i) α β) (sig i) (cc_sig W hX i' 1 i α β) (dv_sig i) A hA
    m k).trans (mul_le_mul (tsum_cc_le _ hX i' (by norm_num) _ α β _) (norm_pow_le_enorm4 k _) (by positivity)
      (Bd_nonneg _ _ _))

/-- **Real moments of `c⁰`** on the column `j`. -/
theorem mom_real (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (α : LieIdx N) (i j : Dir) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv j e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α) 0 ∧
    (∀ a, HasSum (fun e' => YMFlow.Lib.OneStep.wv j e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α * YMFlow.Lib.Misc.dv (eO i) e' a) 0) ∧
    ∀ a b, HasSum (fun e' => YMFlow.Lib.OneStep.wv j e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α * YMFlow.Lib.Misc.dv (eO i) e' a *
      YMFlow.Lib.Misc.dv (eO i) e' b) (-2 * (if i = j then 1 else 0) * (if a = b then 1 else 0)) := by
  let C : Link ℤ → ℝ := fun e' => YMFlow.Lib.OneStep.wv j e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α
  have hcc : ∀ e', cc (Fd.Winf 0).toLocalTerms X j 0 (eO i) α α e' = ((C e' : ℝ) : ℂ) := fun _ => rfl
  have hS : ∀ (M : ℕ) (f : Link ℤ → ℝ), (∀ e', |f e'| ≤ |C e'| * ‖YMFlow.Lib.Misc.dv (eO i) e'‖ ^ M) → Summable f :=
    fun M f hf => Summable.of_norm_bounded (hc_cc (Fd.Winf 0).toLocalTerms hX j (j := 0) (by norm_num) (eO i) α α M) fun e' => by
      rw [Real.norm_eq_abs, hcc, Complex.norm_real, Real.norm_eq_abs]; exact hf e'
  have hd : ∀ e' a, |YMFlow.Lib.Misc.dv (eO i) e' a| ≤ ‖YMFlow.Lib.Misc.dv (eO i) e'‖ := fun e' a => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ a
  obtain ⟨m0, m2⟩ := moments0 Fd hX α i j
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · refine (hS 0 C fun e' => by simp).hasSum_iff.2 ?_
    simp only [hcc] at m0
    rw [← Complex.ofReal_tsum] at m0
    exact_mod_cast m0
  · refine (hS 1 _ fun e' => ?_).hasSum_iff.2 ?_
    · rw [abs_mul, pow_one]; exact mul_le_mul_of_nonneg_left (hd e' a) (abs_nonneg _)
    have h1 := YMFlow.Lib.Torus.odd_mom_zero (cc (Fd.Winf 0).toLocalTerms X j 0 (eO i) α α) (YMFlow.Lib.Misc.dv (eO i)) (sig i) (cc_sig (Fd.Winf 0) hX j 0 i α α)
      (dv_sig i) (Fin.elim0 : Fin 0 → Dir → ℝ) 1 (Pi.single a 1) (by decide)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_one, YMFlow.Lib.Torus.Ld_single, hcc] at h1
    rw [show (fun e' => ((C e' : ℝ) : ℂ) * (YMFlow.Lib.Misc.dv (eO i) e' a : ℂ)) = fun e' => ((C e' * YMFlow.Lib.Misc.dv (eO i) e' a : ℝ) : ℂ)
      from funext fun _ => by push_cast; rfl, ← Complex.ofReal_tsum] at h1
    exact_mod_cast h1
  · refine (hS 2 _ fun e' => ?_).hasSum_iff.2 ?_
    · rw [abs_mul, abs_mul, mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hd e' a) (hd e' b) (abs_nonneg _) (norm_nonneg _))
        (abs_nonneg _)
    have h2 := m2 (Pi.single a 1) (Pi.single b 1)
    simp only [YMFlow.Lib.Torus.Ld_single, hcc, sum_single_mul] at h2
    rw [show (fun e' => ((C e' : ℝ) : ℂ) * (YMFlow.Lib.Misc.dv (eO i) e' a : ℂ) * (YMFlow.Lib.Misc.dv (eO i) e' b : ℂ)) =
      fun e' => ((C e' * YMFlow.Lib.Misc.dv (eO i) e' a * YMFlow.Lib.Misc.dv (eO i) e' b : ℝ) : ℂ) from funext fun _ => by push_cast; rfl,
      ← Complex.ofReal_tsum] at h2
    exact_mod_cast h2

/-- `Σ_{e'}[e'.2 = i']c⁰_{αα}a(e₀,e') = 0`. -/
theorem hasSum_aE0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (α : LieIdx N) (i i' : Dir) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv i' e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α * YMFlow.Lib.Taylor.aE (eO i) e') 0 := by
  obtain ⟨h0, h1, h2⟩ := mom_real Fd hX α i i'
  have := hasSum_form _ (YMFlow.Lib.Misc.dv (eO i)) _ h0 h1 h2 _ _ _ _ _ 0 1 0 _
    fun e' => wv_mul_eq i' e' _ _ _ fun h => aE_col i h
  simpa using this

/-- `Σ_{e'}[e'.2 = 1]c⁰_{αα}x_{e',0}(y_{e'})_{i'} = -2[i = 1][i' = 0]`. -/
theorem hasSum_P0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (α : LieIdx N) (i i' : Dir) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv 1 e' * cf (Fd.Winf 0).toLocalTerms X 0 (eO i) e' α α * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)))
      (-2 * (if i = 1 then 1 else 0) * (if (0 : Dir) = i' then 1 else 0)) := by
  obtain ⟨h0, h1, h2⟩ := mom_real Fd hX α i 1
  have := hasSum_form _ (YMFlow.Lib.Misc.dv (eO i)) _ h0 h1 h2 _ _ _ _ _ 0 i' 0 _
    fun e' => wv_mul_eq 1 e' _ _ _ fun h => P_col i i' h
  simpa using this

/-- `Σ_{e'}[e'.2 = 1]x_{e',0}(y_{e'})_{i'}H⁰_{αα}(e₀,e')`. -/
theorem hasSum_PH (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (α : LieIdx N) (i i' : Dir) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) *
      HS (Fd.Winf 0).toLocalTerms (eO i) e' (lieBasis N α) (lieBasis N α))
      (-2 * (if i = 1 then 1 else 0) * (if (0 : Dir) = i' then 1 else 0) -
        Sx2 i 1 (fun _ f => (f.1 0 : ℝ) * (f.tgt i' : ℝ))) := by
  refine ((hasSum_P0 Fd hX α i i').sub (hasSum_Sx2 i 1 fun _ f => (f.1 0 : ℝ) * (f.tgt i' : ℝ))).congr_fun
    fun e' => ?_
  rw [cf_zero _ hX, Matrix.one_apply_eq, DDs, ← Finset.sum_mul]
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **`Σ_{e'} 𝒦(t)(e,e') 𝒟(t)(e',x) = 0`** at a field `U^{(t)}` at which `W` is stationary. -/
theorem KD_sum (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ)
    (hImg : ∀ e Y, HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (e : Link ℤ) (x : Pt ℤ) :
    ∑ e' ∈ YMFlow.Lib.Misc.sL x, (YMFlow.Lib.Taylor.Th X t e).transpose * YMFlow.Lib.Taylor.HH W X e e' t * YMFlow.Lib.Taylor.Th X t e' * YMFlow.Lib.Taylor.Dm X t e' x = 0 := by
  ext α β
  set V := magField X t
  set w := matAct (YMFlow.Lib.Taylor.Th X t e) (lieBasis N α)
  set φ : Pt ℤ → Lie N := Pi.single x (lieBasis N β)
  have hterm : ∀ p, YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) V (atLink e w) (Dphi V φ) =
      -fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) V) 0 (YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) (atLink e (mixM (φ e.1) w (adSU (V e) (φ e.tgt))))) := by
    intro p
    exact eq_neg_of_add_eq_zero_left (term_KD (YMFlow.Lib.Taylor.hT_dep W p) (YMFlow.Lib.Taylor.hT_smooth W p) (YMFlow.Lib.Taylor.hT_gauge W p) V φ e w)
  have h1 : ∑' p, YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) V (atLink e w) (Dphi V φ) = 0 := by
    simp only [hterm]
    rw [tsum_neg, tsum_d1_zero W V e _ (hImg _ _), neg_zero]
  have hs : ∀ e', Summable fun p => YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) V (atLink e w) (atLink e' (Dphi V φ e')) := by
    intro e'
    rw [show Dphi V φ e' = matAct (YMFlow.Lib.Taylor.Th X t e' * YMFlow.Lib.Taylor.Dm X t e' x) (lieBasis N β) from Dphi_basis X t e' x β]
    simp only [w, YMFlow.Lib.Taylor.hess2_mat (YMFlow.Lib.Taylor.hT_dep W _) (YMFlow.Lib.Taylor.hT_smooth W _)]
    exact YMFlow.Lib.Ward.summable_sandwich (fun p => YMFlow.Lib.Taylor.Hp W X e e' p t) (YMFlow.Lib.Taylor.summable_Hp W hX e e' t) _ _ α β
  rw [Dphi_eq_sum] at h1
  simp only [hess2_sum_right (YMFlow.Lib.Taylor.hT_dep W _) (YMFlow.Lib.Taylor.hT_smooth W _)] at h1
  rw [Summable.tsum_finsetSum (fun e' _ => hs e')] at h1
  rw [Matrix.sum_apply, Matrix.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [show Dphi V φ e' = matAct (YMFlow.Lib.Taylor.Th X t e' * YMFlow.Lib.Taylor.Dm X t e' x) (lieBasis N β) from Dphi_basis X t e' x β]
  simp only [w, YMFlow.Lib.Taylor.hess2_mat (YMFlow.Lib.Taylor.hT_dep W _) (YMFlow.Lib.Taylor.hT_smooth W _)]
  have h2 := YMFlow.Lib.Taylor.tsum_sandwich_apply (fun p => YMFlow.Lib.Taylor.Hp W X e e' p t) (YMFlow.Lib.Taylor.summable_Hp W hX e e' t) (YMFlow.Lib.Taylor.Th X t e)
    (YMFlow.Lib.Taylor.Th X t e' * YMFlow.Lib.Taylor.Dm X t e' x) α β
  rw [Matrix.mul_assoc ((YMFlow.Lib.Taylor.Th X t e).transpose * YMFlow.Lib.Taylor.HH W X e e' t)]
  exact h2.symm

/-- **`𝒦𝒟 = 0`**. -/
theorem KD_zero {ε : ℝ} {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (W : LocalAction N c Cj)
    {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W.toLocalTerms X).mul (Dker0 X) = 0 := by
  obtain ⟨t₀, ht₀, h⟩ := image_all hI
  funext n e x
  rw [YMFlow.Lib.Taylor.KD_mul W.toLocalTerms hX]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ e' ∈ YMFlow.Lib.Misc.sL x, YMFlow.Lib.Taylor.Kt W.toLocalTerms X t e e' * YMFlow.Lib.Taylor.Dm X t e' x) = 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₀] with t ht
    have ht' : |t| ≤ t₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    exact KD_sum W.toLocalTerms hX t (fun e Y => h X hX t ht' c Cj W e Y) e x
  rw [YMFlow.Lib.Taylor.tcM_congr hev, YMFlow.Lib.Taylor.tcM_zero_fun]
  rfl

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **`[t]` of `𝒦𝒟 = 0` at `(e₀, x)`**, entry `αβ`. -/
theorem kd1 (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i : Dir) (x : Pt ℤ)
    (α β : LieIdx N) :
    ∑ e' ∈ YMFlow.Lib.Misc.sL x, YMFlow.Lib.Taylor.sg e' x * ((rx e' x + YMFlow.Lib.Taylor.theta e') * HS (Fd.Winf 0).toLocalTerms (eO i) e' (lieBasis N α)
      (lieBasis N α) * adMat X α β + YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH (Fd.Winf 0).toLocalTerms X (eO i) e') α β) = 0 := by
  let W := (Fd.Winf 0).toLocalTerms
  have h0 : (Kker W X).mul (Dker0 X) 1 (eO i) x = 0 := by rw [KD_zero hI (Fd.Winf 0) hX]; rfl
  rw [YMFlow.Lib.Taylor.KD_mul W hX, YMFlow.Lib.Taylor.tcM_sum _ (fun e' _ => (YMFlow.Lib.Taylor.smoothM_Kt W hX _ _).mul (YMFlow.Lib.Taylor.smoothM_Dm X _ _)) (by norm_num)] at h0
  have h1 := congrFun (congrFun h0 α) β
  simp only [Matrix.sum_apply, Matrix.zero_apply, show ((1 : Fin 3) : ℕ) = 1 from rfl] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hd : ∀ γ, γ ≠ α → YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W X (eO i) e') α γ = 0 := fun γ hγ => by
    rw [tcM0_HH]; exact HS_offdiag Fd _ _ (Ne.symm hγ)
  rw [YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Taylor.smoothM_Kt W hX _ _) (YMFlow.Lib.Taylor.smoothM_Dm X _ _) (by norm_num), Finset.sum_range_succ,
    Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, tcM_Kt0 W hX, tcM_Kt1 W hX, tcM_Dm0, tcM_Dm1]
  simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_one, mul_diag hd, tcM0_HH]
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **`Σ_{e'}[e'.2 = i']H¹_{αβ}(e₀,e') = -(ad X)_{αβ}Σ_{e'}[e'.2 = 1]x_{e',0}(y_{e'})_{i'}H⁰_{αα}(e₀,e')`**. -/
theorem hh1_sum (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir)
    (α β : LieIdx N) :
    let W := (Fd.Winf 0).toLocalTerms
    Summable (fun e' => YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH W X (eO i) e') α β) ∧
    Summable (fun e' => YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HS W (eO i) e' (lieBasis N α) (lieBasis N α)) ∧
    ∑' e', YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH W X (eO i) e') α β = -(adMat X α β * ∑' e', YMFlow.Lib.OneStep.wv 1 e' *
      ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HS W (eO i) e' (lieBasis N α) (lieBasis N α)) := by
  intro W
  let HSa : Link ℤ → ℝ := fun e' => HS W (eO i) e' (lieBasis N α) (lieBasis N α)
  let H1 : Link ℤ → ℝ := fun e' => YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH W X (eO i) e') α β
  let A := adMat X α β
  let G : Link ℤ → Pt ℤ → ℝ := fun e' x => (rx e' x + YMFlow.Lib.Taylor.theta e') * HSa e' * A + H1 e'
  let T : Pt ℤ → Link ℤ → ℝ := fun x e' => (x i' : ℝ) * (YMFlow.Lib.Taylor.sg e' x * G e' x)
  have hA : |A| ≤ YMFlow.Lib.Taylor.KA N := (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (YMFlow.Lib.Taylor.mx_adMat_le hX)
  have hK := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hHS : ∀ e', |HSa e'| ≤ YMFlow.Lib.Taylor.hb W (eO i) e' := fun e' => abs_HS_le W _ _ α α
  have hH1 : ∀ e', |H1 e'| ≤ YMFlow.Lib.Taylor.hb W (eO i) e' := fun e' => YMFlow.Lib.Taylor.abs_tcM_HH_le W hX _ _ (by norm_num) α β
  let g : Link ℤ → ℝ := fun e' => (2 * YMFlow.Lib.Taylor.KA N + 1) * (YMFlow.Lib.Taylor.hb W (eO i) e' * YMFlow.Lib.Taylor.Rr e' ^ 2)
  have hg : Summable g := (YMFlow.Lib.Taylor.summable_hb_weight W (eO i) 2).mul_left _
  have hg0 : ∀ e', 0 ≤ g e' := fun e' => mul_nonneg (by linarith) (mul_nonneg (YMFlow.Lib.Taylor.hb_nonneg _ _ _) (sq_nonneg _))
  have hT : ∀ x e', |T x e'| ≤ if e' ∈ YMFlow.Lib.Misc.sL x then g e' else 0 := by
    intro x e'
    split_ifs with h
    · have h1 := abs_coord_le_Rr h i'
      have h2 := abs_rx_add_le h
      have h3 := abs_sg_le e' x
      have hR := YMFlow.Lib.Taylor.two_le_Rr e'
      have hb0 := YMFlow.Lib.Taylor.hb_nonneg W (eO i) e'
      have hG : |G e' x| ≤ YMFlow.Lib.Taylor.hb W (eO i) e' * (2 * YMFlow.Lib.Taylor.Rr e' * YMFlow.Lib.Taylor.KA N + 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul (mul_le_mul h2 (hHS e') (abs_nonneg _) (by linarith)) hA (abs_nonneg _)
          (by positivity)
        nlinarith [hH1 e']
      have hsG : |YMFlow.Lib.Taylor.sg e' x * G e' x| ≤ YMFlow.Lib.Taylor.hb W (eO i) e' * (2 * YMFlow.Lib.Taylor.Rr e' * YMFlow.Lib.Taylor.KA N + 1) := by
        rw [abs_mul]
        calc |YMFlow.Lib.Taylor.sg e' x| * |G e' x| ≤ 1 * |G e' x| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hG
      show |(x i' : ℝ) * (YMFlow.Lib.Taylor.sg e' x * G e' x)| ≤ (2 * YMFlow.Lib.Taylor.KA N + 1) * (YMFlow.Lib.Taylor.hb W (eO i) e' * YMFlow.Lib.Taylor.Rr e' ^ 2)
      rw [abs_mul]
      calc |(x i' : ℝ)| * |YMFlow.Lib.Taylor.sg e' x * G e' x| ≤ YMFlow.Lib.Taylor.Rr e' * (YMFlow.Lib.Taylor.hb W (eO i) e' * (2 * YMFlow.Lib.Taylor.Rr e' * YMFlow.Lib.Taylor.KA N + 1)) :=
            mul_le_mul h1 hsG (abs_nonneg _) (by linarith)
        _ ≤ _ := by
          nlinarith [mul_nonneg hb0 (mul_nonneg (by linarith : (0 : ℝ) ≤ YMFlow.Lib.Taylor.Rr e') (by linarith : 0 ≤ YMFlow.Lib.Taylor.Rr e' - 1))]
    · show |(x i' : ℝ) * (YMFlow.Lib.Taylor.sg e' x * G e' x)| ≤ 0
      rw [YMFlow.Lib.Taylor.sg_eq_zero h]; simp
  have key := tsum_swap_ends T g hg hg0 hT
  have hL : ∑' x, ∑ e' ∈ YMFlow.Lib.Misc.sL x, T x e' = 0 := by
    refine (tsum_congr fun x => ?_).trans tsum_zero
    show ∑ e' ∈ YMFlow.Lib.Misc.sL x, (x i' : ℝ) * (YMFlow.Lib.Taylor.sg e' x * G e' x) = 0
    rw [← Finset.mul_sum, kd1 hI Fd hX i x α β, mul_zero]
  have hR : ∀ e', ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), T x e' =
      YMFlow.Lib.OneStep.wv i' e' * H1 e' + YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HSa e' * A := by
    intro e'
    rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e').symm]
    simp only [T, G, sg_fst, sg_tgt, rx_fst, rx_tgt, neg_add_cancel, zero_mul, zero_add, ← tgt_sub_fst e' i']
    have := two_theta e'
    rw [show YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HSa e' * A =
      (2 * YMFlow.Lib.Taylor.theta e') * (e'.tgt i' : ℝ) * HSa e' * A by rw [this]; ring]
    ring
  have hs1 : Summable fun e' => YMFlow.Lib.OneStep.wv i' e' * H1 e' :=
    Summable.of_norm_bounded (summable_hb W (eO i)) fun e' => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (YMFlow.Lib.OneStep.abs_wv_le _ _)).trans (hH1 e')
  have hs2 : Summable fun e' => YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HSa e' :=
    Summable.of_norm_bounded (YMFlow.Lib.Taylor.summable_hb_weight W (eO i) 2) fun e' => by
      have hm : e' ∈ YMFlow.Lib.Misc.sL e'.1 := YMFlow.Lib.Taylor.mem_Sx (Or.inl rfl)
      have hm' : e' ∈ YMFlow.Lib.Misc.sL e'.tgt := YMFlow.Lib.Taylor.mem_Sx (Or.inr rfl)
      have h1 := abs_coord_le_Rr hm 0
      have h2 := abs_coord_le_Rr hm' i'
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
      have h3 := YMFlow.Lib.OneStep.abs_wv_le 1 e'
      calc |YMFlow.Lib.OneStep.wv 1 e'| * (|(e'.1 0 : ℝ)| * |(e'.tgt i' : ℝ)|) * |HSa e'| ≤
            1 * (YMFlow.Lib.Taylor.Rr e' * YMFlow.Lib.Taylor.Rr e') * YMFlow.Lib.Taylor.hb W (eO i) e' :=
          mul_le_mul (mul_le_mul h3 (mul_le_mul h1 h2 (abs_nonneg _) (by linarith [YMFlow.Lib.Taylor.two_le_Rr e']))
            (by positivity) zero_le_one) (hHS e') (abs_nonneg _) (by nlinarith [YMFlow.Lib.Taylor.two_le_Rr e'])
        _ = _ := by ring
  refine ⟨hs1, hs2, ?_⟩
  rw [hL, tsum_congr hR, (hs1).tsum_add (hs2.mul_right A), tsum_mul_right] at key
  show ∑' e', YMFlow.Lib.OneStep.wv i' e' * H1 e' = -(A * ∑' e', YMFlow.Lib.OneStep.wv 1 e' * ((e'.1 0 : ℝ) * (e'.tgt i' : ℝ)) * HSa e')
  linarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **The order one at `k = 0`**: `Σ_{e'}[e'.2 = i'][t]Φ(e₀,e')_{αβ} = -2Ω_{ii'}(ad X)_{αβ}`. -/
theorem sum_cc1 (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir)
    (α β : LieIdx N) :
    ∑' e', cc (Fd.Winf 0).toLocalTerms X i' 1 (eO i) α β e' = ((-2 * OmegaM i i' * adMat X α β : ℝ) : ℂ) := by
  obtain ⟨hs1, -, hH⟩ := hh1_sum hI Fd hX i i' α β
  rw [(hasSum_PH Fd hX α i i').tsum_eq] at hH
  have h := ((((hasSum_aE0 Fd hX α i i').sub (hasSum_Sx2 i i' fun _ f => YMFlow.Lib.Taylor.aE (eO i) f)).add
    (hasSum_Sx2 i i' fun x f => YMFlow.Lib.Taylor.bx (eO i) f x)).mul_right (adMat X α β)).add hs1.hasSum
  rw [hH] at h
  have h2 : HasSum (fun e' => YMFlow.Lib.OneStep.wv i' e' * cf (Fd.Winf 0).toLocalTerms X 1 (eO i) e' α β)
      (-2 * OmegaM i i' * adMat X α β) := by
    rw [← fin_id i i']
    have hv : ∀ a b d p A : ℝ, (2 * p - a + b + d) * A = (0 - a + d) * A + -(A * (-2 * p - b)) :=
      fun a b d p A => by ring
    rw [hv, ← mul_assoc (-2 : ℝ)]
    refine h.congr_fun fun e' => ?_
    rw [cf_one Fd hX]
    ring
  simp only [cc]
  rw [← Complex.ofReal_tsum, h2.tsum_eq]

end YMFlow.Lib.Laplace
