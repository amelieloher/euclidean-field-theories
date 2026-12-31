module

public import YMFlow.M1.Proofs.Fluctuation.Core
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.OneStep.OneStep01

/-!
# The fields `JB` and `K'B` for finitely supported `B` (helper of Fluctuation)

Both are absolutely summable, `K·JB = T*K'B` and `K'B = B - T JB - ∇χ_{JB}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem L1.finsupp (B : Link ℤ →₀ ℝ) : L1 ⇑B :=
  summable_of_ne_finset_zero (s := B.support) fun e he => by
    rw [Finsupp.notMem_support_iff.1 he, abs_zero]

theorem Tker_act_eq (b r : ℕ) (X : Field ℤ ℝ) : (Tker b r).act X = TmapM b r X := by
  funext f
  rw [act_eq_kact]
  unfold Lib.Misc.kact
  rw [tsum_eq_sum (s := rowT b r f) fun e he => by
    have : Tker b r f e = 0 := by by_contra h; exact he (mem_rowT b r h)
    rw [this, zero_mul]]
  simp only [Tker_apply, mul_assoc, ← Finset.mul_sum]
  unfold TmapM
  rw [smul_eq_mul, ← tW]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, tIdx, Finset.sum_product]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_ite_eq]
  have hm : Lib.OneStep.tpt b _ f (c, j).1 (c, j).2 ∈ rowT b r f :=
    Finset.mem_image.2 ⟨(c, j), Finset.mem_product.2 ⟨hc, hj⟩, rfl⟩
  rw [if_pos hm]
  rfl

theorem L1.chiP (p : BlockParams) (hb : 1 ≤ p.b) {X : Field ℤ ℝ} (hX : L1 X) :
    Summable fun y => |chiP p X y| := by
  have hinj : ∀ f : Link ℤ, Function.Injective fun y : Pt ℤ => ((f.1 + coarseZ p.b y, f.2) : Link ℤ) :=
    fun f y y' h => by
      funext α
      have := congrFun (Prod.mk.inj h).1 α
      simp only [Pi.add_apply, coarseZ, add_right_inj] at this
      exact mul_left_cancel₀ (by exact_mod_cast (show p.b ≠ 0 by omega)) this
  have hs : Summable fun y => ∑ f ∈ ballLinks (p.R₀ * p.b), |p.ψ f| * |X (f.1 + coarseZ p.b y, f.2)| :=
    summable_sum fun f _ => (hX.comp_injective (hinj f)).mul_left _
  refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  unfold Fluctuation.chiP
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul]

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

theorem jB_field (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    ⇑(D.jB B hB) = Lib.Misc.kact D.Γ (Lib.Misc.kact (Lib.Misc.ktr p.TbKern) B) := rfl

theorem L1_jB (B : Field ℤ ℝ) (hB : Memℓ2 B) (hB1 : L1 B) : L1 ⇑(D.jB B hB) := by
  rw [jB_field]
  exact L1.kact D.Γrow D.Γcol (L1.kact (TbKern_col p D.hb) (TbKern_row p) hB1)

theorem res_field (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    ⇑(D.res B hB) = B - p.Tb ⇑(D.jB B hB) := by
  rw [res, lp.coeFn_sub, D.Tb_eq _ (Lib.Misc.memℓ2_coe _), ofF_coe]
  rfl

theorem L1_res (B : Field ℤ ℝ) (hB : Memℓ2 B) (hB1 : L1 B) : L1 ⇑(D.res B hB) := by
  rw [res, lp.coeFn_sub]
  refine L1.sub hB1 ?_
  show L1 (Lib.Misc.kact p.TbKern ⇑(D.jB B hB))
  exact L1.kact (TbKern_row p) (TbKern_col p D.hb) (D.L1_jB B hB hB1)

theorem res_split (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    ⇑(D.res B hB) = B - (Tker p.b p.r).act ⇑(D.jB B hB) - grad (chiP p ⇑(D.jB B hB)) := by
  rw [res_field, Tb_split, Tker_act_eq]
  abel

include G in
theorem kact_jB (hg : TbGrad p) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    K.act ⇑(D.jB B hB) = (Tker p.b p.r).transpose.act ⇑(D.res B hB) := by
  rw [Lib.Misc.Setup.act_eq K G.hS G.hS G.row G.col _ (Lib.Misc.memℓ2_coe _), ofF_coe]
  change ⇑((YMFlow.M1.Fluctuation.KData.op G) (D.jB B hB)) = _
  rw [D.first_var G hg B hB]
  refine (kact_TbT p D.hb _ fun φ => ?_)
  have h := D.res_ortho G hg B hB φ
  have h2 := Lib.Misc.l2inner_eq (grad ⇑φ) ⇑(D.res B hB) (memℓ2_grad φ) (Lib.Misc.memℓ2_coe _)
  rw [ofF_coe, h] at h2
  exact h2

end Setup

end YMFlow.M1.Fluctuation
