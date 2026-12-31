module

public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04

/-!
# Theorem D: the transported periodic kernel `K_m[U]` (13:72)

It is symmetric ("the reverse path is used for `(f,e)` and the adjoint action is orthogonal"), its rows are
bounded by those of `K_m`, and it is continuous in the field.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem perKern_swap {K : Kern} (hS : K.IsSymm) (hT : K.TransInv) (e f : Link (Torus L)) :
    perKern L L K e f = perKern L L K f e := by
  have h1 := YMFlow.Lib.Resolvent.perKern_proj_of_transInv hT L (liftLink e) (liftLink f)
  have h2 := YMFlow.Lib.Resolvent.perKern_proj_of_transInv hT L (liftLink f) (liftLink e)
  rw [projLink_liftLink, projLink_liftLink] at h1 h2
  rw [h1, h2, ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [hS]
  have h := hT ((L : ℤ) • v) ((liftLink f).1 + (L : ℤ) • (Equiv.neg (Pt ℤ)) v, (liftLink f).2) (liftLink e)
  rw [← h]
  congr 1
  simp

theorem sum_abs_perKern_le {K : Kern} {R : ℝ} (hR : YMFlow.Lib.Misc.RowB K R) (e : Link (Torus L)) :
    ∑ f, |perKern L L K e f| ≤ R := by
  obtain ⟨hs, hle⟩ := hR (liftLink e)
  have h := hs.hasSum.tsum_fiberwise (projLink L)
  have h2 := (hasSum_fintype _).unique h
  refine le_trans (Finset.sum_le_sum fun f _ => ?_) (h2.le.trans hle)
  unfold perKern
  have hsf : Summable fun f' : (projLink L ⁻¹' {f}) => ‖K (liftLink e) f'‖ := hs.subtype _
  exact norm_tsum_le_tsum_norm hsf

theorem lexPt_injective {x y : Pt (Torus L)}
    (h : toLex (fun i => (x i).val) = toLex (fun i => (y i).val)) : x = y := by
  funext i
  exact ZMod.val_injective _ (congrFun (toLex.injective h) i)

theorem transportProd_self (V : Field (Torus L) (SU N)) (x : Pt (Torus L)) : transportProd V x x = 1 := by
  unfold transportProd
  rw [if_pos le_rfl]
  have : (fun i => ZMod.valMinAbs (x i - x i)) = (0 : Pt ℤ) := by
    funext i; simp
  rw [this, YMFlow.Lib.Misc.pathProd_zero]

theorem transportProd_swap (V : Field (Torus L) (SU N)) (x y : Pt (Torus L)) :
    transportProd V y x = (transportProd V x y)⁻¹ := by
  by_cases hxy : x = y
  · subst hxy
    rw [transportProd_self, inv_one]
  · unfold transportProd
    rcases le_total (toLex (fun i => (x i).val)) (toLex (fun i => (y i).val)) with h | h
    · rw [if_pos h, if_neg fun h' => hxy (lexPt_injective (le_antisymm h h'))]
    · rw [if_pos h, if_neg fun h' => hxy (lexPt_injective (le_antisymm h' h)), inv_inv]

/-- `K[V]` is symmetric. -/
theorem transportedKern_symm {K : Kern} (hS : K.IsSymm) (hT : K.TransInv) (V : Field (Torus L) (SU N))
    (a b : LinkIdx L N) : transportedKern K V a b = transportedKern K V b a := by
  unfold transportedKern
  rw [perKern_swap hS hT, transportProd_swap V a.1.1 b.1.1]
  congr 1
  rw [← YMFlow.Lib.SUChart.ad_inner (transportProd V a.1.1 b.1.1)⁻¹,
    YMFlow.Lib.SUChart.adSU_inv_adSU, real_inner_comm]

theorem abs_transportedKern_le (K : Kern) (V : Field (Torus L) (SU N)) (a b : LinkIdx L N) :
    |transportedKern K V a b| ≤ |perKern L L K a.1 b.1| := by
  unfold transportedKern
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
  rw [YMFlow.Lib.SUChart.norm_adSU, YMFlow.Lib.SUChart.norm_lieBasis, YMFlow.Lib.SUChart.norm_lieBasis,
    mul_one]

/-- The rows of `K[V]` are bounded by those of `K` (13:72, `|K_m[U](e,f)| = |K_m^Λ(e,f)|`). -/
theorem sum_abs_transportedKern_le {K : Kern} {R : ℝ} (hR : YMFlow.Lib.Misc.RowB K R)
    (V : Field (Torus L) (SU N)) (a : LinkIdx L N) :
    ∑ b, |transportedKern K V a b| ≤ Fintype.card (LieIdx N) * R := by
  calc ∑ b, |transportedKern K V a b| ≤ ∑ b : LinkIdx L N, |perKern L L K a.1 b.1| :=
        Finset.sum_le_sum fun b _ => abs_transportedKern_le K V a b
    _ = Fintype.card (LieIdx N) * ∑ f, |perKern L L K a.1 f| := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp
    _ ≤ _ := by
        have := sum_abs_perKern_le hR a.1
        gcongr

theorem continuous_transportProd (x y : Pt (Torus L)) :
    Continuous fun V : Field (Torus L) (SU N) => transportProd V x y := by
  unfold transportProd
  split_ifs
  · exact YMFlow.Lib.Graphs.continuous_pathProd _ _
  · exact (YMFlow.Lib.Graphs.continuous_pathProd _ _).inv

theorem continuous_inner_adSU (X Y : Lie N) : Continuous fun V : SU N => (inner ℝ X (adSU V Y) : ℝ) := by
  have e : (fun V : SU N => (inner ℝ X (adSU V Y) : ℝ)) = fun V : SU N =>
      -((X.mat * ((V : Matrix (Fin N) (Fin N) ℂ) * Y.mat *
        star (V : Matrix (Fin N) (Fin N) ℂ))).trace).re / N := rfl
  rw [e]
  have hV : Continuous fun V : SU N => (V : Matrix (Fin N) (Fin N) ℂ) := continuous_subtype_val
  have hm : Continuous fun V : SU N => X.mat * ((V : Matrix (Fin N) (Fin N) ℂ) * Y.mat *
      star (V : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.matrix_mul ((hV.matrix_mul continuous_const).matrix_mul hV.star)
  exact (Complex.continuous_re.comp hm.matrix_trace).neg.div_const _

theorem continuous_transportedKern (K : Kern) (a b : LinkIdx L N) :
    Continuous fun V : Field (Torus L) (SU N) => transportedKern K V a b := by
  unfold transportedKern
  exact continuous_const.mul ((continuous_inner_adSU _ _).comp (continuous_transportProd _ _))

end YMFlow.M456.Proofs.TheoremD
