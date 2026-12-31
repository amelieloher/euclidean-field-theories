module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10

/-!
# YMFlow.Lib.Graphs.Graphs06

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Cont`
- `YMFlow.M1.Proofs.Byparts.SliceAux`
- `YMFlow.M1.Proofs.Byparts.Card`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.CondLaw.TreeMeas`
- `YMFlow.M1.Proofs.CondLaw.Path`
- `YMFlow.M1.Proofs.Hessian.Afield`
- `YMFlow.M1.Proofs.CondLaw.TreeKey`
- `YMFlow.M1.Proofs.Interpolation.Tree`
- `YMFlow.M1.Proofs.Interpolation.Link`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R] [Fintype R] [CoordAbs R]

omit [CommRing R] [CoordAbs R] in
theorem measurable_lieGrad {G : Field R (SU N) → ℝ} (hG : Continuous G) (e : Link R) :
    Measurable fun U => lieGrad G U e := by
  have hf : Continuous (Function.uncurry fun (U : Field R (SU N)) (X : Lie N) =>
      G (expMul (atLink e X) U)) := by
    refine hG.comp (continuous_pi fun f => ?_)
    simp only [expMul, atLink]
    have hs : Continuous fun a : Field R (SU N) × Lie N => (Pi.single e a.2 : Field R (Lie N)) f :=
      (continuous_apply f).comp ((continuous_single e).comp continuous_snd)
    exact (YMFlow.Lib.SUChart.continuous_expSU.comp hs).mul ((continuous_apply f).comp continuous_fst)
  have h := (measurable_fderiv_with_param ℝ hf).comp
    (measurable_id.prodMk measurable_const : Measurable fun U : Field R (SU N) => (U, (0 : Lie N)))
  exact (InnerProductSpace.toDual ℝ (Lie N)).symm.continuous.measurable.comp h

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem measurable_GI (hc : LogRadius N c₁) (hχ : Continuous χ₀) {G : F.Fine m → ℝ}
    (hG : Continuous G) (e' : Link (Torus (F.side m))) (Fb Cχ η CL : ℝ) :
    Measurable (GI S G e' Fb Cχ η CL) := by
  have hn : Measurable fun U : F.Fine m => ‖YMFlow.Lib.Misc.Ahat S U e'‖ :=
    measurable_norm.comp ((measurable_pi_apply e').comp (YMFlow.Lib.Misc.measurable_Ahat hc S))
  have hset : MeasurableSet {U : F.Fine m | YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S U e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S U e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S} :=
    (measurableSet_lt measurable_const hn).inter (measurableSet_le hn measurable_const)
  unfold GI
  refine (measurable_const.mul ((measurable_const.indicator hset))).add ?_
  exact (measurable_const.mul (YMFlow.Lib.Misc.measurable_chiHat hc hχ S)).mul
    (measurable_const.add (measurable_const.mul (measurable_norm.comp (measurable_lieGrad hG e'))))

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem pdist_of_inCells {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {o : Pt (Torus Lc)} {R : ℕ}
    {x : Pt (Torus Lf)} (hx : InCellsT h o R x) : pdist x (coarsePt h o) ≤ (R + 1) * b := by
  obtain ⟨y, ⟨z, hz, rfl⟩, r, hr, rfl⟩ := hx
  unfold pdist
  refine Finset.sup_le fun α _ => ?_
  have : (coarsePt h (o + proj Lc z) + fun α => (r α : Torus Lf)) α - coarsePt h o α =
      (((b : ℤ) * z α + r α : ℤ) : Torus Lf) := by
    rw [YMFlow.Lib.Taylor.coarsePt_add_proj]
    simp [proj, coarseZ]
    ring
  rw [this]
  refine (YMFlow.Lib.Misc.cabs_le_natAbs _ _ rfl).trans ?_
  have h1 := hz α
  have h2 := hr α
  have h3 : |(b : ℤ) * z α| ≤ (b : ℤ) * R := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : ((b : ℤ) * z α + r α).natAbs ≤ ((R + 1) * b : ℕ) := by
    have := abs_add_le ((b : ℤ) * z α) (r α : ℤ)
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r α : ℤ))] at this
    zify
    nlinarith
  exact h4

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `Σ_{e''} |Â_{e''}| ≤ 2L₇ · #bY`. -/
theorem sum_Ahat_le (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (U : F.Fine m)
    (h0 : YMFlow.Lib.Misc.chiHat_Hessian S U ≠ 0) :
    ∑ e'' : FreeT K.b (F.side m), ‖YMFlow.Lib.Misc.Ahat S U e''.1‖ ≤
      2 * YMFlow.Lib.Misc.L7 S * (Real.exp 1 * (4 * (2 + 8 * (((S.RY + 1) * K.b : ℕ) : ℝ)) ^ 4)) := by
  classical
  have hb := K.three_le_b
  refine (YMFlow.Lib.Series.sum_free_le (b := K.b) (fun e => ‖YMFlow.Lib.Misc.Ahat S U e‖) fun _ => norm_nonneg _).trans ?_
  have h1 : ∀ e, ‖YMFlow.Lib.Misc.Ahat S U e‖ ≤
      if LinkOfCellsT (F.side_succ hm1) S.o S.RY e then 2 * YMFlow.Lib.Misc.L7 S else 0 := fun e => by
    split_ifs with he
    · exact (norm_Ahat_lt_of_chiHat S hχ hL h0 e).le
    · simp [YMFlow.Lib.Misc.Ahat, he]
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  refine sum_near_le _ (coarsePt (F.side_succ hm1) S.o, 0) (by positivity)
    (by linarith [L7_pos S hL]) fun e he => ?_
  have := pdist_of_inCells (F.side_succ hm1) he.1
  show ((pdist (coarsePt (F.side_succ hm1) S.o) e.1 : ℕ) : ℝ) ≤ _
  rw [YMFlow.Lib.LatticeSym.pdist_comm]
  exact_mod_cast this

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The tree gauge `g'(U)(x) = γ(by) U(π_x)` of Definition 6.6. -/
def gP (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N) (U : Field (Torus Lf) (SU N)) :
    Gauge (Torus Lf) N := fun x => γ (cellBase b x) * YMFlow.Lib.Taylor.ptree h U x

theorem continuous_gP_apply (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N) (x : Pt (Torus Lf)) :
    Continuous fun U : Field (Torus Lf) (SU N) => gP h γ U x :=
  continuous_const.mul (continuous_pathProd _ _)

theorem continuous_tgauge (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N) :
    Continuous fun U : Field (Torus Lf) (SU N) => gaugeAct (gP h γ U) U := by
  refine continuous_pi fun e => ?_
  simp only [gaugeAct]
  exact ((continuous_gP_apply h γ _).mul (continuous_apply e)).mul (continuous_gP_apply h γ _).inv

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem ptree_congr (h : (Lf : ℕ) = b * Lc) (U U' : Field (Torus Lf) (SU N))
    (hUU : ∀ e, inTreeT b e → U e = U' e) :
    ∀ (n : ℕ) (x : Pt (Torus Lf)), ∑ α, (x α).val % b = n →
      YMFlow.Lib.Taylor.ptree (Lc := Lc) h U x = YMFlow.Lib.Taylor.ptree (Lc := Lc) h U' x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have h0 : ∀ α, (x α).val % b = 0 := fun α =>
      (Finset.sum_eq_zero_iff.1 hx) α (Finset.mem_univ _)
    have : cellOff b x = 0 := by
      funext α
      simp [cellOff, h0 α]
    simp only [YMFlow.Lib.Taylor.ptree, this, YMFlow.Lib.Misc.pathProd_zero]
  | succ n ih =>
    intro x hx
    classical
    have hne : (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      have : ∑ α, (x α).val % b = 0 := Finset.sum_eq_zero fun α hα => by
        simpa using hempty hα
      omega
    set i := (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).max' hne with hi_def
    have hi : (x i).val % b ≠ 0 :=
      (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hgt : ∀ l, i < l → (x l).val % b = 0 := fun l hl => by
      by_contra hc
      have := Finset.le_max' (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0) l
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      exact absurd hl (not_lt.2 this)
    obtain ⟨hx0, hmod, hother⟩ := YMFlow.Lib.Misc.pred_point h x i hi
    set x₀ := x - (unit i : Pt (Torus Lf)) with hx₀
    have hlt : (x₀ i).val % b + 1 < b := by
      have := Nat.mod_lt (x i).val (YMFlow.Lib.Misc.b_pos h)
      omega
    have htree : inTreeT b (x₀, i) := (YMFlow.Lib.Taylor.inTreeT_iff _ _).2 ⟨hlt, fun l hl => by
      rw [hother l (ne_of_gt hl)]
      exact hgt l hl⟩
    have hsum : ∑ α, (x₀ α).val % b = n := by
      have e1 := Finset.add_sum_erase Finset.univ (fun α => (x α).val % b) (Finset.mem_univ i)
      have e2 := Finset.add_sum_erase Finset.univ (fun α => (x₀ α).val % b) (Finset.mem_univ i)
      have e3 : ∑ α ∈ Finset.univ.erase i, (x₀ α).val % b =
          ∑ α ∈ Finset.univ.erase i, (x α).val % b :=
        Finset.sum_congr rfl fun α hα => by rw [hother α (Finset.ne_of_mem_erase hα)]
      omega
    have e1 := YMFlow.Lib.Taylor.ptree_step h U x₀ i htree
    have e2 := YMFlow.Lib.Taylor.ptree_step h U' x₀ i htree
    rw [hx0] at e1 e2
    rw [e1, e2, ih x₀ hsum, hUU _ htree]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem gP_congr (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N) (U U' : Field (Torus Lf) (SU N))
    (hUU : ∀ e, inTreeT b e → U e = U' e) : gP h γ U = gP h γ U' := by
  funext x
  simp only [gP]
  rw [ptree_congr (Lc := Lc) h U U' hUU _ x rfl]

theorem gaugeAct_gP_tree (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N)
    (U : Field (Torus Lf) (SU N)) (e : Link (Torus Lf)) (he : inTreeT b e) :
    gaugeAct (gP h γ U) U e = 1 := by
  obtain ⟨x, i⟩ := e
  have := YMFlow.Lib.Taylor.ptree_step (Lc := Lc) h U x i he
  simp only [gaugeAct, gP, Link.tgt]
  rw [YMFlow.Lib.Taylor.cellBase_add_unit h x i ((YMFlow.Lib.Taylor.inTreeT_iff x i).1 he).1, this]
  group

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem Afld_tree (hc : LogRadius N c₁) (hN : 0 < N) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (e : Link (Torus (F.side m)))
    (hT : inTreeT K.b e) : S.Afld U V e = 0 := by
  by_cases he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · have h1 : Up S U V e = 1 := gaugeAct_gP_tree (F.side_succ hm1) (S.g V) U e hT
    have h2 : absSU (Up S U V e) < c₁ := by rw [h1, YMFlow.Lib.SUChart.absSU_one' hN]; exact hc.1
    rw [Afld_of_lt S U V e he h2, h1, YMFlow.Lib.SUChart.logSU_one_of hc, smul_zero]
  · exact Afld_of_not_cells S U V e he

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem tgauge_split (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N)
    (xt : Subtype (inTreeT b (L := Lf)) → SU N) (xf : FreeT b Lf → SU N) :
    gaugeAct (gP h γ ((treeEquiv b Lf N).symm (xt, xf))) ((treeEquiv b Lf N).symm (xt, xf)) =
      fun e : Link (Torus Lf) => if hp : inTreeT b e then (1 : SU N) else
        gP h γ ((treeEquiv b Lf N).symm (xt, fun _ => 1)) e.1 * xf ⟨e, hp⟩ *
          (gP h γ ((treeEquiv b Lf N).symm (xt, fun _ => 1)) e.tgt)⁻¹ := by
  funext e
  by_cases hp : inTreeT b e
  · rw [dif_pos hp]
    exact gaugeAct_gP_tree h γ _ e hp
  · rw [dif_neg hp]
    have hc : gP h γ ((treeEquiv b Lf N).symm (xt, xf)) =
        gP h γ ((treeEquiv b Lf N).symm (xt, fun _ => 1)) := by
      refine gP_congr h γ _ _ fun e' he' => ?_
      rw [treeEquiv_symm_apply, treeEquiv_symm_apply, dif_pos he', dif_pos he']
    rw [hc]
    simp only [gaugeAct]
    rw [treeEquiv_symm_apply, dif_neg hp]

theorem haar_map_tree (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (h : (Lf : ℕ) = b * Lc)
    (γ : Gauge (Torus Lc) N) :
    (haarField Lf).map (fun U : Field (Torus Lf) (SU N) => gaugeAct (gP h γ U) U) =
      treeHaar b Lf := by
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  have hψT : Measurable fun U : Field (Torus Lf) (SU N) => ψ (gaugeAct (gP h γ U) U) :=
    hψ.comp (continuous_tgauge h γ).measurable
  rw [lintegral_map hψ (continuous_tgauge h γ).measurable, lintegral_tree_split _ hψT]
  unfold treeHaar
  rw [lintegral_map hψ measurable_treeExt]
  have hψE : Measurable fun x : FreeT b Lf → SU N =>
      ψ (fun e : Link (Torus Lf) => if h : inTreeT b e then (1 : SU N) else x ⟨e, h⟩) :=
    hψ.comp measurable_treeExt
  have key : ∀ xt : Subtype (inTreeT b (L := Lf)) → SU N,
      ∫⁻ xf, ψ (gaugeAct (gP h γ ((treeEquiv b Lf N).symm (xt, xf)))
          ((treeEquiv b Lf N).symm (xt, xf))) ∂(Measure.pi fun _ : FreeT b Lf => haarSU N) =
      ∫⁻ x, ψ (fun e : Link (Torus Lf) => if h : inTreeT b e then (1 : SU N) else x ⟨e, h⟩)
        ∂(Measure.pi fun _ : FreeT b Lf => haarSU N) := by
    intro xt
    refine (lintegral_congr fun xf => by rw [tgauge_split h γ xt xf]).trans ?_
    set G := gP h γ ((treeEquiv b Lf N).symm (xt, fun _ => 1)) with hG
    have hmap := YMFlow.Lib.Haar.haarField_map_lr hl hr (fun f : FreeT b Lf => G f.1.1)
      (fun f : FreeT b Lf => (G f.1.tgt)⁻¹)
    have := lintegral_map (μ := Measure.pi fun _ : FreeT b Lf => haarSU N) hψE
      (show Measurable fun xf : FreeT b Lf → SU N => fun f : FreeT b Lf => G f.1.1 * xf f * (G f.1.tgt)⁻¹
        from measurable_pi_lambda _ fun f => ((measurable_pi_apply f).const_mul _).mul_const _)
    rw [hmap] at this
    rw [← this]
  rw [lintegral_congr key]
  simp

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {N : ℕ} {ε : ℝ} {b : ℕ} {L : ℕ+}

theorem zeroTree_eq_self {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0) :
    zeroTree b A = A := by
  funext e
  by_cases h : inTreeT b e
  · rw [zeroTree_apply_of_tree A h, hA e h]
  · exact YMFlow.Lib.Taylor.zeroTree_apply_of_free A h

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {ε : ℝ} {L : ℕ+}

theorem coordGrad_zeroTree (b : ℕ) (φ : Field (Torus L) (Lie N) → ℝ) {P : Field (Torus L) (Lie N)}
    (hP : ∀ e', inTreeT b e' → P e' = 0) {e : Link (Torus L)} (he : ¬ inTreeT b e) :
    coordGrad φ P e = coordGrad (fun A => φ (zeroTree b A)) P e := by
  have hv : ∀ X : Lie N, zeroTree b (P + atLink e X) = P + atLink e X := fun X => by
    refine zeroTree_eq_self fun e'' h'' => ?_
    have hne : e'' ≠ e := fun h => he (h ▸ h'')
    simp [atLink, hne, hP e'' h'']
  unfold coordGrad
  simp only [hv]

end YMFlow.Lib.Graphs
