import Flux

/-!
Cost of one constant curvature. We retain the exact lattice chord and
curvature, and take the even part before bounding the energy error.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Lattice Wilson RG Finset
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {G : Gauge} {m : Side} {u : G.El}

abbrev volume (m : Side) : ℝ := Fintype.card (Site m)

theorem volume_pos (m : Side) : 0 < volume m := by
  exact_mod_cast (Fintype.card_pos (α:=Site m))

def weight (c : Clip) (u : G.El) :=
  c.direct * G.chord u ^ 2 + (1-c.direct) * ‖G.curvature u‖ ^ 2

@[simp] theorem weight_inv (c : Clip) (u : G.El) : weight (G:=G) c u⁻¹ = weight (G:=G) c u := by
  simp [weight]

variable {c : Clip} {p : BudgetPoint} {R : PathData G} {σ C Λ : ℝ}

theorem weight_ge (hR : R.Bounds c σ C Λ) (u : G.El) :
    c.direct * G.chord u ^ 2 ≤ weight (G:=G) c u := by
  let q : PlaqAxes := ⟨(0,1),by decide⟩
  have hd := hR.metric q q
  simp only [if_true] at hd
  have he : 0 ≤ 1 - c.direct := by
    rw [← hd,add_sub_cancel_left]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  exact le_add_of_nonneg_right (mul_nonneg he (sq_nonneg _))

private lemma poly_bound {k : ℕ} (a : Atom G k) {Y : Fin k → G.Color}
    {d : ℝ} (h : ∀ i, ‖Y i‖ ≤ d) : |a.poly Y| ≤ a.magnitude * d^k := by
  have hh (i j) : |Y i j| ≤ d := by
    rw [← EuclideanSpace.basisFun_inner]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [OrthonormalBasis.norm_eq_one, one_mul]
    exact h i
  unfold Atom.poly Atom.magnitude
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have := prod_le_prod (s:=univ) (f:=fun i => |Y i (b i)|) (g:=fun _ => d)
    (fun _ _ => abs_nonneg _) (fun i _ => hh i (b i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using this

namespace Uniform

variable {V W : Config G m} {q : PlaqAxes} (h : Uniform V q u) (ht : G.chord u ≤ p.threshold)

include h in
private lemma ell (hR : R.Bounds c σ C Λ) (x : Site m) (i : PlaqAxes) :
    R.ell V (x,i) = R.symbol0 i q • G.curvature u := by
  rw [PathData.ell,PathData.symbol0, ← (hR.symTerms i q).tsum_smul_const]
  apply tsum_congr
  intro j
  simp only [PathData.ellTerms,h.slot]
  split <;> simp

include h ht
private lemma base (hR : R.Bounds c σ C Λ) :
    (∑ z, R.baseTerm c p V z) = volume m * (weight (G:=G) c u / 2) := by
  have kept (x : Site m) : PathData.kept c p.threshold x V := by
    intro z
    refine ((h.chord z).trans ht).trans (le_mul_of_one_le_right p.threshold_pos.le ?_)
    exact Real.one_le_exp (div_nonneg (by positivity) c.radius_pos.le)
  have row (x : Site m) (i : PlaqAxes) :
      R.baseTerm c p V (x,i) =
      (if i=q then c.direct * G.chord u ^ 2/2 else 0) +
      (R.symbol0 i q * R.symbol0 i q) * ‖G.curvature u‖^2 / 2 := by
    rw [PathData.baseTerm,if_pos (kept _),PathData.clipped,if_pos ((h.chord _).trans ht),
      h.faces,h.ell hR,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq (R.symbol0 i q)]
    split <;> simp
  have price (x : Site m) : (∑ i, R.baseTerm c p V (x,i)) = weight (G:=G) c u / 2 := by
    simp only [row,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_div,← sum_mul]
    have hed := hR.metric q q
    simp only [if_true] at hed
    rw [show (∑ i, R.symbol0 i q * R.symbol0 i q) = 1 - c.direct by linarith]
    unfold weight
    ring
  rw [Fintype.sum_prod_type]
  simp only [price,sum_const,card_univ,nsmul_eq_mul,volume]

private lemma formula {k : ℕ} (a : Atom G k) (x : Site m) :
    a.placed p V x = a.poly (fun i => if (a.leg i).plaq = q then G.curvature u else 0) := by
  have h₀ : Healthy p.threshold (a.footprint x) V := by
    simp only [Healthy,h.flagless ht,Finset.disjoint_empty_right]
  simp only [Atom.placed,masked_eq _ _ _ _ h₀,Atom.unmasked,h.slot]

private lemma loop (hR : R.Bounds c σ C Λ) (x : Site m) :
    PathData.atomSeries R.loop p V x = 0 := by
  let a : Fin 2 → PlaqAxes := fun _ => q
  let X (b : Fin 2 → G.ColorIndex) := ∏ i, G.curvature u (b i)
  have eq (k : ℕ) : (R.loop k).placed p V x = ∑ b, R.loop_coeff a b k * X b := by
    rw [h.formula ht,Atom.poly]
    apply sum_congr rfl
    intro b _
    rw [PathData.loop_coeff]
    split
    next he =>
      have hh (i : Fin 2) : ((R.loop k).leg i).plaq = q := congrFun he i
      simp only [hh,if_true,X]
    next he =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      change ((R.loop k).leg i).plaq ≠ q at hi
      rw [zero_mul, prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
  let f (b : Fin 2 → G.ColorIndex) (j : ℕ) := R.loop_coeff a b j * X b
  have hf : ∀ b ∈ univ, Summable (f b) := fun b _ => (hR.loopTerms a b).1.mul_right _
  simp only [PathData.atomSeries,eq]
  rw [Summable.tsum_finsetSum hf]
  refine sum_eq_zero fun b _ => ?_
  unfold f
  rw [tsum_mul_right,(hR.loop_normal a b).1,zero_mul]

private lemma fourth (hR : R.Bounds c σ C Λ) (x : Site m) :
    |PathData.atomSeries R.quartic p V x| ≤ C * G.chord u ^ 4 := by
  have hit (k : ℕ) : |(R.quartic k).placed p V x| ≤ (R.quartic k).budget σ * G.chord u ^ 4 := by
    rw [h.formula ht]
    refine (poly_bound (d:=G.chord u) _ ?_).trans
      (mul_le_mul_of_nonneg_right ((R.quartic k).lower_budget σ hR.width) (by positivity))
    intro i
    split
    · exact G.curvature_norm _
    · rw [norm_zero]; exact G.chord_nonneg _
  have B := hR.four.2.1.mul_right (G.chord u ^ 4)
  have H := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hit B
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (by simp_rw [Real.norm_eq_abs]; exact H)).trans ?_
  simp only [Real.norm_eq_abs]
  refine (H.tsum_le_tsum hit B).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hR.four.2.2 (by positivity)


private lemma cubic (h' : Uniform W q u⁻¹) (x : Site m) :
    PathData.atomSeries R.cubic p W x = - PathData.atomSeries R.cubic p V x := by
  have ht' : G.chord u⁻¹ ≤ p.threshold := by rwa [Gauge.chord_inv]
  rw [PathData.atomSeries,PathData.atomSeries,← tsum_neg]
  apply tsum_congr
  intro i
  rw [h'.formula ht', h.formula ht, Gauge.curvature_inv]
  let X (j : Fin 3) := if ((R.cubic i).leg j).plaq = q then G.curvature u else 0
  have eq (j : Fin 3) : (if ((R.cubic i).leg j).plaq = q then -G.curvature u else 0) = -X j := by
    unfold X
    split <;> simp
  simp only [eq,Atom.poly, PiLp.neg_apply,prod_neg,card_univ,Fintype.card_fin]
  norm_num [X,sum_neg_distrib]

private lemma deviation (hR : R.Bounds c σ C Λ) {β : ℝ} (hb : 0 ≤ β) :
    |R.principal c p β V - β*(volume m*(weight (G:=G) c u/2) +
      ∑ x, PathData.atomSeries R.cubic p V x)| ≤
        β * (volume m * (C * G.chord u ^ 4)) := by
  rw [PathData.principal,h.base ht hR,sum_add_distrib]
  simp only [h.loop ht hR,sum_const_zero,add_zero]
  rw [← mul_sub, ← add_assoc,add_sub_cancel_left,abs_mul,abs_of_nonneg hb]
  apply mul_le_mul_of_nonneg_left _ hb
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume] using
    (sum_le_sum (s:=univ) (fun x _ => h.fourth ht hR x))

theorem even (h' : Uniform W q u⁻¹) (hR : R.Bounds c σ C Λ) {β : ℝ} (hb : 0 ≤ β) :
    |R.principal c p β V + R.principal c p β W - β * volume m * weight (G:=G) c u| ≤
        2 * β * (volume m * (C * G.chord u ^ 4)) := by
  have e := h.deviation ht hR hb
  have ht' : G.chord u⁻¹ ≤ p.threshold := by rwa [Gauge.chord_inv]
  have e' := h'.deviation ht' hR hb
  simp only [weight_inv, h.cubic ht h', sum_neg_distrib,Gauge.chord_inv] at e'
  rw [abs_le] at e e' ⊢
  constructor <;> linarith

end Uniform

theorem even_channels (hu : u^m.val=1) (ht : G.chord u ≤ p.threshold)
    (hR : R.Bounds c σ C Λ) {β : ℝ} (hb : 0 ≤ β) :
    |R.inChannels c p β (field m u) + R.inChannels c p β (field m u⁻¹)
        - β * volume m * weight (G:=G) c u| ≤
        2 * β * (volume m * (C * G.chord u ^ 4)) := by
  let X s := R.principal c p β (pull s 0 (field m u))
  let Y s := R.principal c p β (pull s 0 (field m u⁻¹))
  let z := β * volume m * weight (G:=G) c u
  let D := 2 * β * (volume m * (C * G.chord u ^ 4))
  have hh (s : Signed) : |X s + Y s - z| ≤ D := by
    obtain ⟨q,v,hv,h,h'⟩ := channels hu s
    rcases hv with a|a <;> subst v
    · exact h.even ht h' hR hb
    · simpa only [weight_inv,Gauge.chord_inv] using
        h.even (show G.chord u⁻¹ ≤ p.threshold by rwa [Gauge.chord_inv]) h' hR hb
  have est := (abs_sum_le_sum_abs (fun s => X s + Y s - z) univ).trans
    (sum_le_sum (fun s _ => hh s))
  let r : ℝ := Fintype.card Signed
  have hr : 0 < r := by unfold r; positivity
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at est
  change |r⁻¹ * ∑ s, X s + r⁻¹ * ∑ s, Y s - z| ≤ D
  rw [← mul_le_mul_iff_right₀ hr, ← abs_of_pos hr, ← abs_mul,abs_of_pos hr,mul_sub,mul_add,
      mul_inv_cancel_left₀ hr.ne',mul_inv_cancel_left₀ hr.ne']
  exact est

#print axioms even_channels

end YM.HS.Flux
