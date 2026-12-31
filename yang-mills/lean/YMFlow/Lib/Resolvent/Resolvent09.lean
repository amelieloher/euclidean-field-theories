module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.Independence.Integration
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Large
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Taylor.Taylor32
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Resolvent.Resolvent09

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Cubes.Indep`
- `YMFlow.M1.Proofs.Cubes.Links`
- `YMFlow.M2.Proofs.PertConv.Kern`
- `YMFlow.M2.Proofs.KmAll.Inv`
- `YMFlow.M1.Proofs.DerivNorm.Shift`
- `YMFlow.M1.Proofs.DerivNorm.Row`
- `YMFlow.M1.Proofs.DerivNorm.Part1`
- `YMFlow.M1.Proofs.Normal.Assemble`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}

/-- `Θ.pull` preserves the product Haar measure (`Θ.perm = 1`). -/
theorem map_pull (hinv : (haarSU N).map (·⁻¹) = haarSU N) {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) :
    (haarField (N := N) L).map (fun U => Θ.pull U) = haarField L := by
  classical
  set s : Link (Torus L) → SU N → SU N := fun f v => if (Θ.applyLink f).2 then v else v⁻¹ with hs
  have e : (fun U : Field (Torus L) (SU N) => Θ.pull U) =
      (fun u : Field (Torus L) (SU N) => fun f => s f (u f)) ∘
        (fun U : Field (Torus L) (SU N) => U ∘ symLink Θ) := by
    funext U f
    simp only [Function.comp, pull_symLink, hs]
  have hm1 : Measurable fun U : Field (Torus L) (SU N) => U ∘ symLink Θ :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hsm : ∀ f, Measurable (s f) := fun f => by
    simp only [hs]
    split_ifs
    · exact measurable_id
    · exact measurable_inv_SU
  have hm2 : Measurable fun u : Field (Torus L) (SU N) => fun f => s f (u f) :=
    measurable_pi_lambda _ fun f => (hsm f).comp (measurable_pi_apply f)
  rw [e, ← Measure.map_map hm2 hm1]
  unfold haarField
  rw [YMFlow.Lib.Misc.pi_map_comp_injective (haarSU N) (symLink Θ) (symLink_injective hΘ)]
  refine YMFlow.Lib.Misc.pi_map_coord (haarSU N) hsm fun f => ?_
  simp only [hs]
  split_ifs
  · exact Measure.map_id
  · exact hinv

theorem lintegral_pull (hinv : (haarSU N).map (·⁻¹) = haarSU N) {Θ : Sym (Torus L)}
    (hΘ : Θ.perm = 1) {G : Field (Torus L) (SU N) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ U, G (Θ.pull U) ∂haarField L = ∫⁻ V, G V ∂haarField L := by
  conv_rhs => rw [← map_pull hinv hΘ]
  rw [lintegral_map hG (YMFlow.Lib.Misc.measurable_pull Θ)]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {N : ℕ} {L : ℕ+}

theorem symLink_ends {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) (f : Link (Torus L)) :
    ((symLink Θ f).1 = Θ.apply f.1 ∧ (symLink Θ f).tgt = Θ.apply f.tgt) ∨
      ((symLink Θ f).1 = Θ.apply f.tgt ∧ (symLink Θ f).tgt = Θ.apply f.1) := by
  obtain ⟨x, α⟩ := f
  cases hf : Θ.flip α
  · left
    have e : symLink Θ (x, α) = (Θ.apply x, α) := by simp [symLink, Sym.applyLink, hΘ, hf]
    rw [e]
    exact ⟨rfl, (YMFlow.Lib.Taylor.apply_add_unit_false hΘ x hf).symm⟩
  · right
    have e : symLink Θ (x, α) = (Θ.apply x - unit α, α) := by simp [symLink, Sym.applyLink, hΘ, hf]
    rw [e]
    refine ⟨(YMFlow.Lib.Taylor.apply_add_unit_true hΘ x hf).symm, ?_⟩
    show Θ.apply x - unit α + unit α = Θ.apply x
    abel

/-- `Θ_k` maps the links internal to `Y₀` onto the links internal to the cube `k`. -/
theorem internalY0_iff {R : ℕ} (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (f : Link (Torus L)) :
    InternalY0 R f ↔ InternalK R k (symLink (cubeSym R k) f) := by
  unfold InternalY0 InternalK
  rw [inY0_iff R hR k, inY0_iff R hR k]
  rcases symLink_ends (cubeSym_perm R k) f with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, and_comm]

/-- `V̄` of `U^{Θ_k}` is `(U_{[k]})^{Θ_k}`. -/
theorem restrictY0_pull {R : ℕ} (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (U : Field (Torus L) (SU N)) :
    restrictY0 R ((cubeSym R k).pull U) = (cubeSym R k).pull (restrictK R k U) := by
  funext f
  have hi := internalY0_iff hR k f
  unfold restrictY0 restrictK
  simp only [pull_symLink]
  by_cases h : InternalK R k (symLink (cubeSym R k) f)
  · rw [if_pos (hi.2 h)]; simp [h]
  · rw [if_neg (fun h' => h (hi.1 h'))]; simp [h]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
open YMFlow

/-- **Rows and columns from the decay** `|J(e,f)| ≤ Ce^{-c|e - bf|}`. -/
theorem rowB_colB_of_decay {J : Kern} {b : ℕ} (hb : 1 ≤ b) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hJ : ∀ e f, |J e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ)))) :
    YMFlow.Lib.Torus.RowB J (C * Treal c) ∧ YMFlow.Lib.Torus.ColB J (C * Treal c) := by
  have hT := four_T_ne_top hc
  constructor
  · intro e
    obtain ⟨hs, hle⟩ := real_sum_le (fun f : Link ℤ => Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))))
      (fun _ => (Real.exp_pos _).le) hT (YMFlow.Lib.Series.tsum_coarse_le_Scaling hb c e.1)
    have hle' : ∑' f : Link ℤ, Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) ≤ Treal c := hle
    have hs2 : Summable fun f : Link ℤ => C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) :=
      hs.mul_left C
    have hs1 : Summable fun f => |J e f| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun f => hJ e f) hs2
    refine ⟨hs1, ?_⟩
    have h1 : ∑' f, |J e f| ≤ ∑' f : Link ℤ, C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) :=
      hs1.tsum_le_tsum (fun f => hJ e f) hs2
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hle' hC)
  · intro f
    have hcol : ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ)))) ≤
        4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(c * (pdist x 0 : ℝ)))) := by
      rw [YMFlow.Lib.Series.tsum_link_eq (fun x => ENNReal.ofReal (Real.exp (-(c * (pdist x (coarseZ b f.1) : ℝ)))))]
      refine le_of_eq ?_
      congr 1
      rw [← (Equiv.addRight (coarseZ b f.1)).tsum_eq]
      refine tsum_congr fun x => ?_
      rw [Equiv.coe_addRight, ← YMFlow.Lib.LatticeSym.pdist_sub_zero (x + coarseZ b f.1), add_sub_cancel_right]
    obtain ⟨hs, hle⟩ := real_sum_le (fun e : Link ℤ => Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))))
      (fun _ => (Real.exp_pos _).le) hT hcol
    have hle' : ∑' e : Link ℤ, Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) ≤ Treal c := hle
    have hs2 : Summable fun e : Link ℤ => C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) :=
      hs.mul_left C
    have hs1 : Summable fun e => |J e f| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => hJ e f) hs2
    refine ⟨hs1, ?_⟩
    have h1 : ∑' e, |J e f| ≤ ∑' e : Link ℤ, C * Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) :=
      hs1.tsum_le_tsum (fun e => hJ e f) hs2
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hle' hC)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow MeasureTheory Complex

/-- `(2π)⁴ Y((0,i),(x,i')) = ∫ Ŷ(k)_{ii'} e^{-ik·x} dk`. -/
theorem inversion_box {Y : Kern} (i i' : Dir) (hrow : Summable fun z : Pt ℤ => |Y (0, i) (z, i')|)
    (x : Pt ℤ) :
    ∫ k in kbox, Y.symbolK k i i' * ewave k (-x) =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * (Y (0, i) (x, i') : ℂ) := by
  set F : Pt ℤ → (Dir → ℝ) → ℂ := fun z k => (Y (0, i) (z, i') : ℂ) * ewave k (z + -x)
  have hF : ∀ k, Y.symbolK k i i' * ewave k (-x) = ∑' z, F z k := fun k => by
    rw [YMFlow.Lib.Torus.symbolK_apply, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    simp only [F, ewave_add]
    ring
  simp_rw [hF]
  have hint : ∀ z, Integrable (F z) (volume.restrict kbox) := fun z =>
    integrableOn_kbox_of_continuous (continuous_const.mul (continuous_ewave _))
  have hnorm : ∀ z, ∫ k in kbox, ‖F z k‖ = |Y (0, i) (z, i')| * volume.real kbox := fun z => by
    simp only [F, norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← integral_tsum_of_summable_integral_norm hint (by simp_rw [hnorm]; exact hrow.mul_right _)]
  simp only [F, integral_const_mul, YMFlow.Lib.SUChart.integral_wave_box]
  rw [tsum_eq_single x]
  · simp; ring
  · intro z hz
    have : z + -x ≠ 0 := fun h => hz (by rw [← sub_eq_add_neg, sub_eq_zero] at h; exact h)
    simp [this]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
variable {N : ℕ}

/-- `‖D^j(f ∘ θ_x)(U)‖ ≤ ‖f‖_{C^j}`, in `ℝ≥0∞`. -/
theorem nnnorm_derivX_shift_le (f : Field ℤ (SU N) → ℝ) (x : Pt ℤ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) {i j : ℕ} (hij : i ≤ j) :
    (‖derivX (fun V => f (translate x V)) (shiftLinks x X) U i‖₊ : ℝ≥0∞) ≤ cNorm f X j := by
  have h : ‖derivX (fun V => f (translate x V)) (shiftLinks x X) U i‖₊ =
      ‖derivX f X (translate x U) i‖₊ := by
    rw [← NNReal.coe_inj]
    exact YMFlow.Lib.Torus.norm_derivX_shift f x X U i
  rw [h]
  exact nnnorm_derivX_le_cNorm f X _ hij

theorem fterm_le (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ)
    (t : Pt ℤ × Finset (Link ℤ)) (es : Fin l → Link ℤ) :
    fterm a l t es ≤ cNorm (a t.2) t.2 l := by
  unfold fterm
  refine le_trans ?_ (nnnorm_derivX_shift_le (a t.2) t.1 t.2 1 le_rfl)
  have h := YMFlow.Lib.Torus.norm_derivForm_le (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es
  exact_mod_cast h

/-- The coefficient sum in one row, for a single term `(x, X)`. -/
theorem inner_le (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {ν' : ℝ} (hν' : 0 ≤ ν') (l : ℕ) (e : Link ℤ)
    (i : Fin l) (t : Pt ℤ × Finset (Link ℤ)) :
    ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν' * tupleDiam es.1)) * fterm a l t es.1 ≤
      if t.1 ∈ t.2.image (fun y => e.1 - y.1) then
        (t.2.card : ℝ≥0∞) ^ l * (ENNReal.ofReal (Real.exp (ν' * dOrigin t.2)) *
          cNorm (a t.2) t.2 l) else 0 := by
  classical
  obtain ⟨x, X⟩ := t
  set S : Finset (Fin l → Link ℤ) := Fintype.piFinset (fun _ => shiftLinks x X) with hS
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ν' * dOrigin X)) * cNorm (a X) X l with hc
  have hpt : ∀ es : Fin l → Link ℤ, es i = e →
      ENNReal.ofReal (Real.exp (ν' * tupleDiam es)) * fterm a l (x, X) es ≤
        if es ∈ S then c else 0 := by
    intro es hes
    split_ifs with hmem
    · have hall : ∀ j, es j ∈ shiftLinks x X := fun j => Fintype.mem_piFinset.1 hmem j
      rw [hc]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        (fterm_le a l (x, X) es)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast tupleDiam_le x X es hall) hν'
    · have : ¬ ∀ j, es j ∈ shiftLinks x X := fun h => hmem (Fintype.mem_piFinset.2 h)
      rw [fterm_eq_zero a l (x, X) es this, mul_zero]
  have h1 : ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν' * tupleDiam es.1)) * fterm a l (x, X) es.1 ≤
      ∑' es : Fin l → Link ℤ, if es ∈ S then c else 0 := by
    calc _ ≤ ∑' es : {es : Fin l → Link ℤ // es i = e}, (if es.1 ∈ S then c else 0) :=
          ENNReal.tsum_le_tsum fun es => hpt es.1 es.2
      _ ≤ _ := by
          have := tsum_subtype ({es : Fin l → Link ℤ | es i = e}) (fun es => if es ∈ S then c else 0)
          refine le_trans (le_of_eq this) (ENNReal.tsum_le_tsum fun es => ?_)
          exact Set.indicator_le_self' (fun _ _ => zero_le) es
  have h2 : ∑' es : Fin l → Link ℤ, (if es ∈ S then c else 0) = (S.card : ℝ≥0∞) * c := by
    rw [tsum_eq_sum (s := S)]
    · simp
    · intro es hes
      simp [hes]
  have hSc : (S.card : ℝ≥0∞) ≤ (X.card : ℝ≥0∞) ^ l := by
    rw [hS, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : (shiftLinks x X).card ≤ X.card := Finset.card_image_le
    exact_mod_cast Nat.pow_le_pow_left this l
  split_ifs with hx
  · refine h1.trans ?_
    rw [h2]
    exact mul_le_mul_left hSc _
  · refine le_of_eq_of_le ?_ (zero_le (a := (0 : ℝ≥0∞)))
    rw [ENNReal.tsum_eq_zero]
    rintro ⟨es, hes⟩
    by_cases hall : ∀ j, es j ∈ shiftLinks x X
    · exfalso
      have := hall i
      rw [hes] at this
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 this
      apply hx
      refine Finset.mem_image.2 ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hy'
      simp only at this
      rw [← this]
      simp
    · simp [fterm_eq_zero a l (x, X) es hall]

/-- The weighted row sum of the norms of the terms. -/
theorem rowSum_le {ν : ℝ} (hν : 0 < ν) (l : ℕ) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (e : Link ℤ) (i : Fin l) :
    ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν / 2 * tupleDiam es.1)) * ∑' t, fterm a l t es.1 ≤
      ENNReal.ofReal (const ν l) * _root_.YMFlow.DerivNorm.weight a ν l := by
  classical
  have hν' : 0 ≤ ν / 2 := (half_pos hν).le
  unfold _root_.YMFlow.DerivNorm.weight
  calc _ = ∑' es : {es : Fin l → Link ℤ // es i = e}, ∑' t,
          ENNReal.ofReal (Real.exp (ν / 2 * tupleDiam es.1)) * fterm a l t es.1 := by
        congr 1
        funext es
        rw [ENNReal.tsum_mul_left]
    _ = ∑' t, ∑' es : {es : Fin l → Link ℤ // es i = e},
          ENNReal.ofReal (Real.exp (ν / 2 * tupleDiam es.1)) * fterm a l t es.1 :=
        ENNReal.tsum_comm
    _ ≤ ∑' t : Pt ℤ × Finset (Link ℤ), (if t.1 ∈ t.2.image (fun y => e.1 - y.1) then
          (t.2.card : ℝ≥0∞) ^ l * (ENNReal.ofReal (Real.exp (ν / 2 * dOrigin t.2)) *
          cNorm (a t.2) t.2 l) else 0) :=
        ENNReal.tsum_le_tsum fun t => inner_le a hν' l e i t
    _ = ∑' X : Finset (Link ℤ), ∑' x : Pt ℤ, (if x ∈ X.image (fun y => e.1 - y.1) then
          (X.card : ℝ≥0∞) ^ l * (ENNReal.ofReal (Real.exp (ν / 2 * dOrigin X)) *
          cNorm (a X) X l) else 0) := by
        rw [ENNReal.tsum_prod (f := fun x X => if x ∈ X.image (fun y => e.1 - y.1) then
          (X.card : ℝ≥0∞) ^ l * (ENNReal.ofReal (Real.exp (ν / 2 * dOrigin X)) *
          cNorm (a X) X l) else 0)]
        exact ENNReal.tsum_comm
    _ ≤ ∑' X : Finset (Link ℤ), (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) ^ l *
          (ENNReal.ofReal (Real.exp (ν / 2 * dOrigin X)) * cNorm (a X) X l)) := by
        refine ENNReal.tsum_le_tsum fun X => ?_
        rw [tsum_eq_sum (s := X.image (fun y => e.1 - y.1))]
        · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_left (by exact_mod_cast Finset.card_image_le) _
        · intro x hx
          simp [hx]
    _ ≤ ∑' X : Finset (Link ℤ), ENNReal.ofReal (const ν l) *
          (ENNReal.ofReal (Real.exp (ν * dOrigin X)) * cNorm (a X) X l) :=
        ENNReal.tsum_le_tsum fun X => pointwise_le hν l X _
    _ = _ := ENNReal.tsum_mul_left

theorem tsum_fterm_le {ν : ℝ} (hν : 0 < ν) {l : ℕ} (hl : 1 ≤ l)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (es : Fin l → Link ℤ) :
    ∑' t, fterm a l t es ≤ ENNReal.ofReal (const ν l) * _root_.YMFlow.DerivNorm.weight a ν l := by
  have h := rowSum_le hν l a (es ⟨0, hl⟩) ⟨0, hl⟩
  refine le_trans ?_ h
  refine le_trans ?_ (ENNReal.le_tsum (⟨es, rfl⟩ : {es' : Fin l → Link ℤ // es' ⟨0, hl⟩ = es ⟨0, hl⟩}))
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν / 2 * tupleDiam es)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    exact mul_nonneg (half_pos hν).le (Nat.cast_nonneg _)
  calc _ = 1 * ∑' t, fterm a l t es := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left this _

theorem part1 {l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : 0 < ν)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hw : _root_.YMFlow.DerivNorm.weight a ν l ≠ ⊤) :
    (∀ es, CoverFormSummable a l es) ∧
      (coverForm a l hl).wnorm (ν / 2) ≤
        ENNReal.ofReal (const ν l) * _root_.YMFlow.DerivNorm.weight a ν l := by
  have hW : ENNReal.ofReal (const ν l) * _root_.YMFlow.DerivNorm.weight a ν l ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw
  have hsum : ∀ es : Fin l → Link ℤ, Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖ := fun es =>
    summable_of_ne_top a es (ne_top_of_le_ne_top hW (tsum_fterm_le hν hl a es))
  refine ⟨hsum, ?_⟩
  unfold Form.wnorm
  refine iSup_le fun e => iSup_le fun i => ?_
  refine le_trans ?_ (rowSum_le hν l a e i)
  refine ENNReal.tsum_le_tsum fun es => ?_
  exact mul_le_mul_right (nnnorm_coverForm_le hl a es.1 (hsum es.1)) _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow MeasureTheory Complex

/-- **The coefficients are bounded by the symbol**: for a translation invariant kernel with summable
rows, `|Y(e,e')| ≤ M` when `|Ŷ(k)_{ii'}| ≤ M` on the box. -/
theorem kern_le_of_symbol {Y : Kern} (hT : Y.TransInv)
    (hrow : ∀ i i', Summable fun z : Pt ℤ => |Y (0, i) (z, i')|) {M : ℝ}
    (hM : ∀ k ∈ kbox, ∀ i i', ‖Y.symbolK k i i'‖ ≤ M) (e e' : Link ℤ) : |Y e e'| ≤ M := by
  have hY : Y e e' = Y (0, e.2) (e'.1 - e.1, e'.2) := by
    have := hT (-e.1) e e'
    simp only [add_neg_cancel] at this
    rw [← this, ← sub_eq_add_neg]
  have h1 := inversion_box (Y := Y) e.2 e'.2 (hrow e.2 e'.2) (e'.1 - e.1)
  have h2 : ‖∫ k in kbox, Y.symbolK k e.2 e'.2 * ewave k (-(e'.1 - e.1))‖ ≤
      M * volume.real kbox := by
    refine norm_setIntegral_le_of_norm_le_const YMFlow.Lib.Taylor.volume_kbox_lt_top fun k hk => ?_
    rw [norm_mul, norm_ewave, mul_one]
    exact hM k hk _ _
  rw [h1, norm_mul, Complex.norm_real, Complex.norm_real, YMFlow.Lib.Torus.volume_real_kbox] at h2
  have hp : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  rw [Real.norm_of_nonneg hp.le, Real.norm_eq_abs, mul_comm] at h2
  rw [hY]
  exact le_of_mul_le_mul_right h2 hp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem kernel_transInv (W : LocalTerms N c Cj) : W.kernel.TransInv := by
  intro v e e'
  have h : ∀ X' Y' : Lie N, W.hessian (e.1 + v, e.2) (e'.1 + v, e'.2) X' Y' = W.hessian e e' X' Y' := by
    intro X' Y'
    rw [YMFlow.Lib.Taylor.hessian_eq_coverForm, YMFlow.Lib.Taylor.hessian_eq_coverForm]
    have := YMFlow.Lib.OneStep.coverForm_transInv W.a W.dep 2 one_le_two v ![e, e']
    have hes : (![(e.1 + v, e.2), (e'.1 + v, e'.2)] : Fin 2 → Link ℤ) =
        fun i => (((![e, e'] : Fin 2 → Link ℤ) i).1 + v, ((![e, e'] : Fin 2 → Link ℤ) i).2) := by
      funext i; fin_cases i <;> rfl
    rw [hes]
    exact congrArg (fun F => F ![X', Y']) this
  unfold LocalTerms.kernel scalarPart
  simp only [h]

end YMFlow.Lib.Resolvent
