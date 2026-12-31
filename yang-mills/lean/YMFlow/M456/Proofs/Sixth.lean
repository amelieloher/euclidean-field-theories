module

public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Main
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import YMFlow.M456.Proofs.Sixth.Claims
import YMFlow.M456.Proofs.Sixth.Moment
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09

/-!
# Proof of x.sixth (13:195-217)

`TreeClaims` is `Sixth/Claims.lean` (TreeGauge's loop form of `U^♮` and the steps of `rootSteps`). (e.sixth)
with a constant `C₀` is `Sixth/Moment.lean` (p.local with `q = 2`, Hinv). The link bounds (13:217): by the
product formula, `|V'V''| ≤ |V'| + |V''|` and `|V^{-1}| = |V|`, `|U^♮_e| ≤ Σ_s |U(p_s)|` with `n_e ≤ 3r` terms;
Minkowski gives `‖|U^♮_e|‖₆ ≤ 3rC₀α^{-1/2}`; `|Z_e| ≤ α^{1/2}|U^♮_e|`, `|Z_p| ≤ α^{1/2}|U(p)|`. `C = 3C₀ + 1`.
Measurability: `LoopTStmt` writes `U^♮_e` as a fixed signed product of links.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.Sixth

open YMFlow YMFlow.M456

variable {N : ℕ}

private theorem absSU_prod_le (hN : 0 < N) {α : Type} (a : α → SU N) :
    ∀ l : List (α × ℤ), (∀ s ∈ l, s.2 = 1 ∨ s.2 = -1) →
      absSU ((l.map fun s => a s.1 ^ s.2).prod) ≤ (l.map fun s => absSU (a s.1)).sum
  | [], _ => by simp [YMFlow.Lib.SUChart.absSU_one' hN]
  | s :: l, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 : absSU (a s.1 ^ s.2) = absSU (a s.1) := by
      rcases h s List.mem_cons_self with h' | h' <;> rw [h'] <;>
        simp [YMFlow.Lib.Resolvent.absSU_inv]
    refine (YMFlow.Lib.Resolvent.absSU_mul hN _ _).trans ?_
    rw [h1]
    exact add_le_add le_rfl (absSU_prod_le hN a l fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem list_minkowski {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : ι → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {B : ENNReal} (hB : ∀ i, eLpNorm (f i) 6 μ ≤ B) :
    ∀ l : List ι, AEStronglyMeasurable (fun x => (l.map fun i => f i x).sum) μ ∧
      eLpNorm (fun x => (l.map fun i => f i x).sum) 6 μ ≤ l.length * B
  | [] => by simp [aestronglyMeasurable_const]
  | i :: l => by
    obtain ⟨h1, h2⟩ := list_minkowski f hf hB l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨(hf i).add h1, ?_⟩
    refine (eLpNorm_add_le (hf i) h1 (by norm_num)).trans ?_
    calc eLpNorm (f i) 6 μ + eLpNorm (fun x => (l.map fun i => f i x).sum) 6 μ ≤ B + l.length * B :=
          add_le_add (hB i) h2
      _ = ((l.length + 1 : ℕ) : ENNReal) * B := by push_cast; ring

private theorem lp_scale {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {β a : ℝ}
    (hβ : 0 < β) (hg : AEStronglyMeasurable g μ) (h : ∀ x, ‖g x‖ ≤ Real.sqrt β * f x)
    (hf : LpLe μ 6 f (a * β ^ (-(1 / 2 : ℝ)))) : LpLe μ 6 g a := by
  refine ⟨hg, ?_⟩
  have e1 : (fun x => Real.sqrt β * f x) = (Real.sqrt β) • f := rfl
  calc eLpNorm g 6 μ ≤ eLpNorm (fun x => Real.sqrt β * f x) 6 μ := eLpNorm_mono_real h
    _ ≤ ‖Real.sqrt β‖ₑ * eLpNorm f 6 μ := by rw [e1]; exact eLpNorm_const_smul_le
    _ ≤ ENNReal.ofReal (Real.sqrt β) * ENNReal.ofReal (a * β ^ (-(1 / 2 : ℝ))) := by
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
        exact mul_le_mul_right hf.2 _
    _ = ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hβ]
        norm_num

private theorem lp_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {b b' : ℝ}
    (h : LpLe μ 6 f b) (hb : b ≤ b') : LpLe μ 6 f b' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hb)⟩

private theorem continuous_rf (hTG : TreeGauge.Stmt N) {L : ℕ+} {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {e : Link ℤ} (he : InBox r e) :
    Continuous fun U : Field (Torus L) (SU N) => rootedField z r U (linkAt z e) := by
  obtain ⟨l, hl⟩ := hTG.2.2.2.2 L z r hr hL (linkAt z e) (linkOfCube z he)
  have h : (fun U : Field (Torus L) (SU N) => rootedField z r U (linkAt z e)) =
      fun U => (l.map fun a => if a.2 then U a.1 else (U a.1)⁻¹).prod := funext hl.2.2
  rw [h]
  refine continuous_list_prod l fun a _ => ?_
  by_cases ha : a.2 = true
  · simp only [ha, if_true]
    exact continuous_apply _
  · simp only [ha, Bool.false_eq_true, if_false]
    exact (continuous_apply _).inv

private theorem continuous_rfp (hTG : TreeGauge.Stmt N) {L : ℕ+} {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) :
    Continuous fun U : Field (Torus L) (SU N) => hol (rootedField z r U) (plaqAt z q) := by
  have h : (fun U : Field (Torus L) (SU N) => hol (rootedField z r U) (plaqAt z q)) = fun U =>
      rootedField z r U (linkAt z (q.links 0)) * rootedField z r U (linkAt z (q.links 1)) *
        (rootedField z r U (linkAt z (q.links 2)))⁻¹ * (rootedField z r U (linkAt z (q.links 3)))⁻¹ :=
    funext fun U => by rw [hol_eq_links]; simp only [links_plaqAt]
  rw [h]
  have hc := fun k => continuous_rf hTG (z := z) hr hL (hq k)
  exact (((hc 0).mul (hc 1)).mul (hc 2).inv).mul (hc 3).inv

private theorem continuous_norm_skew {X : Type} [TopologicalSpace X] (c : ℝ) {v : X → SU N}
    (hv : Continuous v) : Continuous fun x => ‖c • skewPart (v x : Matrix (Fin N) (Fin N) ℂ)‖ := by
  have e : ∀ B : Lie N, ‖c • B‖ = |c| * Real.sqrt (-((B.mat * B.mat).trace).re / N) := fun B => by
    rw [norm_smul, Real.norm_eq_abs, ← YMFlow.Lib.SUChart.lie_norm_sq_F2_6, Real.sqrt_sq (norm_nonneg _)]
  simp only [e]
  have h1 : Continuous fun x => (v x : Matrix (Fin N) (Fin N) ℂ) := continuous_subtype_val.comp hv
  have hm : Continuous fun x => (skewPart (v x : Matrix (Fin N) (Fin N) ℂ)).mat := by
    change Continuous fun x => (2⁻¹ : ℂ) • ((v x : Matrix (Fin N) (Fin N) ℂ) - star (v x : Matrix (Fin N) (Fin N) ℂ)) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((v x : Matrix (Fin N) (Fin N) ℂ) -
        star (v x : Matrix (Fin N) (Fin N) ℂ)).trace)) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have h2 : Continuous fun x => (v x : Matrix (Fin N) (Fin N) ℂ) - star (v x : Matrix (Fin N) (Fin N) ℂ) :=
      h1.sub h1.star
    have h3 : Continuous fun x => (N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((v x : Matrix (Fin N) (Fin N) ℂ) -
        star (v x : Matrix (Fin N) (Fin N) ℂ)).trace) :=
      continuous_const.mul (continuous_const.mul h2.matrix_trace)
    exact ((continuous_const : Continuous fun _ : X => (2⁻¹ : ℂ)).smul h2).sub
      (h3.smul (continuous_const : Continuous fun _ : X => (1 : Matrix (Fin N) (Fin N) ℂ)))
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((Complex.continuous_re.comp (hm.matrix_mul hm).matrix_trace).neg.div_const _))

/-- The bounds at one level, from (e.sixth) with the constant `C₀`. -/
private theorem bounds_core (hTG : TreeGauge.Stmt N) (hN : 0 < N) {L : ℕ+}
    (μ : Measure (Field (Torus L) (SU N))) {β C0 : ℝ} (hβ : 0 < β) (hC0 : 0 ≤ C0)
    (hp : ∀ p : Plaq (Torus L), LpLe μ 6 (fun U => absSU (hol U p)) (C0 * β ^ (-(1 / 2 : ℝ)))) :
    (∀ p : Plaq (Torus L), LpLe μ 6 (fun U => absSU (hol U p)) ((3 * C0 + 1) * β ^ (-(1 / 2 : ℝ)))) ∧
    ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 4 * r < (L : ℕ) →
      (∀ e : Link ℤ, InBox r e →
        LpLe μ 6 (fun U => absSU (rootedField z r U (linkAt z e)))
            ((3 * C0 + 1) * r * β ^ (-(1 / 2 : ℝ))) ∧
          LpLe μ 6 (fun U => ‖rootedLink β z r U (linkAt z e)‖) ((3 * C0 + 1) * r)) ∧
      ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q →
        LpLe μ 6 (fun U => ‖rootedPlaq β z r U (plaqAt z q)‖) (3 * C0 + 1) := by
  have hb : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hp' : ∀ p : Plaq (Torus L),
      LpLe μ 6 (fun U => absSU (hol U p)) ((3 * C0 + 1) * β ^ (-(1 / 2 : ℝ))) := fun p =>
    lp_mono (hp p) (mul_le_mul_of_nonneg_right (by linarith) hb.le)
  have hTC := treeClaims hTG
  refine ⟨hp', fun z r hr hL => ⟨fun e he => ?_, fun q hq => ?_⟩⟩
  · obtain ⟨hlen, hsgn, hprod⟩ := (hTC.1 L z r hr hL).2.2.2.2 e he
    set l := rootDecomp z e.1 e.2
    have hcont : Continuous fun U : Field (Torus L) (SU N) => rootedField z r U (linkAt z e) :=
      continuous_rf hTG hr hL he
    have hpt : ∀ U : Field (Torus L) (SU N),
        ‖absSU (rootedField z r U (linkAt z e))‖ ≤ (l.map fun s => absSU (hol U s.1)).sum := by
      intro U
      rw [Real.norm_of_nonneg (show 0 ≤ absSU (rootedField z r U (linkAt z e)) from Real.sqrt_nonneg _),
        hprod U]
      refine (absSU_prod_le hN (fun p => hol (rootedField z r U) p) l
        fun s hs => (hsgn s hs).2).trans (le_of_eq ?_)
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      rw [rootedField, YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj]
    obtain ⟨-, hmk⟩ := list_minkowski (μ := μ) (fun (s : Plaq (Torus L) × ℤ) U => absSU (hol U s.1))
      (fun s => (YMFlow.Lib.Misc.continuous_absSU.comp (YMFlow.Lib.Misc.continuous_hol s.1)).aestronglyMeasurable)
      (fun s => (hp s.1).2) l
    have hlink : LpLe μ 6 (fun U => absSU (rootedField z r U (linkAt z e)))
        ((3 * C0 + 1) * r * β ^ (-(1 / 2 : ℝ))) := by
      refine ⟨(YMFlow.Lib.Misc.continuous_absSU.comp hcont).aestronglyMeasurable, ?_⟩
      refine (eLpNorm_mono_real hpt).trans (hmk.trans ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hl3 : (l.length : ℝ) ≤ 3 * r := by exact_mod_cast hlen
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have : (l.length : ℝ) * C0 ≤ (3 * C0 + 1) * r := by nlinarith
      nlinarith
    refine ⟨hlink, lp_scale hβ (continuous_norm_skew _ hcont).aestronglyMeasurable (fun U => ?_) hlink⟩
    rw [norm_norm]
    simp only [rootedLink]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_skewPart_le' _) (Real.sqrt_nonneg _)
  · refine lp_scale hβ (continuous_norm_skew _ (continuous_rfp hTG hr hL hq)).aestronglyMeasurable
      (fun U => ?_) (hp' (plaqAt z q))
    rw [norm_norm]
    exact (hTC.1 L z r hr hL).2.2.2.1 β hβ.le U q hq

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.TreePolyN.Stmt N) →
    (_root_.YMFlow.M2.LocalExp.Stmt N ε K) → (_root_.YMFlow.TreeGauge.Stmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Hinv.Stmt N ε K) → _root_.YMFlow.M456.Sixth.Stmt N ε K := by
  intro N ε K _ hLE hTG _ hH
  have hN : 0 < N := by have := K.two_le_N; omega
  refine ⟨treeClaims hTG, fun θ hθ Cx hCx => ?_⟩
  obtain ⟨C0, hC0, hP⟩ := plaq_bound hLE hH hθ hCx
  refine ⟨3 * C0 + 1, by positivity, fun βss δ j βbar hex β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, hp⟩ := hP βss δ j βbar hex β hβ M hM Fl hFl m hmM
  have hpos : 0 < Fl.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm]
  exact ⟨hm, bounds_core hTG hN (Fl.law m hm) hpos hC0 hp⟩

end YMFlow.M456.Proofs.Sixth
