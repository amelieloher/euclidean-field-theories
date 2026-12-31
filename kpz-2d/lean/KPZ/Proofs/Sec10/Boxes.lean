module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Boxes.Grid
import KPZ.Proofs.Sec10.Boxes.Tiles
import KPZ.Proofs.Sec10.Boxes.Weighted
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Lemma 10.2. The origin grid estimate is transported to translated boxes,
then summed with the polynomial endpoint weight. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

private theorem boxes_tile_bound {F : Plane × Plane → ℝ} {t m : ℝ} {n : ℕ}
    (ht : 0 < t) (u v : Plane) (w : Fin 2 ⊕ Fin 2 → ℝ)
    (hw : ∀ j, 1 ≤ w j ∧ w j ≤ (n : ℝ)-2)
    (hF : ConvexOn ℝ univ fun z => F z + Real.log (heatKernel t (z.2-z.1)) +
      (‖z.1‖^2 + ‖z.2‖^2)/2)
    {B : ℝ} (hB : 0 ≤ B)
    (hgrid : ∀ j : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      |F (Boxes.integerPoint n j.1 + u, Boxes.integerPoint n j.2 + v) - m| ≤ B) :
    |F ((Boxes.pointPair w).1 + u, (Boxes.pointPair w).2 + v) - m| ≤ 3*B+4 := by
  let c : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun j => u j) (fun j => v j)
  have hc : Boxes.pointPair c = (u, v) := rfl
  let g (z : Fin 2 ⊕ Fin 2 → ℝ) :=
    F ((Boxes.pointPair z).1 + u, (Boxes.pointPair z).2 + v) - m
  have hg : ConvexOn ℝ univ fun z => g z + Boxes.endpointQuadratic z := by
    have h := Boxes.convex_translate_coordinates (Boxes.convex_height_coordinates ht hF m) c
    have hp (z : Fin 2 ⊕ Fin 2 → ℝ) :
        Boxes.pointPair (z + c) = ((Boxes.pointPair z).1 + u, (Boxes.pointPair z).2 + v) := by
      rw [map_add, hc]
      rfl
    simpa only [g, hp] using h
  exact Boxes.lattice_bound hg w hw hB (fun k => hgrid (k ∘ Sum.inl, k ∘ Sum.inr))

private theorem boxes_weighted_dom {F : Plane × Plane → ℝ} {a r t m : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hr : 1 ≤ r) (ht : 0 < t) (hnr : r+3 ≤ n)
    (hF : ConvexOn ℝ univ fun z => F z + Real.log (heatKernel t (z.2-z.1)) +
      (‖z.1‖^2 + ‖z.2‖^2)/2)
    (M : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hgrid : ∀ i, ∀ j : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      |F (Boxes.integerPoint n j.1 + r • Boxes.tilePoint i.1,
        Boxes.integerPoint n j.2 + r • Boxes.tilePoint i.2) - m| ≤ M i)
    (x y : Plane) :
    ENNReal.ofReal (|F (r • x, r • y)-m| / (1+‖x‖+‖y‖)^a) ≤
      ⨆ i, ENNReal.ofReal (3^a * Boxes.boxWeight a i) * ENNReal.ofReal (3 * M i + 4) := by
  obtain ⟨i, w, hw, hx, hy, hweight⟩ := Boxes.tile_cover hr ha x y
  have hh := boxes_tile_bound ht (r • Boxes.tilePoint i.1) (r • Boxes.tilePoint i.2) w
    (fun j => ⟨(hw j).1, (hw j).2.trans (by linarith only [hnr])⟩) hF (hM i) (hgrid i)
  rw [hx, hy] at hh
  have hp : 0 ≤ 3*M i+4 := add_nonneg (mul_nonneg (by norm_num) (hM i)) (by norm_num)
  have he : |F (r • x, r • y)-m| / (1+‖x‖+‖y‖)^a ≤ (3*M i+4) * (3^a * Boxes.boxWeight a i) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hh hweight (by positivity) hp
  have h₁ := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul hp] at h₁
  exact h₁.trans ((mul_comm _ _).le.trans
    (le_iSup (fun i => ENNReal.ofReal (3^a * Boxes.boxWeight a i) * ENNReal.ofReal (3 * M i + 4)) i))

/-- Lemma 10.2, bounds on boxes on the torus. -/
public theorem periodicBoxBounds : PeriodicBoxBounds.Stmt := by
  intro η Cw hCw
  obtain ⟨K, hK, hgrid⟩ := Boxes.grid_norm η Cw hCw
  refine ⟨K, hK, ?_⟩
  intro α p hα hp
  let q := max p (8 / α)
  have hpq : p ≤ q := le_max_left ..
  have hq : 1 ≤ q := hp.trans hpq
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have haq : 1 < α*q/4 := by
    have h := mul_le_mul_of_nonneg_left (le_max_right p (8/α)) hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at h
    linarith only [h]
  obtain ⟨C, hC, hweighted⟩ := Boxes.weighted_norm hq₀ haq
  obtain ⟨E, hE, hgridq⟩ := hgrid q hq
  refine ⟨C*(3*E+4), by positivity, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw s t ht hperiod
  let A := twoEndedGrowthSize η d v P ξ t
  let r := growthRadius η d v P ξ t
  let m := velocity η d v P ξ * t
  let n := ⌈r⌉₊ + 3
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have ht₀ : 0 < t := by linarith
  have hr : 1 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul ht hA (by norm_num : (0 : ℝ) ≤ 1) ht₀.le
    nlinarith only [hh]
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnr : r+3 ≤ (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith only [Nat.le_ceil r]
  have hnr' : (n : ℝ) ≤ r+4 := by
    dsimp [n]
    push_cast
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hr)]
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hw.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ l from (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl))
  let F (z : Plane × Plane) (ω : Ωl) := twoEndedHeight η d v ξl s (s+t) z.1 z.2 ω
  let U (z : Plane × Plane) (ω : Ωl) :=
    ENNReal.ofReal (|F (r • z.1, r • z.2) ω - m| / (1+‖z.1‖+‖z.2‖)^α)
  let X (ω : Ωl) := ⨆ z : Plane × Plane, U z ω
  let M (i : (ℤ × ℤ) × (ℤ × ℤ)) (ω : Ωl) :=
    ⨆ j : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      |F (Boxes.integerPoint n j.1 + r • Boxes.tilePoint i.1,
        Boxes.integerPoint n j.2 + r • Boxes.tilePoint i.2) ω-m|
  let Y (i : (ℤ × ℤ) × (ℤ × ℤ)) (ω : Ωl) := ENNReal.ofReal (3 * M i ω + 4)
  have hfield := Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl
    Ωl Pl ξl hξl.toIsWhiteNoise s (s+t) (by linarith)
  have hXm : Measurable X := Boxes.measurable_sup_continuous
    (f := U)
    (fun z => ((continuous_abs.measurable.comp ((hfield.2.1 (r • z.1) (r • z.2)).sub_const m)).div_const _).ennreal_ofReal)
    (fun ω => by
      have hh := (hfield.2.2.2 ω).comp (show Continuous (fun z : Plane × Plane => (r • z.1, r • z.2)) by fun_prop)
      have hd' : Continuous (fun z : Plane × Plane => (1 + ‖z.1‖ + ‖z.2‖)^α) :=
        (show Continuous (fun z : Plane × Plane => (1 + ‖z.1‖ + ‖z.2‖)) by fun_prop).rpow_const
          (fun z => Or.inl (by positivity))
      exact ENNReal.continuous_ofReal.comp ((hh.sub continuous_const).abs.div hd' (fun z => by positivity)))
  have hYm (i) : Measurable (Y i) :=
    ((measurable_const.mul (Measurable.iSup fun j : (Fin 2 → Fin n) × (Fin 2 → Fin n) => continuous_abs.measurable.comp ((hfield.2.1
      (Boxes.integerPoint n j.1 + r • Boxes.tilePoint i.1)
      (Boxes.integerPoint n j.2 + r • Boxes.tilePoint i.2)).sub_const m))).add_const 4).ennreal_ofReal
  have hYn (i) : eLpNorm (Y i) (ENNReal.ofReal q) Pl ≤ ENNReal.ofReal ((3*E+4)*A) := by
    refine (Boxes.translated_grid_norm η hξl.toIsWhiteNoise hw.d_pos hw.v_pos.le hdl ht
      (r • Boxes.tilePoint i.1) (r • Boxes.tilePoint i.2) hn hq
      (show 0 ≤ E*A by positivity) (hgridq l hl hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw t ht hperiod n hn hnr')).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith only [hA]))
  have hN : Nonempty ((Fin 2 → Fin n) × (Fin 2 → Fin n)) :=
    ⟨(fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩), fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩⟩
  have hdom (ω : Ωl) : X ω ≤ ⨆ i, ENNReal.ofReal (3^α * Boxes.boxWeight α i) * Y i ω := by
    change (⨆ z : Plane × Plane, U z ω) ≤ _
    rw [iSup_prod (f := fun z => U z ω)]
    have hc : ConvexOn ℝ univ fun z => F z ω + Real.log (heatKernel t (z.2-z.1)) +
        (‖z.1‖^2+‖z.2‖^2)/2 := by
      have hh := hfield.2.2.1 ω
      simpa only [show s+t-s = t by ring] using hh
    let G (i : (ℤ × ℤ) × (ℤ × ℤ)) (j : (Fin 2 → Fin n) × (Fin 2 → Fin n)) :=
      |F (Boxes.integerPoint n j.1 + r • Boxes.tilePoint i.1,
        Boxes.integerPoint n j.2 + r • Boxes.tilePoint i.2) ω-m|
    have hg (i : (ℤ × ℤ) × (ℤ × ℤ)) (j : (Fin 2 → Fin n) × (Fin 2 → Fin n)) :
        G i j ≤ M i ω :=
      le_ciSup (f := G i) (Finite.bddAbove_range (G i)) j
    have hm (i : (ℤ × ℤ) × (ℤ × ℤ)) : 0 ≤ M i ω :=
      (show 0 ≤ G i hN.some from abs_nonneg _).trans (hg i hN.some)
    exact iSup_le fun x => iSup_le fun y =>
      boxes_weighted_dom (F := fun z => F z ω) (m := m) hα.le hr ht₀ hnr hc (fun i => M i ω) hm hg x y
  have hqn := hweighted Pl X Y ((3*E+4)*A) (by positivity) hXm hYm hYn hdom
  have hpn := (eLpNorm_le_eLpNorm_of_exponent_le (f := X) (μ := Pl) (ENNReal.ofReal_le_ofReal hpq)).trans hqn
  have hXeq (ω : Ωl) : X ω = ⨆ x : Plane, ⨆ y : Plane, U (x,y) ω := iSup_prod
  have hresult : MemLp X (ENNReal.ofReal p) Pl ∧
      eLpNorm X (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (C * (3*E+4) * A) := by
    rw [mul_assoc]
    exact ⟨hpn.trans_lt ENNReal.ofReal_lt_top, hpn⟩
  have heX : X = (fun ω => ⨆ x : Plane, ⨆ y : Plane, U (x,y) ω) := funext hXeq
  rw [heX] at hresult
  exact hresult

end KPZ
