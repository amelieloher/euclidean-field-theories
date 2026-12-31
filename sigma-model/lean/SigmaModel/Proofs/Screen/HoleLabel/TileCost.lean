module

public import SigmaModel.Proofs.Screen.HoleLabel.Rotation
public import SigmaModel.Proofs.Screen.HoleLabel.Trace
public import SigmaModel.Proofs.Screen.HoleLabel.Geometry
public import SigmaModel.Statements.FormCalc.Subdivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdivision for ScreenHoleLabelEnergy

L5871–L5874. Each tile contributes its area times a trace cost, evaluated at
the comparison radius allowed by the scale data.
-/

public section

open MeasureTheory
open scoped ENNReal ENat

namespace SigmaModel.ScreenHoleLabelEnergy

open Bg FormCalc

variable {n t w : ℕ}

private theorem box_rotation {Q : Finset (Site t w)} (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    boxArr Q (rotArr f fun _ => A) η = rotArr (fun x : Q => f x) fun _ => A := by
  funext q I
  simp [boxArr, rotArr, oneArr, glue, (I 0).1.property]

private theorem rotCost_nonneg (hBoxCost : BoxCost.Stmt) (hn : 0 < n) {β ell : ℝ}
    (hβ : 0 < β) (hell : 0 < ell) (Q : Finset (Site t w)) (hQ : Q.Nonempty)
    (η : Config (Site t w) n) (a : Fin n × Fin n) :
    0 ≤ rotCost (condLaw β Q η) (β / ell ^ 2) (planeGen a.1 a.2) := by
  have he := (hBoxCost n t w hn β ell hβ hell Q hQ η _ (plane_skew a)).2.1
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
  exact nonneg_of_mul_nonneg_right (he ▸ sq_nonneg _) hq

private theorem trace_dominates (hBoxCost : BoxCost.Stmt) (hn : 3 ≤ n) {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (b : Site t w) {m : ℕ} (hm : 0 < m)
    (η : Config (Site t w) n) (a : Fin n × Fin n) (ha : a ∈ planes n) :
    rotCost (condLaw β (square b m) η) (β / d ^ 2) (planeGen a.1 a.2) ≤
      ((n : ℝ) - 1) * traceRatio β d b m η := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : ((n : ℝ) - 1) * traceRatio β d b m η =
      traceCost (condLaw β (square b m) η) (β / d ^ 2) := by
    rw [traceRatio]
    field_simp
  rw [he]
  exact Finset.single_le_sum (fun k _ =>
    rotCost_nonneg hBoxCost (by omega) hβ hd _ ⟨b, square_anchor b hm⟩ η k) ha

private theorem cell_scaled (hScale : SpeedScale.Stmt) (hBoxCost : BoxCost.Stmt)
    (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (b : Site t w) (ell : ℕ) (hell : 0 < ell) {d : ℝ} (hd : 0 < d) (hde : d ≤ ell)
    (s f : Site t w → ℝ) (hs : ∀ x ∈ square b ell, (ell : ℝ) ≤ s x)
    (hf : ∀ x ∈ square b ell, f x = √β / s x)
    (η : Config (Site t w) n) (a : Fin n × Fin n) (ha : a ∈ planes n) :
    (ell : ℝ) ^ 2 * minCost (fun x : square b ell => s x / √β)
      (boxCls β (square b ell) (rotArr f fun _ => planeGen a.1 a.2) η) ≤
      ((n : ℝ) - 1) * (square b ell).card * (β * traceRatio β d b ell η) := by
  let Q := square b ell
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := cond_probability (by omega) β Q η
  let A := planeGen a.1 a.2
  let sp := fun x : Q => s x / √β
  have hβ' : 0 < √β := Real.sqrt_pos.2 hβ
  have he' : (0 : ℝ) < ell := by exact_mod_cast hell
  have hsp (x : Q) : (ell : ℝ) / √β ≤ sp x :=
    div_le_div_of_nonneg_right (hs x x.property) hβ'.le
  have hV : boxCls β Q (rotArr f fun _ => A) η =
      cls ν (rotArr (fun x : Q => (sp x)⁻¹ * 1) fun _ => A) := by
    unfold boxCls
    rw [box_rotation]
    congr 2
    funext x
    rw [hf x x.property, mul_one, inv_div]
  have hS := hScale ℝ Q n ν sp ((ell : ℝ) / √β) (by positivity) hsp
    _ _ (rotation_multiplier ν A (plane_skew a) (fun _ => 1) (fun x => (sp x)⁻¹))
  rw [← hV, div_pow, Real.sq_sqrt hβ.le] at hS
  have hc := (hBoxCost n t w (by omega) β ell hβ he' Q ⟨b, square_anchor b hell⟩
    η A (plane_skew a)).2.1
  change (Q.card : ℝ) * rotCost ν _ A = minCost (fun _ => (ell : ℝ) / √β)
    (cls ν (boxArr Q (rotArr (fun _ => 1) fun _ => A) η)) at hc
  rw [box_rotation] at hc
  rw [← hc] at hS
  have ht : traceRatio β ell b ell η ≤ traceRatio β d b ell η :=
    (hTrace n t w (by omega) β hβ b ell hell).2 d ell hd hde η
  have hdom := trace_dominates (n := n) hBoxCost hn hβ he' b hell η a ha
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₂ := hdom.trans (mul_le_mul_of_nonneg_left ht hn1)
  calc
    _ ≤ β * ((Q.card : ℝ) * rotCost ν (β / (ell : ℝ) ^ 2) A) := by
      rw [mul_comm β, ← div_le_iff₀ hβ]
      simpa only [div_mul_eq_mul_div] using hS
    _ ≤ β * ((Q.card : ℝ) * (((n : ℝ) - 1) * traceRatio β d b ell η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) hβ.le
    _ = _ := by ring

private theorem integrated_cell_scaled (hScale : SpeedScale.Stmt) (hBoxCost : BoxCost.Stmt)
    (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n) {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (ell : ℕ) (hell : 0 < ell) (hde : d ≤ ell) (a : Site t w)
    (s amp : Site t w → ℝ) (hs : ∀ x ∈ square a ell, (ell : ℝ) ≤ s x)
    (hamp : ∀ x ∈ square a ell, amp x = √β / s x)
    (X : Finset (Site t w)) (η : Config (Site t w) n) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (ν : Measure (Config X n)) [IsFiniteMeasure ν]
    (H : Config X n → ℝ)
    (hH : H = fun q => minCost (fun x : square a ell => s x / √β)
      (boxCls β (square a ell) (rotArr amp fun _ => planeGen A.1 A.2) (glue X q η)))
    (hint : Integrable H ν) :
    (ell : ℝ) ^ 2 * (∫ q, H q ∂ν) ≤ ((n : ℝ) - 1) * (square a ell).card *
      ∫ q, β * traceRatio β d a ell (glue X q η) ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hint.const_mul _)
  · obtain ⟨hm, hb, _⟩ := (hTrace n t w (by omega) β hβ a ell hell).1 d hd
    have hb' (q : Config X n) : 0 ≤ β * traceRatio β d a ell (glue X q η) ∧
        β * traceRatio β d a ell (glue X q η) ≤ β :=
      ⟨mul_nonneg hβ.le (hb _).1, mul_le_of_le_one_right hβ.le (hb _).2⟩
    exact (Integrable.of_bound (measurable_const.mul
      (hm.comp (continuous_glue X η).measurable)).aestronglyMeasurable β
      (.of_forall fun q => by
        change ‖β * traceRatio β d a ell (glue X q η)‖ ≤ β
        rw [Real.norm_eq_abs, abs_of_nonneg (hb' q).1]
        exact (hb' q).2)).const_mul _
  · intro q
    rw [hH]
    exact cell_scaled hScale hBoxCost hTrace hn hβ a ell hell hd hde s amp hs hamp
      (glue X q η) A hA

private theorem scaled_sum {Y : Type} (Q : Finset Y) {v m : ℝ}
    (F : Q → ℝ) (G : Y → ℝ) (hv : v ≤ ∑ a : Q, F a)
    (h : ∀ a : Q, m ^ 2 * F a ≤ G a.val) :
    m ^ 2 * v ≤ ∑ a ∈ Q, G a := by
  have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg m)
  rw [Finset.mul_sum] at hv'
  exact hv'.trans ((Finset.sum_le_sum (fun a _ => h a)).trans_eq (Finset.sum_attach Q G))

/-- A pointwise subdivision estimate for any collection of tiles on which the speed is large. -/
private theorem subdivision_at_speed (hSub : CostSubWeighted.Stmt) (hn : 3 ≤ n)
    (β : ℝ) (ell : ℕ)
    (X P Q : Finset (Site t w)) (hQ : Tiles (Q.biUnion fun a => square a ell) ell Q)
    (hQX : ∀ a ∈ Q, square a ell ⊆ X ∧ Disjoint (square a ell) P)
    (s : Site t w → ℝ) (η : Config (Site t w) n) (A : Fin n × Fin n)
    (W : Config (Site t w) n → ℝ) (M : ℝ) (hW : ∀ q, W q ≤ M)
    (f : (X → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hfP : ∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v)
    (hfW : ∀ q : Config X n, W (glue X q η) = Real.exp (-f (ambient q))) :
    let ν := screenWeightedLaw β X η W
    let D := Finset.univ.filter fun x : X => x.val ∈ Q.biUnion fun a => square a ell
    let V := screenRotation ν β (fun x => s x) D (planeGen A.1 A.2)
    let amp (x : Site t w) := if x ∈ Q.biUnion (fun a => square a ell) then √β / s x else 0
    let U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ := rotArr amp fun _ => planeGen A.1 A.2
    let H := fun (a : Q) (q : Config X n) =>
      minCost (fun x : square a.val ell => s x / √β)
        (boxCls β (square a.val ell) U (glue X q η))
    (∀ a, Integrable (H a) ν) ∧ minCost (fun x : X => s x / √β) V ≤
      ∑ a : Q, ∫ q, H a q ∂ν := by
  classical
  intro ν D V amp U H
  let R := planeGen A.1 A.2
  let : IsFiniteMeasure ν := weighted_finite (by omega) X η W hW
  have hbox : boxArr X U η = rotArr (fun x : X => amp x) fun _ => R := box_rotation η R amp
  have hV : cls ν (boxArr X U η) = V := by
    rw [hbox]
    unfold V screenRotation
    congr 2
    funext x
    simp [amp, D]
  have hν : ν =
      (condLaw β X η).withDensity (fun q => ENNReal.ofReal (Real.exp (-f (ambient q)))) := by
    unfold ν screenWeightedLaw
    simp_rw [hfW]
  have hmem : MemLp (fun q => arr (boxArr X U η q)) 2 ν := by
    rw [hbox]
    exact (continuous_arr (continuous_rot R (fun x : X => amp x))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub := hSub ℝ n t w (by omega) β X η P f hf hfP Q (fun a => square a.val ell)
    (fun a b hab => hQ.disjoint a a.property b b.property (fun h => hab (Subtype.ext h)))
    (fun a => hQX a a.property) (fun x => s x / √β) (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) U (continuous_rot R amp).measurable (fun q I hI => by
      have hnmem : (I 0).1 ∉ Q.biUnion (fun a => square a ell) := by
        intro hm
        obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hm
        exact hI ⟨a, ha⟩ hx
      change amp (I 0).1 * _ = 0
      rw [show amp (I 0).1 = 0 from ite_eq_right hnmem, zero_mul]) (hν ▸ hmem)
  rw [← hν, hV] at hsub
  simp only [one_mul] at hsub
  exact hsub

/-- A pointwise subdivision estimate for any collection of tiles on which the speed is large. -/
theorem subdivision (hSub : CostSubWeighted.Stmt) (hScale : SpeedScale.Stmt)
    (hBoxCost : BoxCost.Stmt) (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n)
    {β : ℝ} (hβ : 0 < β) (ell : ℕ) (hell : 0 < ell) (d : ℝ) (hd : 0 < d) (hde : d ≤ ell)
    (X P Q : Finset (Site t w)) (hQ : Tiles (Q.biUnion fun a => square a ell) ell Q)
    (hQX : ∀ a ∈ Q, square a ell ⊆ X ∧ Disjoint (square a ell) P)
    (s : Site t w → ℝ) (hs : ∀ a ∈ Q, ∀ x ∈ square a ell, (ell : ℝ) ≤ s x)
    (η : Config (Site t w) n) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (W : Config (Site t w) n → ℝ) (M : ℝ) (hW : ∀ q, W q ≤ M)
    (f : (X → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hfP : ∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v)
    (hfW : ∀ q : Config X n, W (glue X q η) = Real.exp (-f (ambient q))) :
    let ν := screenWeightedLaw β X η W
    let D := Finset.univ.filter fun x : X => x.val ∈ Q.biUnion fun a => square a ell
    let V := screenRotation ν β (fun x => s x) D (planeGen A.1 A.2)
    (ell : ℝ) ^ 2 * minCost (fun x : X => s x / √β) V ≤
      ∑ a ∈ Q, ((n : ℝ) - 1) * (square a ell).card *
        (∫ q, β * traceRatio β d a ell (glue X q η) ∂ν) := by
  intro ν D V
  let amp (x : Site t w) := if x ∈ Q.biUnion (fun a => square a ell) then √β / s x else 0
  let H := fun (a : Q) (q : Config X n) =>
    minCost (fun x : square a.val ell => s x / √β)
      (boxCls β (square a.val ell) (rotArr amp fun _ => planeGen A.1 A.2) (glue X q η))
  let : IsFiniteMeasure ν := weighted_finite (by omega) X η W hW
  have hsub := subdivision_at_speed hSub hn β ell X P Q hQ hQX s η A W M hW f hf hfP hfW
  have hmono (a : Q) :
      (ell : ℝ) ^ 2 * (∫ q, H a q ∂ν) ≤ ((n : ℝ) - 1) * (square a.val ell).card *
        ∫ q, β * traceRatio β d a.val ell (glue X q η) ∂ν :=
    integrated_cell_scaled hScale hBoxCost hTrace hn hβ hd ell hell hde
    a.val s amp (hs a.val a.property)
    (fun x hx => ite_eq_left (Finset.mem_biUnion.mpr ⟨a.val, a.property, hx⟩))
    X η A hA ν (H a) rfl (hsub.1 a)
  let G (a : Site t w) := ((n : ℝ) - 1) * (square a ell).card *
    (∫ q, β * traceRatio β d a ell (glue X q η) ∂ν)
  exact scaled_sum Q (fun a => ∫ q, H a q ∂ν) G hsub.2 hmono

end SigmaModel.ScreenHoleLabelEnergy
