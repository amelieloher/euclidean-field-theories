module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import SigmaModel.Defs.Reflection.PeriodLemmas
public import SigmaModel.Statements.Excess.Sides
public import SigmaModel.Statements.Loc.Rectangle

/-! t.count.trace (L7220–L7278), e.count.rect (L7286–L7292), u.s16.sides (L7295–L7308),
and c.count.window (L7310–L7318), assembled from the named inputs. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Read the spectral extension on the integer mesh and apply the width comparison. -/
theorem countMesh_assembly (hreal : CountRealTime.Stmt) (hloc : LocRectanglePressure.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {β p : ℝ} (hβ : 0 < β) (hp : IsPressure n β p) (D : CountFamily n) :
    CountMesh (D.g (fun _ => p) β) := by
  have hdata (w : ℕ) (hw : 3 ≤ w) :
      (fun t => D.g (fun _ => p) β t w) = (D β hβ w hw).realExcess p := by
    funext t
    simp [CountFamily.g, CountFamily.eval, hβ, hw]
  have hint (t w : ℕ) [NeZero t] [NeZero w] (ht : 3 ≤ t) (hw : 3 ≤ w) :
      D.g (fun _ => p) β t w = excess n β p t w := by
    rw [show D.g (fun _ => p) β t w = (D β hβ w hw).realExcess p t from congrFun (hdata w hw) t]
    exact (hreal n hn β p hβ hp w hw (D β hβ w hw)).2.2.2.2.2.2 t ht
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have : NeZero w := ⟨by omega⟩
    have hh := hreal n hn β p hβ hp w hw (D β hβ w hw)
    exact ⟨by rw [hdata w hw]; exact hh.2.2.2.2.1,
      by
        intro s hs t ht hst
        change D.g (fun _ => p) β t w / (t * w) ≤ D.g (fun _ => p) β s w / (s * w)
        rw [congrFun (hdata w hw) t, congrFun (hdata w hw) s]
        exact hh.2.2.2.2.2.1 hs ht hst⟩
  · intro t w ht hw
    have : NeZero t := ⟨by omega⟩
    have : NeZero w := ⟨by omega⟩
    rw [hint t w ht hw, hint w t hw ht]
    unfold excess
    rw [partitionFn_swap n t w β]
    ring
  · intro t ht
    have : NeZero t := ⟨by omega⟩
    apply antitoneOn_nat_Ici_of_succ_le
    intro w hw
    have : NeZero w := ⟨by omega⟩
    rw [hint t w ht hw, hint t (w + 1) ht (by omega)]
    exact (hloc n hn β p hβ hp t w ht hw).2.2.2.2

/-- The real-time count needs only a single width on the scale rBeta. -/
theorem countTrace_assembly (hreal : CountRealTime.Stmt) (hloc : LocRectanglePressure.Stmt)
    (hinit : CountInitialWidth.Stmt) (hdouble : CountDoubling.Stmt) : CountTrace.Stmt := by
  intro n hn
  obtain ⟨B, β₀, hB, hβ₀, hin⟩ := hinit n hn
  obtain ⟨A, d, hA, hd, hout⟩ := hdouble
  refine ⟨max A B, d / B, β₀, hA.trans_le (le_max_left _ _), div_pos hd hB, hβ₀, ?_⟩
  intro β p hβ hp D w _ _ hw
  have hβpos := hβ₀.trans_le hβ
  obtain ⟨b, hb, hEven, hbR, hbJ⟩ := hin β hβ D
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hbw : b ≤ w := by
    exact_mod_cast hbR.trans ((mul_le_mul_of_nonneg_right (le_max_right A B) hr.le).trans hw)
  obtain ⟨hlo, hhi⟩ := hout n hn β p D hβpos hp (countMesh_assembly hreal hloc hn hβpos hp D)
    b hb hEven hbJ w hbw
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have harg : d / B * w / rBeta n β ≤ d * w / b := by
    calc
      d / B * w / rBeta n β = d * w / (B * rBeta n β) := by ring
      _ ≤ d * w / b := div_le_div_of_nonneg_left (by positivity) hbpos hbR
  exact ⟨hlo, hhi.trans
    (mul_le_mul (le_max_left A B) (Real.exp_le_exp.mpr (neg_le_neg harg))
      (Real.exp_nonneg _) (hA.trans_le (le_max_left A B)).le)⟩

/-- Apply the square estimate on the shorter side. -/
theorem countRect_assembly (hreal : CountRealTime.Stmt) (hcompare : CountRectCompare.Stmt)
    (htrace : CountTrace.Stmt) : CountRect.Stmt := by
  intro n hn
  obtain ⟨C, c, β₀, hC, hc, hβ₀, hsq⟩ := htrace n hn
  refine ⟨C, c, β₀, hC, hc, hβ₀, ?_⟩
  intro β p hβ hp D t w _ _ ht hw
  dsimp only
  intro hvR
  let v := min t w
  have hv : 3 ≤ v := le_min ht hw
  have : NeZero v := ⟨by omega⟩
  have hβpos := hβ₀.trans_le hβ
  have hs : 0 ≤ D.s β (((v + 1) / 2 : ℕ) : ℝ) v := by
    have ht' : (2 : ℝ) ≤ (((v + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ (v + 1) / 2 by omega)
    have hh := (hreal n hn β p hβpos hp v hv (D β hβpos v hv)).2.1 _ ht'
    simpa [CountFamily.s, CountFamily.eval, hβpos, hv] using hh.2.1
  have hsquare : excess n β p v v ≤ C * Real.exp (-(c * v / rBeta n β)) :=
    (le_add_of_nonneg_right hs).trans (hsq β p hβ hp D v hv hvR).2
  obtain ⟨hlo, hmid, hhi⟩ := hcompare n hn β p hβpos hp D t w ht hw
  refine ⟨hlo, hmid, hhi, hhi.trans ?_⟩
  simpa only [mul_left_comm, mul_assoc] using
    (mul_le_mul_of_nonneg_left hsquare
      (show 0 ≤ (t : ℝ) * w / (v : ℝ) ^ 2 by positivity))

private theorem area_ratio_le {t w u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a)
    (htu : u ≤ t) (hwu : u ≤ w) (ht : t ≤ a * u) (hw : w ≤ a * u) :
    t * w / min t w ^ 2 ≤ a := by
  rcases le_total t w with h | h
  · rw [min_eq_left h, show t * w / t ^ 2 = w / t by
      field_simp [(hu.trans_le htu).ne']]
    exact (div_le_iff₀ (hu.trans_le htu)).2
      (hw.trans (mul_le_mul_of_nonneg_left htu ha))
  · rw [min_eq_right h, show t * w / w ^ 2 = t / w by
      field_simp [(hu.trans_le hwu).ne']]
    exact (div_le_iff₀ (hu.trans_le hwu)).2
      (ht.trans (mul_le_mul_of_nonneg_left hwu ha))

private theorem length_threshold {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β ≥ β₁, 12 ≤ a * rBeta n β := by
  let d : ℝ := (n : ℝ) - 2
  have hd : 0 < d := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  refine ⟨max 1 (12 / a * d), by positivity, ?_⟩
  intro β hβ
  have hβpos : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have hscale : 12 / a ≤ β / d := (le_div_iff₀ hd).2 ((le_max_right _ _).trans hβ)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hnum : β ≤ 2 * Real.pi * β - Real.log β := by
    have hh := mul_le_mul_of_nonneg_right hpi hβpos.le
    linarith [Real.log_le_sub_one_of_pos hβpos]
  have hlog : β / d ≤ logLength n β := div_le_div_of_nonneg_right hnum hd.le
  have hlast : logLength n β ≤ rBeta n β := by
    unfold rBeta
    linarith [Real.add_one_le_exp (logLength n β)]
  have hdiv := (div_le_iff₀ ha).1 (hscale.trans (hlog.trans hlast))
  simpa only [mul_comm] using hdiv

/-- Assemble the large and bounded aspect ranges of the pressure window. -/
theorem countWindow_assembly (hrows : CountSpectra.Stmt) (hrect : CountRect.Stmt)
    (hbounded : CountBoundedWindow.Stmt) : CountWindow.Stmt := by
  intro n hn a ha
  obtain ⟨D⟩ := hrows n hn
  obtain ⟨C, c, β₀, hC, hc, hβ₀, hr⟩ := hrect n hn
  let b := max a (4 * C)
  obtain ⟨M, βb, hM, _, hb⟩ := hbounded n hn a b ha (le_max_left _ _)
  obtain ⟨β₁, _, hlen⟩ := length_threshold hn ha
  refine ⟨max M (8 * C), max β₀ (max βb β₁), hM.trans_le (le_max_left _ _),
    hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro β p hβ hp R hR
  have hβr := (le_max_left β₀ (max βb β₁)).trans hβ
  have hβw := (le_max_left βb β₁).trans ((le_max_right β₀ (max βb β₁)).trans hβ)
  have hβl := (le_max_right βb β₁).trans ((le_max_right β₀ (max βb β₁)).trans hβ)
  have hR12 : 12 ≤ R := by exact_mod_cast (hlen β hβl).trans hR
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  refine ⟨hR12, ?_⟩
  intro t w _ _ htlo hthi hwlo hwhi
  have ht : 3 ≤ t := by
    have h12 : (12 : ℝ) ≤ R := by exact_mod_cast hR12
    have h3 : (3 : ℝ) ≤ t := by linarith
    exact_mod_cast h3
  have hw : 3 ≤ w := by
    have h12 : (12 : ℝ) ≤ R := by exact_mod_cast hR12
    have h3 : (3 : ℝ) ≤ w := by linarith
    exact_mod_cast h3
  by_cases hsmall : (R : ℝ) ≤ b * rBeta n β
  · obtain ⟨hl, hh⟩ := hb β p hβw hp R hR hsmall t w ht hw htlo hthi hwlo hwhi
    exact ⟨hl, hh.trans (le_max_left _ _)⟩
  · let v := min t w
    have hv : (v : ℝ) = min (t : ℝ) (w : ℝ) := Nat.cast_min _ _
    have h4C : 4 * C ≤ b := le_max_right _ _
    have hrv : 0 < rBeta n β := Real.exp_pos _
    have hlarge := (mul_le_mul_of_nonneg_right h4C hrv.le).trans (le_of_not_ge hsmall)
    have hCv : C * rBeta n β ≤ v := by
      rw [hv]
      exact le_min (by linarith) (by linarith)
    obtain ⟨hl, hm, _, hh⟩ := hr β p hβr hp D t w ht hw hCv
    have hthi' : (t : ℝ) ≤ 2 * R := by exact_mod_cast hthi
    have hwhi' : (w : ℝ) ≤ 2 * R := by exact_mod_cast hwhi
    have harea : (t : ℝ) * w / (v : ℝ) ^ 2 ≤ 8 := by
      rw [hv]
      exact area_ratio_le (by positivity) (by norm_num) htlo hwlo (by linarith) (by linarith)
    have hexp : Real.exp (-(c * (v : ℝ) / rBeta n β)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact ⟨hl.trans hm, hh.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left harea hC.le) hexp
        (Real.exp_nonneg _) (by positivity)).trans
        (by rw [mul_one, mul_comm C (8 : ℝ)]; exact le_max_right _ _))⟩

/-- Comparable squares are connected by one change of each period, then by doubling. -/
theorem countSides_assembly (hrows : CountSpectra.Stmt) (hpress : LocPressureExists.Stmt)
    (hrect : CountRect.Stmt) (hstep : CountSidesStep.Stmt) (hlimit : CountSidesLimit.Stmt) :
    CountSides.Stmt := by
  intro n hn
  obtain ⟨D⟩ := hrows n hn
  obtain ⟨C, c, β₀, hC, hc, hβ₀, hrect⟩ := hrect n hn
  let A := 8 * C
  let d := c / 2
  let E := max (2 * C) (max (A / d) (16 * Real.sqrt A))
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hEC : 2 * C ≤ E := le_max_left _ _
  have hEA : A / d ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hEsqrt : 16 * Real.sqrt A ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  have hE : 0 < E := (mul_pos (by norm_num) hC).trans_le hEC
  obtain ⟨β₁, _, hlen⟩ := length_threshold hn hE
  let F := max E (E / (1 - Real.exp (-(d / 2 * E))))
  have hEF : E ≤ F := le_max_left _ _
  refine ⟨F, d / 2, max β₀ β₁, hE.trans_le hEF, by positivity,
    hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro β hβ
  have hβrect : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβpos := hβ₀.trans_le hβrect
  have hlenβ := hlen β ((le_max_right _ _).trans hβ)
  have hr : 0 < rBeta n β := Real.exp_pos _
  obtain ⟨p, hp⟩ := hpress n hn β hβpos
  have hcomp (R U : ℕ) [NeZero R] [NeZero U] (hR : 12 ≤ R)
      (hER : E * rBeta n β ≤ R) (hRU : R ≤ U) (hUR : U ≤ 2 * R)
      (o : Site 0 0) (s : ℕ) (hs : 3 * s ≤ R) :
      Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
        (countRectMarginal (n := n) (t := U) (w := U) β (square o s)) ≤
        ENNReal.ofReal (E * Real.exp (-(d / 2 * R / rBeta n β))) := by
    let x := d * (R : ℝ) / rBeta n β
    let δ := A * Real.exp (-x)
    have hRreal : (12 : ℝ) ≤ R := by exact_mod_cast hR
    have hAx : A ≤ x := by
      have h₁ := (div_le_iff₀ hd).1 hEA
      have h₂ := (le_div_iff₀ hr).2 hER
      exact h₁.trans (by
        simpa only [x, mul_comm E d, mul_div_assoc] using
          (mul_le_mul_of_nonneg_left h₂ hd.le))
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ1 : δ ≤ 1 := calc
      δ ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (hAx.trans (by linarith [Real.add_one_le_exp x]))
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcounts (t w : ℕ) (htlo : R ≤ 2 * t) (hthi : t ≤ 4 * R)
        (hwlo : R ≤ w) (hwhi : w ≤ 2 * R) :
        Real.log (1 + D.s β t w) ≤ δ := by
      have htlow : (R : ℝ) ≤ 2 * t := by exact_mod_cast htlo
      have hthigh : (t : ℝ) ≤ 4 * R := by exact_mod_cast hthi
      have hwlow : (R : ℝ) ≤ w := by exact_mod_cast hwlo
      have hwhigh : (w : ℝ) ≤ 2 * R := by exact_mod_cast hwhi
      have ht : 3 ≤ t := by omega
      have hw : 3 ≤ w := by omega
      have : NeZero t := ⟨by omega⟩
      have : NeZero w := ⟨by omega⟩
      let v := min t w
      have hvcast : (v : ℝ) = min (t : ℝ) (w : ℝ) := Nat.cast_min _ _
      have hv : (R : ℝ) / 2 ≤ v := by rw [hvcast]; exact le_min (by linarith) (by linarith)
      have hbig := (mul_le_mul_of_nonneg_right hEC hr.le).trans hER
      have hCv : C * rBeta n β ≤ v := by linarith
      have harea : (t : ℝ) * w / (v : ℝ) ^ 2 ≤ 8 := by
        rw [hvcast]
        exact area_ratio_le (u := (R : ℝ) / 2) (by positivity) (by norm_num)
          (by linarith) (by linarith) (by linarith) (by linarith)
      have hexp : Real.exp (-(c * (v : ℝ) / rBeta n β)) ≤ Real.exp (-x) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        dsimp [x, d]
        apply div_le_div_of_nonneg_right _ hr.le
        have hmul := mul_le_mul_of_nonneg_left hv hc.le
        linarith
      obtain ⟨_, hl, _, hu⟩ := hrect β p hβrect hp D t w ht hw hCv
      have hconst : C * ((t : ℝ) * w / (v : ℝ) ^ 2) ≤ A := calc
        _ ≤ C * 8 := mul_le_mul_of_nonneg_left harea hC.le
        _ = A := by dsimp [A]; ring
      exact hl.trans (hu.trans (mul_le_mul hconst hexp (Real.exp_nonneg _) hA.le))
    have hδout := hstep n hn β hβpos D R U hR hRU hUR δ hδ hδ1 hcounts o s hs
    refine hδout.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show Real.sqrt δ = Real.sqrt A * Real.exp (-(d / 2 * R / rBeta n β)) by
      rw [show δ = A * Real.exp (-x) from rfl, Real.sqrt_mul hA.le, ← Real.exp_half]
      congr 2
      dsimp [x]
      ring]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hEsqrt (Real.exp_nonneg _)
  obtain ⟨μ, hplane, hlocal⟩ := hlimit n hn β E (d / 2) hβpos hE (by positivity) hcomp
  refine ⟨μ, hplane, ?_⟩
  intro R _ _ hFR o s hs
  have hER := (mul_le_mul_of_nonneg_right hEF hr.le).trans hFR
  have hR : 12 ≤ R := by exact_mod_cast hlenβ.trans hER
  intro S hS
  exact (hlocal R hR hER o s hs S hS).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end SigmaModel
