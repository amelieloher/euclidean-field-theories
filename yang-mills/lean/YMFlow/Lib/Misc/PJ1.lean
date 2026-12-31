module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Defs.Lattice
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step

/-!
# YMFlow.Lib.Misc.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.Backstep.Assemble`: `reduce_lhs`, `compl_le_of_prob`, `setLIntegral_eq_mean`, `setLIntegral_eq_norm`, `lintegral_split_le`
- `YMFlow.M1.Proofs.Backstep.Geom`: `InHat`, `instDecidablePredPtIntInHat`, `HatLink`, `instDecidablePredLinkIntHatLink`, `hatLinks`, `mem_hatLinks`, `eq_of_proj_eq`, `proj_injOn_hat`, `projLink_injOn_hat`, `inCells_of_inHat`, `linkOfCells_of_hat`, `inHat_of_inCube`, …
- `YMFlow.M1.Proofs.Backstep.BoxSum`: `boxLinks`, `mem_boxLinks`, `card_boxLinks_le`, `boxField`, `boxField_of_not`, `boxField_of`, `sum_cube_eq_box`, `jL_eq_box`, `act_eq_box`, `norm_sum_box_le`
- `YMFlow.M1.Proofs.Backstep.Bridge`: `Xset`
- `YMFlow.M1.Proofs.Backstep.PerV`: `split_cutoff`
- `YMFlow.M1.Proofs.Backstep.Setting`: `gauge_cube_eq`, `Bfield_of_box`, `Bfield_of_not_box`, `loop_small`, `mkS`, `boxField_Bfld`
- `YMFlow.M1.Proofs.Backstep.Event`: `event_of`
- `YMFlow.M1.Proofs.Backstep.Step2`: `Az`, `Az_of_not_X`, `gPrime_zero`, `sinv_eq_sqrt`, `Bfield_eq_Wlog`
-/

@[expose] public section

section
open scoped ENNReal

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **Step 1**: the conditional expectation given `U_{m'+1}` is `𝓔_V` at `V = U_{m'+1}`. -/
theorem reduce_lhs (hCL : CondLaw.PartA N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    {f : F.Fine m → ℝ} (hf : Measurable f) {M : ℝ} (hfb : ∀ U, |f U| ≤ M)
    {H : F.Coarse m → ℝ} (hH : Measurable H) :
    ∫⁻ p, ‖F.condNext m hm1 f p - H p.2‖ₑ ∂(F.jointLaw m hm1) =
      ∫⁻ V, ‖(∫ q, f q.1 ∂(F.condLaw m hm1 V)) - H V‖ₑ ∂(F.law (m + 1) hm1) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hCL F m hm1
  have hae := h6 (fun p => f p.1) (hf.comp measurable_fst) ⟨M, fun p => hfb p.1⟩
  have hGm : Measurable fun V => ∫ q, f q.1 ∂(F.condLaw m hm1 V) :=
    (h5 (fun r => f r.1.1) (hf.comp (measurable_fst.comp measurable_fst))
      ⟨M, fun p => hfb p.1.1⟩).1
  rw [lintegral_congr_ae (hae.mono fun p hp => by rw [Flow.condNext_eq_condPair, hp])]
  have hm : Measurable fun V => ‖(∫ q, f q.1 ∂(F.condLaw m hm1 V)) - H V‖ₑ := (hGm.sub hH).enorm
  rw [← Flow.jointLaw_snd, lintegral_map hm measurable_snd]

theorem compl_le_of_prob {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {e : ℝ} (h : ENNReal.ofReal (1 - e) ≤ μ s) :
    μ sᶜ ≤ ENNReal.ofReal e := by
  rw [prob_compl_eq_one_sub hs, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (e + (1 - e)) := by rw [add_sub_cancel, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal (1 - e) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add le_rfl h

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem setLIntegral_eq_mean (S : EventSetting F m hm1 c₁ χ₀ D)
    [IsProbabilityMeasure (F.law (m + 1) hm1)] (Z : F.Coarse m → ℝ≥0∞) :
    ∫⁻ V in S.𝒰, Z V ∂(F.law (m + 1) hm1) = S.mean1U Z * F.law (m + 1) hm1 S.𝒰 := by
  unfold EventSetting.mean1U
  rw [ENNReal.div_mul_cancel (law_ne_zero S) (measure_ne_top _ _)]

theorem setLIntegral_eq_norm {E : Type} [NormedAddCommGroup E] (S : EventSetting F m hm1 c₁ χ₀ D)
    [IsProbabilityMeasure (F.law (m + 1) hm1)] (Z : F.Coarse m → E) :
    ∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1) = S.norm1U Z * F.law (m + 1) hm1 S.𝒰 := by
  unfold EventSetting.norm1U
  rw [ENNReal.div_mul_cancel (law_ne_zero S) (measure_ne_top _ _)]

/-- **Step 7**, the measure part: the expectation split over `𝒰` and its complement. -/
theorem lintegral_split_le (S : EventSetting F m hm1 c₁ χ₀ D)
    [IsProbabilityMeasure (F.law (m + 1) hm1)] {E : Type} [NormedAddCommGroup E]
    {Φ : F.Coarse m → ℝ≥0∞} {Z1 : F.Coarse m → ℝ≥0∞} {Z3 : F.Coarse m → E}
    {a c J Pz Kd Moff e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ0 : 0 ≤ J) (hP0 : 0 ≤ Pz)
    (hK0 : 0 ≤ Kd) (hM0 : 0 ≤ Moff) (he0 : 0 ≤ e)
    (hoff : ∀ V, Φ V ≤ ENNReal.ofReal Moff)
    (hon : ∀ V ∈ S.𝒰, Φ V ≤ ENNReal.ofReal a * Z1 V + ENNReal.ofReal Kd + ENNReal.ofReal c * ‖Z3 V‖ₑ)
    (hZ1 : Measurable Z1) (hJ : S.mean1U Z1 ≤ ENNReal.ofReal J)
    (hP : S.norm1U Z3 ≤ ENNReal.ofReal Pz)
    (hcompl : F.law (m + 1) hm1 S.𝒰ᶜ ≤ ENNReal.ofReal e) :
    ∫⁻ V, Φ V ∂(F.law (m + 1) hm1) ≤ ENNReal.ofReal (a * J + Kd + c * Pz + Moff * e) := by
  set μ := F.law (m + 1) hm1
  have h1 : μ S.𝒰 ≤ 1 := prob_le_one
  have hon' : ∫⁻ V in S.𝒰, Φ V ∂μ ≤ ENNReal.ofReal (a * J + Kd + c * Pz) := by
    refine (setLIntegral_mono' S.𝒰_meas hon).trans ?_
    have hm1' : Measurable fun V => ENNReal.ofReal a * Z1 V + ENNReal.ofReal Kd :=
      (hZ1.const_mul _).add measurable_const
    have hm2 : Measurable fun V => ENNReal.ofReal a * Z1 V := hZ1.const_mul _
    rw [lintegral_add_left hm1', lintegral_add_left hm2, lintegral_const_mul _ hZ1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
      setLIntegral_eq_mean S, setLIntegral_eq_norm S]
    have e1 : S.mean1U Z1 * μ S.𝒰 ≤ ENNReal.ofReal J :=
      (mul_le_mul' hJ h1).trans (by rw [mul_one])
    have e2 : S.norm1U Z3 * μ S.𝒰 ≤ ENNReal.ofReal Pz :=
      (mul_le_mul' hP h1).trans (by rw [mul_one])
    have e3 : ENNReal.ofReal Kd * μ S.𝒰 ≤ ENNReal.ofReal Kd :=
      (mul_le_mul' le_rfl h1).trans (by rw [mul_one])
    calc ENNReal.ofReal a * (S.mean1U Z1 * μ S.𝒰) + ENNReal.ofReal Kd * μ S.𝒰 +
          ENNReal.ofReal c * (S.norm1U Z3 * μ S.𝒰)
        ≤ ENNReal.ofReal a * ENNReal.ofReal J + ENNReal.ofReal Kd +
          ENNReal.ofReal c * ENNReal.ofReal Pz := by gcongr
      _ = ENNReal.ofReal (a * J + Kd + c * Pz) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hK0,
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc]
  have hoff' : ∫⁻ V in S.𝒰ᶜ, Φ V ∂μ ≤ ENNReal.ofReal (Moff * e) := by
    refine (setLIntegral_mono' S.𝒰_meas.compl fun V _ => hoff V).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul hM0]
    exact mul_le_mul' le_rfl hcompl
  rw [← lintegral_add_compl _ S.𝒰_meas]
  refine (add_le_add hon' hoff').trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

/-- The box `Ŷ = {x : -bR ≤ x_α ≤ bR + b - 1}`. -/
def InHat (b R : ℕ) (x : Pt ℤ) : Prop := ∀ α, -((b : ℤ) * R) ≤ x α ∧ x α ≤ (b : ℤ) * R + b - 1

instance (b R : ℕ) : DecidablePred (InHat b R) := fun x => by unfold InHat; infer_instance

/-- The links of `Ŷ`: both end points in `Ŷ`. -/
def HatLink (b R : ℕ) (e : Link ℤ) : Prop := InHat b R e.1 ∧ InHat b R e.tgt

instance (b R : ℕ) : DecidablePred (HatLink b R) := fun e => by unfold HatLink; infer_instance

/-- The finite set of the links of `Ŷ`. -/
def hatLinks (b R : ℕ) : Finset (Link ℤ) :=
  ((Fintype.piFinset fun _ : Dir => Finset.Icc (-((b : ℤ) * R)) ((b : ℤ) * R + b - 1)) ×ˢ
    (Finset.univ : Finset Dir)).filter fun e => InHat b R e.tgt

theorem mem_hatLinks {b R : ℕ} {e : Link ℤ} : e ∈ hatLinks b R ↔ HatLink b R e := by
  unfold hatLinks HatLink InHat
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true]

theorem eq_of_proj_eq {L : ℕ+} {x y : Pt ℤ} (hxy : ∀ α, |x α - y α| < (L : ℕ))
    (h : YMFlow.proj L x = YMFlow.proj L y) : x = y := by
  funext α
  have h1 := congrFun h α
  simp only [YMFlow.proj] at h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 : |y α - x α| < ((L : ℕ) : ℤ) := by rw [abs_sub_comm]; exact hxy α
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

theorem proj_injOn_hat {b R : ℕ} {L : ℕ+} (hL : (b : ℤ) * (2 * R + 1) ≤ (L : ℕ))
    {x y : Pt ℤ} (hx : InHat b R x) (hy : InHat b R y) (h : YMFlow.proj L x = YMFlow.proj L y) : x = y := by
  refine eq_of_proj_eq (fun α => ?_) h
  have h1 := hx α
  have h2 := hy α
  rw [abs_lt]
  constructor <;> nlinarith

theorem projLink_injOn_hat {b R : ℕ} {L : ℕ+} (hL : (b : ℤ) * (2 * R + 1) ≤ (L : ℕ)) :
    Set.InjOn (projLink L) {e | HatLink b R e} := by
  intro e he e' he' h
  have h1 : YMFlow.proj L e.1 = YMFlow.proj L e'.1 := congrArg Prod.fst h
  have h2 : (projLink L e).2 = (projLink L e').2 := congrArg Prod.snd h
  exact Prod.ext (proj_injOn_hat hL he.1 he'.1 h1) h2

theorem inCells_of_inHat {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (hb : 0 < b) {R : ℕ}
    {x : Pt ℤ} (hx : InHat b R x) : InCellsT h 0 R (YMFlow.proj Lf x) := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  refine ⟨YMFlow.proj Lc (fun α => x α / b), ⟨fun α => x α / b, fun α => ?_, by simp⟩,
    fun α => (x α % b).toNat, fun α => ?_, ?_⟩
  · have h1 := hx α
    rw [_root_.abs_le]
    constructor
    · rw [Int.le_ediv_iff_mul_le hb0]
      nlinarith
    · rw [Int.ediv_le_iff_le_mul hb0]
      nlinarith
  · have h0 : 0 ≤ x α % b := Int.emod_nonneg _ hb0.ne'
    have h1 : x α % b < b := Int.emod_lt_of_pos _ hb0
    show (x α % b).toNat < b
    omega
  · funext α
    have h0 : 0 ≤ x α % b := Int.emod_nonneg _ hb0.ne'
    have h1 : (((x α % b).toNat : ℕ) : Torus Lf) = (((x α % b : ℤ)) : Torus Lf) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    simp only [Pi.add_apply, coarsePt, YMFlow.proj]
    rw [coarse_cast h, h1, ← Int.cast_add, Int.mul_ediv_add_emod]

theorem linkOfCells_of_hat {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (hb : 0 < b) {R : ℕ}
    {e : Link ℤ} (he : HatLink b R e) : LinkOfCellsT h 0 R (projLink Lf e) := by
  refine ⟨inCells_of_inHat h hb he.1, ?_⟩
  rw [projLink_tgt]
  exact inCells_of_inHat h hb he.2

theorem inHat_of_inCube {b R : ℕ} (hb : 0 < b) {x : Pt ℤ} (hx : InCube 0 R x) : InHat b R x := by
  intro α
  have h1 := hx α
  simp only [Pi.zero_apply, sub_zero, _root_.abs_le] at h1
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hR : (0 : ℤ) ≤ R := by positivity
  constructor <;> nlinarith

theorem hat_of_box {b R : ℕ} (hb : 0 < b) {e : Link ℤ} (he : InBox R e) : HatLink b R e :=
  ⟨inHat_of_inCube hb he.1, inHat_of_inCube hb he.2⟩

theorem le_pdist_of_coord {x : Pt ℤ} {R : ℕ} (α : Dir) (h : (R : ℤ) ≤ |x α|) :
    R ≤ pdist x 0 := by
  have h1 : CoordAbs.cabs (x α - (0 : Pt ℤ) α) ≤ pdist x 0 :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (0 : Pt ℤ) i)) (Finset.mem_univ α)
  have h2 : CoordAbs.cabs (x α - (0 : Pt ℤ) α) = (x α).natAbs := by simp [CoordAbs.cabs]
  rw [h2] at h1
  have h3 : (R : ℤ) ≤ ((x α).natAbs : ℤ) := by rwa [Int.natCast_natAbs]
  omega

theorem unit_apply_le (i α : Dir) : (YMFlow.unit i : Pt ℤ) α ≤ 1 ∧ 0 ≤ (YMFlow.unit i : Pt ℤ) α := by
  by_cases h : α = i <;> simp [YMFlow.unit, h]

/-- A link which is not a link of `Ŷ` is at distance at least `R` from `0`. -/
theorem radius_of_not_hat {b R : ℕ} (hb : 0 < b) {e : Link ℤ} (he : ¬ HatLink b R e) :
    R ≤ pdist e.1 0 := by
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hR : (0 : ℤ) ≤ R := by positivity
  have hbR : (R : ℤ) ≤ b * R := by nlinarith
  unfold HatLink InHat at he
  rw [not_and_or] at he
  rcases he with h | h
  · push Not at h
    obtain ⟨α, hα⟩ := h
    refine le_pdist_of_coord α ?_
    by_cases h1 : -((b : ℤ) * R) ≤ e.1 α
    · have := hα h1
      rw [le_abs]; left; nlinarith
    · rw [le_abs]; right; push Not at h1; nlinarith
  · push Not at h
    obtain ⟨α, hα⟩ := h
    refine le_pdist_of_coord α ?_
    have hu := unit_apply_le e.2 α
    have ht : e.tgt α = e.1 α + (YMFlow.unit e.2 : Pt ℤ) α := rfl
    by_cases h1 : -((b : ℤ) * R) ≤ e.tgt α
    · have := hα h1
      rw [le_abs]; left; nlinarith
    · rw [le_abs]; right; push Not at h1; nlinarith

/-! ## The cube `Y'` of the coarse torus and the box of `ℤ⁴` -/

theorem valMinAbs_cast {L : ℕ+} (z : ℤ) (R : ℕ) (hz : |z| ≤ R) (hR : 2 * R < (L : ℕ)) :
    ((z : ZMod (L : ℕ))).valMinAbs = z := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  rw [_root_.abs_le] at hz
  simp only [Set.mem_Ioc]
  omega

theorem inCubeT_proj {L : ℕ+} {R : ℕ} {x : Pt ℤ} (hx : InCube 0 R x) :
    InCubeT (0 : Pt (Torus L)) R (YMFlow.proj L x) :=
  ⟨x, fun α => by simpa using hx α, by simp⟩

theorem linkOfCubeT_of_box {L : ℕ+} {R : ℕ} {e : Link ℤ} (he : InBox R e) :
    LinkOfCubeT (0 : Pt (Torus L)) R (projLink L e) := by
  refine ⟨inCubeT_proj he.1, ?_⟩
  rw [projLink_tgt]
  exact inCubeT_proj he.2

theorem box_injOn {L : ℕ+} {R : ℕ} (hR : 2 * R < (L : ℕ)) :
    Set.InjOn (projLink L) {e | InBox R e} := by
  intro e he e' he' h
  have h1 : YMFlow.proj L e.1 = YMFlow.proj L e'.1 := congrArg Prod.fst h
  have h2 : (projLink L e).2 = (projLink L e').2 := congrArg Prod.snd h
  refine Prod.ext (eq_of_proj_eq (fun α => ?_) h1) h2
  have a1 := he.1 α
  have a2 := he'.1 α
  simp only [Pi.zero_apply, sub_zero, _root_.abs_le] at a1 a2
  rw [abs_lt]
  constructor <;> omega

/-- A link of the cube of radius `R` of a torus of side `L > 2R + 1` is the projection of a box link
`e` of `ℤ⁴`, and `e.1` is the representative of least absolute value. -/
theorem exists_box_of_cube {L : ℕ+} {R : ℕ} (hR : 2 * R + 1 < (L : ℕ)) (f : Link (Torus L))
    (hf : LinkOfCubeT (0 : Pt (Torus L)) R f) :
    ∃ e : Link ℤ, InBox R e ∧ projLink L e = f ∧ (fun α => (f.1 α).valMinAbs) = e.1 := by
  obtain ⟨⟨z0, hz0, h0⟩, ⟨z1, hz1, h1⟩⟩ := hf
  rw [zero_add] at h0 h1
  have h2 : YMFlow.proj L (z0 + YMFlow.unit f.2) = YMFlow.proj L z1 := by
    rw [← h1, Link.tgt, h0, proj_add, proj_unit]
  have key : z0 + YMFlow.unit f.2 = z1 := by
    refine eq_of_proj_eq (fun a => ?_) h2
    have hb := hz0 a
    have hb1 := hz1 a
    have hu := unit_apply_le f.2 a
    rw [_root_.abs_le] at hb hb1
    simp only [Pi.add_apply]
    rw [abs_lt]
    constructor <;> omega
  refine ⟨(z0, f.2), ⟨fun α => by simpa using hz0 α, ?_⟩, ?_, ?_⟩
  · intro α
    show |((z0 + YMFlow.unit f.2 : Pt ℤ)) α - 0| ≤ (R : ℤ)
    rw [key, sub_zero]
    exact hz1 α
  · show (YMFlow.proj L z0, f.2) = f
    rw [← h0]
  · funext α
    rw [h0]
    exact valMinAbs_cast (z0 α) R (hz0 α) (by omega)

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

/-- The links of the box of radius `R`. -/
def boxLinks (R : ℕ) : Finset (Link ℤ) :=
  ((Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.univ : Finset Dir)).filter
    (InBox R)

theorem mem_boxLinks {R : ℕ} {e : Link ℤ} : e ∈ boxLinks R ↔ InBox R e := by
  unfold boxLinks
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro h α
  have := h.1 α
  simp only [Pi.zero_apply, sub_zero, _root_.abs_le] at this
  exact this

theorem card_boxLinks_le (R : ℕ) : ((boxLinks R).card : ℝ) ≤ 4 * (2 * R + 1) ^ 4 := by
  have h1 : (boxLinks R).card ≤ ((Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R) ×ˢ
      (Finset.univ : Finset Dir)).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h1
  have h2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h2] at h1
  have : ((boxLinks R).card : ℝ) ≤ (((2 * R + 1) ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

/-- The field of `ℤ⁴` of a coarse torus field: `B(f mod L)` on the box links, `0` elsewhere. -/
def boxField {L : ℕ+} (R : ℕ) (B : Field (Torus L) (Lie N)) : Field ℤ (Lie N) := by
  classical
  exact fun e => if InBox R e then B (projLink L e) else 0

theorem boxField_of_not {L : ℕ+} {R : ℕ} (B : Field (Torus L) (Lie N)) {e : Link ℤ}
    (h : ¬ InBox R e) : boxField R B e = 0 := by
  classical
  simp [boxField, h]

theorem boxField_of {L : ℕ+} {R : ℕ} (B : Field (Torus L) (Lie N)) {e : Link ℤ}
    (h : InBox R e) : boxField R B e = B (projLink L e) := by
  classical
  simp [boxField, h]

/-- A sum over the torus links of a function vanishing off the cube is the sum over the box links. -/
theorem sum_cube_eq_box {L : ℕ+} {R : ℕ} (hR : 2 * R + 1 < (L : ℕ)) {M : Type}
    [AddCommMonoid M] (g : Link (Torus L) → M)
    (hg : ∀ f, ¬ LinkOfCubeT (0 : Pt (Torus L)) R f → g f = 0) :
    ∑ f, g f = ∑ e ∈ boxLinks R, g (projLink L e) := by
  classical
  have hinj : ∀ x ∈ boxLinks R, ∀ y ∈ boxLinks R, projLink L x = projLink L y → x = y :=
    fun x hx y hy hxy => box_injOn (by omega) (mem_boxLinks.1 hx) (mem_boxLinks.1 hy) hxy
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => hg f fun hc => hf ?_
  obtain ⟨e, he, rfl, -⟩ := exists_box_of_cube hR f hc
  exact Finset.mem_image.2 ⟨e, mem_boxLinks.2 he, rfl⟩

/-- `J^Λ B` as a sum over the box links, for `B` vanishing off the cube. -/
theorem jL_eq_box (p : BlockParams) {Lc Lf : ℕ+} (K : Kern) {R : ℕ} (hR : 2 * R + 1 < (Lc : ℕ))
    (B : Field (Torus Lc) (Lie N)) (hB : ∀ f, ¬ LinkOfCubeT (0 : Pt (Torus Lc)) R f → B f = 0)
    (e : Link (Torus Lf)) :
    ∑ f, jmapT p Lc Lf K e f • B f =
      ∑ g ∈ boxLinks R, jmapT p Lc Lf K e (projLink Lc g) • boxField R B g := by
  rw [sum_cube_eq_box hR _ fun f hf => by rw [hB f hf, smul_zero]]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [boxField_of B (mem_boxLinks.1 hg)]

/-- `J B` as a sum over the box links, for `B` vanishing off the box. -/
theorem act_eq_box (K : Kern) {R : ℕ} (B : Field ℤ (Lie N)) (hB : ∀ f, ¬ InBox R f → B f = 0)
    (e : Link ℤ) : K.act B e = ∑ g ∈ boxLinks R, K e g • B g := by
  unfold Kern.act
  refine tsum_eq_sum fun g hg => ?_
  rw [hB g fun h => hg (mem_boxLinks.2 h), smul_zero]

theorem norm_sum_box_le {R : ℕ} (a : Link ℤ → ℝ) (v : Link ℤ → Lie N) {A r : ℝ}
    (ha : ∀ g ∈ boxLinks R, |a g| ≤ A) (hv : ∀ g, ‖v g‖ ≤ r) (hA0 : 0 ≤ A) (hr : 0 ≤ r) :
    ‖∑ g ∈ boxLinks R, a g • v g‖ ≤ 4 * (2 * R + 1) ^ 4 * A * r := by
  have hA : ∀ g ∈ boxLinks R, ‖a g • v g‖ ≤ A * r := fun g hg => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ha g hg) (hv g) (norm_nonneg _) ((abs_nonneg _).trans (ha g hg))
  calc ‖∑ g ∈ boxLinks R, a g • v g‖ ≤ ∑ g ∈ boxLinks R, ‖a g • v g‖ := norm_sum_le _ _
    _ ≤ ∑ _g ∈ boxLinks R, A * r := Finset.sum_le_sum hA
    _ = (boxLinks R).card * (A * r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (2 * R + 1) ^ 4 * (A * r) := by
        exact mul_le_mul_of_nonneg_right (card_boxLinks_le R) (mul_nonneg hA0 hr)
    _ = 4 * (2 * R + 1) ^ 4 * A * r := by ring

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ}

/-- The links of `Ŷ` outside the tree. -/
def Xset (b R : ℕ) : Set (Link ℤ) := {e | HatLink b R e ∧ ¬ inTree b e}

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory

theorem split_cutoff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f χ g : Ω → ℝ} (hf : Measurable f) (hχ : Measurable χ) (hg : Measurable g) {M Mg K : ℝ}
    (hfb : ∀ q, |f q| ≤ M) (hχ01 : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (hgb : ∀ q, |g q| ≤ Mg) (hK : 0 ≤ K)
    (hfg : ∀ q, χ q ≠ 0 → |f q - g q| ≤ K) :
    ‖(∫ q, f q ∂μ) - ∫ q, χ q * g q ∂μ‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ q, ENNReal.ofReal (1 - χ q) ∂μ + ENNReal.ofReal K := by
  have hif : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hfb q)
  have hichi : Integrable (fun q => χ q * g q) μ :=
    Integrable.of_bound (hχ.mul hg).aestronglyMeasurable Mg (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 q).1]
      exact (mul_le_mul (hχ01 q).2 (hgb q) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hi1 : Integrable (fun q => (1 - χ q) * f q) μ :=
    Integrable.of_bound ((measurable_const.sub hχ).mul hf).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hχ01 q).2])]
        exact (mul_le_mul (by linarith [(hχ01 q).1]) (hfb q) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
  have hi2 : Integrable (fun q => χ q * (f q - g q)) μ := by
    have := (hif.const_mul 1).sub hi1
    refine (this.sub hichi).congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsplit : (∫ q, f q ∂μ) - ∫ q, χ q * g q ∂μ =
      (∫ q, (1 - χ q) * f q ∂μ) + ∫ q, χ q * (f q - g q) ∂μ := by
    rw [← integral_sub hif hichi, ← integral_add hi1 hi2]
    congr 1
    funext q
    ring
  rw [hsplit]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (by linarith [(hχ01 q).2]), mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact hfb q
  · have h := norm_integral_le_of_norm_le_const (μ := μ) (C := K)
      (f := fun q => χ q * (f q - g q)) (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 q).1]
        by_cases h0 : χ q = 0
        · rw [h0, zero_mul]; exact hK
        · exact (mul_le_mul (hχ01 q).2 (hfg q h0) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]))
    rw [probReal_univ, mul_one] at h
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow

variable {N : ℕ}

/-- On a link `e = g mod L` of the cube (`g` a box link), `(g_V V)_e` is the loop holonomy of `g`. -/
theorem gauge_cube_eq (hT : TreeGauge.TStmt N) {L : ℕ+} {R : ℕ} (hR1 : 1 ≤ R) (hR : 4 * R < (L : ℕ))
    (V : Field (Torus L) (SU N)) {g : Link ℤ} (hg : InBox R g) :
    gaugeAct (torusTreeGauge (0 : Pt (Torus L)) R V) V (projLink L g) = loopHol V 0 g.1 g.2 := by
  obtain ⟨-, -, h3, -, -⟩ := hT L 0 R hR1 hR
  rw [h3 V (projLink L g) (linkOfCubeT_of_box hg)]
  congr 1
  funext α
  have := (hg.1 α)
  simp only [Pi.zero_apply, sub_zero] at this
  show ((g.1 α : ZMod (L : ℕ)) - 0).valMinAbs = g.1 α
  rw [sub_zero]
  exact valMinAbs_cast (g.1 α) R this (by omega)

theorem Bfield_of_box {L : ℕ+} (β c₁ : ℝ) (X₀ : Lie N) {R : ℕ} (U : Field (Torus L) (SU N))
    {g : Link ℤ} (hg : InBox R g) :
    Bfield β c₁ X₀ R U g = if absSU (loopHol U 0 g.1 g.2) < c₁ then
      Real.sqrt β • logSU (loopHol U 0 g.1 g.2) else Real.sqrt β • X₀ := by
  unfold Bfield
  rw [if_pos hg]

theorem Bfield_of_not_box {L : ℕ+} (β c₁ : ℝ) (X₀ : Lie N) {R : ℕ} (U : Field (Torus L) (SU N))
    {g : Link ℤ} (hg : ¬ InBox R g) : Bfield β c₁ X₀ R U g = 0 := by
  unfold Bfield
  rw [if_neg hg]

/-- If `|B_e| < β^{1/2}` on a box link, the loop holonomy is in the log chart and `B_e` is its log. -/
theorem loop_small {L : ℕ+} {β c₁ M : ℝ} {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {R : ℕ}
    (U : Field (Torus L) (SU N)) {g : Link ℤ} (hg : InBox R g)
    (hB : ‖Bfield β c₁ X₀ R U g‖ ≤ M) (hM : M < Real.sqrt β) :
    absSU (loopHol U 0 g.1 g.2) < c₁ ∧
      Bfield β c₁ X₀ R U g = Real.sqrt β • logSU (loopHol U 0 g.1 g.2) := by
  rw [Bfield_of_box β c₁ X₀ U hg] at hB ⊢
  by_cases h : absSU (loopHol U 0 g.1 g.2) < c₁
  · exact ⟨h, by rw [if_pos h]⟩
  · rw [if_neg h, norm_smul, hX₀, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hB
    exact absurd (hB.trans_lt hM) (lt_irrefl _)

/-- The setting of Definition 6.6 with `D = 10`, centre `0`, radius `R`, the tree gauge of the cube,
the event `𝒰` and `X_* = X₀`. -/
def mkS {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (c₁ : ℝ)
    (χ₀ : ℝ → ℝ) (R : ℕ) (U𝒰 : Set (Field (Torus (F.side (m + 1))) (SU N))) (X₀ : Lie N)
    (hX₀ : ‖X₀‖ = 1) (hR0 : 0 < R) (hlo : Real.log (F.βs m) ^ 6 ≤ 2 * (R : ℝ) + 1)
    (hhi : 2 * (R : ℝ) + 1 ≤ Real.log (F.βs m) ^ (10 : ℝ)) (hside : 2 * R + 1 < (F.side (m + 1) : ℕ))
    (hmeas : MeasurableSet U𝒰)
    (hprob : Real.exp (-(Real.log (F.βs m) ^ (10 : ℝ))) ≤ (F.law (m + 1) hm1 U𝒰).toReal)
    (hev : ∀ V ∈ U𝒰, ∀ e, LinkOfCubeT (0 : Pt (Torus (F.side (m + 1)))) R e →
      absSU (gaugeAct (torusTreeGauge 0 R V) V e) < c₁ ∧
        ‖logSU (gaugeAct (torusTreeGauge 0 R V) V e)‖ ≤
          (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (10 : ℝ)) :
    EventSetting F m hm1 c₁ χ₀ 10 where
  six_le_D := by norm_num
  o := 0
  RY := R
  RY_pos := hR0
  RY_lo := hlo
  RY_hi := hhi
  RY_side := hside
  𝒰 := U𝒰
  𝒰_meas := hmeas
  g := fun V => torusTreeGauge 0 R V
  g_meas := YMFlow.Lib.Graphs.measurable_treeGauge 0 R
  prob := hprob
  event := hev
  Xstar := X₀
  Xstar_norm := hX₀

/-- On `𝒰`, the coarse field of Definition 6.6, read on `ℤ⁴`, is `s⁻¹ β'^{-1/2} B_{m'+1}`, if
`|B_{m'+1}| < β'^{1/2}` on `𝒰`. -/
theorem boxField_Bfld {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
    {c₁ : ℝ} {χ₀ : ℝ → ℝ} (S : EventSetting F m hm1 c₁ χ₀ 10) (hT : TreeGauge.TStmt N)
    (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V) (h4 : 4 * S.RY < (F.side (m + 1) : ℕ))
    {β' M : ℝ} {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (hM : M < Real.sqrt β')
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰)
    (hB : ∀ g, ‖Bfield β' c₁ X₀ S.RY V g‖ ≤ M) :
    boxField S.RY (S.Bfld V) = ((Real.sqrt β')⁻¹ * S.s⁻¹) • Bfield β' c₁ X₀ S.RY V := by
  funext g
  by_cases hgb : InBox S.RY g
  · rw [boxField_of _ hgb]
    obtain ⟨-, hB'⟩ := loop_small hX₀ V hgb (hB g) hM
    have hpos : 0 < Real.sqrt β' := (norm_nonneg _).trans_lt ((hB g).trans_lt hM) |>.trans_le le_rfl
    have hcube : LinkOfCubeT S.o S.RY (projLink (F.side (m + 1)) g) := by
      rw [ho]; exact linkOfCubeT_of_box hgb
    unfold EventSetting.Bfld
    rw [if_pos ⟨hV, hcube⟩, hg, Pi.smul_apply, hB', smul_smul,
      gauge_cube_eq hT S.RY_pos h4 V hgb]
    congr 1
    field_simp
  · rw [boxField_of_not _ hgb, Pi.smul_apply, Bfield_of_not_box β' c₁ X₀ V hgb, smul_zero]

end YMFlow.Lib.Misc
end
end

section
open scoped ENNReal

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow

variable {N : ℕ}

theorem event_of (hT : TreeGauge.TStmt N) {L : ℕ+} {R : ℕ} (hR1 : 1 ≤ R) (h4 : 4 * R < (L : ℕ))
    {β' c₁ M : ℝ} {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (hM : M < Real.sqrt β')
    (V : Field (Torus L) (SU N)) (hB : ∀ g, ‖Bfield β' c₁ X₀ R V g‖ ≤ M)
    (e : Link (Torus L)) (he : LinkOfCubeT (0 : Pt (Torus L)) R e) :
    absSU (gaugeAct (torusTreeGauge 0 R V) V e) < c₁ ∧
      ‖logSU (gaugeAct (torusTreeGauge 0 R V) V e)‖ ≤ M / Real.sqrt β' := by
  obtain ⟨g, hg, rfl, -⟩ := exists_box_of_cube (by omega) e he
  rw [gauge_cube_eq hT hR1 h4 V hg]
  obtain ⟨h1, h2⟩ := loop_small hX₀ V hg (hB g) hM
  refine ⟨h1, ?_⟩
  have hpos : 0 < Real.sqrt β' := (norm_nonneg _).trans_lt ((hB g).trans_lt hM)
  have h3 := hB g
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h3
  rw [le_div_iff₀ hpos, mul_comm]
  exact h3

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ}

/-- The fine field `A(U,V)` on `Ŷ ⊂ ℤ⁴`, zero elsewhere. -/
def Az (S : EventSetting F m hm1 c₁ χ₀ 10) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : Field ℤ (Lie N) :=
  fun e => if HatLink K.b S.RY e then S.Afld U V (projLink (F.side m) e) else 0

theorem Az_of_not_X (S : EventSetting F m hm1 c₁ χ₀ 10) (hc : LogRadius N c₁) (hN : 0 < N)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    {e : Link ℤ} (he : e ∉ Xset K.b S.RY) : Az S U V e = 0 := by
  unfold Az
  split_ifs with h
  · have hT : inTree K.b e := by
      by_contra hT
      exact he ⟨h, hT⟩
    have hdvd : K.b ∣ (F.side m : ℕ) := ⟨_, F.side_succ hm1⟩
    exact YMFlow.Lib.Graphs.Afld_tree S hc hN U V _ ((YMFlow.Lib.Graphs.inTreeT_projLink_iff hdvd e).2 hT)
  · rfl

theorem gPrime_zero (S : EventSetting F m hm1 c₁ χ₀ 10)
    (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.gPrime U V 0 = 1 := by
  have h1 : cellBase K.b (0 : Pt (Torus (F.side m))) = (0 : Pt (Torus (F.side (m + 1)))) := by
    funext α; simp [cellBase]
  have h2 : cellOff K.b (0 : Pt (Torus (F.side m))) = 0 := by
    funext α; simp [cellOff]
  unfold EventSetting.gPrime
  rw [h1, h2, pathProd_zero, mul_one, hg]
  unfold torusTreeGauge
  have h3 : (fun i => ((0 : Pt (Torus (F.side (m + 1)))) i - (0 : Pt (Torus (F.side (m + 1)))) i)
      |>.valMinAbs) = (0 : Pt ℤ) := by
    funext i; simp
  simp only [h3]
  split_ifs
  · exact pathProd_zero _ _
  · rfl

theorem sinv_eq_sqrt {α : ℝ} (hα : 0 < α) : (α ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt α := by
  rw [Real.rpow_neg hα.le, inv_inv, Real.sqrt_eq_rpow]

/-- **Step 2**: where `χ ≠ 0`, `B_{m'}(U) = 1_Y 𝒲^s(A_z)`, provided the loop holonomies of
`exp(sA_z)` on the box links are in the log chart. -/
theorem Bfield_eq_Wlog (S : EventSetting F m hm1 c₁ χ₀ 10) (hT : TreeGauge.TStmt N)
    (hTr : TreeGauge.TransferStmt N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V) (h4 : 4 * S.RY < (F.side m : ℕ))
    (hα : 0 < F.βs m) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) < S.s⁻¹)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hχ0 : S.chi U V ≠ 0) (X : Lie N)
    (hsmall : ∀ g, InBox S.RY g → absSU (loopHol (expField (S.s • Az S U V)) 0 g.1 g.2) < c₁) :
    Bfield (F.βs m) c₁ X S.RY U = boxRestrict S.RY (Wlog S.s c₁ (Az S U V)) := by
  classical
  have hs : 0 < S.s := Real.rpow_pos_of_pos hα _
  have hb : 0 < K.b := b_pos (F.side_succ hm1)
  funext g
  by_cases hgb : InBox S.RY g
  · have hloop1 : loopHol U 0 g.1 g.2 = loopHol (YMFlow.Lib.Graphs.Up S U V) 0 g.1 g.2 := by
      obtain ⟨-, h2, -, -, -⟩ := hT (F.side m) 0 S.RY S.RY_pos h4
      rw [h2, gPrime_zero S hg, one_mul, inv_one, mul_one]
    have hloop2 : loopHol (YMFlow.Lib.Graphs.Up S U V) 0 g.1 g.2 = loopHol (expField (S.s • Az S U V)) 0 g.1 g.2 := by
      have := hTr (F.side m) 0 S.RY (YMFlow.Lib.Graphs.Up S U V) (expField (S.s • Az S U V)) (fun f hf1 hf2 => ?_)
        g.1 g.2 (by simpa using hgb.1) (by simpa [Link.tgt] using hgb.2)
      · have h0 : YMFlow.proj (F.side m) (0 : Pt ℤ) = 0 := by funext α; simp [YMFlow.proj]
        rwa [h0] at this
      · have hfb : InBox S.RY f := ⟨hf1, hf2⟩
        have hhat := hat_of_box (b := K.b) hb hfb
        have hcell : LinkOfCellsT (F.side_succ hm1) S.o S.RY (projLink (F.side m) f) := by
          rw [ho]; exact linkOfCells_of_hat (F.side_succ hm1) hb hhat
        have := (YMFlow.Lib.Graphs.exp_Afld S hc hχ hL hs hbig S.Xstar_norm U V hχ0 _ hcell).2
        simp only [expField, Pi.smul_apply, Az, if_pos hhat]
        exact this
    have hlt := hsmall g hgb
    rw [Bfield_of_box _ c₁ X U hgb, hloop1, hloop2, if_pos hlt]
    simp only [boxRestrict, if_pos hgb, Wlog, if_pos hlt]
    have hsq : S.s⁻¹ = Real.sqrt (F.βs m) := sinv_eq_sqrt hα
    rw [hsq]
  · rw [Bfield_of_not_box _ c₁ X U hgb]
    simp [boxRestrict, hgb]

end YMFlow.Lib.Misc
end
end
