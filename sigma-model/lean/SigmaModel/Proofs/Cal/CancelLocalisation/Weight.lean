module

public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Cal.CancelLocalisation.Profiles
public import SigmaModel.Proofs.Cal.CancelLocalisation.Sphere
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The pinned weight with frozen boundary centres, as a smooth function

For `CalCancelFirstDerivative` (P2:L4904–4912).  The coarse field moves along a line, the fixed
fine spins follow their centres, and the pinned weight divided by its value at the centres is a
`C¹` function of the line parameter and of the free spins. -/

@[expose] public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {g : Grid} {n : ℕ}

/-- The data of a pinned density. -/
structure Frozen (g : Grid) (n : ℕ) where
  φ : ℝ → ℝ
  t : Tests
  b : ℝ
  U : Config g.X n → ℝ
  S : Config g.Y n → Config g.X n
  Z : Config g.X n × Config g.Y n → ℝ

/-- The regularity used to differentiate the pinned density. -/
structure Frozen.Smooth (F : Frozen g n) : Prop where
  bump : IsBump F.φ
  tests : F.t.Valid
  σ_le : F.t.σ ≤ 1 / 2
  U : ContDiffOn ℝ 1 (normalizedExtension F.U) (ambientChart (chart F.t.τ))
  S : ∀ x, ContDiffOn ℝ 1 (normalizedExtension (fun V => (F.S V x : Amb n)))
    (ambientChart (chart (4 * F.t.τ)))
  Z : ContDiffOn ℝ 1 (normalizedExtension (fun r => F.Z (splitState r)))
    (ambientChart (splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ))))
  Zpos : ∀ r ∈ chart F.t.τ ×ˢ chart (4 * F.t.τ), 0 < F.Z r
  mean : ∀ q ∈ (chart F.t.τ : Set (Config g.X n)), ∀ Y, g.mean F.φ q Y ≠ 0

theorem Frozen.Smooth.σ_pos {F : Frozen g n} (hF : F.Smooth) : 0 < F.t.σ :=
  hF.tests.2.2.2.2.2.2.2.2.2.2.1

/-- The coarse fields at which the centres are smooth and the wall tests keep the fine field
in the chart. -/
def Frozen.Good (F : Frozen g n) (V : Config g.Y n) : Prop :=
  V ∈ chart (4 * F.t.τ) ∧
    ∀ q : Config g.X n, (∀ x, residualChord q (F.S V) x ≤ 2 * F.t.σ) → q ∈ chart F.t.τ

/-- The unit spins of an ambient configuration. -/
noncomputable def units {X : Type*} (v : X → Amb n) (hv : ∀ x, v x ≠ 0) : Config X n :=
  fun x => unitSpin (v x) (hv x)

theorem coe_units {X : Type*} (v : X → Amb n) (hv : ∀ x, v x ≠ 0) (x : X) :
    (units v hv x : Amb n) = hat (v x) := rfl

theorem hat_of_unit {v : Amb n} (hv : ‖v‖ = 1) : hat v = v := by
  simp [hat, hv]

theorem norm_hat {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 :=
  norm_eq_of_mem_sphere (unitSpin v hv)

theorem units_coe {X : Type*} (q : Config X n) :
    units (fun x => (q x : Amb n)) (coe_nonzero q) = q := by
  funext x
  exact Subtype.ext (hat_of_unit (norm_eq_of_mem_sphere (q x)))

theorem mem_ambientChart_iff {X : Type*} {D : Set (Config X n)} {v : X → Amb n}
    (hv : ∀ x, v x ≠ 0) : v ∈ ambientChart D ↔ units v hv ∈ D :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩

theorem normalizedExtension_units {X E : Type*} [Zero E] (U : Config X n → E)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) : normalizedExtension U v = U (units v hv) := by
  unfold normalizedExtension
  rw [dite_eq_left hv]
  rfl

theorem contDiffAt_hat_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Amb n} {p : E} (hf : ContDiffAt ℝ 1 f p) (h : f p ≠ 0) :
    ContDiffAt ℝ 1 (fun p => hat (f p)) p := by
  unfold hat
  exact ((hf.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hf

/-- Charts of small chords are open. -/
theorem isOpen_ambientChart_chart {R : ℕ} [NeZero R] (τ : ℝ) :
    IsOpen (ambientChart (chart τ : Set (Config (Site R R) n))) := by
  have h0 : IsOpen {v : Site R R → Amb n | ∀ x, v x ≠ 0} := isOpen_nonzero
  have hc : ∀ x : Site R R,
      ContinuousOn (fun v : Site R R → Amb n => hat (v x)) {v | ∀ x, v x ≠ 0} := by
    intro x v hv
    exact (contDiffAt_hat_comp (contDiff_apply ℝ (Amb n) x).contDiffAt
      (hv x)).continuousAt.continuousWithinAt
  have hs : ambientChart (chart τ : Set (Config (Site R R) n))
      = ⋂ e : Bond R, {v : Site R R → Amb n | ∀ x, v x ≠ 0}
        ∩ (fun v => ‖hat (v e.1) - hat (v e.tip)‖) ⁻¹' Iio τ := by
    ext v
    simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
    constructor
    · rintro ⟨hv, h⟩ e
      exact ⟨hv, h e⟩
    · intro h
      have hv : ∀ x, v x ≠ 0 := (h ((0, 0), 0)).1
      exact ⟨hv, fun e => (h e).2⟩
  rw [hs]
  exact isOpen_iInter_of_finite fun e =>
    ((hc e.1).sub (hc e.tip)).norm.isOpen_inter_preimage h0 isOpen_Iio

section weight

variable (F : Frozen g n) (B : Finset g.Y) (V' w : g.Y → Amb n)

/-- The free sites of the patch. -/
abbrev Free (g : Grid) (B : Finset g.Y) : Type := freeSites g B

/-- The coarse field on the line. -/
def line (s : ℝ) : g.Y → Amb n := fun Y => V' Y + s • w Y

/-- The centres in ambient coordinates. -/
noncomputable def centre (s : ℝ) (x : g.X) : Amb n :=
  normalizedExtension (fun V => (F.S V x : Amb n)) (line V' w s)

/-- The fine field: free spins inside the patch, centres outside. -/
noncomputable def fill (p : ℝ × (Free g B → Amb n)) : g.X → Amb n := fun x =>
  if h : x ∈ freeSites g B then p.2 ⟨x, h⟩ else centre F V' w p.1 x

/-- Half the squared residual at a free site. -/
noncomputable def sigma (x : Free g B) (p : ℝ × (Free g B → Amb n)) : ℝ :=
  ‖hat (p.2 x) - centre F V' w p.1 x.1‖ ^ 2 / 2

/-- The block means in ambient coordinates. -/
noncomputable def meanA (u : g.X → Amb n) (Y : g.Y) : Amb n :=
  ∑ x, g.Q F.φ Y x • hat (u x)

/-- The energy of the pinned density, less its value at the centres. -/
noncomputable def energy (p : ℝ × (Free g B → Amb n)) : ℝ :=
  normalizedExtension F.U (fill F B V' w p)
    - normalizedExtension F.U (centre F V' w p.1)
    + ∑ Y ∈ B, ‖hat (line V' w p.1 Y) - hat (meanA F (fill F B V' w p) Y)‖ ^ 2 / 2
    + F.t.ζ * ∑ x : Free g B, penaltyAt F.t (F.t.kpen * F.t.δ) (sigma F B V' w x p)

/-- The logarithm of the history factor in ambient coordinates. -/
noncomputable def logZ (u : g.X → Amb n) (y : g.Y → Amb n) : ℝ :=
  Real.log (normalizedExtension (fun r => F.Z (splitState r)) (Sum.elim u y))

/-- The smooth part of the exponent. -/
noncomputable def delta (p : ℝ × (Free g B → Amb n)) : ℝ :=
  -F.b * energy F B V' w p + logZ F (fill F B V' w p) (line V' w p.1)
    - logZ F (centre F V' w p.1) (line V' w p.1)

/-- The fine field lies in the chart. -/
def Inside (p : ℝ × (Free g B → Amb n)) : Prop :=
  fill F B V' w p ∈ ambientChart (chart F.t.τ)

/-- The normalized weight. -/
noncomputable def ww (p : ℝ × (Free g B → Amb n)) : ℝ := by
  classical
  exact if Inside F B V' w p then
    (∏ x : Free g B, wallFactor F.t (sigma F B V' w x p)) * Real.exp (delta F B V' w p)
  else 0

/-- The part of the weight on the wall of one free site. -/
noncomputable def qx (x : Free g B) (p : ℝ × (Free g B → Amb n)) : ℝ := by
  classical
  exact if Inside F B V' w p then
    Real.exp (delta F B V' w p) * (-deriv (wallFactor F.t) (sigma F B V' w x p))
      * ∏ x' ∈ Finset.univ.erase x, wallFactor F.t (sigma F B V' w x' p)
  else 0

theorem ww_nonneg (p) : 0 ≤ ww F B V' w p := by
  classical
  unfold ww
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => wallFactor_nonneg _ _) (Real.exp_nonneg _)
  · exact le_rfl

theorem qx_nonneg (hF : F.Smooth) (x) (p) : 0 ≤ qx F B V' w x p := by
  classical
  unfold qx
  split_ifs
  · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) ?_)
      (Finset.prod_nonneg fun _ _ => wallFactor_nonneg _ _)
    exact neg_nonneg.2 (deriv_wallFactor_nonpos hF.tests _)
  · exact le_rfl

/-- An interval of line parameters with good coarse fields. -/
structure GoodLine (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  ne : ∀ s ∈ I, ∀ Y, line V' w s Y ≠ 0
  good : ∀ s (hs : s ∈ I), F.Good (units (line V' w s) (ne s hs))

variable {F B V' w} {I : Set ℝ}

/-- The domain of the weight. -/
def Dom (B : Finset g.Y) (n : ℕ) (I : Set ℝ) : Set (ℝ × (Free g B → Amb n)) :=
  {p | p.1 ∈ I ∧ ∀ x, p.2 x ≠ 0}

theorem isOpen_dom (hI : IsOpen I) : IsOpen (Dom (g := g) B n I) := by
  have : Dom (g := g) B n I = Prod.fst ⁻¹' I ∩ Prod.snd ⁻¹' {u | ∀ x, u x ≠ 0} := rfl
  rw [this]
  exact (hI.preimage continuous_fst).inter (isOpen_nonzero.preimage continuous_snd)

theorem contDiff_line : ContDiff ℝ 1 (line V' w) := by
  unfold line
  exact contDiff_pi.2 fun Y => contDiff_const.add (contDiff_id.smul contDiff_const)

theorem centre_eq (L : GoodLine F V' w I) {s : ℝ} (hs : s ∈ I) (x : g.X) :
    centre F V' w s x = (F.S (units (line V' w s) (L.ne s hs)) x : Amb n) :=
  normalizedExtension_units _ (L.ne s hs)

theorem norm_centre (L : GoodLine F V' w I) {s : ℝ} (hs : s ∈ I) (x : g.X) :
    ‖centre F V' w s x‖ = 1 := by
  rw [centre_eq L hs]
  exact norm_eq_of_mem_sphere _

theorem contDiffAt_centre (hF : F.Smooth) (L : GoodLine F V' w I) {s : ℝ} (hs : s ∈ I)
    (x : g.X) : ContDiffAt ℝ 1 (fun s => centre F V' w s x) s := by
  have hm : line V' w s ∈ ambientChart (chart (4 * F.t.τ)) :=
    (mem_ambientChart_iff (L.ne s hs)).2 (L.good s hs).1
  exact ((hF.S x).contDiffAt
    ((isOpen_ambientChart_chart _).mem_nhds hm)).comp s contDiff_line.contDiffAt

theorem fill_ne (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I) (x : g.X) :
    fill F B V' w p x ≠ 0 := by
  unfold fill
  split_ifs with h
  · exact hp.2 _
  · rw [← norm_ne_zero_iff, norm_centre L hp.1]
    exact one_ne_zero

theorem contDiffAt_fill (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I) :
    ContDiffAt ℝ 1 (fill F B V' w) p := by
  refine contDiffAt_pi.2 fun x => ?_
  unfold fill
  split_ifs with h
  · exact ((contDiff_apply ℝ (Amb n) (⟨x, h⟩ : Free g B)).comp contDiff_snd).contDiffAt
  · exact (contDiffAt_centre hF L hp.1 x).comp p contDiffAt_fst

theorem contDiffAt_sigma (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (x : Free g B) : ContDiffAt ℝ 1 (sigma F B V' w x) p := by
  unfold sigma
  refine (ContDiffAt.norm_sq ℝ (ContDiffAt.sub ?_ ?_)).div_const 2
  · exact contDiffAt_hat_comp (contDiffAt_pi.1 contDiffAt_snd x) (hp.2 x)
  · exact (contDiffAt_centre hF L hp.1 x.1).comp p contDiffAt_fst

theorem meanA_eq {u : g.X → Amb n} (hu : ∀ x, u x ≠ 0) (Y : g.Y) :
    meanA F u Y = g.mean F.φ (units u hu) Y := rfl

theorem contDiffAt_delta (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (hin : Inside F B V' w p) : ContDiffAt ℝ 1 (delta F B V' w) p := by
  have hfill := contDiffAt_fill (B := B) hF L hp
  have hfne := fill_ne (B := B) L hp
  have hline : ContDiffAt ℝ 1 (fun p : ℝ × (Free g B → Amb n) => line V' w p.1) p :=
    contDiff_line.contDiffAt.comp p contDiffAt_fst
  have hcen : ContDiffAt ℝ 1 (fun p : ℝ × (Free g B → Amb n) => centre F V' w p.1) p :=
    contDiffAt_pi.2 fun x => (contDiffAt_centre hF L hp.1 x).comp p contDiffAt_fst
  have hVne := L.ne p.1 hp.1
  have hS := (L.good p.1 hp.1).1
  have hSne : ∀ x, centre F V' w p.1 x ≠ 0 := fun x => by
    rw [← norm_ne_zero_iff, norm_centre L hp.1]
    exact one_ne_zero
  have hSu : units (centre F V' w p.1) hSne
      = F.S (units (line V' w p.1) hVne) := by
    funext x
    refine Subtype.ext ?_
    rw [coe_units, hat_of_unit (norm_centre L hp.1 x), centre_eq L hp.1]
  have hSτ : F.S (units (line V' w p.1) hVne) ∈ chart F.t.τ := by
    refine (L.good p.1 hp.1).2 _ fun x => ?_
    simp only [residualChord, sub_self, norm_zero]
    exact mul_nonneg zero_le_two hF.σ_pos.le
  have hSin : centre F V' w p.1 ∈ ambientChart (chart F.t.τ) :=
    (mem_ambientChart_iff hSne).2 (hSu ▸ hSτ)
  have hU : ∀ v : ℝ × (Free g B → Amb n) → g.X → Amb n, ContDiffAt ℝ 1 v p →
      v p ∈ ambientChart (chart F.t.τ) →
      ContDiffAt ℝ 1 (fun p => normalizedExtension F.U (v p)) p := fun v hv hm =>
    (hF.U.contDiffAt ((isOpen_ambientChart_chart _).mem_nhds hm)).comp p hv
  have hZ : ∀ v : ℝ × (Free g B → Amb n) → g.X → Amb n, ContDiffAt ℝ 1 v p →
      ∀ hvne : ∀ x, v p x ≠ 0, units (v p) hvne ∈ chart F.t.τ →
      ContDiffAt ℝ 1 (fun p => logZ F (v p) (line V' w p.1)) p := by
    intro v hv hvne hm
    have hj : ContDiffAt ℝ 1 (fun p : ℝ × (Free g B → Amb n) =>
        (Sum.elim (v p) (line V' w p.1) : g.X ⊕ g.Y → Amb n)) p := by
      refine contDiffAt_pi.2 fun z => ?_
      rcases z with x | Y
      · exact contDiffAt_pi.1 hv x
      · exact contDiffAt_pi.1 hline Y
    have hne : ∀ z, (Sum.elim (v p) (line V' w p.1) : g.X ⊕ g.Y → Amb n) z ≠ 0 := by
      rintro (x | Y)
      · exact hvne x
      · exact hVne Y
    have hmem : units _ hne ∈ splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ)) := by
      exact ⟨hm, hS⟩
    have hopen : IsOpen (ambientChart
        (splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ)) : Set (Config (g.X ⊕ g.Y) n))) := by
      have : ambientChart (splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ))
            : Set (Config (g.X ⊕ g.Y) n))
          = (fun z x => z (Sum.inl x)) ⁻¹' ambientChart (chart F.t.τ)
            ∩ (fun z Y => z (Sum.inr Y)) ⁻¹' ambientChart (chart (4 * F.t.τ)) := by
        ext z
        constructor
        · rintro ⟨hz, h1, h2⟩
          exact ⟨⟨fun x => hz _, h1⟩, ⟨fun Y => hz _, h2⟩⟩
        · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
          refine ⟨?_, h1', h2'⟩
          rintro (x | Y)
          · exact h1 x
          · exact h2 Y
      rw [this]
      exact ((isOpen_ambientChart_chart _).preimage (by fun_prop)).inter
        ((isOpen_ambientChart_chart _).preimage (by fun_prop))
    have h1 := (hF.Z.contDiffAt (hopen.mem_nhds ((mem_ambientChart_iff hne).2 hmem))).comp p hj
    refine h1.log ?_
    change normalizedExtension (fun r => F.Z (splitState r))
      (Sum.elim (v p) (line V' w p.1)) ≠ 0
    rw [normalizedExtension_units _ hne]
    exact (hF.Zpos _ hmem).ne'
  have hfin : units (fill F B V' w p) hfne ∈ chart F.t.τ := (mem_ambientChart_iff hfne).1 hin
  have hmean : ∀ Y, ContDiffAt ℝ 1 (fun p => hat (meanA F (fill F B V' w p) Y)) p := by
    intro Y
    have h1 : ContDiffAt ℝ 1 (fun p => meanA F (fill F B V' w p) Y) p := by
      unfold meanA
      refine ContDiffAt.sum fun x _ => ?_
      exact (contDiffAt_hat_comp (contDiffAt_pi.1 hfill x) (hfne x)).const_smul (g.Q F.φ Y x)
    refine contDiffAt_hat_comp h1 ?_
    rw [meanA_eq hfne]
    exact hF.mean _ hfin Y
  have henergy : ContDiffAt ℝ 1 (energy F B V' w) p := by
    unfold energy
    refine (((hU _ hfill hin).sub (hU _ hcen hSin)).add (ContDiffAt.sum fun Y _ => ?_)).add
      (contDiffAt_const.mul (ContDiffAt.sum fun x _ => ?_))
    · refine (ContDiffAt.norm_sq ℝ (ContDiffAt.sub ?_ (hmean Y))).div_const 2
      exact contDiffAt_hat_comp (contDiffAt_pi.1 hline Y) (hVne Y)
    · exact (contDiff_penaltyAt _ _).contDiffAt.comp p (contDiffAt_sigma hF L hp x)
  unfold delta
  exact ((contDiffAt_const.mul henergy).add (hZ _ hfill hfne hfin)).sub
    (hZ _ hcen hSne (hSu ▸ hSτ))

/-- Outside the chart some free site is beyond its wall. -/
theorem exists_wall (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (hin : ¬ Inside F B V' w p) : ∃ x : Free g B, 2 * F.t.σ ^ 2 < sigma F B V' w x p := by
  by_contra h
  push Not at h
  refine hin ((mem_ambientChart_iff (fill_ne L hp)).2 ?_)
  refine (L.good p.1 hp.1).2 _ fun x => ?_
  rw [residualChord, coe_units]
  unfold fill
  split_ifs with hx
  · have h1 := h ⟨x, hx⟩
    unfold sigma at h1
    change ‖hat (p.2 ⟨x, hx⟩) - (F.S (units (line V' w p.1) (L.ne p.1 hp.1)) x : Amb n)‖ ≤ _
    rw [← centre_eq L hp.1]
    have hσ := hF.σ_pos
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith
  · rw [hat_of_unit (norm_centre L hp.1 x), centre_eq L hp.1, sub_self, norm_zero]
    exact mul_nonneg zero_le_two hF.σ_pos.le

end weight

end SigmaModel.CalCancelFirstDerivative
