module

public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Critical.RY2

/-!
# YMFlow.Lib.Critical.RY3

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.ActT`
- `YMFlow.M3.Proofs.FieldEnergyS.ActJ`
- `YMFlow.M3.Proofs.FieldEnergyS.VertP`
- `YMFlow.M3.Proofs.FieldEnergyS.VertB`
- `YMFlow.M3.Proofs.FieldEnergyS.DLoc`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.ActT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (phiT Gc rB rv)
open YMFlow.Lib.Torus (tTerm UL)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Positions -/

theorem tau_pt {L : ℕ+} (y : Pt ℤ) (x : Pt (Torus L)) : proj L (y + liftPt x) = proj L y + x := by
  rw [YMFlow.Lib.Misc.proj_add]
  congr 1
  funext k
  simp [proj, liftPt]

theorem pdist_tau_center {L : ℕ+} (y : Pt ℤ) (x : Pt (Torus L)) : pdist x (proj L (y + liftPt x)) ≤ pdist y 0 := by
  rw [tau_pt, YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps]
  have h := YMFlow.Lib.LatticeSym.pdist_proj_le L y 0
  have h0 : proj L (0 : Pt ℤ) = 0 := by funext k; simp [proj]
  rw [h0] at h
  refine le_trans (le_of_eq ?_) h
  unfold pdist; simp

theorem pdist_tau_zero {L : ℕ+} (y : Pt ℤ) (x : Pt (Torus L)) :
    pdist (proj L (y + liftPt x)) 0 ≤ pdist y 0 + pdist x 0 := by
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (proj L (y + liftPt x)) x 0
  have h2 := pdist_tau_center y x
  rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps] at h2
  omega

/-! ## The terms -/

/-- The directions of a term. -/
def bT {L : ℕ+} (x : Pt (Torus L)) (S : Finset (Link ℤ)) {d : ℕ} (es : Fin d → Link (Torus L)) (Ys : Fin d → Lie N) :
    Fin d → (S → Lie N) × (S → Lie N) := fun r => (piX x S (atLink (es r) (Ys r)), 0)

theorem norm_bT_le {L : ℕ+} (x : Pt (Torus L)) (S : Finset (Link ℤ)) {d : ℕ} (es : Fin d → Link (Torus L))
    (Ys : Fin d → Lie N) (r : Fin d) : ‖bT x S es Ys r‖ ≤ ‖Ys r‖ := by
  unfold bT
  rw [Prod.norm_def, norm_zero]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_) (norm_nonneg _)
  show ‖piX x S (atLink (es r) (Ys r)) l‖ ≤ _
  rw [YMFlow.Lib.OneStep.piX_apply]
  unfold atLink
  by_cases h : projLink L (l.1.1 + liftPt x, l.1.2) = es r
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, norm_zero]; exact norm_nonneg _

theorem bT_eq_zero {L : ℕ+} (x : Pt (Torus L)) (S : Finset (Link ℤ)) {d : ℕ} (es : Fin d → Link (Torus L))
    (Ys : Fin d → Lie N) (r : Fin d) (h : ∀ l ∈ S, projLink L (l.1 + liftPt x, l.2) ≠ es r) : bT x S es Ys r = 0 := by
  unfold bT
  refine Prod.ext (funext fun l => ?_) rfl
  show piX x S (atLink (es r) (Ys r)) l = 0
  rw [YMFlow.Lib.OneStep.piX_apply]
  exact Pi.single_eq_of_ne (h l.1 l.2) _

/-- A term of the action at `exp(A)exp(B)`. -/
theorem tTerm_Gc (W : LocalTerms N c Cj) {L : ℕ+} (x : Pt (Torus L)) (S : Finset (Link ℤ))
    (A B : Field (Torus L) (Lie N)) :
    tTerm W.a L x S (expMul A (expField B)) = Gc (W.a S) S 1 (piX x S A, piX x S B) := by
  unfold tTerm Gc
  apply W.dep S
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, periodic, expMul, extendZero, dif_pos hl', YMFlow.Lib.OneStep.piX_apply, Pi.one_apply, mul_one,
    expField]

/-- The derivatives of a term are `phiT`. -/
theorem tTerm_phiT (W : LocalTerms N c Cj) {L : ℕ+} (x : Pt (Torus L)) (S : Finset (Link ℤ))
    (B : Field (Torus L) (Lie N)) {d : ℕ} (es : Fin d → Link (Torus L)) (Ys : Fin d → Lie N)
    (hD : ContDiffAt ℝ d (Gc (W.a S) S (1 : Field ℤ (SU N))) (0, piX x S B)) :
    dirDeriv (fun A => tTerm W.a L x S (expMul A (expField B))) 0 es Ys =
      phiT (W.a S) S 1 (bT x S es Ys) (piX x S B) := by
  set Λ : (Fin d → ℝ) →L[ℝ] (S → Lie N) × (S → Lie N) :=
    (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N)).comp ((piX x S).comp (sliceT es Ys))
  have hf : (fun t : Fin d → ℝ => tTerm W.a L x S (expMul ((0 : Field (Torus L) (Lie N)) +
      ∑ i, t i • atLink (es i) (Ys i)) (expField B))) = fun t => Gc (W.a S) S 1 (((0 : S → Lie N), piX x S B) + Λ t) := by
    funext t
    rw [tTerm_Gc, zero_add, ← sliceT_apply]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [Λ]
  have hD' : ContDiffAt ℝ d (Gc (W.a S) S (1 : Field ℤ (SU N))) (((0 : S → Lie N), piX x S B) + Λ 0) := by
    rw [map_zero, add_zero]; exact hD
  unfold dirDeriv
  rw [hf, YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine Λ hD', map_zero, add_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold phiT
  congr 1
  funext i
  have h1 : sliceT es Ys (Pi.single i 1) = atLink (es i) (Ys i) := by
    rw [sliceT_apply, Finset.sum_eq_single i (fun r' _ h' => by simp [h']) (by simp)]
    simp
  simp only [Λ, ContinuousLinearMap.comp_apply, h1, bT]
  rfl

/-- The action with the points restricted by `χ`. -/
def onX (W : LocalTerms N c Cj) {L : ℕ+} (χ : Pt (Torus L) → Prop) (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ x, if χ x then ∑' S, tTerm W.a L x S U else 0

/-- The derivatives of the action, term by term. -/
theorem dirDeriv_onX (W : LocalTerms N c Cj) {L : ℕ+} (χ : Pt (Torus L) → Prop) (U : Field (Torus L) (SU N)) {d : ℕ}
    (es : Fin d → Link (Torus L)) (Ys : Fin d → Lie N) :
    (∀ x, Summable fun S => dirDeriv (fun A => tTerm W.a L x S (expMul A U)) 0 es Ys) ∧
    dirDeriv (fun A => onX W χ (expMul A U)) 0 es Ys =
      ∑ x, if χ x then ∑' S, dirDeriv (fun A => tTerm W.a L x S (expMul A U)) 0 es Ys else 0 := by
  set ι := YMFlow.Lib.Misc.iotaU (N := N) L
  have hx : ∀ a : Field (Torus L) (Lie N), extendZero (UL L) (ι a) = a := fun a => by
    funext e; simp [extendZero, ι, YMFlow.Lib.Misc.iotaU]
  have ht : ∀ x S, (fun A => tTerm W.a L x S (expMul A U)) = chart (tTerm W.a L x S) (UL L) U ∘ ι := fun x S => by
    funext A; simp only [Function.comp_apply, chart, hx]
  have hct : ∀ x S, ContDiffAt ℝ d (chart (tTerm W.a L x S) (UL L) U) 0 := fun x S =>
    (YMFlow.Lib.Torus.isCk_tTerm W x S U).of_le (by exact_mod_cast le_top)
  have hcomp : ∀ {g : (UL L → Lie N) → ℝ}, ContDiffAt ℝ d g 0 →
      dirDeriv (g ∘ ι) 0 es Ys = iteratedFDeriv ℝ d g 0 fun r => ι (atLink (es r) (Ys r)) := fun {g} hg => by
    have hg' : ContDiffAt ℝ d g (ι 0) := by rw [map_zero]; exact hg
    rw [dirDeriv_eq_iter (hg'.comp (0 : Field (Torus L) (Lie N)) ι.contDiff.contDiffAt),
      YMFlow.Lib.Taylor.iteratedFDeriv_comp_right_at ι hg' le_rfl, map_zero]
    rfl
  have hS : ∀ x, Summable fun S => iteratedFDeriv ℝ d (chart (tTerm W.a L x S) (UL L) U) 0 := fun x =>
    ((YMFlow.Lib.Torus.torus_series W x U).2.2 d).of_norm
  have hsum : ∀ x, Summable fun S => dirDeriv (fun A => tTerm W.a L x S (expMul A U)) 0 es Ys := fun x => by
    refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => UL L → Lie N) ℝ
      fun r => ι (atLink (es r) (Ys r))).summable (hS x)).congr fun S => ?_
    rw [ht, hcomp (hct x S)]; rfl
  refine ⟨hsum, ?_⟩
  set g : Pt (Torus L) → (UL L → Lie N) → ℝ := fun x b => ∑' S, chart (tTerm W.a L x S) (UL L) U b
  have hg : ∀ x, ContDiffAt ℝ d (g x) 0 := fun x => (YMFlow.Lib.Torus.torus_series W x U).1 d
  have hgx : ∀ x, dirDeriv (g x ∘ ι) 0 es Ys = ∑' S, dirDeriv (fun A => tTerm W.a L x S (expMul A U)) 0 es Ys :=
    fun x => by
    rw [hcomp (hg x), (YMFlow.Lib.Torus.torus_series W x U).2.1 d, ContinuousMultilinearMap.tsum_eval (hS x)]
    exact tsum_congr fun S => by rw [ht, hcomp (hct x S)]
  have he : (fun A => onX W χ (expMul A U)) = (fun b => ∑ x, if χ x then g x b else 0) ∘ ι := by
    funext A
    simp only [onX, Function.comp_apply, g, chart, hx]
  have hg' : ∀ x, ContDiffAt ℝ d (fun b => if χ x then g x b else 0) 0 := fun x => by
    by_cases h : χ x
    · simp only [if_pos h]; exact hg x
    · simp only [if_neg h]; exact contDiffAt_const
  rw [he, hcomp (ContDiffAt.sum fun x _ => hg' x), iteratedFDeriv_fun_sum_apply fun x _ => hg' x,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : χ x
  · simp only [if_pos h]
    rw [← hgx x, hcomp (hg x)]
  · simp only [if_neg h]
    simp

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.ActJ`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (phiT Gc rB rv)
open YMFlow.Lib.Torus (tTerm UL)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## The weights -/

theorem summable_hW (W : LocalTerms N c Cj) (k j : ℕ) : Summable (hWg W k j) := by
  have hs := ENNReal.summable_toReal (YMFlow.Lib.OneStep.weighted_ne_top W j)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (hWg_nonneg W k j) (fun S => ?_) (hs.mul_left (YMFlow.Lib.Series.powA k (c / 2)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hd : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have h1 := YMFlow.Lib.Series.pow_exp_le k (c := c / 2) (by positivity) hd
  have h2 : Real.exp (-(c / 2 / 2 * (dOrigin S : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hp := YMFlow.Lib.Series.powA_nonneg k (c := c / 2) (by positivity)
  have h3 : (1 + (dOrigin S : ℝ)) ^ k * Real.exp (-(c / 2 * dOrigin S)) ≤ YMFlow.Lib.Series.powA k (c / 2) :=
    h1.trans (mul_le_of_le_one_right hp h2)
  have e1 : Real.exp (c / 2 * dOrigin S) = Real.exp (-(c / 2 * dOrigin S)) * Real.exp (c * dOrigin S) := by
    rw [← Real.exp_add]; ring_nf
  unfold hWg
  rw [e1, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- `(1 + d(S))^k ‖a_S‖_{C^j}`. -/
def wh (W : LocalTerms N c Cj) (k j : ℕ) (S : Finset (Link ℤ)) : ℝ :=
  (1 + (dOrigin S : ℝ)) ^ k * (cNorm (W.a S) S j).toReal

theorem wh_nonneg (W : LocalTerms N c Cj) (k j : ℕ) (S : Finset (Link ℤ)) : 0 ≤ wh W k j S := by
  unfold wh; positivity

theorem wh_exp_le (W : LocalTerms N c Cj) (k j : ℕ) (S : Finset (Link ℤ)) {t : ℝ} (ht : t ≤ c / 2 * dOrigin S) :
    wh W k j S * Real.exp t ≤ hWg W k j S := by
  unfold wh hWg
  calc _ = (1 + (dOrigin S : ℝ)) ^ k * Real.exp t * (cNorm (W.a S) S j).toReal := by ring
    _ ≤ _ := by gcongr

theorem summable_wh (W : LocalTerms N c Cj) (k j : ℕ) : Summable (wh W k j) := by
  refine Summable.of_nonneg_of_le (wh_nonneg W k j) (fun S => ?_) (summable_hW W k j)
  have hc := W.c_pos
  have := wh_exp_le W k j S (t := 0) (by positivity)
  simpa using this

/-- The constants of the terms. -/
theorem act_consts (d : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    (∀ W : LocalTerms N c Cj, WTB W d 2 δ C) ∧ WJ N d δ := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := YMFlow.Lib.Taylor.wterm_bound (N := N) (c := c) (Cj := Cj) d 2
  obtain ⟨δ', C', hδ', hC', hJ⟩ := YMFlow.Lib.Taylor.jet_bound (N := N) d
  exact ⟨min δ δ', C, lt_min hδ hδ', hC, fun W S U₀ β v₀ hv => hW W S U₀ β v₀ (hv.trans_le (min_le_left _ _)),
    fun S f hd hs U₀ a₀ ha => (hJ S f hd hs U₀ a₀ (ha.trans_le (min_le_right _ _))).1⟩

/-! ## One torus -/

/-- The links of the labels. -/
def lk {R : Type} {d : ℕ} (is : Fin d → Link R × LieIdx N) : Fin d → Link R := fun r => (is r).1

/-- The directions of the labels. -/
def bs {R : Type} {d : ℕ} (is : Fin d → Link R × LieIdx N) : Fin d → Lie N := fun r => lieBasis N (is r).2

theorem norm_bs {R : Type} {d : ℕ} (is : Fin d → Link R × LieIdx N) (r : Fin d) : ‖bs is r‖ = 1 :=
  (lieBasis N).orthonormal.1 _

/-- The coefficient of one term along a path with the coefficients `p`. -/
def wJ (W : LocalTerms N c Cj) {L : ℕ+} (χ : Pt (Torus L) → Prop) (p : ℕ → Field (Torus L) (Lie N)) (n : ℕ) {d : ℕ}
    (is : Fin d → FLabT L N) (x : Pt (Torus L)) (S : Finset (Link ℤ)) : ℝ :=
  if χ x then chJ (phiT (W.a S) S 1 (bT x S (lk is) (bs is))) (fun j => piX x S (p j)) n else 0

section OneTorus

variable {W : LocalTerms N c Cj} {L : ℕ+} {d : ℕ} {δ C : ℝ}

theorem prod_bT_le (x : Pt (Torus L)) (S : Finset (Link ℤ)) (is : Fin d → FLabT L N) :
    ∏ r, ‖bT x S (lk is) (bs is) r‖ ≤ 1 :=
  Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => (norm_bT_le _ _ _ _ _).trans (norm_bs is r).le

theorem phiT_bound (hW : WTB W d 2 δ C) (hC : 0 ≤ C) (x : Pt (Torus L)) (S : Finset (Link ℤ)) (is : Fin d → FLabT L N)
    (v : S → Lie N) (hv : ‖v‖ < δ) (j : ℕ) (hj : j ≤ 2) :
    ContDiffAt ℝ j (phiT (W.a S) S 1 (bT x S (lk is) (bs is))) v ∧
      ‖iteratedFDeriv ℝ j (phiT (W.a S) S 1 (bT x S (lk is) (bs is))) v‖ ≤ C * wh W (4 * (d + 2)) (d + 2) S := by
  obtain ⟨h1, h2⟩ := hW S 1 (bT x S (lk is) (bs is)) v hv j hj
  refine ⟨h1, h2.trans (mul_le_of_le_one_right (mul_nonneg hC (wh_nonneg W _ _ S)) (prod_bT_le x S is))⟩

/-- **The coefficients of a vertex along a path.** -/
theorem onX_vertex (hδ : 0 < δ) (hC : 0 ≤ C) (hW : WTB W d 2 δ C) (hJ : WJ N d δ) (χ : Pt (Torus L) → Prop)
    {γ : ℝ → Field (Torus L) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) (is : Fin d → FLabT L N) {n : ℕ}
    (hn : n ≤ 2) :
    ContDiffAt ℝ 2 (fun B : Field (Torus L) (Lie N) =>
        dirDeriv (fun A => onX W χ (expMul A (expField B))) 0 (lk is) (bs is)) 0 ∧
      taylorCoeff n (fun s => dirDeriv (fun A => onX W χ (expMul A (expField (γ s)))) 0 (lk is) (bs is)) =
        ∑ x, ∑' S, wJ W χ (jetV γ) n is x S := by
  set wt : Pt (Torus L) × Finset (Link ℤ) → ℝ := fun q => C * wh W (4 * (d + 2)) (d + 2) q.2
  have hwt : Summable wt := by
    have h1 : Summable fun q : Pt (Torus L) × Finset (Link ℤ) => |(1 : ℝ) * wh W (4 * (d + 2)) (d + 2) q.2| := by
      refine (Summable.mul_of_nonneg (f := fun _ : Pt (Torus L) => (1 : ℝ)) Summable.of_finite
        (summable_wh W (4 * (d + 2)) (d + 2)) (fun _ => zero_le_one) (wh_nonneg W _ _)).abs
    refine (h1.of_abs.mul_left C).congr fun q => ?_
    simp only [wt, one_mul]
  set φ : Pt (Torus L) × Finset (Link ℤ) → Field (Torus L) (Lie N) → ℝ := fun q B =>
    if χ q.1 then phiT (W.a q.2) q.2 1 (bT q.1 q.2 (lk is) (bs is)) (piX q.1 q.2 B) else 0
  have hpn : ∀ (x : Pt (Torus L)) S (B : Field (Torus L) (Lie N)), ‖B‖ < δ → ‖piX x S B‖ < δ := fun x S B hB =>
    (YMFlow.Lib.OneStep.norm_piX_apply_le x S B).trans_lt hB
  have hp1 : ∀ (x : Pt (Torus L)) S, ‖piX (N := N) x S‖ ≤ 1 := fun x S =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
      rw [one_mul]; exact YMFlow.Lib.OneStep.norm_piX_apply_le x S B
  have hφ : ∀ q B, ‖B‖ < δ → ∀ j : ℕ, j ≤ 2 → ContDiffAt ℝ j (φ q) B ∧ ‖iteratedFDeriv ℝ j (φ q) B‖ ≤ wt q := by
    rintro ⟨x, S⟩ B hB j hj
    by_cases hx : χ x
    · have e : φ (x, S) = phiT (W.a S) S 1 (bT x S (lk is) (bs is)) ∘ piX x S := by
        funext B; simp only [φ, if_pos hx, Function.comp_apply]
      obtain ⟨h1, h2⟩ := phiT_bound hW hC x S is _ (hpn x S B hB) j hj
      rw [e]
      refine ⟨h1.comp B (piX x S).contDiff.contDiffAt, ?_⟩
      rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_right_at (piX x S) h1 le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h2
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hp1 x S
    · have e : φ (x, S) = fun _ => 0 := by funext B; simp only [φ, if_neg hx]
      rw [e]
      refine ⟨contDiffAt_const, ?_⟩
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC (wh_nonneg W _ _ _)
  have hval : ∀ B : Field (Torus L) (Lie N), ‖B‖ < δ →
      dirDeriv (fun A => onX W χ (expMul A (expField B))) 0 (lk is) (bs is) = ∑' q, φ q B := fun B hB => by
    obtain ⟨hs, he⟩ := dirDeriv_onX W χ (expField B) (lk is) (bs is)
    have e1 : ∀ x S, dirDeriv (fun A => tTerm W.a L x S (expMul A (expField B))) 0 (lk is) (bs is) =
        phiT (W.a S) S 1 (bT x S (lk is) (bs is)) (piX x S B) := fun x S =>
      tTerm_phiT W x S B (lk is) (bs is) (hJ S (W.a S) (W.dep S) (W.smooth S) 1 _ (hpn x S B hB))
    simp only [e1] at hs he
    rw [he]
    have hsq : Summable fun q => φ q B := Summable.of_norm_bounded hwt fun q => by
      have := (hφ q B hB 0 (by norm_num)).2
      rwa [norm_iteratedFDeriv_zero] at this
    rw [hsq.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : χ x
    · simp only [φ, if_pos hx]
    · simp only [φ, if_neg hx, tsum_zero]
  have hev : (fun B : Field (Torus L) (Lie N) => dirDeriv (fun A => onX W χ (expMul A (expField B))) 0 (lk is) (bs is))
      =ᶠ[𝓝 0] fun B => ∑' q, φ q B := by
    filter_upwards [Metric.ball_mem_nhds (0 : Field (Torus L) (Lie N)) hδ] with B hB
    exact hval B (by simpa using hB)
  obtain ⟨hc, hj⟩ := chJ_tsum hδ hwt hφ (jetV γ) hn
  have hc' := hc.congr_of_eventuallyEq hev
  refine ⟨hc', ?_⟩
  rw [tc_chJ (φ := fun B : Field (Torus L) (Lie N) =>
    dirDeriv (fun A => onX W χ (expMul A (expField B))) 0 (lk is) (bs is)) hc' hγ h0 hn, chJ_congr hev, hj]
  have hterm : ∀ q, chJ (φ q) (jetV γ) n = wJ W χ (jetV γ) n is q.1 q.2 := by
    rintro ⟨x, S⟩
    by_cases hx : χ x
    · have e : φ (x, S) = fun B => phiT (W.a S) S 1 (bT x S (lk is) (bs is)) (piX x S B) := by
        funext B; simp only [φ, if_pos hx]
      rw [e]
      simp only [wJ, if_pos hx]
      exact chJ_comp (piX x S) (phiT_bound hW hC x S is 0 (by simpa using hδ) 2 le_rfl).1 _ hn
    · have e : φ (x, S) = fun _ => 0 := by funext B; simp only [φ, if_neg hx]
      rw [e]
      simp only [wJ, if_neg hx]
      interval_cases n <;> simp [chJ]
  have hsj : Summable fun q => chJ (φ q) (jetV γ) n := by
    set P := ‖jetV γ 1‖ + ‖jetV γ 2‖
    refine Summable.of_norm_bounded ((hwt.mul_left 2).mul_right ((1 + P) ^ 2)) fun q => ?_
    rw [Real.norm_eq_abs]
    refine abs_chJ_le (fun j hj => (hφ q 0 (by simpa using hδ) j hj).2) (by positivity) (fun j hj hj' => ?_) hn
    have h1 := norm_nonneg (jetV γ 1)
    have h2 := norm_nonneg (jetV γ 2)
    interval_cases j <;> simp only [P] <;> linarith
  rw [hsj.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ => tsum_congr fun S => hterm (x, S)

end OneTorus

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.VertP`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

section Rho

variable (K : Construction N ε) (X : Lie N)

/-- The boxes of the coarse links which see one of the links `e_r`. -/
def FU {d : ℕ} (es : Fin d → Link ℤ) : Finset (Link ℤ) :=
  Finset.univ.biUnion fun r => Fbox (es r) (K.R₀ * K.b)

/-- A coarse term of the derivative of order `d`. -/
def rTerm (V U : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) : ℝ :=
  dirDeriv (fun A => gρ K (V f) f.2 (translate (coarseZ K.b f.1) (expMul A U))) 0 es Ys

theorem rsl_XB_eq_zero {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) {f : Link ℤ} (hf : f ∉ FU K es) :
    rsl (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) es Ys = 0 := by
  ext1 τ
  rw [rsl, YMFlow.Lib.Taylor.sliceL_apply]
  have h : ∀ r, rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (es r) (Ys r) = 0 := fun r =>
    rv_SB_eq_zero K (es r) f (Ys r) fun h => hf (Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, h⟩)
  simp only [h, smul_zero, Finset.sum_const_zero]
  rfl

/-- The charts of the coarse terms seen by the slice are `C^d`. -/
def RGood (V U : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) : Prop :=
  ∀ f ∈ FU K es, ContDiffAt ℝ d
    (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)) 0

/-- **The split of the derivatives of `Φ`** of order `d ≥ 1`. -/
theorem phi_split_at (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) {d : ℕ} [NeZero d] (es : Fin d → Link ℤ)
    (Ys : Fin d → Lie N) (hρ : RGood K V U es) :
    dirDeriv (fun A => PhiDiffZ K W0 V U (expMul A U)) 0 es Ys =
      actionDerivZ W0.toLocalTerms U es Ys + ∑ f ∈ FU K es, rTerm K V U es Ys f := by
  set g : Link ℤ → (Fin d → ℝ) → ℝ := fun f τ =>
    chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)
      (rsl (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) es Ys τ)
  have hval : ∀ f τ, gρ K (V f) f.2 (translate (coarseZ K.b f.1)
      (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) = g f τ := fun f τ =>
    term_rsl (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K (V f) f.2) (coarseZ K.b f.1) U es Ys τ
  have hg0 : ∀ f, gρ K (V f) f.2 (translate (coarseZ K.b f.1) U) = g f 0 := fun f => by
    simp only [g, map_zero]
    exact (term_two_zero _ _ _ _).symm
  have hfun : (fun τ : Fin d → ℝ => PhiDiffZ K W0 V U
      (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) = fun τ =>
      W0.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U) +
        ∑ f ∈ FU K es, (g f τ - g f 0) := by
    funext τ
    unfold PhiDiffZ
    congr 1
    have e : ∀ f : Link ℤ, (YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1)
        (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)))⁻¹) -
        YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹)) = g f τ - g f 0 := fun f => by
      rw [← hval f τ, ← hg0 f]; rfl
    rw [tsum_congr e]
    refine tsum_eq_sum fun f hf => ?_
    simp only [g, rsl_XB_eq_zero K es Ys hf, zero_apply, sub_self]
  have hgc : ∀ f ∈ FU K es, ContDiffAt ℝ d (g f) 0 := fun f hf => by
    have h := hρ f hf
    have h' : ContDiffAt ℝ d (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U))
        (rsl (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) es Ys 0) := by rw [map_zero]; exact h
    exact h'.comp (0 : Fin d → ℝ) (rsl (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) es Ys).contDiff.contDiffAt
  have hgc' : ∀ f ∈ FU K es, ContDiffAt ℝ d (fun τ => g f τ - g f 0) 0 := fun f hf =>
    (hgc f hf).sub contDiffAt_const
  have hW := (diff_slice W0.toLocalTerms U es Ys d).1
  rw [← dirDeriv_diff W0.toLocalTerms U es Ys]
  unfold dirDeriv
  rw [hfun, fun_iteratedFDeriv_add_apply hW (ContDiffAt.sum hgc'), add_apply,
    iteratedFDeriv_fun_sum_apply hgc', sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun f hf => ?_
  unfold rTerm dirDeriv
  rw [show (fun t : Fin d → ℝ => gρ K (V f) f.2 (translate (coarseZ K.b f.1)
      (expMul ((0 : Field ℤ (Lie N)) + ∑ i, t i • atLink (es i) (Ys i)) U))) = g f from funext (hval f)]
  rw [fun_iteratedFDeriv_sub_apply (hgc f hf) contDiffAt_const, iteratedFDeriv_const_of_ne (NeZero.ne d)]
  simp

/-- The derivatives of `Rρ` at `A = X` in the links of the ball, in the coordinates `(t, v)`. -/
def Gd (d : ℕ) (i : Dir) : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) →
    ContinuousMultilinearMap ℝ (fun _ : Fin d =>
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ :=
  iteratedFDeriv ℝ d (Rρ K i X) ∘ jρ2 K

theorem contDiffAt_Gd (d : ℕ) (i : Dir) (n : ℕ) : ContDiffAt ℝ n (Gd K X d i) 0 := by
  have h1 : ContDiffAt ℝ n (iteratedFDeriv ℝ d (Rρ K i X)) (jρ2 K 0) := by
    rw [map_zero]
    exact (contDiffAt_Rρ K i X (n + d)).iteratedFDeriv_right (by push_cast; exact le_rfl)
  exact h1.comp (0 : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) (jρ2 K).contDiff.contDiffAt

/-- The directions of the derivative. -/
def βv {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) :
    Fin d → ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
  fun r => (0, βd (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) es Ys r)

/-- The line of the coarse term of `f`. -/
def wLine (f : Link ℤ) : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) :=
  (sA f, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))

theorem magField_sA (t : ℝ) (f : Link ℤ) : magField X t f = expSU ((t * sA f) • X) := by
  rw [show magField X t f = expSU (t • magA1 X f) from magField_eq_expMul X t f, magA1_eq_smul, smul_smul]

/-- The derivatives of a function of `(s, y)` in `y`. -/
theorem iter_slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F × E → ℝ} {s : F} {y : E} {d : ℕ}
    (hg : ContDiffAt ℝ d g (s, y)) (m : Fin d → E) :
    iteratedFDeriv ℝ d (fun y' => g (s, y')) y m = iteratedFDeriv ℝ d g (s, y) fun i => (0, m i) := by
  have e2 : (fun y' => g (s, y')) = fun y' => g ((s, 0) + ContinuousLinearMap.inr ℝ F E y') := by
    funext y'; simp
  have hp : ((s, (0 : E)) + ContinuousLinearMap.inr ℝ F E y) = (s, y) := by simp
  rw [e2, iteratedFDeriv_comp_affine (ContinuousLinearMap.inr ℝ F E) (by rw [hp]; exact hg), hp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact congrArg _ (funext fun i => by simp)

theorem rho_smooth {d : ℕ} {i : Dir} {s : ℝ} {y : (YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)}
    (p : Pt ℤ) (hR : ContDiffAt ℝ d (Rρ K i X) (s, y)) :
    ContDiffAt ℝ d (Gc (gρ K (expSU (s • X)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1)) y := by
  have h : ContDiffAt ℝ d (fun y' => Rρ K i X (s, y')) y :=
    hR.comp y ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
  exact h

theorem rho_iter {d : ℕ} {i : Dir} {s : ℝ} {y : (YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)}
    (p : Pt ℤ) (hR : ContDiffAt ℝ d (Rρ K i X) (s, y))
    (m : Fin d → (YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :
    iteratedFDeriv ℝ d (Gc (gρ K (expSU (s • X)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1)) y m =
      iteratedFDeriv ℝ d (Rρ K i X) (s, y) fun r => (0, m r) :=
  iter_slice hR m

/-- Where `Rρ` is `C^d` the coarse term is `D^dRρ` on the line. -/
theorem rTerm_line {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) (t : ℝ)
    (hR : ContDiffAt ℝ d (Rρ K f.2 X) (jρ2 K (t • wLine K X f))) :
    rTerm K (magField X t) (magTilde K.b X t) es Ys f = Gd K X d f.2 (t • wLine K X f) (βv K es Ys f) := by
  have hR' : ContDiffAt ℝ d (Rρ K f.2 X) (t * sA f, ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
      t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) := hR
  have hG := rho_smooth K X (coarseZ K.b f.1) hR'
  unfold rTerm
  rw [magTilde_eq, magField_sA, dterm_eq_phiT _ _ (dep_gρ K _ f.2) _ _ _ es Ys (by rw [rB_smul]; exact hG), rB_smul]
  unfold phiT
  rw [rho_iter K X (coarseZ K.b f.1) hR']
  rfl

theorem tendsto_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun t : ℝ => t • w := by fun_prop
  exact h.tendsto' 0 0 (zero_smul ℝ w)

theorem eventually_Rρ (d : ℕ) (f : Link ℤ) :
    ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ d (Rρ K f.2 X) (jρ2 K (t • wLine K X f)) := by
  have hR := (contDiffAt_Rρ K f.2 X d).eventually (by simp)
  have hj : Tendsto (fun t : ℝ => jρ2 K (t • wLine K X f)) (𝓝 0) (𝓝 0) := by
    have h := (jρ2 K).continuous.tendsto 0
    rw [map_zero] at h
    exact h.comp (tendsto_line _)
  exact hj.eventually hR

/-- The charts of the coarse terms are `C^d` at small `t`. -/
theorem rGood_eventually {d : ℕ} (es : Fin d → Link ℤ) :
    ∀ᶠ t : ℝ in 𝓝 0, RGood K (magField X t) (magTilde K.b X t) es := by
  unfold RGood
  rw [Filter.eventually_all_finset]
  intro f _
  filter_upwards [eventually_Rρ K X d f] with t ht
  rw [magTilde_eq, magField_sA, chart_translate _ _ (dep_gρ K _ f.2), rB_smul]
  have hl : ContDiffAt ℝ d (fun w : YMFlow.Lib.Taylor.XB K → Lie N => ((t * sA f, (w,
      t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) 0 :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have ht' : ContDiffAt ℝ d (Rρ K f.2 X) (t * sA f, ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
      t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) := ht
  have h := ht'.comp (0 : YMFlow.Lib.Taylor.XB K → Lie N) hl
  exact h

/-- The constant of the coarse terms of order `d`. -/
def Cd (d n : ℕ) : ℝ := ∑ i : Dir, ‖iteratedFDeriv ℝ n (Gd K X d i) 0‖

theorem Cd_nonneg (d n : ℕ) : 0 ≤ Cd K X d n := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The evaluation at the directions. -/
def Gβ {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) :
    ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) → ℝ := fun x => Gd K X d f.2 x (βv K es Ys f)

theorem contDiffAt_Gβ {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) (n : ℕ) :
    ContDiffAt ℝ n (Gβ K X es Ys f) 0 := by
  set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) ×
    (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ (βv K es Ys f)
  have h := (contDiffAt_Gd K X d f.2 n).continuousLinearMap_comp L
  exact h

theorem norm_iter_Gβ_le {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Gβ K X es Ys f) 0‖ ≤ Cd K X d n * ∏ r, ‖βv K es Ys f r‖ := by
  set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) ×
    (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ (βv K es Ys f)
  have e1 : Gβ K X es Ys f = L ∘ Gd K X d f.2 := rfl
  have hP : 0 ≤ ∏ r, ‖βv K es Ys f r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [e1, L.iteratedFDeriv_comp_left (contDiffAt_Gd K X d f.2 n) le_rfl]
  set D := iteratedFDeriv ℝ n (Gd K X d f.2) 0
  have hG : ‖D‖ ≤ Cd K X d n := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ n (Gd K X d i) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ f.2)
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Cd_nonneg K X d n) hP) fun m => ?_
  change ‖(D m) (βv K es Ys f)‖ ≤ _
  calc ‖(D m) (βv K es Ys f)‖ ≤ ‖D m‖ * ∏ r, ‖βv K es Ys f r‖ := (D m).le_opNorm _
    _ ≤ (‖D‖ * ∏ j, ‖m j‖) * ∏ r, ‖βv K es Ys f r‖ := mul_le_mul_of_nonneg_right (D.le_opNorm m) hP
    _ ≤ (Cd K X d n * ∏ j, ‖m j‖) * ∏ r, ‖βv K es Ys f r‖ := by gcongr
    _ = _ := by ring

/-- Near `t = 0` the coarse term is smooth. -/
theorem contDiffAt_rTerm {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f) 0 := by
  refine ContDiffAt.congr_of_eventuallyEq (f := fun t : ℝ => Gβ K X es Ys f (t • wLine K X f)) ?_
    ((eventually_Rρ K X d f).mono fun t ht => rTerm_line K X es Ys f t ht)
  have h : ContDiffAt ℝ n (Gβ K X es Ys f) ((0 : ℝ) • wLine K X f) := by
    rw [zero_smul]; exact contDiffAt_Gβ K X es Ys f n
  exact h.comp (0 : ℝ) (contDiff_id.smul contDiff_const).contDiffAt

/-- The coefficients of a coarse term. -/
theorem abs_tc_rTerm_le {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) (n : ℕ) :
    |taylorCoeff n fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f| ≤
      (n.factorial : ℝ)⁻¹ * ((Cd K X d n * ∏ r, ‖βv K es Ys f r‖) * ‖wLine K X f‖ ^ n) := by
  have hev : (fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f) =ᶠ[𝓝 0]
      fun t => Gβ K X es Ys f ((t - 0) • wLine K X f) :=
    (eventually_Rρ K X d f).mono fun t ht => by
      change rTerm K (magField X t) (magTilde K.b X t) es Ys f = Gβ K X es Ys f ((t - 0) • wLine K X f)
      rw [sub_zero]; exact rTerm_line K X es Ys f t ht
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev n]
  refine abs_tc_of_iter ((abs_iteratedDeriv_line_le (contDiffAt_Gβ K X es Ys f n) (wLine K X f) 0 le_rfl).trans ?_)
  exact mul_le_mul_of_nonneg_right (norm_iter_Gβ_le K X es Ys f n) (by positivity)

end Rho

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.VertB`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

/-- `t ↦ ∂_{e_1..e_d} W(Ũ^{(t)})` is smooth at `0`. -/
theorem contDiffAt_actionDeriv (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj)
    (d : ℕ) [NeZero d] (n : ℕ) (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    ContDiffAt ℝ n (fun t => actionDerivZ W (magTilde K.b X t) es Ys) 0 := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) d n
  obtain ⟨δ', C', hδ', hC', hJ⟩ := jet_bound (N := N) d
  have hJ' : WJ N d δ' := fun S f hd hs U₀ a₀ ha => (hJ S f hd hs U₀ a₀ ha).1
  have r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hbd := dterm_deriv_le K X hX W d n hδ hδ' (hW W) hJ' hC es Ys r₀
  have h := (YMFlow.Lib.Series.contDiffOn_tsum' (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) isPreconnected_Ioo
    ⟨0, by norm_num, by norm_num⟩
    (fun q t₀ _ => (dterm_contDiff K X W d n hδ hδ' (hW W) hJ' es Ys q t₀).contDiffWithinAt) _
    (fun i _ => (wtd_sum W (d + n) (4 * (d + n) + i) es r₀).1.mul_left _) fun i hi q t₀ _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; exact hbd i hi q t₀).1
  exact h.contDiffAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)

section Phi

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The derivative of `Φ` of order `d` at `(U^{(t)}, Ũ^{(t)})`. -/
def phiD {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (t : ℝ) : ℝ :=
  dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t) (expMul A (magTilde K.b X t))) 0 es Ys

/-- `[tⁿ]` of a vertex of `Φ` is the sum of the coefficients. -/
theorem tc_phi_eq (hX : ‖X‖ = 1) {d : ℕ} [NeZero d] (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (n : ℕ) :
    taylorCoeff n (phiD K W0 X es Ys) =
      taylorCoeff n (fun t => actionDerivZ W0.toLocalTerms (magTilde K.b X t) es Ys) +
        ∑ f ∈ FU K es, taylorCoeff n fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f := by
  have hev : phiD K W0 X es Ys =ᶠ[𝓝 0] fun t => actionDerivZ W0.toLocalTerms (magTilde K.b X t) es Ys +
      ∑ f ∈ FU K es, rTerm K (magField X t) (magTilde K.b X t) es Ys f :=
    (rGood_eventually K X es).mono fun t ht => phi_split_at K W0 _ _ es Ys ht
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev n]
  have h1 := contDiffAt_actionDeriv K X hX W0.toLocalTerms d n es Ys
  have h2 : ContDiffAt ℝ n (fun t => ∑ f ∈ FU K es, rTerm K (magField X t) (magTilde K.b X t) es Ys f) 0 :=
    ContDiffAt.sum fun f _ => contDiffAt_rTerm K X es Ys f n
  unfold taylorCoeff
  rw [iteratedDeriv_fun_add h1 h2, add_div]
  congr 1
  rw [iteratedDeriv_fun_sum fun f _ => contDiffAt_rTerm K X es Ys f n, Finset.sum_div]

end Phi

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.DLoc`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ}

/-! ## Functions of one link -/

section Lattice

end Lattice

section Seq

variable {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {d : ℕ}
  (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N)

include hL in
theorem proj_eq_ev (x y : Pt ℤ) : ∀ᶠ m in atTop, (proj (L m) x = proj (L m) y ↔ x = y) := by
  filter_upwards [lft_proj_ev hL x, lft_proj_ev hL y] with m hx hy
  exact ⟨fun h => by rw [← hx, ← hy, h], fun h => by rw [h]⟩

end Seq

end YMFlow.Lib.Critical

end
