/-
Uses OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
-/
import YMFlowBridge.Statements.Average
import YMFlowBridge.Statements.Group
import YMFlowBridge.Statements.Local
import YM.Branch.Covariant
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Proof of T7 -/

noncomputable section

namespace Bridge.T7

open YM.Wilson (CoverConfig)
open YMFlow MeasureTheory YM.RG YM.RG.Supply
open YM.Lattice hiding Site translate pdist
open scoped BigOperators

private theorem unit_step {R : Type} [CommRing R] (i : Dir) :
    (YMFlow.unit i : Pt R) = step i := rfl

private theorem embed_eq {b c f : ℕ+} {hb : 3 ≤ b.val} {ho : Odd b.val} (C : KernelChoices)
    (h : (f : ℕ) = b * c) (y : Pt (Torus c)) :
    (stepData C b hb ho h).ratio.embed y = coarsePt h y := by
  have hw : wrap c (liftPt y) = y := by
    funext j
    exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  rw [← hw, Ratio.embed_wrap, hw]
  funext j
  change (((b.val • liftPt y : Cover) j : ℤ) : Torus f) = _
  simp [coarsePt, liftPt]

private theorem expand_eq {n : ℕ} {b c f : ℕ+} {hb : 3 ≤ b.val} {ho : Odd b.val} (C : KernelChoices)
    (h : (f : ℕ) = b * c) (y : Pt (Torus c)) (U : Field (Torus f) (SU (n + 2))) :
    expandAt ((stepData C b hb ho h).ratio.embed y) (read U) =
      read (YMFlow.translate (coarseZ b (liftPt y)) (periodic f U)) := by
  rw [embed_eq]
  funext e
  apply congrArg (fun x : Pt (Torus f) => toEl (U (x,e.2)))
  funext j
  change (e.1 j : Torus f) + (↑(b.val * (y j).val) : Torus f) =
    ((e.1 j + (b.val : ℤ) * ((y j).val : ℤ) : ℤ) : Torus f)
  push_cast
  rfl

private theorem expand_target {n : ℕ} {c f : ℕ+} (S : StepData c f)
    (U : Field (Torus f) (SU (n + 2))) (y : Pt (Torus c)) (i : Dir) :
    expandAt (S.ratio.embed (y + step i)) (read U) =
      YM.Lattice.translate (bondShift S.patch i) (expandAt (S.ratio.embed y) (read U)) := by
  rw [S.leap]
  funext e
  unfold expandAt YM.Lattice.translate bondShift
  dsimp only
  rw [map_add, map_nsmul, show wrap f (step i) = step i from wrap_vec f (posDir i)]
  rw [add_comm (S.ratio.embed y), add_assoc]

private theorem box_coord {b : ℕ+} {hb ho} {i : Dir} {x : Cover}
    (hx : x ∈ boxSites (patchOf b hb ho) i) (j : Dir) :
    -(8 * (b.val : ℤ)) ≤ x j ∧ x j ≤ 8 * (b.val : ℤ) := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
  have hl' := hl j
  have hu' := hu j
  change -(↑(7 * b.val) : ℤ) ≤ x j at hl'
  change x j ≤ (↑(7 * b.val) : ℤ) + (if j = i then (b.val : ℤ) else 0) at hu'
  push_cast at hl' hu'
  split at hu' <;> omega

private theorem cover_dist {x : Cover} {r : ℕ}
    (hx : ∀ j, -(r : ℤ) ≤ x j ∧ x j ≤ r) : pdist x 0 ≤ r := by
  apply Finset.sup_le
  intro j _
  change (x j - 0).natAbs ≤ r
  have := hx j
  omega

private theorem torus_dist (f : ℕ+) (a : Pt (Torus f)) (x : Cover) {r : ℕ}
    (hx : ∀ j, -(r : ℤ) ≤ x j ∧ x j ≤ r) : pdist (wrap f x + a) a ≤ r := by
  apply Finset.sup_le
  intro j _
  change (((x j : ZMod f.val) + a j - a j).valMinAbs).natAbs ≤ r
  rw [add_sub_cancel_right]
  have h := hx j
  have hmin := ZMod.natAbs_valMinAbs_le (x j : ZMod f.val)
  by_cases hr : f.val / 2 ≤ r
  · exact hmin.trans hr
  · have he : (x j : ZMod f.val).valMinAbs = x j :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by
        change -(f.val : ℤ) < x j * 2 ∧ x j * 2 ≤ f.val
        omega⟩
    rw [he]
    omega

private theorem box_dist {b : ℕ+} {hb ho} {i : Dir} {x : Cover}
    (hx : x ∈ boxSites (patchOf b hb ho) i) :
    ∀ j, -(↑(8 * b.val) : ℤ) ≤ x j ∧ x j ≤ (↑(8 * b.val) : ℤ) := by
  intro j
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using box_coord hx j

private theorem q_local {n : ℕ} (h41 : T4_1.Stmt) (p : Sheet (G n))
    (b : ℕ+) (hb : 3 ≤ b.val) (ho : Odd b.val) (i : Dir) :
    YMFlow.DependsOn (q (n := n) p.kernel b hb ho i) {f | ldist f ((0 : Pt ℤ), i) ≤ 8 * b.val} := by
  intro U V h
  let P := patchOf b hb ho
  have hloc := (h41 p.kernel P (p.has P) i).2 (defaultTag P) (defaultTag P) P.center
  apply congrArg fromEl
  exact hloc.1 _ _ (fun e he _ => congrArg toEl (h e (cover_dist (box_dist he))))

private theorem sample_value {n : ℕ} (h40 : T4_0.Stmt) {b c f : ℕ+} {hb ho}
    (C : KernelChoices) (h : (f : ℕ) = b * c) (U : Field (Torus f) (SU (n + 2)))
    (ω : Ω c) (y : Pt (Torus c)) (i : Dir) :
    let S := stepData C b hb ho h
    let V := expandAt (S.ratio.embed y) (read U)
    let l := quantile (S.patch.frameMass C V) (ω (Sum.inl y) : ℝ)
    let r := quantile (S.patch.frameMass C (YM.Lattice.translate (bondShift S.patch i) V))
      (ω (Sum.inl (y + step i)) : ℝ)
    let z := quantile (S.patch.predictorMass C (coverConnector C S.patch i V l r))
      (ω (Sum.inr (y,i)) : ℝ)
    Q C b hb ho h U ω (y,i) = fromEl (coverPred C S.patch i V l r z) := by
  let S := stepData C b hb ho h
  let V := expandAt (S.ratio.embed y) (read U)
  let k := choicesOf S (read U) ω
  let l := quantile (S.patch.frameMass C V) (ω (Sum.inl y) : ℝ)
  let r := quantile (S.patch.frameMass C (YM.Lattice.translate (bondShift S.patch i) V))
    (ω (Sum.inl (y + step i)) : ℝ)
  have hl : k.1 y = l := rfl
  have hr : k.1 (y + step i) = r :=
    congrArg (fun X => quantile (S.patch.frameMass C X) (ω (Sum.inl (y + step i)) : ℝ))
      (expand_target S U y i)
  have hz : k.2 (y,i) = quantile (S.patch.predictorMass C (coverConnector C S.patch i V l r))
      (ω (Sum.inr (y,i)) : ℝ) := by
    change quantile (S.patch.predictorMass C (S.connector (read U) k.1 (y,i))) _ = _
    rw [(h40 S (read U) k y i).1, hl, hr]
    rfl
  change fromEl (S.prediction (read U) k (y,i)) = fromEl (coverPred C S.patch i V l r _)
  rw [(h40 S (read U) k y i).2, hl, hr, hz]
  rfl

private theorem local_clause {n : ℕ} (h40 : T4_0.Stmt) (h41 : T4_1.Stmt)
    (p : Sheet (G n)) {b c f : ℕ+} {hb ho}
    (h : (f : ℕ) = b * c) (e : Link (Torus c)) (U U' : Field (Torus f) (SU (n + 2)))
    (ω ω' : Ω c)
    (hU : ∀ l, ldist l (coarsePos h e) ≤ 8 * b.val → U l = U' l)
    (hω : ∀ z, pdist (coarsePt h (YMFlow.Site.base z)) (coarsePt h e.1) ≤ 8 * b.val → ω z = ω' z) :
    Q p.kernel b hb ho h U ω e = Q p.kernel b hb ho h U' ω' e := by
  obtain ⟨y,i⟩ := e
  let P := patchOf b hb ho
  let S := stepData p.kernel b hb ho h
  let V := expandAt (S.ratio.embed y) (read U)
  let W := expandAt (S.ratio.embed y) (read U')
  have ha : Agrees (↑(boxSites P i) : Set Cover) V W := by
    intro l hl _
    apply congrArg toEl
    apply hU
    rw [embed_eq]
    exact torus_dist _ _ _ (box_dist hl)
  have hc : coarsePt h (y + step i) = wrap f (bondShift P i) + coarsePt h y := by
    rw [← embed_eq (hb := hb) (ho := ho) p.kernel h, ← embed_eq (hb := hb) (ho := ho) p.kernel h y, S.leap, bondShift,
      map_nsmul, show wrap f (step i) = step i from wrap_vec f (posDir i)]
    exact add_comm ..
  have hleft := hω (Sum.inl y) (by simp [YMFlow.Site.base, pdist, CoordAbs.cabs, ZMod.valMinAbs_zero])
  have hright := hω (Sum.inl (y + step i)) (by
    change pdist (coarsePt h (y + step i)) (coarsePt h y) ≤ _
    rw [hc]
    apply torus_dist
    intro j
    simp [bondShift, P, patchOf, step_apply]
    split <;> omega)
  have hbond := hω (Sum.inr (y,i)) (by simp [YMFlow.Site.base, pdist, CoordAbs.cabs, ZMod.valMinAbs_zero])
  let loc := (h41 p.kernel P (p.has P) i).2
  have hl : P.frameMass p.kernel V = P.frameMass p.kernel W :=
    funext fun l => (loc l (defaultTag P) P.center).2.1 V W ha
  have hr : P.frameMass p.kernel (YM.Lattice.translate (bondShift P i) V) =
      P.frameMass p.kernel (YM.Lattice.translate (bondShift P i) W) :=
    funext fun r => (loc (defaultTag P) r P.center).2.2.1 V W ha
  have hz (l r : P.FrameTag) :
      P.predictorMass p.kernel (coverConnector p.kernel P i V l r) =
      P.predictorMass p.kernel (coverConnector p.kernel P i W l r) :=
    funext fun z => (loc l r z).2.2.2 V W ha
  rw [sample_value h40, sample_value h40]
  let atLink (X : CoverConfig (G n)) (η : Ω c) :=
    let l := quantile (P.frameMass p.kernel X) (η (Sum.inl y) : ℝ)
    let r := quantile (P.frameMass p.kernel (YM.Lattice.translate (bondShift P i) X))
      (η (Sum.inl (y + step i)) : ℝ)
    fromEl (coverPred p.kernel P i X l r
      (quantile (P.predictorMass p.kernel (coverConnector p.kernel P i X l r))
        (η (Sum.inr (y,i)) : ℝ)))
  change atLink V ω = atLink W ω'
  dsimp only [atLink]
  rw [hleft, hright, hbond, hl, hr, hz]
  exact congrArg fromEl ((loc _ _ _).1 V W ha)

private theorem read_gauge {n : ℕ} {R : Type} [CommRing R]
    (g : Pt R → SU (n + 2)) (U : Field R (SU (n + 2))) :
    read (gaugeAct g U) = gauge (readGauge g) (read U) := rfl

private theorem gauge_tags {H : YM.Gauge} {c f : ℕ+} (S : StepData c f)
    (hp : S.patch.Branches S.kernel H) (g : Pt (Torus f) → H.El)
    (U : YM.Wilson.Config H f) (ω : Ω c) :
    choicesOf S (gauge g U) ω = choicesOf S U ω := by
  have hf (y : Pt (Torus c)) :
      S.patch.frameMass S.kernel (expandAt (S.ratio.embed y) (gauge g U)) =
        S.patch.frameMass S.kernel (expandAt (S.ratio.embed y) U) := by
    funext l
    rw [expandAt_gauge]
    exact (S.patch.frame_gauged hp _ _ l).1
  have ht : (choicesOf S (gauge g U) ω).1 = (choicesOf S U ω).1 := by
    funext y
    change quantile (S.patch.frameMass S.kernel (expandAt (S.ratio.embed y) (gauge g U))) _ = _
    exact congrArg (fun m => quantile m (ω (Sum.inl y) : ℝ)) (hf y)
  refine Prod.ext ht (funext fun e => ?_)
  change quantile (S.patch.predictorMass S.kernel
    (S.connector (gauge g U) (choicesOf S (gauge g U) ω).1 e)) _ = _
  let k := (choicesOf S U ω).1
  change _ = quantile (S.patch.predictorMass S.kernel (S.connector U k e)) _
  rw [ht, S.updateGauged hp]
  exact congrArg (fun m => quantile m (ω (Sum.inr e) : ℝ))
    (funext fun z => (S.patch.bond_gauge (h := hp) _ _ _ z).1)

private theorem gauge_clause {n : ℕ} (p : Sheet (G n)) {b c f : ℕ+}
    {hb : 3 ≤ b.val} {ho : Odd b.val} (h : (f : ℕ) = b * c)
    (g : YMFlow.Gauge (Torus f) (n + 2)) (U : Field (Torus f) (SU (n + 2))) :
    (omegaLaw c).map (fun ω => Q p.kernel b hb ho h (gaugeAct g U) ω) =
      (omegaLaw c).map (fun ω => gaugeAct (fun y => g (coarsePt h y)) (Q p.kernel b hb ho h U ω)) := by
  congr 1
  funext ω e
  let S := stepData p.kernel b hb ho h
  have hp : S.patch.Branches S.kernel (G n) := p.has S.patch
  let k := choicesOf S (read U) ω
  apply (elEquiv n).injective
  change S.prediction (read (gaugeAct g U)) (choicesOf S (read (gaugeAct g U)) ω) e =
    toEl (gaugeAct (fun y => g (coarsePt h y)) (unread (S.prediction (read U) k)) e)
  rw [read_gauge, gauge_tags S hp]
  change S.patch.predict S.kernel (S.connector (gauge (readGauge g) (read U)) k.1 e) (k.2 e) = _
  rw [S.updateGauged hp, (S.patch.bond_gauge (h := hp) _ _ _ _).2]
  change toEl (g (S.ratio.embed e.1)) * S.prediction (read U) k e *
    (toEl (g (S.ratio.embed (e.1 + step e.2))))⁻¹ =
    toEl (g (coarsePt h e.1)) * S.prediction (read U) k e *
    (toEl (g (coarsePt h (e.1 + step e.2))))⁻¹
  rw [embed_eq, embed_eq]

private theorem pull_eq {R : Type} [CommRing R] {K : Type} [Group K]
    (Θ : YMFlow.Sym R) (U : Link R → K) :
    pull (⟨Θ.perm, fun i => Θ.flip (Θ.perm i)⟩ : YM.Signed) Θ.shift U = Θ.pull U := by
  have ha (x : Pt R) : affine (⟨Θ.perm, fun i => Θ.flip (Θ.perm i)⟩ : YM.Signed) Θ.shift x =
      Θ.apply x := by
    funext j
    simp only [affine, YM.Signed.act, Pi.add_apply, Equiv.apply_symm_apply, Sym.apply, Sym.sgn]
    cases Θ.flip j <;> simp
  funext ⟨x,i⟩
  simp only [pull, ha, Step.rotate, posDir, Bool.false_xor, Sym.pull, Sym.applyLink, unit_step]
  cases Θ.flip (Θ.perm i) <;> rfl

local instance nativeMeasurable (n : ℕ) : MeasurableSpace (G n).El := (G n).elMeasurableSpace
local instance nativeBorel (n : ℕ) : BorelSpace (G n).El := (G n).elBorelSpace

private theorem continuous_fromEl (n : ℕ) : Continuous (@fromEl n) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem measurable_unread {n : ℕ} {R : Type} :
    Measurable (@unread R n) :=
  measurable_pi_lambda _ fun e => (continuous_fromEl n).measurable.comp (measurable_pi_apply e)

private theorem continuous_toEl (n : ℕ) : Continuous (@toEl n) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem measurable_read {n : ℕ} {R : Type} : Measurable (@read R n) :=
  measurable_pi_lambda _ fun e => (continuous_toEl n).measurable.comp (measurable_pi_apply e)

private theorem map_mixture {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {g : X → Y} (hg : Measurable g) (m : ι → ENNReal) (v : ι → X) :
    (∑ i, m i • Measure.dirac (v i)).map g = ∑ i, m i • Measure.dirac (g (v i)) := by
  rw [Measure.map_finset_sum' hg.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' hg]

private theorem measurable_pull {n : ℕ} {c : ℕ+} (Θ : Sym (Torus c)) :
    Measurable (Θ.pull : Field (Torus c) (SU (n + 2)) → _) := by
  apply measurable_pi_lambda
  intro e
  change Measurable (fun U : Field (Torus c) (SU (n + 2)) =>
    if (Θ.applyLink e).2 then U (Θ.applyLink e).1 else (U (Θ.applyLink e).1)⁻¹)
  split
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).inv

private theorem law_transport {X A B I : Type} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [Fintype I] (μ : Measure X) {F₁ F₂ : X → A}
    {readF : A → B} {unreadF : B → A} {pullF : A → A}
    (hr : Measurable readF) (hu : Measurable unreadF) (hp : Measurable pullF)
    (hi : ∀ x, unreadF (readF x) = x) (h₁ : Measurable F₁) (h₂ : Measurable F₂)
    (m₁ m₂ : I → ENNReal) (v₁ v₂ : I → B) (e : Equiv.Perm I)
    (hm : ∀ k, m₁ k = m₂ (e k)) (hv : ∀ k, unreadF (v₁ k) = pullF (unreadF (v₂ (e k))))
    (he₁ : μ.map (readF ∘ F₁) = ∑ k, m₁ k • Measure.dirac (v₁ k))
    (he₂ : μ.map (readF ∘ F₂) = ∑ k, m₂ k • Measure.dirac (v₂ k)) :
    μ.map F₁ = μ.map (pullF ∘ F₂) := by
  have transfer {F : X → A} (hF : Measurable F) {m : I → ENNReal} {v : I → B}
      (he : μ.map (readF ∘ F) = ∑ k, m k • Measure.dirac (v k)) :
      μ.map F = ∑ k, m k • Measure.dirac (unreadF (v k)) := by
    calc
      μ.map F = (μ.map (readF ∘ F)).map unreadF := by
        rw [Measure.map_map hu (hr.comp hF)]
        congr 1
        exact funext fun x => (hi (F x)).symm
      _ = _ := (congrArg (Measure.map unreadF) he).trans (map_mixture hu m v)
  calc
    μ.map F₁ = ∑ k, m₁ k • Measure.dirac (unreadF (v₁ k)) := transfer h₁ he₁
    _ = ∑ k, m₂ (e k) • Measure.dirac (pullF (unreadF (v₂ (e k)))) :=
      Finset.sum_congr rfl fun k _ => by rw [hm, hv]
    _ = ∑ k, m₂ k • Measure.dirac (pullF (unreadF (v₂ k))) :=
      Equiv.sum_comp e (fun k => m₂ k • Measure.dirac (pullF (unreadF (v₂ k))))
    _ = (μ.map F₂).map pullF := (map_mixture hp m₂ (unreadF ∘ v₂)).symm.trans
      (congrArg (Measure.map pullF) (transfer h₂ he₂).symm)
    _ = _ := Measure.map_map hp h₂

private theorem unread_pull {n : ℕ} {c : ℕ+} (Θ : Sym (Torus c))
    (V : YM.Wilson.Config (G n) c) :
    unread (pull (⟨Θ.perm, fun i => Θ.flip (Θ.perm i)⟩ : YM.Signed) Θ.shift V) =
      Θ.pull (unread V) := by
  rw [pull_eq]
  funext e
  unfold unread Sym.pull
  split <;> rfl

private theorem read_pull {n : ℕ} {b c f : ℕ+} {hb ho} (C : KernelChoices)
    (h : (f : ℕ) = b * c) (Θ : Sym (Torus c)) (U : Field (Torus f) (SU (n + 2))) :
    read ((Θ.lift h).pull U) =
      pull (⟨Θ.perm, fun i => Θ.flip (Θ.perm i)⟩ : YM.Signed)
        ((stepData C b hb ho h).ratio.embed Θ.shift) (read U) := by
  rw [embed_eq]
  have he := pull_eq (Θ.lift h) (read U)
  refine Eq.trans ?_ he.symm
  funext e
  unfold read Sym.pull
  split <;> rfl

private theorem measurable_Q_slice {n : ℕ} (h6a : T6a.Stmt n) (p : Sheet (G n)) {b c f : ℕ+}
    {hb : 3 ≤ b.val} {ho : Odd b.val} (h : (f : ℕ) = b * c) (Y : Field (Torus f) (SU (n + 2))) :
    Measurable (Q (n := n) p.kernel b hb ho h Y) :=
  Measurable.of_uncurry_left (h6a p b hb ho h)

private theorem sym_clause {n : ℕ} (h6a : T6a.Stmt n) (h6b : T6b.Stmt n)
    (p : Sheet (G n)) {b c f : ℕ+} {hb : 3 ≤ b.val} {ho : Odd b.val}
    (h : (f : ℕ) = b * c) (Θ : Sym (Torus c)) (U : Field (Torus f) (SU (n + 2))) :
    (omegaLaw c).map (fun ω => Q p.kernel b hb ho h ((Θ.lift h).pull U) ω) =
      (omegaLaw c).map (fun ω => Θ.pull (Q p.kernel b hb ho h U ω)) := by
  let S := stepData p.kernel b hb ho h
  let s : YM.Signed := ⟨Θ.perm, fun i => Θ.flip (Θ.perm i)⟩
  let F := Q (n := n) p.kernel b hb ho h
  let W := (Θ.lift h).pull U
  have hp : S.patch.Branches S.kernel (G n) := p.has S.patch
  have hm := measurable_Q_slice h6a p (hb := hb) (ho := ho) h
  have he : read W = pull s (S.ratio.embed Θ.shift) (read U) :=
    read_pull (hb := hb) (ho := ho) p.kernel h Θ U
  have hmass (k : S.Choices) :
      S.likelihood (read W) k = S.likelihood (read U) (S.withinChoice s Θ.shift k) :=
    (congrArg (fun X => S.likelihood X k) he).trans (S.mass_channel hp s Θ.shift (read U) k)
  have hpred (k : S.Choices) :
      S.prediction (read W) k = pull s Θ.shift (S.prediction (read U) (S.withinChoice s Θ.shift k)) :=
    (congrArg (fun X => S.prediction X k) he).trans (S.prediction_channel hp s Θ.shift (read U) k)
  let I := S.Choices
  let m₁ (k : I) := ENNReal.ofReal (S.likelihood (read W) k)
  let m₂ (k : I) := ENNReal.ofReal (S.likelihood (read U) k)
  let v₁ : I → YM.Wilson.Config (G n) c := S.prediction (read W)
  let v₂ : I → YM.Wilson.Config (G n) c := S.prediction (read U)
  let e : Equiv.Perm I := S.withinChoice s Θ.shift
  have hh₁ : (omegaLaw c).map (read ∘ F W) = ∑ k : I, m₁ k • Measure.dirac (v₁ k) :=
    h6b p b hb ho h W
  have hh₂ : (omegaLaw c).map (read ∘ F U) = ∑ k : I, m₂ k • Measure.dirac (v₂ k) :=
    h6b p b hb ho h U
  have hmass' (k : I) : m₁ k = m₂ (e k) := congrArg ENNReal.ofReal (hmass k)
  have hpred' (k : I) : unread (v₁ k) = Θ.pull (unread (v₂ (e k))) :=
    (congrArg (@unread (Torus c) n) (hpred k)).trans (unread_pull Θ (v₂ (e k)))
  change (omegaLaw c).map (F W) = (omegaLaw c).map (Θ.pull ∘ F U)
  exact law_transport (I := I) (F₁ := F W) (F₂ := F U) (readF := @read (Torus c) n)
    (unreadF := @unread (Torus c) n) (pullF := Θ.pull) (omegaLaw c)
    measurable_read measurable_unread (measurable_pull Θ) unread_read (hm W) (hm U)
    m₁ m₂ v₁ v₂ e hmass' hpred' hh₁ hh₂

private theorem face_hol {n : ℕ} (U : Field ℤ (SU (n + 2))) (a : Plaq ℤ) :
    faceValue (read U) a = toEl (hol U a) := by
  obtain ⟨x, ⟨⟨i,j⟩, hij⟩⟩ := a
  unfold faceValue square hol
  simp only [travel, Step.vec_pos, Step.vec_neg, Step.pos_read, Step.neg_read, mul_one,
    unit_step]
  simp only [read, toEl_mul, toEl_inv, mul_assoc]
  congr 3 <;> abel_nf

private theorem face_bases {P : Patch} {i : Dir} {a : Plaq ℤ} (ha : a ∈ boxFaces P i) :
    ∀ k, (a.links k).1 ∈ boxSites P i := by
  have hh := (Finset.mem_filter.mp (by simpa only [boxFaces] using ha)).2
  have h0 := hh a.1 (by simp [square, visits])
  have h1 := hh (a.1 + step a.2.val.1) (by simp [square, visits])
  have h2 := hh (a.1 + step a.2.val.2) (by
    simp only [square, visits, Step.vec_pos, Step.vec_neg]
    have he : a.1 + step a.2.val.1 + step a.2.val.2 + -step a.2.val.1 =
        a.1 + step a.2.val.2 := by abel
    rw [he]
    simp)
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h0

private theorem plaq_cover {n : ℕ} (h0d : T0d.Stmt) {b : ℕ+} {hb ho} {i : Dir} {δ : ℝ}
    (U : Field ℤ (SU (n + 2)))
    (hs : ∀ a ∈ plaqNear ((0 : Pt ℤ), i) (8 * b.val), absSU (hol U a) ≤ δ) :
    ∀ a ∈ boxFaces (patchOf b hb ho) i, (G n).chord (faceValue (read U) a) ≤ δ := by
  intro a ha
  rw [face_hol, (h0d n _).2]
  exact hs a (fun k => cover_dist (box_dist (face_bases ha k)))

private theorem project_links (f : ℕ+) (x : Pt (Torus f)) (a : Plaq ℤ) (k : Fin 4) :
    Plaq.links (R := Torus f) (wrap f a.1 + x, a.2) k =
      (wrap f (a.links k).1 + x, (a.links k).2) := by
  fin_cases k
  · rfl
  · change (wrap f a.1 + x + step a.2.val.1, _) = (wrap f (a.1 + step a.2.val.1) + x, _)
    rw [map_add, show wrap f (step a.2.val.1) = step a.2.val.1 from wrap_vec f (posDir _),
      add_right_comm]
    rfl
  · change (wrap f a.1 + x + step a.2.val.2, _) = (wrap f (a.1 + step a.2.val.2) + x, _)
    rw [map_add, show wrap f (step a.2.val.2) = step a.2.val.2 from wrap_vec f (posDir _),
      add_right_comm]
    rfl
  · rfl

private theorem hol_project {n : ℕ} {f : ℕ+} (U : Field (Torus f) (SU (n + 2)))
    (x : Pt (Torus f)) (a : Plaq ℤ) :
    faceValue (expandAt x (read U)) a = toEl (hol U (wrap f a.1 + x, a.2)) := by
  let V : Field ℤ (SU (n + 2)) := fun e => U (wrap f e.1 + x, e.2)
  change faceValue (read V) a = _
  rw [face_hol]
  apply congrArg toEl
  change U (wrap f (a.links 0).1 + x, (a.links 0).2) *
    U (wrap f (a.links 1).1 + x, (a.links 1).2) *
    (U (wrap f (a.links 2).1 + x, (a.links 2).2))⁻¹ *
    (U (wrap f (a.links 3).1 + x, (a.links 3).2))⁻¹ = _
  rw [← project_links f x a 0, ← project_links f x a 1, ← project_links f x a 2,
    ← project_links f x a 3]
  rfl

private theorem flat_value {n : ℕ} (h0d : T0d.Stmt) (h40 : T4_0.Stmt)
    {C : KernelChoices} {b c f : ℕ+} {hb ho} {δ δ₀ : ℝ} (hlt : δ₀ < δ)
    (ht : ∀ i, TagIndep (G := G n) C (patchOf b hb ho) i δ)
    (h : (f : ℕ) = b * c) (U : Field (Torus f) (SU (n + 2))) (ω : Ω c) (e : Link (Torus c))
    (hs : ∀ a ∈ plaqNear (coarsePos h e) (8 * b.val), absSU (hol U a) ≤ δ₀) :
    Q C b hb ho h U ω e = q C b hb ho e.2 (YMFlow.translate (coarseZ b (liftPt e.1)) (periodic f U)) := by
  obtain ⟨y,i⟩ := e
  let S := stepData C b hb ho h
  let V := expandAt (S.ratio.embed y) (read U)
  have hv : PlaqSmall S.patch i δ V := by
    intro a ha
    change (G n).chord (faceValue (expandAt (S.ratio.embed y) (read U)) a) < _
    rw [hol_project, (h0d n _).2]
    apply lt_of_le_of_lt (hs _ ?_) hlt
    intro k
    rw [project_links]
    change pdist (wrap f (Plaq.links a k).1 + S.ratio.embed y) (coarsePt h y) ≤ _
    rw [show S.ratio.embed y = coarsePt h y from embed_eq C h y]
    exact torus_dist _ _ _ (box_dist (face_bases ha k))
  rw [sample_value h40]
  change fromEl (coverPred C S.patch i V _ _ _) = _
  have hh : TagIndep (G := G n) C S.patch i δ := ht i
  rw [hh V hv]
  unfold q
  exact congrArg (fun X => fromEl (coverPred₀ C S.patch i X)) (expand_eq C h y U)

private theorem flat_one {n : ℕ} (h40 : T4_0.Stmt) {C : KernelChoices} {b c f : ℕ+} {hb ho}
    {δ : ℝ} (hδ : 0 < δ) (ht : ∀ i, TagIndep (G := G n) C (patchOf b hb ho) i δ)
    (hone : ∀ i, q (n := n) C b hb ho i 1 = 1) (h : (f : ℕ) = b * c) (ω : Ω c) :
    Q (n := n) C b hb ho h 1 ω = 1 := by
  funext ⟨y,i⟩
  let S := stepData C b hb ho h
  have he : expandAt (S.ratio.embed y) (read (1 : Field (Torus f) (SU (n + 2)))) =
      (1 : CoverConfig (G n)) := rfl
  have hs : PlaqSmall (G := G n) S.patch i δ 1 := by
    intro a _
    simpa [faceValue, square, travel, Step.read] using hδ
  rw [sample_value h40]
  change fromEl (coverPred C S.patch i _ _ _ _) = 1
  have hh : TagIndep (G := G n) C S.patch i δ := ht i
  have hv : PlaqSmall (G := G n) S.patch i δ (expandAt (S.ratio.embed y)
      (read (1 : Field (Torus f) (SU (n + 2))))) := he.symm ▸ hs
  rw [hh _ hv]
  exact hone i

private theorem box_subset {b : ℕ+} {hb ho} (i : Dir) :
    boxLinks (patchOf b hb ho) i ⊆ ballLinks (8 * b.val) := by
  intro l hl
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp hl).1).1
  refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Finset.mem_univ _⟩
  exact Finset.mem_Icc.mpr (box_dist hx j)

private def chartRestrict {n : ℕ} {b : ℕ+} {hb ho} (i : Dir)
    (E : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) :
    (ballLinks (8 * b.val) → Lie (n + 2)) →L[ℝ] (boxLinks (patchOf b hb ho) i → (G n).Color) :=
  ContinuousLinearMap.pi fun l =>
    E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj ⟨l.val, box_subset i l.property⟩)

private theorem chartRestrict_norm {n : ℕ} {b : ℕ+} {hb ho} (i : Dir)
    (E : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) : ‖chartRestrict (b := b) (hb := hb) (ho := ho) i E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro l
  change ‖E.symm (a ⟨l.val, box_subset i l.property⟩)‖ ≤ ‖a‖
  rw [LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm _ _

private theorem chart_eq {n : ℕ} (h41 : T4_1.Stmt) (p : Sheet (G n))
    {b : ℕ+} {hb ho} (i : Dir) (U : Field ℤ (SU (n + 2)))
    (E : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (hexp : ∀ c, fromEl ((G n).lieExp c) = expSU (E c)) :
    chartSU (q p.kernel b hb ho i) (ballLinks (8 * b.val)) U =
      coverChart (coverPredMat p.kernel (patchOf b hb ho) i) (boxLinks (patchOf b hb ho) i) (read U) ∘
        chartRestrict i E := by
  let P := patchOf b hb ho
  funext a
  have hh : Agrees (↑(boxSites P i) : Set Cover)
      (read (expMul (extendZero (ballLinks (8 * b.val)) a) U))
      (fun l => if h : l ∈ boxLinks P i then
        (G n).lieExp ((chartRestrict i E a) ⟨l,h⟩) * read U l else read U l) := by
    intro l hx hy
    have hl : l ∈ boxLinks P i :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hy⟩
    have hm := box_subset i hl
    unfold read expMul extendZero
    dsimp only
    rw [dif_pos hm, dif_pos hl, toEl_mul]
    congr 1
    change toEl (expSU (a ⟨l,hm⟩)) = (G n).lieExp (E.symm (a ⟨l,hm⟩))
    rw [← toEl_fromEl ((G n).lieExp _), hexp, E.apply_symm_apply]
  have he := (h41 p.kernel P (p.has P) i).2 (defaultTag P) (defaultTag P) P.center
  have hv := he.1 _ _ hh
  funext s t
  exact congrArg (fun x => (G n).mat x s t) hv

private theorem norm_comp_at_zero {D V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : D →L[ℝ] V) (hL : ‖L‖ ≤ 1) {F : V → W}
    (hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F 0) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (F ∘ L) 0‖ ≤ ‖iteratedFDeriv ℝ k F 0‖ := by
  obtain ⟨s, hs, hd⟩ := hF.contDiffOn (m := (k : WithTop ℕ∞)) (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
    (fun h => False.elim ((ENat.coe_lt_top k).ne (WithTop.coe_injective h)))
  obtain ⟨t, hts, ht, hzero⟩ := mem_nhds_iff.mp hs
  have ho : IsOpen (L ⁻¹' t) := ht.preimage L.continuous
  have hz : (0 : D) ∈ L ⁻¹' t := by simpa only [Set.mem_preimage, map_zero]
  rw [← iteratedFDerivWithin_of_isOpen k ho hz,
    L.iteratedFDerivWithin_comp_right (hd.mono hts) ht.uniqueDiffOn ho.uniqueDiffOn hz le_rfl,
    map_zero, iteratedFDerivWithin_of_isOpen k ht hzero]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL))

theorem proof (n : ℕ) (h0c : T0c.Stmt) (h0d : T0d.Stmt) (h40 : T4_0.Stmt)
    (h41 : T4_1.Stmt) (h44a : T4_4a.Stmt) (h44b : T4_4b.Stmt) (h44c : T4_4c.Stmt)
    (h5 : T5.Stmt n) (h6a : T6a.Stmt n) (h6b : T6b.Stmt n) : T7.Stmt n := by
  classical
  intro p b hb ho
  let P := patchOf b hb ho
  have hp := p.has P
  obtain ⟨E, _, hexp⟩ := h0c n
  obtain ⟨a, ha, htag⟩ := h44a p.kernel P hp
  obtain ⟨d, hd, hsmooth⟩ := h44b p.kernel P hp
  obtain ⟨hone, ψ, hder, hgrad⟩ := h5 p b hb ho
  let δ := min a d
  let δ₀ := δ / 2
  let δ₁ := 3 * δ / 4
  have hδ : 0 < δ := lt_min ha hd
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  have h01 : δ₀ < δ₁ := by dsimp [δ₀, δ₁]; linarith
  have h0δ : δ₀ < δ := by dsimp [δ₀]; linarith
  have h1δ : δ₁ < δ := by dsimp [δ₁]; linarith
  have h0a := h0δ.trans_le (min_le_left a d)
  have h0d' := h0δ.trans_le (min_le_right a d)
  have h1d := h1δ.trans_le (min_le_right a d)
  refine ⟨h6a p b hb ho, ?_, ?_, ?_, ?_, ?_⟩
  · intro c f h e U U' ω ω' hu hw
    exact local_clause h40 h41 p h e U U' ω ω' hu hw
  · intro c f h g U
    exact gauge_clause p h g U
  · intro c f h Θ U
    exact sym_clause h6a h6b p h Θ U
  · intro c f h ω
    exact flat_one h40 ha htag hone h ω
  refine ⟨δ₀, hδ₀, q p.kernel b hb ho, q_local h41 p b hb ho, ?_, ?_, ?_, ψ, hder, hgrad⟩
  · intro c f h U ω e hs
    exact flat_value h0d h40 h0a htag h U ω e hs
  · refine ⟨δ₁, h01, ?_⟩
    intro i U hsmall
    have hs : PlaqSmall P i d (read U) := by
      intro a' hmem
      rw [face_hol, (h0d n _).2]
      exact (hsmall a' (fun k => cover_dist (box_dist (face_bases hmem k)))).trans h1d
    rw [chart_eq h41 p i U E hexp]
    apply ContDiffAt.comp 0 _ ((chartRestrict i E).contDiff.contDiffAt)
    rw [map_zero]
    exact hsmooth i _ hs
  · choose B hB using fun i => h44c p.kernel P i d (hsmooth i) δ₀ hδ₀ h0d'
    refine ⟨fun k => Finset.univ.sup' Finset.univ_nonempty (fun i => B i k), ?_⟩
    intro i U hsmall k
    have hs := plaq_cover (hb := hb) (ho := ho) (i := i) h0d U hsmall
    rw [chart_eq h41 p i U E hexp]
    exact (norm_comp_at_zero _ (chartRestrict_norm i E)
      (hsmooth i _ (fun a' hm => (hs a' hm).trans_lt h0d')) k).trans
      ((hB i _ hs k).trans (Finset.le_sup' (fun j => B j k) (Finset.mem_univ i)))

end Bridge.T7
