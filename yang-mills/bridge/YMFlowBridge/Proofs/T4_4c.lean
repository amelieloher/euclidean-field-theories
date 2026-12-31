/-
Uses OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
The box geometry follows the proof of T4.1.
-/
import YMFlowBridge.Statements.Local
import YM.Gauge.Chart

/-! # Proof of T4.4c

The native logarithm gives smooth chart transitions. Compactness bounds the chart jets.
-/

noncomputable section

namespace Bridge.T4_4c

open YM YM.Lattice YM.RG YM.Wilson
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Frobenius

variable {G : Gauge} {P : Patch} {C : KernelChoices}

private theorem visits_append_cases {x y : Cover} (a b : Walk)
    (hy : y ∈ visits x (a ++ b)) :
    y ∈ visits x a ∨ y ∈ visits (YM.Lattice.stop x a) b := by
  induction a generalizing x with
  | nil => exact Or.inr hy
  | cons d a ih =>
    rw [List.cons_append, visits, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Or.inl List.mem_cons_self
    · exact (ih hy).imp_left (List.mem_cons_of_mem x)

private theorem repeat_visits (a : Step) (n : ℕ) {x y : Cover}
    (hy : y ∈ visits x (List.replicate n a)) :
    ∃ k : ℕ, k ≤ n ∧ y = x + k • a.vec := by
  induction n generalizing x with
  | zero =>
    have h : y = x := by simpa [visits] using hy
    exact ⟨0, le_rfl, by simpa using h⟩
  | succ n ih =>
    rw [List.replicate_succ, visits, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih hy
      exact ⟨k+1, Nat.succ_le_succ hk, by rw [succ_nsmul]; abel⟩

private theorem repeat_between (a : Step) (n : ℕ) {x y : Cover}
    (hy : y ∈ visits x (List.replicate n a)) (j : Axis) :
    min (x j) (((x + n • a.vec : Cover)) j) ≤ y j ∧
      y j ≤ max (x j) (((x + n • a.vec : Cover)) j) := by
  obtain ⟨k, hk, rfl⟩ := repeat_visits a n hy
  rcases a with ⟨d, b | b⟩ <;> by_cases hd : j = d <;>
    simp [Step.vec, step_apply, hd, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul] <;> omega

private theorem straight_end_eq (a : Axis) (d : ℤ) (x : Cover) :
    x + d.natAbs • (Step.mk a (decide (d < 0))).vec = x + d • step a := by
  have hr (s : Step) (n : ℕ) (u : Cover) :
      YM.Lattice.stop u (List.replicate n s) = u + n • s.vec := by
    induction n generalizing u with
    | zero => simp [YM.Lattice.stop]
    | succ n ih => rw [List.replicate_succ, YM.Lattice.stop, ih, succ_nsmul]; abel
  rw [← hr]
  exact straight_stop x a d

private theorem route_visits (lo hi x y : Cover) (hx : lo ≤ x ∧ x ≤ hi)
    (hy : lo ≤ y ∧ y ≤ hi) (o : Order) {v : Cover} (hv : v ∈ visits x (route x y o)) :
    lo ≤ v ∧ v ≤ hi := by
  have aux (axes : List Axis) (hn : axes.Nodup) (u : Cover)
      (hu : lo ≤ u ∧ u ≤ hi) (he : ∀ a ∈ axes, u a = x a)
      (hv : v ∈ visits u (axisRoute x y axes)) : lo ≤ v ∧ v ≤ hi := by
    induction axes generalizing u with
    | nil =>
      have h : v = u := by simpa [axisRoute, visits] using hv
      exact h.symm ▸ hu
    | cons a axes ih =>
      let d := y a - x a
      let w := u + d • step a
      have ha := he a List.mem_cons_self
      have hw : w a = y a := by simp [w, d, ha]
      have hother (j : Axis) (hj : j ≠ a) : w j = u j := by
        simp [w, step_apply, hj]
      have hb (j : Axis) : lo j ≤ w j ∧ w j ≤ hi j := by
        by_cases hj : j = a
        · subst j
          rw [hw]
          exact ⟨hy.1 a, hy.2 a⟩
        · rw [hother j hj]
          exact ⟨hu.1 j, hu.2 j⟩
      change v ∈ visits u (straight a d ++ axisRoute x y axes) at hv
      rcases visits_append_cases _ _ hv with hv | hv
      · have hb' (j : Axis) := repeat_between ⟨a, decide (d < 0)⟩ d.natAbs hv j
        have bounds (j : Axis) : lo j ≤ v j ∧ v j ≤ hi j := by
          have h := hb' j
          rw [straight_end_eq] at h
          exact ⟨(le_min (hu.1 j) (hb j).1).trans h.1,
            h.2.trans (max_le (hu.2 j) (hb j).2)⟩
        exact ⟨fun j => (bounds j).1, fun j => (bounds j).2⟩
      · rw [straight_stop] at hv
        refine ih (List.nodup_cons.mp hn).2 w ⟨fun j => (hb j).1, fun j => (hb j).2⟩
          (fun j hj => ?_) hv
        have hne : j ≠ a := fun e => (List.nodup_cons.mp hn).1 (e ▸ hj)
        rw [hother j hne]
        exact he j (List.mem_cons_of_mem _ hj)
  exact aux (allAxes o) ((List.nodup_finRange _).map o.injective) x hx (fun _ _ => rfl) hv

private theorem patch_routes (x y : P.Points) (o : Order) {v : Cover}
    (hv : v ∈ visits x.val (route x.val y.val o)) : v ∈ P.sites :=
  box_test.mpr (route_visits _ _ _ _ (box_test.mp x.property) (box_test.mp y.property) o hv)

private theorem box_bounds {i : Axis} {x : Cover} :
    x ∈ boxSites P i ↔ (∀ j, -(P.radius : ℤ) ≤ x j) ∧
      (∀ j, x j ≤ (P.radius : ℤ) + if j = i then (P.L.val : ℤ) else 0) :=
  Finset.mem_Icc

private theorem patch_in_box (i : Axis) {x : Cover} (hx : x ∈ P.sites) :
    x ∈ boxSites P i := by
  obtain ⟨hl, hu⟩ := box_test.mp hx
  refine box_bounds.mpr ⟨hl, fun j => (hu j).trans ?_⟩
  split <;> omega

private theorem shifted_in_box (i : Axis) {x : Cover} (hx : x ∈ P.sites) :
    x + bondShift P i ∈ boxSites P i := by
  obtain ⟨hl, hu⟩ := box_test.mp hx
  have hb (j : Axis) : (bondShift P i) j = if j = i then (P.L.val : ℤ) else 0 := by
    by_cases hj : j = i <;> simp [bondShift, step_apply, hj]
  apply box_bounds.mpr
  constructor <;> intro j <;> rw [Pi.add_apply, hb] <;> have := hl j <;> have := hu j <;>
    split <;> omega

private theorem bond_visits (i : Axis) (x : P.Points) {v : Cover}
    (hv : v ∈ visits x.val (alongBond P i)) : v ∈ boxSites P i := by
  have hl := box_bounds.mp (patch_in_box i x.property)
  have hr := box_bounds.mp (shifted_in_box i x.property)
  have h (j : Axis) := repeat_between (posDir i) P.L.val hv j
  exact box_bounds.mpr ⟨fun j => (le_min (hl.1 j) (hr.1 j)).trans (h j).1,
    fun j => (h j).2.trans (max_le (hl.2 j) (hr.2 j))⟩

private theorem choose_eq_of_pred_eq {A : Type*} {p q : A → Prop} (h : p = q)
    (hp : ∃ x, p x) (hq : ∃ x, q x) : hp.choose = hq.choose := by
  subst q
  rfl

private theorem frame_reads {U V : CoverConfig G}
    (h : Agrees (↑P.sites : Set Cover) U V) (t : P.FrameTag) :
    P.frame C U t = P.frame C V t := by
  classical
  have ht (x y : P.Points) (o : Order) :
      travel U x.val (route x.val y.val o) = travel V x.val (route x.val y.val o) :=
    travel_local _ _ U V fun e he hf => h e (patch_routes x y o he) (patch_routes x y o hf)
  have ha : P.axial U = P.axial V := funext fun a => funext fun x => ht a.1 x a.2
  have hv (f : P.Frame G) : P.via f U = P.via f V := by
    funext x y o
    simp only [Patch.via, ht]
  have hs : P.score U = P.score V := by
    funext f
    simp only [Patch.score, hv]
  have hm : (fun f => P.minimizing U f) = (fun f => P.minimizing V f) := by
    funext f
    simp only [Patch.minimizing, congrFun hs]
  have hsel : P.selected U = P.selected V := by
    unfold Patch.selected
    exact choose_eq_of_pred_eq hm (P.min_exists U) (P.min_exists V)
  have hmin : P.usesMin C U ↔ P.usesMin C V := by
    simp only [Patch.usesMin, ha, hv]
  by_cases hh : P.usesMin C V
  · simp only [Patch.frame, if_pos hh, if_pos (hmin.mpr hh), hsel]
  · simp only [Patch.frame, if_neg hh, if_neg (mt hmin.mp hh), ha]


private theorem pred_reads (i : Axis) {U V : CoverConfig G}
    (h : ∀ e ∈ boxLinks P i, U e = V e) :
    coverPredMat C P i U = coverPredMat C P i V := by
  classical
  have ha : Agrees (↑(boxSites P i) : Set Cover) U V := by
    intro e he hf
    apply h e
    simpa [boxLinks] using And.intro he hf
  have hr : Agrees (↑P.sites : Set Cover) (translate (bondShift P i) U)
      (translate (bondShift P i) V) := by
    intro e he hf
    apply ha (e.1 + bondShift P i, e.2) (shifted_in_box i he)
    rw [add_right_comm]
    exact shifted_in_box i hf
  have hc : coverConnector C P i U (defaultTag P) (defaultTag P) =
      coverConnector C P i V (defaultTag P) (defaultTag P) := by
    funext x
    have ht := travel_local x.val (alongBond P i) U V
      (fun e he hf => ha e (bond_visits i x he) (bond_visits i x hf))
    simp only [coverConnector, frame_reads (C := C) hr, ht,
      frame_reads (C := C) (fun e he hf => ha e (patch_in_box i he) (patch_in_box i hf))]
  unfold coverPredMat coverPred₀ coverPred
  rw [hc]

private abbrev D (G : Gauge) (P : Patch) (i : Axis) := boxLinks P i → G.Color

private theorem plog_coords (i : Axis) (U : CoverConfig G) :
    Tendsto (fun V : CoverConfig G => fun e : boxLinks P i =>
      G.plog (G.mat (V e * (U e)⁻¹))) (𝓝 U) (𝓝 (0 : D G P i)) := by
  apply tendsto_pi_nhds.mpr
  intro e
  have h : Continuous fun V : CoverConfig G => G.mat (V e * (U e)⁻¹) :=
    G.continuous_mat.comp ((continuous_apply e.val).mul continuous_const)
  have ht : Tendsto (fun V : CoverConfig G => G.mat (V e * (U e)⁻¹)) (𝓝 U) (𝓝 1) := by
    simpa only [mul_inv_cancel, Gauge.mat_one] using (h.continuousAt (x := U)).tendsto
  simpa only [Gauge.plog_one, Function.comp_def, Pi.zero_apply] using G.plog_diff.continuousAt.tendsto.comp ht

private def transition (i : Axis) (p : D G P i × D G P i) : D G P i :=
  fun e => G.plog (G.mat (G.lieExp (p.2 e) * G.lieExp (p.1 e)))

private theorem transition_zero (i : Axis) :
    transition (G := G) (P := P) i 0 = 0 := by
  funext e
  simp [transition]

private theorem transition_smooth (i : Axis) :
    ContDiffAt ℝ ω (transition (G := G) (P := P) i) 0 := by
  apply contDiffAt_pi.mpr
  intro e
  have h (f : (D G P i × D G P i) → D G P i) (hf : ContDiff ℝ ω f) :
      ContDiff ℝ ω (fun p => G.mat (G.lieExp (f p e))) :=
    G.exp_jet.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : boxLinks P i => G.Color) e).contDiff.comp hf)
  have hm := (h Prod.snd contDiff_snd).mul (h Prod.fst contDiff_fst)
  have hp : ContDiffAt ℝ ω G.plog
      (G.mat (G.lieExp ((0 : D G P i) e)) * G.mat (G.lieExp ((0 : D G P i) e))) := by
    simpa using G.plog_diff
  simpa only [transition, G.mat_mul, Function.comp_def] using hp.comp (0 : D G P i × D G P i) hm.contDiffAt

private theorem chart_germs (i : Axis) (U : CoverConfig G) :
    ∀ᶠ V in 𝓝 U, ∀ᶠ v in 𝓝 (0 : D G P i),
      coverChart (coverPredMat C P i) (boxLinks P i) V v =
        coverChart (coverPredMat C P i) (boxLinks P i) U
          (transition i ((fun e => G.plog (G.mat (V e * (U e)⁻¹))), v)) := by
  have h : ∀ᶠ V in 𝓝 U, ∀ e : boxLinks P i,
      G.lieExp (G.plog (G.mat (V e * (U e)⁻¹))) = V e * (U e)⁻¹ := by
    apply eventually_all.mpr
    intro e
    have hc : Continuous fun V : CoverConfig G => V e * (U e)⁻¹ :=
      (continuous_apply e.val).mul continuous_const
    have ht : Tendsto (fun V : CoverConfig G => V e * (U e)⁻¹) (𝓝 U) (𝓝 1) := by
      simpa only [mul_inv_cancel] using (hc.continuousAt (x := U)).tendsto
    exact ht.eventually G.plog_right
  have hlog : ∀ᶠ p in 𝓝 (0 : D G P i × D G P i), ∀ e : boxLinks P i,
      G.lieExp (transition i p e) = G.lieExp (p.2 e) * G.lieExp (p.1 e) := by
    apply eventually_all.mpr
    intro e
    have hc : Continuous fun p : D G P i × D G P i =>
        G.lieExp (p.2 e) * G.lieExp (p.1 e) :=
      (G.lieExp_cont.comp ((continuous_apply e).comp continuous_snd)).mul
        (G.lieExp_cont.comp ((continuous_apply e).comp continuous_fst))
    have ht : Tendsto (fun p : D G P i × D G P i =>
        G.lieExp (p.2 e) * G.lieExp (p.1 e)) (𝓝 0) (𝓝 1) := by
      simpa using (hc.continuousAt (x := 0)).tendsto
    exact ht.eventually G.plog_right
  change ∀ᶠ p in 𝓝 ((0 : D G P i), (0 : D G P i)), _ at hlog
  rw [nhds_prod_eq] at hlog
  obtain ⟨_, hb, _, hv, hrec⟩ := eventually_prod_iff.mp hlog
  filter_upwards [h, (plog_coords i U).eventually hb] with V hV hB
  filter_upwards [hv] with v hv'
  apply pred_reads
  intro e he
  simp only [dif_pos he]
  rw [hrec hB hv' ⟨e, he⟩, hV ⟨e, he⟩, ← mul_assoc, inv_mul_cancel_right]

private theorem slice_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × E → F) (a : E) (k : ℕ)
    (hf : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) f (a, 0)) :
    iteratedFDeriv ℝ k (fun v => f (a, v)) 0 =
      (iteratedFDeriv ℝ k f (a, 0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E E) := by
  let L := ContinuousLinearMap.inr ℝ E E
  let g := fun p : E × E => f ((a, 0) + p)
  have hg : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) g 0 := by
    have ht : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞)
        (fun p : E × E => (a, 0) + p) 0 := contDiffAt_const.add contDiffAt_id
    have hh : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) f ((a, 0) + (0 : E × E)) := by
      simpa only [add_zero] using hf
    exact hh.comp 0 ht
  obtain ⟨s, hs, hzero, hd⟩ := (hg.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hd
  have hzs : L (0 : E) ∈ s := by simpa only [map_zero] using hzero
  have he := L.iteratedFDerivWithin_comp_right hd hs.uniqueDiffOn
    (hs.preimage L.continuous).uniqueDiffOn hzs le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (hs.preimage L.continuous) hzs,
    iteratedFDerivWithin_of_isOpen k hs hzs, map_zero,
    iteratedFDeriv_comp_add_left, add_zero] at he
  simpa [g, L, Function.comp_def] using he

private theorem jet_continuous (i : Axis) (U : CoverConfig G) (k : ℕ)
    (h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (coverChart (coverPredMat C P i) (boxLinks P i) U) 0) :
    ContinuousAt (fun V : CoverConfig G =>
      iteratedFDeriv ℝ k (coverChart (coverPredMat C P i) (boxLinks P i) V) 0) U := by
  let f := coverChart (coverPredMat C P i) (boxLinks P i) U ∘ transition i
  have hn : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0 := by
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (coverChart (coverPredMat C P i) (boxLinks P i) U) (transition i 0) := by
      rw [transition_zero]
      exact h
    exact hh.comp 0 ((transition_smooth i).of_le le_top)
  let a := fun V : CoverConfig G => fun e : boxLinks P i => G.plog (G.mat (V e * (U e)⁻¹))
  have ha : Tendsto (fun V => (a V, (0 : D G P i))) (𝓝 U) (𝓝 (0 : D G P i × D G P i)) :=
    (plog_coords i U).prodMk_nhds tendsto_const_nhds
  have hzero : (a U, (0 : D G P i)) = 0 := by
    have hz : a U = 0 := by funext e; simp [a]
    simp [hz]
  let L := ContinuousLinearMap.inr ℝ (D G P i) (D G P i)
  have ht := (ContinuousMultilinearMap.continuous_precomp (F := Fin G.repDim → Fin G.repDim → ℂ)
    (fun _ : Fin k => L)).continuousAt (x := iteratedFDeriv ℝ k f 0) |>.tendsto
  have hc := (hf.continuousAt_iteratedFDeriv hn).tendsto.comp ha
  have hd : ContinuousAt (fun V => (iteratedFDeriv ℝ k f (a V, 0)).compContinuousLinearMap
      (fun _ => L)) U := by
    simpa only [ContinuousAt, hzero, Function.comp_def] using ht.comp hc
  apply hd.congr
  have hh : ∀ᶠ p in 𝓝 (0 : D G P i × D G P i), ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) f p :=
    (hf.of_le hn).eventually (by simp)
  filter_upwards [ha.eventually hh, chart_germs (C := C) (P := P) i U] with V hV he
  have he' : coverChart (coverPredMat C P i) (boxLinks P i) V =ᶠ[𝓝 0]
      (fun v => f (a V, v)) := he
  exact (slice_deriv f (a V) k hV).symm.trans (he'.iteratedFDeriv ℝ k).eq_of_nhds.symm

theorem proof : T4_4c.Stmt := by
  classical
  intro G C P i δ hs δ₀ _ hδ
  let K : Set (CoverConfig G) := {U | ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ₀}
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    simp only [K, setOf_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
    exact isClosed_le (G.continuous_chord.comp (continuous_travel _ _)) continuous_const
  have hb (k : ℕ) : ∃ c : ℝ, ∀ U ∈ K,
      ‖iteratedFDeriv ℝ k (coverChart (coverPredMat C P i) (boxLinks P i) U) 0‖ ≤ c := by
    let j := fun U : CoverConfig G => ‖iteratedFDeriv ℝ k (coverChart (coverPredMat C P i) (boxLinks P i) U) 0‖
    have hj : ContinuousOn j K := by
      intro U hU
      exact (jet_continuous i U k (hs U (fun p hp => (hU p hp).trans_lt hδ))).norm.continuousWithinAt
    obtain ⟨c, hc⟩ := hK.bddAbove_image hj
    exact ⟨c, fun U hU => hc (mem_image_of_mem j hU)⟩
  choose Cq hCq using hb
  exact ⟨Cq, fun U hU k => hCq k U hU⟩

end Bridge.T4_4c
