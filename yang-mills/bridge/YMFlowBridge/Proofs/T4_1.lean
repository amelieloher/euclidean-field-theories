/-
Uses and adapts OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
The frame comparison follows YM/Next/FLUCTUATIONS/Prediction.lean.
-/
import YMFlowBridge.Statements.Local
import YM.Branch.Predict

/-! # Proof of T4.1

Gauge covariance follows from cancellation at the connector endpoints.
Locality follows from coordinate bounds on the walks and agreement on internal links.
-/

namespace Bridge.T4_1

open YM YM.Lattice YM.RG YM.Wilson

variable {G : Gauge} {P : Patch} {C : KernelChoices}

private theorem bond_end (i : Axis) (x : Cover) :
    YM.Lattice.stop x (alongBond P i) = x + bondShift P i := by
  have he : alongBond P i = straight i (P.L.val : ℤ) := by
    simp [alongBond, straight, posDir]
  rw [he, straight_stop, bondShift, Nat.cast_smul_eq_nsmul]

private theorem gauge_claims (hb : P.Branches C G) (i : Axis)
    (g : Cover → G.El) (U : CoverConfig G) (l r : P.FrameTag) (z : P.Points) :
    coverPred C P i (gauge g U) l r z = g 0 * coverPred C P i U l r z * (g (bondShift P i))⁻¹ ∧
    P.frameMass C (gauge g U) l = P.frameMass C U l ∧
    P.frameMass C (translate (bondShift P i) (gauge g U)) r =
      P.frameMass C (translate (bondShift P i) U) r ∧
    P.predictorMass C (coverConnector C P i (gauge g U) l r) z =
      P.predictorMass C (coverConnector C P i U l r) z := by
  let b := bondShift P i
  have ht : translate b (gauge g U) = gauge (fun x => g (x + b)) (translate b U) := by
    funext e
    simp only [translate, Lattice.gauge]
    rw [add_right_comm e.1 b (step e.2)]
  have hl := P.frame_gauged hb g U l
  have hr := P.frame_gauged hb (fun x => g (x + b)) (translate b U) r
  have hc : coverConnector C P i (gauge g U) l r =
      fun x => g 0 * coverConnector C P i U l r x * (g b)⁻¹ := by
    funext x
    unfold coverConnector
    rw [ht, hl.2, hr.2, travel_gauge, bond_end]
    simp only [Patch.changed, show P.center.val = 0 from rfl, zero_add]
    dsimp only [b]
    group
  have hp := P.bond_gauge (h := hb) (g 0) (g b)⁻¹ (coverConnector C P i U l r) z
  refine ⟨?_, hl.1, ?_, ?_⟩
  · unfold coverPred
    rw [hc]
    exact hp.2
  · change P.frameMass C (translate b (gauge g U)) r = P.frameMass C (translate b U) r
    rw [ht]
    exact hr.1
  · rw [hc]
    exact hp.1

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

private theorem facesum_eq {U V : CoverConfig G} (h : Agrees (↑P.sites : Set Cover) U V) :
    P.facesum U = P.facesum V := by
  classical
  unfold Patch.facesum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · apply congrArg G.chord
    exact travel_local _ _ U V fun e he hf => h e (hp _ he) (hp _ hf)
  · rfl

private theorem axialCost_eq {U V : CoverConfig G} (h : Agrees (↑P.sites : Set Cover) U V)
    (ha : P.axial U = P.axial V) (t : P.FrameTag) :
    P.axialCost U t = P.axialCost V t := by
  unfold Patch.axialCost
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [ha, h (x.val,j) x.property hj]
  · rfl

private theorem frame_reads (hb : P.Branches C G) {U V : CoverConfig G}
    (h : Agrees (↑P.sites : Set Cover) U V) (t : P.FrameTag) :
    P.frame C U t = P.frame C V t ∧ P.frameMass C U t = P.frameMass C V t := by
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
  have hm : P.usesMin C U ↔ P.usesMin C V := by simp only [Patch.usesMin, ha, hv]
  by_cases hh : P.usesMin C V
  · simp only [Patch.frame, Patch.frameMass, if_pos hh, if_pos (hm.mpr hh), and_true]
    have hmin : P.minimizing V (P.selected U) := by
      simp only [Patch.minimizing, ← hs]
      exact (P.min_exists U).choose_spec
    exact (hb.frame_unique V hh).unique hmin (P.min_exists V).choose_spec
  · have he : P.eligible C U = P.eligible C V := by
      simp only [Patch.eligible, axialCost_eq h ha, facesum_eq h]
    simp only [Patch.frame, Patch.frameMass, if_neg hh, if_neg (mt hm.mp hh), ha, he, and_self]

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

private theorem locality_claims (hb : P.Branches C G) (i : Axis)
    (l r : P.FrameTag) (z : P.Points) :
    LocalOn (↑(boxSites P i) : Set Cover) (fun U : CoverConfig G => coverPred C P i U l r z) ∧
    LocalOn (↑(boxSites P i) : Set Cover) (fun U : CoverConfig G => P.frameMass C U l) ∧
    LocalOn (↑(boxSites P i) : Set Cover)
      (fun U : CoverConfig G => P.frameMass C (translate (bondShift P i) U) r) ∧
    LocalOn (↑(boxSites P i) : Set Cover)
      (fun U : CoverConfig G => P.predictorMass C (coverConnector C P i U l r) z) := by
  have hl {U V : CoverConfig G} (h : Agrees (↑(boxSites P i) : Set Cover) U V) :=
    frame_reads hb (fun e he hf => h e (patch_in_box i he) (patch_in_box i hf)) l
  have hr {U V : CoverConfig G} (h : Agrees (↑(boxSites P i) : Set Cover) U V) :
      Agrees (↑P.sites : Set Cover) (translate (bondShift P i) U) (translate (bondShift P i) V) := by
    intro e he hf
    apply h (e.1 + bondShift P i,e.2) (shifted_in_box i he)
    rw [add_right_comm]
    exact shifted_in_box i hf
  have hc {U V : CoverConfig G} (h : Agrees (↑(boxSites P i) : Set Cover) U V) :
      coverConnector C P i U l r = coverConnector C P i V l r := by
    funext x
    have ht := travel_local x.val (alongBond P i) U V
      (fun e he hf => h e (bond_visits i x he) (bond_visits i x hf))
    simp only [coverConnector, (hl h).1, (frame_reads hb (hr h) r).1, ht]
  exact ⟨fun _ _ h => congrArg (fun X => P.predict C X z) (hc h),
    fun _ _ h => (hl h).2, fun _ _ h => (frame_reads hb (hr h) r).2,
    fun _ _ h => congrArg (fun X => P.predictorMass C X z) (hc h)⟩

theorem proof : T4_1.Stmt := by
  intro G C P hb i
  exact ⟨gauge_claims hb i, locality_claims hb i⟩

end Bridge.T4_1
