import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Proof of T10.5(a)

Localize the clip, mask and cutoff differences to plaquettes above half the native threshold.
-/

noncomputable section

namespace Bridge.T10_5a

open YM YM.RG YM.RG.Supply YM.Lattice YM.Wilson YMFlow

variable {s : Side} {Gg : YM.Gauge}

private def bad (t : ℝ) (U : Config Gg s) : Finset (Face (Per s)) := by
  classical
  exact Finset.univ.filter fun q => t / 2 < Gg.chord (faceValue U q)

private theorem bad_pull_card (t : ℝ) (U : Config Gg s) (a : Signed) :
    (bad (Gg := Gg) (s := s) t (pull a 0 U)).card ≤ (bad t U).card := by
  classical
  let f : Face (Per s) → Face (Per s) := Face.send a 0
  refine Finset.card_le_card_of_injOn f ?_ (Face.injective_send a (0 : Lattice.Site s)).injOn
  intro q hq
  have he := Face.send_price U q a 0 Gg.chord Gg.chord_inv (fun k g => Gg.chord_conj g k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ (Finset.mem_filter.mp hq).2⟩

private theorem visits_length {R : Type} [AddCommGroup R] [One R] (W : Walk) (x : Four R) :
    (visits x W).length = W.length + 1 := by
  induction W generalizing x with
  | nil => rfl
  | cons d W ih => simp only [visits, List.length_cons, ih]

private theorem touched_card (q : Face (Per s)) : (touched q).card ≤ 5 :=
  (List.toFinset_card_le _).trans (by rw [visits_length]; rfl)

private theorem bad_vertices_card (t : ℝ) (U : Config Gg s) :
    ((bad t U).biUnion touched).card ≤ 5 * (bad t U).card := by
  classical
  calc
    _ ≤ ∑ q ∈ bad t U, (touched q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ bad t U, 5 := Finset.sum_le_sum fun q _ => touched_card q
    _ = _ := by simp [Nat.mul_comm]

private theorem flags_subset (t : ℝ) (ht : 0 ≤ t) (U : Config Gg s) :
    flags t U ⊆ (bad t U).biUnion touched := by
  classical
  intro x hx
  obtain ⟨q, hq, hc⟩ := (flags_spec t U x).mp hx
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, hq⟩

private theorem gas_log_le (p : BudgetPoint) (A : Activities Gg s) (U : Config Gg s)
    (w : ℝ) (hw : w ≤ 1) (hg : 0 < A.gas p U)
    (hle : A.gas p U ≤ Real.exp ((flags p.threshold U).card * w)) :
    Real.log (A.gas p U) ≤ 5 * ((bad p.threshold U).card : ℝ) := by
  calc
    _ ≤ Real.log (Real.exp ((flags p.threshold U).card * w)) := Real.log_le_log hg hle
    _ = _ * w := Real.log_exp _
    _ ≤ (flags p.threshold U).card * 1 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact_mod_cast (Finset.card_le_card (flags_subset _ p.threshold_pos.le U)).trans (bad_vertices_card _ U)

private theorem face_read {n : ℕ} (U : Field (Torus s) (SU (n + 2))) (q : Face (Per s)) :
    faceValue (read U) q = toEl (hol U q) := by
  have he (x : Lattice.Site s) (i j : Axis) : x + step i + step j - step i = x + step j := by abel
  have he' (x : Lattice.Site s) (j : Axis) : x + step j - step j = x := add_sub_cancel_right _ _
  simp only [faceValue, square, travel, Step.pos_read, Step.neg_read, Step.vec_pos,
    Step.vec_neg, ← sub_eq_add_neg, he, he', mul_one, read, hol, toEl_mul, toEl_inv]
  simp only [← mul_assoc, show (YMFlow.unit : Axis → Lattice.Site s) = step from rfl]

private theorem ball_card (x : Lattice.Site s) (r : ℕ) :
    (Finset.univ.filter fun y : Lattice.Site s => separation y x ≤ r).card ≤ (2 * r + 1)^4 := by
  let B := Finset.univ.filter fun y : Lattice.Site s => separation y x ≤ r
  let code (y : B) (i : Axis) : Fin (2 * r + 1) :=
    ⟨(lift (y.val - x) i + r).toNat, by
      have hy : (lift (y.val - x) i).natAbs ≤ r :=
        (Finset.le_sup (f := fun j => (lift (y.val - x) j).natAbs) (Finset.mem_univ i)).trans
          (Finset.mem_filter.mp y.property).2
      omega⟩
  have hinj : Function.Injective code := by
    intro y z h
    apply Subtype.ext
    have hl : lift (y.val - x) = lift (z.val - x) := by
      funext i
      have hs (v : B) : (lift (v.val - x) i).natAbs ≤ r :=
        (Finset.le_sup (f := fun j => (lift (v.val - x) j).natAbs) (Finset.mem_univ i)).trans
          (Finset.mem_filter.mp v.property).2
      have hi := congrArg (fun f => (f i).val) h
      change (lift (y.val - x) i + r).toNat = (lift (z.val - x) i + r).toNat at hi
      have hy := hs y
      have hz := hs z
      omega
    exact sub_left_inj.mp (by simpa only [wrap_lift] using congrArg (wrap s) hl)
  have hc := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

private theorem regular_loss (A : Activities Gg s) (p : BudgetPoint) (U : Config Gg s)
    (i : ℕ) {b : ℝ} (hb : p.supBounds (A.reg i).site (A.reg i).support (A.E i) b) :
    -(if Disjoint (A.reg i).support ((bad p.threshold U).biUnion touched) then 0 else b) ≤
      A.regularOccurrence p i U - ETerm A p.threshold i U := by
  classical
  let X := (A.reg i).support
  let T := Finset.univ.filter fun q : Face (Per s) => ¬ Disjoint (touched q) X
  let c (q : Face (Per s)) := chi (Gg.chord (faceValue U q)^2 / p.threshold^2)
  change -(if Disjoint X ((bad p.threshold U).biUnion touched) then 0 else b) ≤
    masked p.threshold X (A.E i) U - A.E i U * ∏ q ∈ T, c q
  by_cases hd : Disjoint X ((bad p.threshold U).biUnion touched)
  · have hh : Healthy p.threshold X U := Disjoint.mono_right (flags_subset _ p.threshold_pos.le _) hd
    have hc : ∏ q ∈ T, c q = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      have hbad : ¬ p.threshold / 2 < Gg.chord (faceValue U q) := by
        intro h
        obtain ⟨x, hx, hxX⟩ :=
          Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
        exact Finset.disjoint_left.mp hd hxX
          (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hx⟩)
      apply chi_of_le
      rw [div_le_iff₀ (sq_pos_of_pos p.threshold_pos)]
      nlinarith [Gg.chord_nonneg (faceValue U q), le_of_not_gt hbad]
    rw [if_pos hd, masked_eq _ _ _ _ hh, hc, mul_one, sub_self, neg_zero]
  · rw [if_neg hd]
    by_cases hh : Healthy p.threshold X U
    · rw [masked_eq _ _ _ _ hh, ← mul_one_sub]
      have hE := hb.2 U hh [] (Nat.zero_le _) (by simp)
      have h0 : 0 ≤ ∏ q ∈ T, c q := Finset.prod_nonneg fun q _ => (chi_mem _).1
      have h1 : ∏ q ∈ T, c q ≤ 1 := Finset.prod_le_one
        (fun q _ => (chi_mem (Gg.chord (faceValue U q)^2 / p.threshold^2)).1)
        (fun q _ => (chi_mem (Gg.chord (faceValue U q)^2 / p.threshold^2)).2)
      have hlow : -b ≤ A.E i U := by
        change ‖A.E i U‖ ≤ b at hE
        exact neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hE)
      exact (by nlinarith [hb.1] : -b ≤ -b * (1 - ∏ q ∈ T, c q)).trans
        (mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr h1))
    · obtain ⟨x, hx, hf⟩ := Finset.not_disjoint_iff.mp hh
      obtain ⟨q, hq, ht⟩ := (flags_spec p.threshold U x).mp hf
      have hqT : q ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨x, hq, hx⟩⟩
      have hq0 : c q = 0 := by
        apply chi_of_ge
        rw [le_div_iff₀ (sq_pos_of_pos p.threshold_pos)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (add_nonneg p.threshold_pos.le
          (Gg.chord_nonneg (faceValue U q)))]
      rw [masked_ne _ _ _ _ hh, Finset.prod_eq_zero hqT hq0, mul_zero, sub_zero]
      exact neg_nonpos.mpr hb.1

private theorem atom_stencil_card {k : ℕ} (a : Atom Gg k) :
    a.stencil.card ≤ 1 + 2 * a.length := by
  classical
  calc
    _ ≤ (Finset.univ.biUnion fun i => (a.leg i).stencil).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ i, (a.leg i).stencil.card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ _ := by
      rw [Atom.length, Finset.mul_sum, add_comm 1]
      apply Nat.add_le_add_right
      apply Finset.sum_le_sum
      intro i _
      unfold Slot.stencil
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _)
        (List.toFinset_card_le _)) |>.trans ?_
      rw [visits_length, visits_length]
      change (a.leg i).walk.length + 1 + (4 + 1) ≤ 2 * ((a.leg i).walk.length + 4)
      omega

private theorem atom_fail_card {k : ℕ} (a : Atom Gg k) (p : BudgetPoint) (U : Config Gg s) :
    (by classical exact Finset.univ.filter fun x => ¬ Healthy p.threshold (a.footprint x) U :
      Finset (Lattice.Site s)).card ≤ (flags p.threshold U).card * (1 + 2 * a.length) := by
  classical
  let T := (flags p.threshold U).biUnion fun y => a.stencil.image fun z => y - wrap s z
  have hsub : (Finset.univ.filter fun x => ¬ Healthy p.threshold (a.footprint x) U) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, hf⟩ := Finset.not_disjoint_iff.mp
      (show ¬ Disjoint (a.footprint x) (flags p.threshold U) from (Finset.mem_filter.mp hx).2)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_biUnion.mpr ⟨_, hf, Finset.mem_image.mpr ⟨z, hz, ?_⟩⟩
    abel
  calc
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ flags p.threshold U, (a.stencil.image fun z => y - wrap s z).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ flags p.threshold U, (1 + 2 * a.length) :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (atom_stencil_card a)
    _ = _ := by simp

private theorem flat_face (q : Face (Per s)) :
    faceValue (1 : Config Gg s) q = 1 := by
  simp [faceValue, square, travel]

private theorem flat_flags (p : BudgetPoint) : flags p.threshold (1 : Config Gg s) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨q, _, hq⟩ := (flags_spec p.threshold (1 : Config Gg s) x).mp hx
  rw [flat_face, Gg.chord_one] at hq
  exact p.threshold_pos.not_gt hq

private theorem flat_principal (R : PathData Gg) (c : Clip) (p : BudgetPoint) (β : ℝ) :
    R.principal c p β (1 : Config Gg s) = principalRaw R c β (1 : Config Gg s) := by
  classical
  have hh (X : Support s) : Healthy p.threshold X (1 : Config Gg s) := by
    simp [Healthy, flat_flags]
  have hk (x : Lattice.Site s) : PathData.kept c p.threshold x (1 : Config Gg s) := by
    intro q
    rw [flat_face, Gg.chord_one]
    exact mul_nonneg p.threshold_pos.le (Real.exp_pos _).le
  have ha {k : ℕ} (a : Atom Gg k) (x : Lattice.Site s) :
      a.placed p 1 x = a.unmasked 1 x := masked_eq _ _ _ _ (hh _)
  simp only [PathData.principal, principalRaw, PathData.baseTerm, PathData.clipped,
    PathData.atomSeries, ha, hk, flat_face, Gg.chord_one, p.threshold_pos.le, if_pos]

private theorem flat_regular (A : Activities Gg s) (p : BudgetPoint) (j : ℕ) :
    A.regularOccurrence p j 1 = ETerm A p.threshold j 1 := by
  classical
  have hh : Healthy p.threshold (A.reg j).support (1 : Config Gg s) := by
    simp [Healthy, flat_flags]
  rw [Activities.regularOccurrence, masked_eq _ _ _ _ hh]
  simp [ETerm, flat_face, chi_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private theorem flat_pull (t : Signed) :
    pull t (0 : Lattice.Site s) (1 : Config Gg s) = 1 := by
  funext e
  simp [pull, Step.read]

private theorem scale {n : ℕ} {p : Sheet (G n)} {b : Side} (F : HS.PrefixFamily p b)
    {nn v i : ℕ} {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hc : Coarse F nn v i u w)
    (h1 : T10_1.Stmt) (hb : max 12 (3 * ((G n).slopeConstant * Real.log b.val)) ≤ F.bar) :
    F.bar ≤ (F.levels nn).clock.hatBeta i ∧
      (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧ u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hd : 0 < d := by
    have h := HS.step_pos (F.levels nn) i
    rw [F.block nn i hc.lt] at h
    exact mul_pos (Gauge.slopeConstant_pos (HS.SU.simple n)) h
  have hi := F.hat nn i hc.lt.le
  have hi' := F.hat nn (i + 1) hc.lt
  change (F.levels nn).clock.hatBeta i = F.bar + i * d at hi
  change (F.levels nn).clock.hatBeta (i + 1) = F.bar + (↑(i + 1) : ℝ) * d at hi'
  have he : (F.levels nn).clock.hatBeta (i + 1) = (F.levels nn).clock.hatBeta i + d := by
    rw [hi, hi', Nat.cast_succ]
    ring
  have hbar : F.bar ≤ (F.levels nn).clock.hatBeta i := by
    rw [hi]
    exact le_add_of_nonneg_right (by positivity)
  have hband := hc.band
  change (F.levels nn).clock.hatBeta (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * (F.levels nn).clock.hatBeta (i + 1) at hband
  rw [he] at hband
  have hdr := hc.relays.drift
  rw [F.block nn i hc.lt] at hdr
  exact ⟨hbar, h1.1 _ _ _ _ hd ((le_max_left _ _).trans (hb.trans hbar))
    ((le_max_right _ _).trans (hb.trans hbar)) hband.1 hband.2 (hdr.trans (F.drift nn i hc.lt))⟩

private theorem connected_distance (S : Support s) (x y : S)
    (h : Relation.ReflTransGen (fun u v : Lattice.Site s =>
      u ∈ S ∧ v ∈ S ∧ separation u v ≤ 1) x.val y.val) :
    separation x.val y.val ≤ S.card := by
  classical
  let G : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ separation a.val b.val ≤ 1
    symm := ⟨fun a b hab => ⟨hab.1.symm, (separation_comm b.val a.val).le.trans hab.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have reach (z : Lattice.Site s) (hz : z ∈ S)
      (hz' : Relation.ReflTransGen (fun u v : Lattice.Site s =>
        u ∈ S ∧ v ∈ S ∧ separation u v ≤ 1) x.val z) : G.Reachable x ⟨z, hz⟩ := by
    induction hz' with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hab ih =>
      by_cases he : a = b
      · subst b
        exact ih hab.1
      · exact (ih hab.1).trans (SimpleGraph.Adj.reachable ⟨fun hh => he (congrArg Subtype.val hh), hab.2.2⟩)
  obtain ⟨w, hw⟩ := (reach y.val y.property h).exists_isPath
  have len {a b : S} (W : G.Walk a b) : separation a.val b.val ≤ W.length := by
    induction W with
    | nil => simp
    | @cons a b c e W ih =>
      exact (separation_triangle a.val b.val c.val).trans
        (by simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm] using Nat.add_le_add e.2 ih)
  exact (len w).trans (by simpa only [Fintype.card_coe] using hw.length_lt.le)

private theorem cover_distance (B : ℕ) {X : Support s} {x y : Lattice.Site s}
    (hx : x ∈ X) (hy : y ∈ X) :
    separation x y ≤ coverNumber B X * (2 * B + 1)^4 := by
  classical
  obtain ⟨D, hD, hcard⟩ := coverNumber_realized B X
  have hc : (halo B D).card ≤ D.card * (2 * B + 1)^4 := by
    have he : halo B D = D.biUnion fun z => Finset.univ.filter fun q => separation q z ≤ B := by
      ext q
      simp only [halo_spec, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [separation_comm q]
    rw [he]
    calc
      _ ≤ ∑ z ∈ D, (Finset.univ.filter fun q => separation q z ≤ B).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ D, (2 * B + 1)^4 := Finset.sum_le_sum fun z _ => ball_card z B
      _ = _ := by simp
  rw [← hcard]
  exact (connected_distance (halo B D) ⟨x, hD.1 hx⟩ ⟨y, hD.1 hy⟩
    (hD.2 x (hD.1 hx) y (hD.1 hy))).trans hc

private theorem selector_card (c : Clip) (p : BudgetPoint) (U : Config Gg s) (r : ℕ)
    (hr : 2 ≤ p.threshold * Real.exp ((r : ℝ) / c.relaxation)) :
    (by classical exact Finset.univ.filter fun x => ¬ PathData.kept c p.threshold x U :
      Finset (Lattice.Site s)).card ≤ (bad p.threshold U).card * (2 * r + 1)^4 := by
  classical
  let T := (bad p.threshold U).biUnion fun q =>
    Finset.univ.filter fun x => separation x q.1 ≤ r
  have hs : (Finset.univ.filter fun x => ¬ PathData.kept c p.threshold x U) ⊆ T := by
    intro x hx
    obtain ⟨q, hq⟩ := not_forall.mp (Finset.mem_filter.mp hx).2
    have hlt := lt_of_not_ge hq
    have hp : p.threshold / 2 < Gg.chord (faceValue U q) := by
      have he := Real.one_le_exp (show 0 ≤ (separation x q.1 : ℝ) / c.relaxation by
        exact div_nonneg (by positivity) c.radius_pos.le)
      exact (by linarith [p.threshold_pos] : p.threshold / 2 ≤ p.threshold).trans_lt
        ((le_mul_of_one_le_right p.threshold_pos.le he).trans_lt hlt)
    have hqr : separation x q.1 ≤ r := by
      by_contra! h
      have he := Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (show (r : ℝ) ≤ separation x q.1 by exact_mod_cast h.le)
          c.radius_pos.le)
      exact ((hr.trans (mul_le_mul_of_nonneg_left he p.threshold_pos.le)).trans_lt hlt).not_ge
        (Gg.chord_le_two _)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr⟩⟩
  calc
    _ ≤ T.card := Finset.card_le_card hs
    _ ≤ ∑ q ∈ bad p.threshold U, (Finset.univ.filter fun x => separation x q.1 ≤ r).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ bad p.threshold U, (2 * r + 1)^4 :=
      Finset.sum_le_sum fun q _ => ball_card q.1 r
    _ = _ := by simp

private theorem ell_bound (R : PathData Gg) {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (U : Config Gg s) (q : Face (Per s)) :
    ‖R.ell U q‖ ≤ 2 * K := by
  let b (i : ℕ) := |(R.row q.2 i).1| * Real.exp (σ * (R.row q.2 i).2.length)
  have hs := ((h.rows q.2).2.1.mul_left 2)
  have hd (i : ℕ) : ‖R.ellTerms q i U‖ ≤ 2 * b i := by
    rw [PathData.ellTerms, norm_smul, Real.norm_eq_abs, mul_comm 2]
    exact mul_le_mul ((le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg h.width.le (by positivity))))) (Slot.eval_norm _ _)
      (norm_nonneg _) ((h.rows q.2).1 i)
  have ht := hs.of_nonneg_of_le (fun i => norm_nonneg (R.ellTerms q i U)) hd
  calc
    _ ≤ ∑' i, ‖R.ellTerms q i U‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' i, 2 * b i := ht.tsum_le_tsum hd hs
    _ = 2 * ∑' i, b i := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.rows q.2).2.2 (by norm_num)

private def siteWeight (ρ : ℝ) (D : ℕ) (x y : Lattice.Site s) : ℝ :=
  Real.exp (-ρ * ((separation x y + D - 1) / D : ℕ))

private theorem summable_siteWeight (ρ : ℝ) (hρ : 0 < ρ) :
    Summable fun j : ℕ => ((j : ℝ) + 1)^4 * Real.exp (-ρ * j) := by
  let f (j : ℕ) := ((j : ℝ) + 1)^4 * Real.exp (-ρ * j)
  have H := (Real.summable_pow_mul_exp_neg_nat_mul 4 hρ).comp_injective
    (i := Nat.succ) Nat.succ_injective
  have H' := H.mul_right (Real.exp ρ)
  have he : f = fun j => (((fun n : ℕ => (n : ℝ)^4 * Real.exp (-ρ * n)) ∘ Nat.succ) j) *
      Real.exp ρ := by
    funext j
    dsimp [f, Function.comp]
    rw [Nat.cast_succ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  change Summable f
  rw [he]
  exact H'

private theorem sum_siteWeight (ρ : ℝ) (hρ : 0 < ρ) (D : ℕ) (hD : 0 < D)
    (y : Lattice.Site s) :
    ∑ x : Lattice.Site s, siteWeight ρ D x y ≤
      (3 * (D : ℝ))^4 * ∑' j : ℕ, ((j : ℝ) + 1)^4 * Real.exp (-ρ * j) := by
  classical
  let k (x : Lattice.Site s) := (separation x y + D - 1) / D
  let I := Finset.univ.image k
  let f (j : ℕ) := ((j : ℝ) + 1)^4 * Real.exp (-ρ * j)
  have hs : Summable f := summable_siteWeight ρ hρ
  have hc (j : ℕ) :
      (Finset.univ.filter fun x => k x = j).card ≤ (2 * (j * D) + 1)^4 := by
    refine (Finset.card_le_card ?_).trans (ball_card y (j * D))
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hj := (Finset.mem_filter.mp hx).2
    have hlt : separation x y + D - 1 < (j + 1) * D := by
      apply (Nat.div_lt_iff_lt_mul hD).mp
      change k x < j + 1
      omega
    rw [Nat.add_mul, one_mul] at hlt
    omega
  calc
    _ = ∑ j ∈ I, ∑ _x ∈ Finset.univ.filter (fun x => k x = j), Real.exp (-ρ * j) := by
      calc
        _ = ∑ j ∈ I, ∑ x ∈ Finset.univ.filter (fun x => k x = j), siteWeight ρ D x y :=
          (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem k hx) _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro x hx
          change Real.exp (-ρ * (k x : ℝ)) = _
          rw [(Finset.mem_filter.mp hx).2]
    _ ≤ ∑ j ∈ I, (3 * (D : ℝ))^4 * f j := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul, show (3 * (D : ℝ))^4 * f j =
          (3 * (D : ℝ) * (j + 1))^4 * Real.exp (-ρ * j) by unfold f; ring]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine (show ((Finset.univ.filter fun x => k x = j).card : ℝ) ≤
        (2 * ((j : ℝ) * D) + 1)^4 by exact_mod_cast hc j).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum I (fun j _ => by unfold f; positivity))
        (by positivity)

private theorem mass_at_vertex (p : BudgetPoint) {b : ℝ} (hb : 0 ≤ b)
    {X : Support s} {x y : Lattice.Site s} (hx : x ∈ X) (hy : y ∈ X) :
    b ≤ siteWeight p.supportExponent ((2 * p.B + 1)^4) x y * p.mass X b := by
  let D := (2 * p.B + 1)^4
  have hc := cover_distance p.B hx hy
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : (separation x y + D - 1) / D ≤ coverNumber p.B X := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    rw [Nat.succ_mul]
    change separation x y ≤ coverNumber p.B X * D at hc
    omega
  unfold siteWeight BudgetPoint.mass
  rw [← mul_assoc, ← Real.exp_add]
  conv_lhs => rw [← one_mul b]
  apply mul_le_mul_of_nonneg_right _ hb
  apply Real.one_le_exp
  have hk' : (((separation x y + D - 1) / D : ℕ) : ℝ) ≤
      coverNumber p.B X := by exact_mod_cast hk
  nlinarith [mul_nonneg p.exponent_pos.le (sub_nonneg.mpr hk')]

private theorem regular_partial (A : Activities Gg s) (p : BudgetPoint) (U : Config Gg s)
    {δ : ℝ} (h : A.EBound p δ) (L : Finset ℕ) :
    ∑ i ∈ L, (ETerm A p.threshold i U - A.regularOccurrence p i U) ≤
      ((bad p.threshold U).biUnion touched).card *
        (((3 * ((2 * (p.B : ℝ) + 1)^4))^4 *
          ∑' j : ℕ, ((j : ℝ) + 1)^4 * Real.exp (-p.supportExponent * j)) * δ) := by
  classical
  obtain ⟨b, hb, H⟩ := h
  let V := (bad p.threshold U).biUnion touched
  let D := (2 * p.B + 1)^4
  let q (x : Lattice.Site s) (i : ℕ) :=
    if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0
  have hδ : 0 ≤ δ := (tsum_nonneg (H 0).1).trans (H 0).2.2
  have hterm (i : ℕ) :
      ETerm A p.threshold i U - A.regularOccurrence p i U ≤
        ∑ y ∈ V, ∑ x : Lattice.Site s, siteWeight p.supportExponent D x y * q x i := by
    have hm : 0 ≤ p.mass (A.reg i).support (b i) := (hb i).1.trans (p.loMass _ _ (hb i).1)
    have hpos (z : Lattice.Site s) : 0 ≤ siteWeight p.supportExponent D (A.reg i).site z *
        p.mass (A.reg i).support (b i) := mul_nonneg (Real.exp_pos _).le hm
    have hl := regular_loss A p U i (hb i)
    simp only [q, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hd : Disjoint (A.reg i).support V
    · rw [if_pos hd] at hl
      exact (by linarith : ETerm A p.threshold i U - A.regularOccurrence p i U ≤ 0).trans
        (Finset.sum_nonneg fun y _ => hpos y)
    · rw [if_neg hd] at hl
      obtain ⟨y, hy, hv⟩ := Finset.not_disjoint_iff.mp hd
      exact (by linarith : ETerm A p.threshold i U - A.regularOccurrence p i U ≤ b i).trans
        ((mass_at_vertex p (hb i).1 (A.reg i).anchor hy).trans (Finset.single_le_sum (fun z _ => hpos z) hv))
  calc
    _ ≤ ∑ i ∈ L, ∑ y ∈ V, ∑ x : Lattice.Site s, siteWeight p.supportExponent D x y * q x i :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ y ∈ V, ∑ x : Lattice.Site s, siteWeight p.supportExponent D x y * ∑ i ∈ L, q x i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ y ∈ V, (∑ x : Lattice.Site s, siteWeight p.supportExponent D x y) * δ := by
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (((H x).2.1.sum_le_tsum L fun i _ => (H x).1 i).trans (H x).2.2) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ hδ
      simpa only [D, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        sum_siteWeight p.supportExponent p.exponent_pos D (by dsimp [D]; positivity) y

private theorem atom_term_loss {k : ℕ} (a : Atom Gg k) (p : BudgetPoint)
    (U : Config Gg s) {σ : ℝ} (hσ : 0 < σ) :
    ∑ x : Lattice.Site s, (a.unmasked U x - a.placed p U x) ≤
      (5 * ((bad p.threshold U).card : ℝ)) * ((1 + 2 / σ) * (2 : ℝ)^k * a.budget σ) := by
  classical
  let T := Finset.univ.filter fun x => ¬ Healthy p.threshold (a.footprint x) U
  have hc : (T.card : ℝ) ≤ (5 * ((bad p.threshold U).card : ℝ)) * (1 + 2 * a.length) := by
    exact_mod_cast (atom_fail_card a p U).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (flags_subset _ p.threshold_pos.le U)).trans
        (bad_vertices_card _ U)))
  have he : 1 + 2 * (a.length : ℝ) ≤ (1 + 2 / σ) * Real.exp (σ * a.length) := by
    have hx : 0 ≤ σ * (a.length : ℝ) := mul_nonneg hσ.le (by positivity)
    calc
      _ ≤ (1 + 2 / σ) * (1 + σ * a.length) := by
        have h : (2 / σ) * (σ * (a.length : ℝ)) = 2 * a.length := by
          field_simp
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hσ.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans' (by linarith))
        (by positivity)
  calc
    _ = ∑ x ∈ T, a.unmasked U x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : Healthy p.threshold (a.footprint x) U
      · simp [Atom.placed, hh]
      · simp [Atom.placed, hh]
    _ ≤ ∑ _x ∈ T, a.magnitude * (2 : ℝ)^k := Finset.sum_le_sum fun x _ =>
      (le_abs_self _).trans (a.unmasked_bound U x)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm : 0 ≤ a.magnitude := by unfold Atom.magnitude; positivity
      unfold Atom.budget
      calc
        _ ≤ (5 * ((bad p.threshold U).card : ℝ)) *
            (((1 + 2 * (a.length : ℝ)) * a.magnitude) * (2 : ℝ)^k) := by
          convert mul_le_mul_of_nonneg_right hc (show 0 ≤ a.magnitude * (2 : ℝ)^k by positivity)
            using 1 <;> first | rfl | ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left he
            (show 0 ≤ 5 * ((bad p.threshold U).card : ℝ) * a.magnitude * (2 : ℝ)^k by positivity)
            using 1 <;> first | rfl | ring

private theorem atom_loss {k : ℕ} (a : ℕ → Atom Gg k) (p : BudgetPoint)
    (U : Config Gg s) {σ K : ℝ} (hσ : 0 < σ)
    (h : SumBudget (fun i => (a i).budget σ) K) :
    ∑ x : Lattice.Site s, ((∑' i, (a i).unmasked U x) - PathData.atomSeries a p U x) ≤
      (5 * ((bad p.threshold U).card : ℝ)) * ((1 + 2 / σ) * (2 : ℝ)^k * K) := by
  classical
  have wu (x : Lattice.Site s) : Summable (fun i => (a i).unmasked U x) := by
    apply Summable.of_norm
    apply (h.2.1.mul_right ((2 : ℝ)^k)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [Real.norm_eq_abs]
    exact ((a i).unmasked_bound U x).trans
      (mul_le_mul_of_nonneg_right ((a i).lower_budget σ hσ) (by positivity))
  have wp (x : Lattice.Site s) : Summable (fun i => (a i).placed p U x) :=
    (PathData.atom_dominated a p x hσ h).summable U
  simp_rw [PathData.atomSeries, ← (wu _).tsum_sub (wp _)]
  rw [← Summable.tsum_finsetSum (fun x _ => (wu x).sub (wp x))]
  calc
    _ ≤ ∑' i, (5 * ((bad p.threshold U).card : ℝ)) *
        ((1 + 2 / σ) * (2 : ℝ)^k * (a i).budget σ) :=
      (summable_sum fun x _ => (wu x).sub (wp x)).tsum_le_tsum (fun i => atom_term_loss (a i) p U hσ)
        ((h.2.1.mul_left _).mul_left _)
    _ ≤ _ := by
      simp only [tsum_mul_left]
      gcongr
      exact h.2.2

private theorem direct_le_one (R : PathData Gg) {c : Clip} {σ K Λ : ℝ} (h : R.Bounds c σ K Λ) :
    c.direct ≤ 1 := by
  let q : PlaqAxes := ⟨(0, 1), by decide⟩
  have he := h.metric q q
  simp only [ite_true, ← sq] at he
  have hn : 0 ≤ ∑ j, R.symbol0 j q ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

private theorem sum_over_faces (T : Finset (Lattice.Site s)) (k : ℝ) : (∑ x : Lattice.Site s, ∑ _j : PlaqAxes,
      if x ∈ T then k else 0) =
      (T.card : ℝ) * (Fintype.card PlaqAxes : ℝ) * k := by
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem base_loss (R : PathData Gg) {c : Clip} {σ K Λ : ℝ} (h : R.Bounds c σ K Λ)
    (p : BudgetPoint) (U : Config Gg s) (r : ℕ)
    (hr : 2 ≤ p.threshold * Real.exp ((r : ℝ) / c.relaxation)) :
    (∑ q : Face (Per s), (c.direct * Gg.chord (faceValue U q)^2 / 2 + ‖R.ell U q‖^2 / 2)) -
      ∑ q : Face (Per s), R.baseTerm c p U q ≤
        (bad p.threshold U).card * (2 + (6 : ℝ) * (2 * (r : ℝ) + 1)^4 * (2 * K)^2 / 2) := by
  classical
  let T := Finset.univ.filter fun x => ¬ PathData.kept c p.threshold x U
  have hc : (T.card : ℝ) ≤ (bad p.threshold U).card * (2 * (r : ℝ) + 1)^4 := by
    exact_mod_cast selector_card c p U r hr
  have hp : (Fintype.card PlaqAxes : ℝ) ≤ 6 := by exact_mod_cast (show Fintype.card PlaqAxes ≤ 6 by decide)
  have hq (q : Face (Per s)) :
      c.direct * Gg.chord (faceValue U q)^2 / 2 + ‖R.ell U q‖^2 / 2 - R.baseTerm c p U q ≤
        (if q ∈ bad p.threshold U then 2 else 0) +
          (if q.1 ∈ T then (2 * K)^2 / 2 else 0) := by
    let d := Gg.chord (faceValue U q)
    have hclip : c.direct * d^2 / 2 - PathData.clipped c p.threshold d ≤
        if q ∈ bad p.threshold U then 2 else 0 := by
      unfold PathData.clipped
      by_cases hh : d ≤ p.threshold
      · rw [if_pos hh, sub_self]
        split <;> norm_num
      · have hqbad : q ∈ bad p.threshold U := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          have hd : p.threshold < d := lt_of_not_ge hh
          change p.threshold / 2 < d
          linarith [p.threshold_pos]
        rw [if_neg hh, if_pos hqbad]
        have hd₀ : 0 ≤ d := Gg.chord_nonneg _
        have hd₂ : d ≤ 2 := Gg.chord_le_two _
        have hprod := mul_le_mul (direct_le_one R h) (pow_le_pow_left₀ hd₀ hd₂ 2)
          (sq_nonneg d) (by norm_num : (0 : ℝ) ≤ 1)
        nlinarith [mul_nonneg (mul_nonneg c.tail_pos.le p.threshold_pos.le) hd₀]
    have hrow : ‖R.ell U q‖^2 / 2 -
        (if PathData.kept c p.threshold q.1 U then ‖R.ell U q‖^2 / 2 else 0) ≤
          if q.1 ∈ T then (2 * K)^2 / 2 else 0 := by
      by_cases hh : PathData.kept c p.threshold q.1 U
      · simp [T, hh]
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hh, not_false_eq_true,
          if_true, if_false, sub_zero]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (ell_bound R h U q) 2) (by norm_num)
    unfold PathData.baseTerm
    linarith
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Fintype.sum_prod_type]
  rw [sum_over_faces]
  have hh := mul_le_mul hc hp (by positivity : 0 ≤ (Fintype.card PlaqAxes : ℝ)) (by positivity)
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ (2 * K)^2 / 2 by positivity)
  nlinarith only [he]

private theorem log_poly {h : ℝ} (hh : 1 ≤ h) (k : ℕ) :
    (1 + Real.log h)^k ≤ (k.factorial : ℝ) * Real.exp 1 * h := by
  have hx : 0 ≤ 1 + Real.log h := by linarith [Real.log_nonneg hh]
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have H := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hx k)
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < h)] at H
  exact H.trans_eq (by ring)

private theorem allowance_le_inv {n : ℕ} (a : Levels (G n)) (i : ℕ)
    (hh : 1 ≤ a.clock.hatBeta i) : a.clock.allowance i ≤ (a.clock.hatBeta i)⁻¹ := by
  let h := a.clock.hatBeta i
  have hs : 1 ≤ Real.sqrt h := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hh)
  have he : 0 < (Real.sqrt h)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hs)
  have hl : (Real.sqrt h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  unfold Calendar.allowance Calendar.hatCoupling
  change (Real.sqrt h)⁻¹ ^ ((11 : ℝ) / 5) ≤ h⁻¹
  calc
    _ ≤ (Real.sqrt h)⁻¹ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he hl (by norm_num)
    _ = _ := by rw [Real.rpow_two, inv_pow, Real.sq_sqrt (show 0 ≤ h by linarith)]

private theorem regular_scale {n : ℕ} (a : Levels (G n)) (i : ℕ)
    (hh : 1 ≤ a.clock.hatBeta i) :
    (3 * ((2 * (a.clock.coverSize i : ℝ) + 1)^4))^4 * a.clock.allowance i ≤
      (3 * (3 : ℝ)^4)^4 * ((32 : ℕ).factorial : ℝ) * Real.exp 1 := by
  let h := a.clock.hatBeta i
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  have hb : (a.clock.coverSize i : ℝ) ≤ Real.log h ^ 2 + 1 := (Nat.ceil_lt_add_one
    (sq_nonneg (Real.log h))).le
  have he : 2 * (a.clock.coverSize i : ℝ) + 1 ≤ 3 * (1 + Real.log h)^2 := by nlinarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (a.clock.coverSize i : ℝ) + 1) he 4
  have hp' := pow_le_pow_left₀ (by positivity :
    0 ≤ 3 * ((2 * (a.clock.coverSize i : ℝ) + 1)^4))
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3)) 4
  calc
    _ ≤ (3 * (3 : ℝ)^4)^4 * (1 + Real.log h)^32 * h⁻¹ := by
      have hh' : 0 ≤ a.clock.allowance i := Real.rpow_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
      have hnon : 0 ≤ (3 * (3 * (1 + Real.log h)^2)^4 : ℝ)^4 := by positivity
      have hm := mul_le_mul hp' (allowance_le_inv a i hh) hh' hnon
      convert hm using 1 <;> first | rfl | ring
    _ ≤ (3 * (3 : ℝ)^4)^4 * (((32 : ℕ).factorial : ℝ) * Real.exp 1 * h) * h⁻¹ := by
      gcongr
      exact log_poly hh 32
    _ = _ := by field_simp [show h ≠ 0 by linarith]

private theorem selector_scale {n : ℕ} (a : Levels (G n)) (i : ℕ)
    (hh : 1 ≤ a.clock.hatBeta i) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℕ, 2 ≤ a.clock.threshold i * Real.exp ((r : ℝ) / R) ∧
      (2 * (r : ℝ) + 1)^4 ≤ (2 * R + 3)^4 * 24 * Real.exp 1 * a.clock.hatBeta i := by
  let h := a.clock.hatBeta i
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  let r := Nat.ceil (R * (1 + Real.log h))
  have hr : R * (1 + Real.log h) ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) ≤ R * (1 + Real.log h) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ R * (1 + Real.log h))).le
  have ht : h⁻¹ ≤ a.clock.threshold i := by
    have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh
    have hs : Real.sqrt h ≤ h := by
      have hsq := Real.sq_sqrt hhpos.le
      nlinarith [Real.sqrt_nonneg h, mul_nonneg hhpos.le (sub_nonneg.mpr hh)]
    unfold Calendar.threshold Calendar.hatCoupling Calendar.monitor
    exact (inv_anti₀ (by positivity : 0 < Real.sqrt h) hs).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg _)))
  refine ⟨r, ?_, ?_⟩
  · have he := Real.exp_le_exp.mpr ((le_div_iff₀ hR).mpr (by simpa [mul_comm] using hr))
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < h)] at he
    have hm := mul_le_mul ht he (mul_nonneg (Real.exp_pos _).le (by linarith : 0 ≤ h)) (a.budget i).threshold_pos.le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp 1 := h2
      _ = h⁻¹ * (Real.exp 1 * h) := by field_simp [show h ≠ 0 by linarith]
      _ ≤ _ := hm
  · have hh' : 2 * (r : ℝ) + 1 ≤ (2 * R + 3) * (1 + Real.log h) := by nlinarith
    calc
      _ ≤ ((2 * R + 3) * (1 + Real.log h))^4 := pow_le_pow_left₀ (by positivity) hh' 4
      _ ≤ _ := by
        rw [mul_pow]
        have := log_poly hh 4
        norm_num [Nat.factorial] at this
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left this
          (show 0 ≤ (2 * R + 3)^4 by positivity)

private def pathConstant (σ K A : ℝ) : ℝ :=
  2 + 3 * A * (2 * K)^2 + 5 * (1 + 2 / σ) * (24 * K + 4)

private theorem principal_loss (R : PathData Gg) {c : Clip} {σ K Λ : ℝ} (h : R.Bounds c σ K Λ)
    (p : BudgetPoint) (U : Config Gg s) (r : ℕ) {β A : ℝ} (hβ : 1 ≤ β) (hΛ : Λ ≤ β)
    (hr : 2 ≤ p.threshold * Real.exp ((r : ℝ) / c.relaxation))
    (hA : (2 * (r : ℝ) + 1)^4 ≤ A * β) :
    principalRaw R c β U - R.principal c p β U ≤ pathConstant σ K A * β^2 *
      ((bad p.threshold U).card : ℝ) := by
  let m := ((bad p.threshold U).card : ℝ)
  let a := (2 * (r : ℝ) + 1)^4
  let d := 1 + 2 / σ
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hb : 0 ≤ β := by linarith
  have hd : 0 ≤ d := by dsimp [d]; exact add_nonneg zero_le_one (div_nonneg (by norm_num) h.width.le)
  have hK : 0 ≤ K := (tsum_nonneg h.three.1).trans h.three.2.2
  have hbase := base_loss R h p U r hr
  have hcu := atom_loss R.cubic p U h.width h.three
  have hqu := atom_loss R.quartic p U h.width h.four
  have hlo := atom_loss R.loop p U h.width h.two
  simp only [principalRaw, PathData.principal, Finset.sum_add_distrib]
  calc
    _ ≤ β * (m * (2 + 6 * a * (2 * K)^2 / 2) +
        (5 * m) * (d * 2^3 * K) + (5 * m) * (d * 2^4 * K)) +
        (5 * m) * (d * 2^2 * Λ) := by
      rw [Finset.sum_add_distrib] at hbase
      rw [Finset.sum_sub_distrib] at hcu hqu hlo
      have hb₀ := mul_le_mul_of_nonneg_left hbase hb
      have hc₀ := mul_le_mul_of_nonneg_left hcu hb
      have hq₀ := mul_le_mul_of_nonneg_left hqu hb
      dsimp only [m, a, d]
      nlinarith only [hb₀, hc₀, hq₀, hlo]
    _ ≤ β * (m * (2 + 6 * (A * β) * (2 * K)^2 / 2) +
        (5 * m) * (d * 2^3 * K) + (5 * m) * (d * 2^4 * K)) +
        (5 * m) * (d * 2^2 * β) := by
      gcongr
    _ ≤ pathConstant σ K A * β^2 * m := by
      rw [show pathConstant σ K A = 2 + 3 * A * (2 * K)^2 + 5 * d * (24 * K + 4) from rfl]
      have h₀ : 0 ≤ (2 + 5 * d * (24 * K + 4)) * β * m :=
        mul_nonneg (mul_nonneg (by positivity) hb) hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) h₀]

private def regConstant (ρ : ℝ) : ℝ :=
  5 * ((3 * (3 : ℝ)^4)^4 * ((32 : ℕ).factorial : ℝ) * Real.exp 1) *
    ∑' j : ℕ, ((j : ℝ) + 1)^4 * Real.exp (-ρ * j)

private theorem regular_total {n : ℕ} (a : Levels (G n)) (i : ℕ) (hh : 1 ≤ a.clock.hatBeta i)
    {s : Side} (A : Activities (G n) s) (U : Config (G n) s)
    (h : A.EBound (a.budget i) (a.clock.allowance i))
    (hs : Summable fun j => ETerm A (a.budget i).threshold j U)
    (hs' : Summable fun j => A.regularOccurrence (a.budget i) j U) :
    ∑' j, (ETerm A (a.budget i).threshold j U - A.regularOccurrence (a.budget i) j U) ≤
      regConstant (a.params i).supportExponent * ((bad (a.budget i).threshold U).card : ℝ) := by
  classical
  apply (hs.sub hs').tsum_le_of_sum_le
  intro L
  refine (regular_partial A (a.budget i) U h L).trans ?_
  let ρ := (a.params i).supportExponent
  let M := ∑' j : ℕ, ((j : ℝ) + 1)^4 * Real.exp (-ρ * j)
  have hM : 0 ≤ M := tsum_nonneg fun j => by positivity
  have hv : (((bad (a.budget i).threshold U).biUnion touched).card : ℝ) ≤
      5 * ((bad (a.budget i).threshold U).card : ℝ) := by exact_mod_cast bad_vertices_card _ U
  have hscale := regular_scale a i hh
  have hδ : 0 ≤ a.clock.allowance i := Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  change (((bad (a.budget i).threshold U).biUnion touched).card : ℝ) *
    (((3 * (2 * (a.clock.coverSize i : ℝ) + 1)^4)^4 * M) * a.clock.allowance i) ≤
      regConstant ρ * ((bad (a.budget i).threshold U).card : ℝ)
  unfold regConstant
  calc
    _ ≤ (5 * ((bad (a.budget i).threshold U).card : ℝ)) *
        (((3 * (2 * (a.clock.coverSize i : ℝ) + 1)^4)^4 * a.clock.allowance i) * M) := by
      rw [mul_right_comm _ M]
      gcongr
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale
          (show 0 ≤ 5 * ((bad (a.budget i).threshold U).card : ℝ) by positivity)) hM using 1 <;> first | rfl | ring

private def selectorConstant (R : ℝ) : ℝ := 4 * (2 * R + 3)^4 * 24 * Real.exp 1

private def totalConstant (a : Stage) : ℝ :=
  pathConstant a.width a.paths (selectorConstant a.clip.relaxation) +
    regConstant a.supportExponent + 5

private theorem average_bound {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (M : ℝ)
    (h : ∀ i, f i ≤ M) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ≤ M := by
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, M := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc, inv_mul_cancel₀, one_mul]
      exact ne_of_gt (by positivity)

private theorem loss_bound {n : ℕ} (a : Levels (G n)) (i : ℕ) {s : Side} (u : Rep (G n) s)
    (hp : u.p = a.budget i) (hc : u.clip = (a.params i).clip)
    (hv : u.Lawful (a.params i).width (a.params i).paths (a.clock.loopCap i)
      (a.clock.allowance i) (a.clock.forcedAllowance i))
    (hh : 1 ≤ a.clock.hatBeta i) (hb : 1 ≤ u.beta)
    (hβ : a.clock.hatBeta i ≤ 4 * u.beta) (hΛ : a.clock.loopCap i ≤ u.beta)
    (U : Field (Torus s) (SU (n + 2))) (hg : 0 < u.activities.gas u.p (read U))
    (hg' : u.activities.gas u.p (read U) ≤ Real.exp ((flags u.p.threshold (read U)).card *
      Real.exp (-Real.exp (Real.log (Real.log (a.clock.hatBeta i))^2 / 5))))
    (he : Summable fun j => ETerm u.activities u.p.threshold j (read U))
    (he' : Summable fun j => u.activities.regularOccurrence u.p j (read U)) :
    ((Fintype.card Signed : ℝ)⁻¹ * ∑ t : Signed,
      (principalRaw u.path u.clip u.beta (pull t 0 (read U)) -
        u.path.principal u.clip u.p u.beta (pull t 0 (read U)))) +
      (∑' j, (ETerm u.activities u.p.threshold j (read U) -
        u.activities.regularOccurrence u.p j (read U))) +
      Real.log (u.activities.gas u.p (read U)) ≤
        totalConstant (a.params i) * u.beta^2 * ((bad u.p.threshold (read U)).card : ℝ) := by
  let R := (a.params i).clip.relaxation
  let P := pathConstant (a.params i).width (a.params i).paths (selectorConstant R)
  let M := regConstant (a.params i).supportExponent
  let d := ((bad u.p.threshold (read U)).card : ℝ)
  obtain ⟨r, hr, harea⟩ := selector_scale a i hh R (a.params i).clip.radius_pos
  have ha : (2 * (r : ℝ) + 1)^4 ≤ selectorConstant R * u.beta := by
    have hc' : 0 ≤ (2 * R + 3)^4 * 24 * Real.exp 1 := by positivity
    have heq : (2 * R + 3)^4 * 24 * Real.exp 1 * (4 * u.beta) =
        selectorConstant R * u.beta := by unfold selectorConstant; ring
    exact harea.trans ((mul_le_mul_of_nonneg_left hβ hc').trans_eq heq)
  have hw := (a.params i).width_pos
  have hK := (a.params i).paths_pos
  have hP : 0 ≤ P := by unfold P pathConstant selectorConstant; positivity
  have hM : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity)
  have hpull (t : Signed) : principalRaw u.path u.clip u.beta (pull t 0 (read U)) -
      u.path.principal u.clip u.p u.beta (pull t 0 (read U)) ≤ P * u.beta^2 * d := by
    refine (principal_loss u.path hv.paths u.p (pull t 0 (read U)) r hb hΛ ?_ ha).trans ?_
    · rwa [hp, hc]
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP (sq_nonneg _))
      dsimp only [d]
      exact_mod_cast bad_pull_card u.p.threshold (read U) t
  have hre : ∑' j, (ETerm u.activities u.p.threshold j (read U) -
      u.activities.regularOccurrence u.p j (read U)) ≤ M * d := by
    have H := hv.labels.boundE
    dsimp only [d]
    rw [hp] at H he he' ⊢
    exact regular_total a i hh u.activities (read U) H he he'
  have hg₀ := gas_log_le u.p u.activities (read U) _
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)) hg hg'
  have hav := average_bound _ _ hpull
  have hd : 0 ≤ d := by dsimp [d]; positivity
  change _ ≤ (P + M + 5) * u.beta^2 * d
  have hb' : 1 ≤ u.beta^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hb' (mul_nonneg (by linarith : 0 ≤ M + 5) hd)
  linarith only [hav, hre, hg₀, hmul]

/-- The energy loss is bounded by the number of plaquettes above half the native threshold. -/
theorem proof (n : ℕ) (h0d : T0d.Stmt) (h1 : T10_1.Stmt) (h4a : T10_4a.Stmt n)
    (h4r : T10_4r.Stmt n) : T10_5a.Stmt n := by
  classical
  intro p hfirst b
  obtain ⟨hg, Hg⟩ := h4a p hfirst b
  obtain ⟨hr, Hr⟩ := h4r p hfirst b
  obtain ⟨_, _, _, _, _, _, H₁⟩ := h1.2
  obtain ⟨h₁, hh₁, H₁⟩ := H₁ 1 zero_lt_one
  let d := (G n).slopeConstant * Real.log b.val
  refine ⟨totalConstant (p.profile p.first), max (max hg hr) (max h₁ (max 12 (3 * d))), ?_⟩
  intro C hC F hF nn v i u w hu U
  have hgr : max hg hr ≤ F.bar := (le_max_left _ _).trans hF
  have hbar : max h₁ (max 12 (3 * d)) ≤ F.bar := (le_max_right _ _).trans hF
  obtain ⟨hFh, hlow, hhigh⟩ := scale F hu h1 ((le_max_right _ _).trans hbar)
  let a := F.levels nn
  have h₁' : h₁ ≤ a.clock.hatBeta i := ((le_max_left _ _).trans hbar).trans hFh
  have hh : 1 ≤ a.clock.hatBeta i := (by norm_num : (1 : ℝ) ≤ 12).trans (hh₁.trans h₁')
  have hb : 1 ≤ u.beta := by linarith
  have hΛ : a.clock.loopCap i ≤ u.beta := by
    simpa only [one_mul] using (H₁ a i u.beta h₁' hlow hhigh).2.2
  obtain ⟨hg₀, hg₁⟩ := Hg F ((le_max_left _ _).trans hgr) nn v i u w hu (read U)
  have hrec := Hr F ((le_max_right _ _).trans hgr) nn v i u w hu
  obtain ⟨_, hreg, hcut, hU⟩ := hrec U
  have hflat := (hrec 1).2.2.2
  have hr1 : read (1 : Field (Torus (a.S.side i v)) (SU (n + 2))) = 1 := rfl
  simp only [flat_pull, flat_principal, sub_self, Finset.sum_const_zero, mul_zero,
    hr1, flat_regular, tsum_zero, add_zero, Activities.gas_one _ _ (flat_flags u.p),
    Real.log_one, sub_zero] at hflat
  have hl := loss_bound a i u hu.lives.point hu.lives.clip hu.lives.valid hh hb
    (by linarith) hΛ U hg₀ hg₁ hcut hreg
  rw [F.params nn i hu.lt.le] at hl
  have he : bad u.p.threshold (read U) =
      Finset.univ.filter (fun q => u.p.threshold / 2 < absSU (hol U q)) := by
    ext q
    simp only [bad, Finset.mem_filter, face_read, (h0d n (hol U q)).2]
  rw [he] at hl
  have hnegS : (∑' j, (ETerm u.activities u.p.threshold j (read U) -
      u.activities.regularOccurrence u.p j (read U))) =
      -(∑' j, (u.activities.regularOccurrence u.p j (read U) -
        ETerm u.activities u.p.threshold j (read U))) := by simp only [← tsum_neg, neg_sub]
  have hnegF : (∑ t : Signed, (principalRaw u.path u.clip u.beta (pull t 0 (read U)) -
      u.path.principal u.clip u.p u.beta (pull t 0 (read U)))) =
      -(∑ t : Signed, (u.path.principal u.clip u.p u.beta (pull t 0 (read U)) -
        principalRaw u.path u.clip u.beta (pull t 0 (read U)))) := by
    simp only [← Finset.sum_neg_distrib, neg_sub]
  rw [hnegS, hnegF, mul_neg] at hl
  have hex := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg u.beta))
    (show 0 ≤ ((bad u.p.threshold (read U)).card : ℝ) by positivity)
  rw [he] at hex
  linarith only [hU, hflat, hl, hex]

end Bridge.T10_5a
