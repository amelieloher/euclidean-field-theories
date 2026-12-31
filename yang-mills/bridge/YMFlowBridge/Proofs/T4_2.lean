/-
Uses OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
-/
import YMFlowBridge.Statements.Local

/-! # Proof of T4.2

Comparison of consecutive coordinate routes by strips of elementary squares.
-/

namespace Bridge.T4_2

open YM YM.Lattice YM.RG YM.Wilson

variable {G : Gauge} {P : Patch} {i : Axis}
variable {U : CoverConfig G} {δ : ℝ}

private theorem mem_box {x : Cover} :
    x ∈ boxSites P i ↔
      (∀ a, -(P.radius : ℤ) ≤ x a) ∧
      (∀ a, x a ≤ (P.radius : ℤ) + if a = i then (P.L.val : ℤ) else 0) :=
  Finset.mem_Icc

private theorem mem_box_between {x y z : Cover} (hx : x ∈ boxSites P i)
    (hy : y ∈ boxSites P i)
    (hz : ∀ a, min (x a) (y a) ≤ z a ∧ z a ≤ max (x a) (y a)) :
    z ∈ boxSites P i := by
  rw [mem_box] at hx hy ⊢
  exact ⟨fun a => (le_min (hx.1 a) (hy.1 a)).trans (hz a).1,
    fun a => (hz a).2.trans (max_le (hx.2 a) (hy.2 a))⟩

private theorem chord_comp (A B C D k l m : G.El) :
    G.chord ((A * C) * m * (k * (B * D))⁻¹) ≤
      G.chord (C * m * (l * D)⁻¹) + G.chord (A * l * (k * B)⁻¹) := by
  have he : (A * C) * m * (k * (B * D))⁻¹ =
      (A * (C * m * (l * D)⁻¹) * A⁻¹) * (A * l * (k * B)⁻¹) := by group
  rw [he]
  simpa only [G.chord_conj] using G.chord_triangle
    (A * (C * m * (l * D)⁻¹) * A⁻¹) (A * l * (k * B)⁻¹)

private theorem square_chord (hface : ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ)
    (a : Step) (j : Axis) (hne : a.dir ≠ j) (z : Cover)
    (hz : z ∈ boxSites P i) (ha : z + a.vec ∈ boxSites P i)
    (hb : z + step j ∈ boxSites P i) (hab : z + a.vec + step j ∈ boxSites P i) :
    G.chord (travel U z (oriented a (posDir j))) ≤ δ := by
  rw [price_shift_pos G.chord U G.chord_inv (fun k g => G.chord_conj g k)]
  let v : Cover := atFace z a (posDir j)
  have corners : v ∈ boxSites P i ∧ v + step a.dir ∈ boxSites P i ∧
      v + step j ∈ boxSites P i ∧ v + step a.dir + step j ∈ boxSites P i := by
    rcases a with ⟨d, b | b⟩
    · have hv : v = z := by simp [v, atFace, posDir]
      rw [hv]
      exact ⟨hz, ha, hb, hab⟩
    · have h₁ : v = z - step d := by simp [v, atFace, posDir, Step.vec, sub_eq_add_neg]
      have h₂ : v + step d = z := by rw [h₁]; abel
      have h₃ : v = z + (Step.mk d true).vec := by rw [h₁]; rfl
      exact ⟨h₃.symm ▸ ha, h₂.symm ▸ hz, h₃.symm ▸ hab, by rw [h₂]; exact hb⟩
  have mk_face (d e : Axis) (h : d < e) (h₁ : v + step d ∈ boxSites P i)
      (h₂ : v + step d + step e ∈ boxSites P i) (h₃ : v + step e ∈ boxSites P i) :
      (v, (⟨(d,e), h⟩ : PlaqAxes)) ∈ boxFaces P i := by
    classical
    rw [boxFaces, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨corners.1, Finset.mem_univ _⟩, ?_⟩
    intro y hy
    change y ∈ visits v (square d e) at hy
    have h₄ : v + step d + step e + -step d = v + step e := by abel
    have h₅ : v + step e + -step e = v := by abel
    simp only [square, visits, Step.vec_pos, Step.vec_neg, h₄, h₅, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    exacts [corners.1, h₁, h₂, h₃, corners.1]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hface (v, ⟨(a.dir,j), h⟩) (mk_face _ _ h corners.2.1 corners.2.2.2 corners.2.2.1)
  · change G.chord (travel U v (oriented (posDir a.dir) (posDir j))) ≤ δ
    rw [oriented_swap, G.chord_inv]
    apply hface (v, ⟨(j,a.dir), h⟩)
    apply mk_face _ _ h corners.2.2.1 _ corners.2.1
    rw [add_right_comm]
    exact corners.2.2.2

private theorem square_gap (a : Step) (j : Axis) (z : Cover) :
    travel U z (oriented a (posDir j)) =
      a.read U z * U (z + a.vec, j) *
        (U (z,j) * a.read U (z + step j))⁻¹ := by
  have h₁ : z + a.vec + step j = (z + step j) + a.vec := by abel
  have h₂ : z + a.vec + step j + a.rev.vec = z + step j := by rw [Step.vec_rev]; abel
  simp only [oriented, travel, Step.vec_pos, Step.pos_read, mul_one, h₂]
  rw [h₁, Step.read_rev]
  have h₃ := Step.read_rev (posDir j) U z
  rw [Step.vec_pos, Step.pos_read] at h₃
  rw [h₃]
  group

private theorem repeat_stop (a : Step) (n : ℕ) (z : Cover) :
    YM.Lattice.stop z (List.replicate n a) = z + n • a.vec := by
  induction n generalizing z with
  | zero => simp [YM.Lattice.stop]
  | succ n ih => rw [List.replicate_succ, YM.Lattice.stop, ih, succ_nsmul]; abel

private theorem next_mem (a : Step) (n : ℕ) (z : Cover) (hz : z ∈ boxSites P i)
    (ht : z + (n + 1) • a.vec ∈ boxSites P i) : z + a.vec ∈ boxSites P i := by
  apply mem_box_between hz ht
  intro k
  rcases a with ⟨d, b | b⟩ <;> by_cases hd : k = d <;>
    simp [Step.vec, step_apply, hd, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul]
  all_goals omega

private theorem repeat_gap (hface : ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ)
    (a : Step) (j : Axis) (hne : a.dir ≠ j) (n : ℕ) (z : Cover)
    (hz : z ∈ boxSites P i) (hz' : z + step j ∈ boxSites P i)
    (ht : z + n • a.vec ∈ boxSites P i) (ht' : z + n • a.vec + step j ∈ boxSites P i) :
    G.chord (travel U z (List.replicate n a) * U (z + n • a.vec,j) *
      (U (z,j) * travel U (z + step j) (List.replicate n a))⁻¹) ≤ (n : ℝ) * δ := by
  induction n generalizing z with
  | zero => simp [travel]
  | succ n ih =>
    have h₁ : z + (n + 1) • a.vec = (z + a.vec) + n • a.vec := by rw [succ_nsmul]; abel
    have h₂ : (z + step j) + a.vec = (z + a.vec) + step j := by abel
    have h₃ : (z + step j) + (n + 1) • a.vec = z + (n + 1) • a.vec + step j := by abel
    have ha := next_mem a n z hz ht
    have hab := next_mem a n (z + step j) hz' (h₃.symm ▸ ht')
    rw [h₂] at hab
    have hs := square_chord hface a j hne z hz ha hz' hab
    rw [square_gap] at hs
    have hr := ih (z + a.vec) ha hab (h₁ ▸ ht)
      (show (z + a.vec) + n • a.vec + step j ∈ boxSites P i by rwa [← h₁])
    rw [List.replicate_succ, travel, travel, h₂, h₁]
    refine (chord_comp _ _ _ _ _ (U (z + a.vec,j)) _).trans ?_
    push_cast
    linarith only [hs, hr]

private theorem straight_gap (hface : ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ)
    (a j : Axis) (hne : a ≠ j) (d : ℤ) (z : Cover)
    (hz : z ∈ boxSites P i) (hz' : z + step j ∈ boxSites P i)
    (ht : z + d • step a ∈ boxSites P i) (ht' : z + d • step a + step j ∈ boxSites P i) :
    G.chord (travel U z (straight a d) * U (z + d • step a,j) *
      (U (z,j) * travel U (z + step j) (straight a d))⁻¹) ≤ (d.natAbs : ℝ) * δ := by
  let s : Step := ⟨a, decide (d < 0)⟩
  have he : z + d.natAbs • s.vec = z + d • step a := by
    rw [← repeat_stop]
    exact straight_stop z a d
  have h := repeat_gap hface s j hne d.natAbs z hz hz'
    (he.symm ▸ ht) (show z + d.natAbs • s.vec + step j ∈ boxSites P i by rwa [he])
  rwa [he] at h

private theorem straight_extend (j : Axis) (d : ℤ) (z : Cover) :
    travel U z (straight j (d + 1)) =
      travel U z (straight j d) * U (z + d • step j,j) := by
  cases d with
  | ofNat n =>
    have he : straight j ((n : ℤ) + 1) = straight j (n : ℤ) ++ [posDir j] := by
      have hn : ¬ (n : ℤ) + 1 < 0 := by omega
      have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      have hn₀ : ¬ (n : ℤ) < 0 := by omega
      simp only [straight, hn, hn₀, habs, decide_false, Int.natAbs_natCast, posDir,
        List.replicate_succ']
    change travel U z (straight j ((n : ℤ) + 1)) = _
    rw [he, travel_append, straight_stop]
    simp [travel]
  | negSucc n =>
    have he : straight j (Int.negSucc n) = straight j (Int.negSucc n + 1) ++ [negDir j] := by
      cases n with
      | zero => rfl
      | succ n =>
        change straight j (Int.negSucc (n+1)) = straight j (Int.negSucc n) ++ _
        simp [straight, negDir, List.replicate_succ']
    have hx : z + (Int.negSucc n + 1) • step j - step j = z + Int.negSucc n • step j := by
      rw [add_smul, one_smul]; abel
    conv_rhs => rw [he, travel_append, straight_stop]
    simp only [travel, Step.neg_read, mul_one, hx, mul_assoc, inv_mul_cancel, mul_one]

private theorem leg_mem (z x : Cover) (a : Axis)
    (hz : z ∈ boxSites P i) (hx : x ∈ boxSites P i) :
    z + (x a - z a) • step a ∈ boxSites P i := by
  apply mem_box_between hz hx
  intro k
  by_cases hk : k = a
  · subst k
    simp [Pi.add_apply]
  · simp [Pi.add_apply, step_apply, hk]

private theorem leg_length (z x : Cover) (a : Axis)
    (hz : z ∈ boxSites P i) (hx : x ∈ boxSites P i) :
    (x a - z a).natAbs ≤ 2 * P.radius + P.L.val := by
  rw [mem_box] at hz hx
  have hz₁ := hz.1 a
  have hz₂ := hz.2 a
  have hx₁ := hx.1 a
  have hx₂ := hx.2 a
  split at hz₂ <;> split at hx₂ <;> omega

private theorem route_cons (z x : Cover) (a : Axis) (l : List Axis) (ha : a ∉ l) :
    axisRoute z x (a :: l) = straight a (x a - z a) ++
      axisRoute (z + (x a - z a) • step a) x l := by
  change straight a (x a - z a) ++ axisRoute z x l = _
  congr 1
  unfold axisRoute
  apply List.flatMap_congr
  intro k hk
  have hka : k ≠ a := by rintro rfl; exact ha hk
  simp [Pi.add_apply, step_apply, hka]

private theorem parallel_routes (hδ : 0 ≤ δ)
    (hface : ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ)
    (j : Axis) (l : List Axis) (hn : l.Nodup) (hj : j ∉ l) (z x : Cover)
    (hz : z ∈ boxSites P i) (hz' : z + step j ∈ boxSites P i)
    (hx : x ∈ boxSites P i) (hx' : x + step j ∈ boxSites P i) :
    G.chord (travel U z (axisRoute z x l) * U (YM.Lattice.stop z (axisRoute z x l),j) *
      (U (z,j) * travel U (z + step j) (axisRoute (z + step j) (x + step j) l))⁻¹) ≤
      (l.length : ℝ) * ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ := by
  induction l generalizing z with
  | nil => simp [axisRoute, YM.Lattice.stop, travel]
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have haj : a ≠ j := by rintro rfl; exact hj (List.mem_cons_self)
    let d := x a - z a
    let t := z + d • (step a : Cover)
    have hd : (x + (step j : Cover)) a - (z + (step j : Cover)) a = d := by simp [d, Pi.add_apply]
    have ht' : (z + step j) + d • step a = t + step j := by dsimp [t]; abel
    have htz : t ∈ boxSites P i := leg_mem z x a hz hx
    have htj : t + step j ∈ boxSites P i := by
      rw [← ht', ← hd]
      exact leg_mem _ _ a hz' hx'
    have hleg := straight_gap hface a j haj d z hz hz' htz htj
    have htail := ih hn (fun h => hj (List.mem_cons_of_mem _ h)) t htz htj
    have hlength : (d.natAbs : ℝ) ≤ ((2 * P.radius + P.L.val : ℕ) : ℝ) := by
      exact_mod_cast leg_length z x a hz hx
    rw [route_cons z x a l ha, route_cons (z + step j) (x + step j) a l ha, hd,
      travel_append, travel_append, stop_append, straight_stop, straight_stop, ht']
    apply (chord_comp _ _ _ _ _ (U (t,j)) _).trans
    apply (add_le_add htail hleg).trans
    calc
      _ ≤ (l.length : ℝ) * ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ +
          ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hlength hδ) _
      _ = _ := by simp only [List.length_cons, Nat.cast_succ]; ring

private theorem chord_prefix (A B C k : G.El) :
    G.chord ((A * B) * k * (A * C)⁻¹) = G.chord (B * k * C⁻¹) := by
  rw [show (A * B) * k * (A * C)⁻¹ = A * (B * k * C⁻¹) * A⁻¹ by group, G.chord_conj]

private theorem joined_routes (hδ : 0 ≤ δ)
    (hface : ∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ)
    (j : Axis) (l : List Axis) (hn : l.Nodup) (hj : j ∈ l) (z x : Cover)
    (hz : z ∈ boxSites P i) (hx : x ∈ boxSites P i) (hx' : x + step j ∈ boxSites P i) :
    G.chord (travel U z (axisRoute z x l) * U (YM.Lattice.stop z (axisRoute z x l),j) *
      (travel U z (axisRoute z (x + step j) l))⁻¹) ≤
      (l.length : ℝ) * ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ := by
  induction l generalizing z with
  | nil => simp at hj
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    let d := x a - z a
    let t := z + d • (step a : Cover)
    have ht : t ∈ boxSites P i := leg_mem z x a hz hx
    have grow : (l.length : ℝ) * ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ ≤
        ((a :: l).length : ℝ) * ((2 * P.radius + P.L.val : ℕ) : ℝ) * δ := by
      gcongr
      simp
    rw [route_cons z x a l ha, route_cons z (x + step j) a l ha,
      travel_append, travel_append, stop_append, straight_stop, straight_stop]
    change G.chord ((travel U z (straight a d) * travel U t (axisRoute t x l)) *
      U (YM.Lattice.stop t (axisRoute t x l), j) *
      (travel U z (straight a ((x + (step j : Cover)) a - z a)) *
        travel U (z + ((x + (step j : Cover)) a - z a) • step a)
          (axisRoute (z + ((x + (step j : Cover)) a - z a) • step a) (x + step j) l))⁻¹) ≤ _
    by_cases h : a = j
    · subst j
      have hd : (x + (step a : Cover)) a - z a = d + 1 := by
        have hunit : (step a : Cover) a = 1 := by simp
        simp only [Pi.add_apply, hunit, d]
        omega
      have he : z + (d + 1) • step a = t + step a := by rw [add_smul, one_smul, ← add_assoc]
      have ht' : t + step a ∈ boxSites P i := by
        rw [← he, ← hd]
        exact leg_mem z (x + step a) a hz hx'
      rw [hd, he, straight_extend,
        mul_assoc (travel U z (straight a d)) (U (t,a)), chord_prefix]
      exact (parallel_routes hδ hface a l hn ha t x ht ht' hx hx').trans grow
    · have hd : (x + (step j : Cover)) a - z a = d := by
        simp [Pi.add_apply, step_apply, h, d]
      have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      rw [hd, chord_prefix]
      exact (ih hn hj' t ht).trans grow

theorem proof : T4_2.Stmt := by
  intro G P i
  refine ⟨4 * ((2 * P.radius + P.L.val : ℕ) : ℝ), ?_⟩
  intro δ hδ U hface e he
  rcases e with ⟨x,j⟩
  classical
  rw [boxLinks, Finset.mem_filter, Finset.mem_product] at he
  have hz : (0 : Cover) ∈ boxSites P i := by
    rw [mem_box]
    constructor
    · intro a
      simp
    · intro a
      by_cases h : a = i <;> simp [h]
      all_goals positivity
  have hl : (allAxes 1).Nodup := (List.nodup_finRange _).map ((1 : Order).injective)
  have hj : j ∈ allAxes 1 := by simp [allAxes]
  have h := joined_routes hδ hface j (allAxes 1) hl hj 0 x hz he.1.1 he.2
  change G.chord (travel U 0 (route 0 x 1) * U (YM.Lattice.stop 0 (route 0 x 1),j) *
    (travel U 0 (route 0 (x + step j) 1))⁻¹) ≤ _ at h
  rw [route_end] at h
  simpa only [allAxes, List.length_map, List.length_finRange, Nat.cast_ofNat,
    routeFixed, YM.Lattice.gauge, routeGauge] using h

end Bridge.T4_2
