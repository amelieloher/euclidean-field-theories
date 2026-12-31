module

public import SigmaModel.Statements.Cal.Auxiliary

/-! Boundary-grid estimates for `CalFillContinuous` (P2:L4596–4597, P2:L6209). -/

public section

namespace SigmaModel.CalFillContinuous
open Set
noncomputable section

/-- The position of a lattice vertex in the unit box. -/
@[expose] def gridPoint {m : ℕ} {a : Fin m → ℕ} (x : Cal.Rect m a) : Fin m → ℝ :=
  fun i => (x i).val / (a i : ℝ)

private theorem mem_boundary {m : ℕ} {a : Fin m → ℕ} {x : Cal.Rect m a} :
    x ∈ Cal.rectBoundary a ↔ ∃ i, (x i).val = 0 ∨ (x i).val = a i := by
  simp [Cal.rectBoundary]

private theorem coordinate_path {m n : ℕ} {a : Fin m → ℕ} {b : ℝ}
    (v : Config (Cal.rectBoundary a) n)
    (hv : ∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
      dist (v x) (v y) ≤ b)
    (x : Cal.Rect m a) (i j : Fin m) (hij : i ≠ j)
    (hx : (x i).val = 0 ∨ (x i).val = a i) (u w : Fin (a j + 1)) :
    let lift := fun k : Fin (a j + 1) =>
      (⟨Function.update x j k, mem_boundary.mpr ⟨i, by simpa [hij] using hx⟩⟩ :
        Cal.rectBoundary a)
    dist (v (lift u)) (v (lift w)) ≤ b * |(u.val : ℝ) - (w.val : ℝ)| := by
  classical
  dsimp only
  wlog huw : u.val ≤ w.val generalizing u w
  · rw [dist_comm, abs_sub_comm]
    exact this w u (by omega)
  let f : ℕ → Sph n := fun k =>
    v ⟨Function.update x j ⟨min k (a j), by omega⟩,
      mem_boundary.mpr ⟨i, by simpa [hij] using hx⟩⟩
  have hpath := dist_le_Ico_sum_of_dist_le (f := f) (d := fun _ => b) huw
  have hstep : ∀ k : ℕ, u.val ≤ k → k < w.val → dist (f k) (f (k + 1)) ≤ b := by
    intro k _ hk
    apply hv
    unfold Cal.rectDist
    rw [Finset.sum_eq_single j]
    · have hwa := w.isLt
      simp only [Function.update_self, min_eq_left (show k ≤ a j by omega),
        min_eq_left (show k + 1 ≤ a j by omega)]
      omega
    · intro l _ hlj
      simp [Function.update_of_ne hlj]
    · simp
  specialize hpath (fun {k} => hstep k)
  have hu : min u.val (a j) = u.val := min_eq_left (by have := u.isLt; omega)
  have hw : min w.val (a j) = w.val := min_eq_left (by have := w.isLt; omega)
  have hr : (u.val : ℝ) ≤ (w.val : ℝ) := by exact_mod_cast huw
  rw [abs_of_nonpos (sub_nonpos.mpr hr)]
  simpa [f, hu, hw, Nat.cast_sub huw, mul_comm b] using hpath

private theorem face_path {m n : ℕ} {a : Fin m → ℕ} {b M : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M) (v : Config (Cal.rectBoundary a) n)
    (hv : ∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
      dist (v x) (v y) ≤ b)
    (x y : Cal.rectBoundary a) (i : Fin m) (hxy : x.val i = y.val i)
    (hi : (x.val i).val = 0 ∨ (x.val i).val = a i)
    (hMxy : ∀ j, |((x.val j).val : ℝ) - (y.val j).val| ≤ M) :
    dist (v x) (v y) ≤ (m : ℝ) * (b * M) := by
  classical
  let z (s : Finset (Fin m)) : Cal.rectBoundary a :=
    ⟨fun j => if j ∈ s then y.val j else x.val j,
      mem_boundary.mpr ⟨i, by simpa [← hxy] using hi⟩⟩
  have hz (s : Finset (Fin m)) :
      dist (v x) (v (z s)) ≤ (s.card : ℝ) * (b * M) := by
    induction s using Finset.induction_on with
    | empty =>
      have : z ∅ = x := Subtype.ext (funext fun j => by simp [z])
      simp [this]
    | @insert j s hjs ih =>
      have hcard : (s.card : ℝ) * (b * M) ≤ ((insert j s).card : ℝ) * (b * M) :=
        mul_le_mul_of_nonneg_right (by simp [Finset.card_insert_of_notMem hjs]) (by positivity)
      by_cases hji : j = i
      · subst j
        have : z (insert i s) = z s := Subtype.ext (funext fun k => by
          by_cases hki : k = i
          · subst k
            simp [z, hjs, hxy]
          · simp [z, hki])
        rw [this]
        exact ih.trans hcard
      have hzi : (z s).val i = x.val i := by simp [z, ← hxy]
      have hd := coordinate_path v hv (z s).val i j (Ne.symm hji)
        (by simpa only [hzi] using hi) (x.val j) (y.val j)
      have hl : Function.update (z s).val j (x.val j) = (z s).val := by
        have hej : (z s).val j = x.val j := by simp [z, hjs]
        rw [← hej, Function.update_eq_self]
      have hr : Function.update (z s).val j (y.val j) = (z (insert j s)).val := by
        funext k
        by_cases hkj : k = j
        · subst k
          simp [z]
        · simp [z, hkj]
      dsimp only at hd
      have hd' : dist (v (z s)) (v (z (insert j s))) ≤ b * M :=
        (le_trans (by
            convert hd using 2 <;> congr 1 <;> apply Subtype.ext <;>
              first | exact hl.symm | exact hr.symm)
          (mul_le_mul_of_nonneg_left (hMxy j) hb))
      calc
        _ ≤ dist (v x) (v (z s)) + dist (v (z s)) (v (z (insert j s))) :=
          dist_triangle _ _ _
        _ ≤ (s.card : ℝ) * (b * M) + b * M := add_le_add ih hd'
        _ = _ := by rw [Finset.card_insert_of_notMem hjs, Nat.cast_succ, add_mul, one_mul]
  have : z Finset.univ = y := Subtype.ext (funext fun j => by simp [z])
  simpa [this] using hz Finset.univ

/-- The boundary of the unit box, written as closed faces. -/
@[expose] def boxBoundary (m : ℕ) : Set (Fin m → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ ∃ i, x i = 0 ∨ x i = 1}

theorem gridPoint_mem {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 0 < a i)
    (x : Cal.rectBoundary a) : gridPoint x.val ∈ boxBoundary m := by
  have hp (i : Fin m) : (0 : ℝ) < a i := by exact_mod_cast ha i
  refine ⟨⟨fun i => by change 0 ≤ gridPoint x.val i; unfold gridPoint; positivity, fun i => ?_⟩, ?_⟩
  · change gridPoint x.val i ≤ 1
    apply (div_le_one (hp i)).mpr
    exact_mod_cast Nat.le_of_lt_succ (x.val i).isLt
  · obtain ⟨i, hi | hi⟩ := mem_boundary.mp x.property
    · exact ⟨i, Or.inl (by simp [gridPoint, hi])⟩
    · exact ⟨i, Or.inr (by simp [gridPoint, hi, (hp i).ne'])⟩

private theorem box_dist_le_one {m : ℕ} {x y : Fin m → ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : ‖x - y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change |x i - y i| ≤ 1
  have hx0 : 0 ≤ x i := hx.1 i
  have hx1 : x i ≤ 1 := hx.2 i
  have hy0 : 0 ≤ y i := hy.1 i
  have hy1 : y i ≤ 1 := hy.2 i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The nearest-neighbour chord bound controls all boundary pairs in scaled coordinates. -/
theorem grid_lipschitz {m n K : ℕ} {a : Fin m → ℕ} {D : ℝ}
    (hm : 2 ≤ m) (hK : 0 < K) (ha : ∀ i, K ≤ a i ∧ a i ≤ 12 * K) (hD : 0 ≤ D)
    (v : Config (Cal.rectBoundary a) n)
    (hv : ∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
      dist (v x) (v y) ≤ D / K) (x y : Cal.rectBoundary a) :
    dist (v x) (v y) ≤ (36 * m * D) * ‖gridPoint x.val - gridPoint y.val‖ := by
  classical
  have hpos (i : Fin m) : 0 < a i := hK.trans_le (ha i).1
  have hp (i : Fin m) : (0 : ℝ) < a i := by exact_mod_cast hpos i
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  let L : ℝ := 12 * m * D
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have face (p q : Cal.rectBoundary a) (i : Fin m) (hpq : p.val i = q.val i)
      (hi : (p.val i).val = 0 ∨ (p.val i).val = a i) :
      dist (v p) (v q) ≤ L * ‖gridPoint p.val - gridPoint q.val‖ := by
    let r := ‖gridPoint p.val - gridPoint q.val‖
    have hM (j : Fin m) :
        |((p.val j).val : ℝ) - (q.val j).val| ≤ (12 * K) * r := by
      have hj : |gridPoint p.val j - gridPoint q.val j| ≤ r := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm (gridPoint p.val - gridPoint q.val) j
      have ha' : (a j : ℝ) ≤ 12 * K := by exact_mod_cast (ha j).2
      rw [gridPoint, gridPoint, ← sub_div, abs_div, abs_of_pos (hp j)] at hj
      calc
        _ ≤ r * (a j : ℝ) := (div_le_iff₀ (hp j)).mp hj
        _ ≤ _ := by rw [mul_comm r]; gcongr
    have h := face_path (div_nonneg hD hk.le) (show 0 ≤ (12 * (K : ℝ)) * r by positivity)
      v hv p q i hpq hi hM
    convert h using 1
    dsimp [L, r]
    field_simp
  let r := ‖gridPoint x.val - gridPoint y.val‖
  suffices h : dist (v x) (v y) ≤ (L + L + L) * r by
    convert h using 1
    dsimp [L, r]
    ring
  obtain ⟨i, hi⟩ := mem_boundary.mp x.property
  obtain ⟨j, hj⟩ := mem_boundary.mp y.property
  by_cases hij : i = j
  · subst j
    by_cases he : x.val i = y.val i
    · exact (face x y i he hi).trans (by gcongr; linarith)
    have hr : 1 ≤ r := by
      have hcoord : |gridPoint x.val i - gridPoint y.val i| ≤ r := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm (gridPoint x.val - gridPoint y.val) i
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (he (Fin.ext (hi.trans hj.symm))).elim
      · simpa [gridPoint, hi, hj, (hp i).ne'] using hcoord
      · simpa [gridPoint, hi, hj, (hp i).ne'] using hcoord
      · exact (he (Fin.ext (hi.trans hj.symm))).elim
    let zeroIndex : Fin m := ⟨0, by omega⟩
    let oneIndex : Fin m := ⟨1, by omega⟩
    have hne : ∃ k : Fin m, k ≠ i := by
      by_cases h : zeroIndex = i
      · exact ⟨oneIndex, fun hh => by
          have he : (1 : ℕ) = 0 := congrArg Fin.val (hh.trans h.symm)
          omega⟩
      · exact ⟨zeroIndex, h⟩
    obtain ⟨k, hkne⟩ := hne
    let p : Cal.rectBoundary a :=
      ⟨Function.update x.val k 0, mem_boundary.mpr ⟨k, Or.inl (by simp)⟩⟩
    let q : Cal.rectBoundary a :=
      ⟨Function.update y.val k 0, mem_boundary.mpr ⟨k, Or.inl (by simp)⟩⟩
    have edge (z w : Cal.rectBoundary a) (l : Fin m) (heq : z.val l = w.val l)
        (hl : (z.val l).val = 0 ∨ (z.val l).val = a l) : dist (v z) (v w) ≤ L :=
      (face z w l heq hl).trans
        (mul_le_of_le_one_right hL
          (box_dist_le_one (gridPoint_mem hpos z).1 (gridPoint_mem hpos w).1))
    have hx : dist (v x) (v p) ≤ L := edge x p i (by simp [p, Ne.symm hkne]) hi
    have hpq : dist (v p) (v q) ≤ L := edge p q k (by simp [p, q]) (Or.inl (by simp [p]))
    have hy : dist (v y) (v q) ≤ L := edge y q i (by simp [q, Ne.symm hkne]) hj
    rw [dist_comm] at hy
    have hle := (dist_triangle (v x) (v p) (v y)).trans
      (add_le_add hx ((dist_triangle (v p) (v q) (v y)).trans (add_le_add hpq hy)))
    exact hle.trans (by nlinarith)
  · let z : Cal.rectBoundary a :=
      ⟨Function.update x.val j (y.val j), mem_boundary.mpr ⟨j, by simpa using hj⟩⟩
    have hz : gridPoint z.val = Function.update (gridPoint x.val) j (gridPoint y.val j) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [z, gridPoint]
      · simp [z, gridPoint, hk]
    have hdist : ‖gridPoint x.val - gridPoint z.val‖ ≤ r ∧
        ‖gridPoint z.val - gridPoint y.val‖ ≤ r := by
      rw [hz]
      constructor <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr <;> intro k
      all_goals
        have hle : ‖(gridPoint x.val - gridPoint y.val) k‖ ≤ r := norm_le_pi_norm _ k
        by_cases hk : k = j
        · subst k
          simp only [Pi.sub_apply, Function.update_self, sub_self, norm_zero] at *
          first | exact hle | exact norm_nonneg (gridPoint x.val - gridPoint y.val)
        · simp only [Pi.sub_apply, Function.update_of_ne hk, sub_self, norm_zero] at *
          first | exact hle | exact norm_nonneg (gridPoint x.val - gridPoint y.val)
    have hx := face x z i (by simp [z, hij]) hi
    have hy := face y z j (by simp [z]) hj
    rw [dist_comm, norm_sub_rev] at hy
    exact (dist_triangle _ _ _).trans
      ((add_le_add (hx.trans (mul_le_mul_of_nonneg_left hdist.1 hL))
        (hy.trans (mul_le_mul_of_nonneg_left hdist.2 hL))).trans
          (by nlinarith [mul_nonneg hL (show 0 ≤ r from norm_nonneg _)]))

/-- Rounding down on a face stays on the boundary and moves by at most one grid spacing. -/
theorem grid_near {m K : ℕ} {a : Fin m → ℕ} (hK : 0 < K) (ha : ∀ i, K ≤ a i)
    {x : Fin m → ℝ} (hx : x ∈ boxBoundary m) :
    ∃ z : Cal.rectBoundary a, ‖x - gridPoint z.val‖ ≤ 1 / (K : ℝ) := by
  have hp (i : Fin m) : (0 : ℝ) < a i := by exact_mod_cast hK.trans_le (ha i)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hx0 (i : Fin m) : 0 ≤ x i := hx.1.1 i
  have hx1 (i : Fin m) : x i ≤ 1 := hx.1.2 i
  let k (i : Fin m) : ℕ := ⌊x i * (a i : ℝ)⌋₊
  have hka (i : Fin m) : k i ≤ a i := by
    have h : x i * (a i : ℝ) ≤ a i := mul_le_of_le_one_left (hp i).le (hx1 i)
    simpa [k] using Nat.floor_mono h
  let z : Cal.Rect m a := fun i => ⟨k i, Nat.lt_succ_of_le (hka i)⟩
  have hz : z ∈ Cal.rectBoundary a := by
    obtain ⟨i, hi | hi⟩ := hx.2
    · exact mem_boundary.mpr ⟨i, Or.inl (by simp [z, k, hi])⟩
    · exact mem_boundary.mpr ⟨i, Or.inr (by simp [z, k, hi])⟩
  refine ⟨⟨z, hz⟩, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  change |x i - (k i : ℝ) / (a i : ℝ)| ≤ 1 / (K : ℝ)
  have hlow : (k i : ℝ) ≤ x i * (a i : ℝ) := Nat.floor_le (mul_nonneg (hx0 i) (hp i).le)
  have hhigh : x i * (a i : ℝ) < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (hp i)).mpr hlow))]
  calc
    _ ≤ 1 / (a i : ℝ) := by
      apply (le_div_iff₀ (hp i)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (hp i).ne']
      linarith
    _ ≤ _ := one_div_le_one_div_of_le hk (by exact_mod_cast ha i)

end
end SigmaModel.CalFillContinuous
