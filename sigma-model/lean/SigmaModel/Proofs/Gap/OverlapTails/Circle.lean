module

public import SigmaModel.Proofs.Gap.OverlapTails.Assemble

/-!
# `GapOverlapTails` on a circle, P2:L6084–6094

The depth coordinate starts at the first prescribed site. The two overlaps are centred at
`L + B` and `N - 1 - B`, where `L` is the number of prescribed columns, and the depth is measured
from the nearer of the two.
-/

public section

namespace SigmaModel.GapOverlapTails

open Gap

variable {w : ℕ}

/-- A slice of a circle in the chart starting at `p₀`. -/
private theorem circle_slice {N h : ℕ} (G : Chart w N h) (D : Rectangle w) (axis : Bool)
    (hh : D.axisLength (!axis) = h) (p₀ : ℕ) (hpt : ∀ v y, G.pt v y = raw D axis (p₀ + v) y)
    (a s len : ℕ) (ha : (a : ZMod w) = ((p₀ + s : ℕ) : ZMod w)) (hlen : s + len ≤ N)
    (P : ℕ → Prop) (hP : ∀ v < N, (s ≤ v ∧ v < s + len) ↔ P v) :
    (D.slice axis a len).sites = G.region fun v _ => P v := by
  rw [slice_congr D axis ha]
  ext x
  rw [mem_slice, G.mem_region, hh]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    refine ⟨s + i, by omega, y, hy, (hP _ (by omega)).1 (by omega), ?_⟩
    rw [hpt, Nat.add_assoc]
  · rintro ⟨v, hv, y, hy, hPv, rfl⟩
    have h1 := (hP v hv).2 hPv
    refine ⟨v - s, by omega, y, hy, ?_⟩
    rw [hpt, show p₀ + s + (v - s) = p₀ + v by omega]

/-- One overlap of a circle, centred at depth coordinate `e`. -/
private theorem circle_strip [NeZero w] (D : Rectangle w) (axis : Bool) (p₀ o B e μ y : ℕ)
    (he : ((o + B : ℕ) : ZMod w) = ((p₀ + e : ℕ) : ZMod w)) (hμ : μ ≤ B) (h1 : B ≤ e)
    (h2 : e + B < w) (x : Site w w) :
    (∃ p, o + B ≤ p + μ ∧ p ≤ o + B + μ ∧ raw D axis p y = x) ↔
      ∃ v < w, (e ≤ v + μ ∧ v ≤ e + μ) ∧ raw D axis (p₀ + v) y = x := by
  constructor
  · rintro ⟨p, a, b, rfl⟩
    refine ⟨e + p - (o + B), by omega, by omega, raw_congr D axis ?_ y⟩
    have key : (p₀ + (e + p - (o + B))) + (o + B) = (p₀ + e) + p := by omega
    have := congrArg (Nat.cast : ℕ → ZMod w) key
    rw [Nat.cast_add, he, Nat.cast_add (p₀ + e)] at this
    exact add_left_cancel ((add_comm _ _).trans this)
  · rintro ⟨v, _, ⟨a, b⟩, rfl⟩
    refine ⟨o + B + v - e, by omega, by omega, raw_congr D axis ?_ y⟩
    have key : (o + B + v - e) + (p₀ + e) = (o + B) + (p₀ + v) := by omega
    have := congrArg (Nat.cast : ℕ → ZMod w) key
    rw [Nat.cast_add, ← he, Nat.cast_add (o + B) (p₀ + v)] at this
    exact add_left_cancel ((add_comm _ _).trans this)

/-- The arithmetic of the axial distance on a circle. -/
private theorem circle_near [NeZero w] {B L μ v v' : ℕ} (hμ : μ ≤ B)
    (_ : v < w) (hv' : v' < w) (h1 : 0 < min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v))
    (h2 : min ((v' : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v') < -(μ : ℤ)) :
    ∃ i j, (μ : ℤ) + |(v : ℤ) - (![(L + B : ℤ), (w : ℤ) - 1 - B, w] : Fin 3 → ℤ) i| +
      |(v' : ℤ) - (![(L + B : ℤ) - μ, 0, (w : ℤ) - 1 - B + μ, w] : Fin 4 → ℤ) j| ≤
      cyc w ((v : ℤ) - v') := by
  obtain ⟨a1, a2⟩ := lt_min_iff.1 h1
  have hc := cyc_cases (w := w) (z := (v : ℤ) - v') (by omega) (by omega)
  have z := abs_cases ((v : ℤ) - v')
  have p1 := abs_of_pos (a := (v : ℤ) - (L + B)) a1
  have p2 := abs_of_neg (a := (v : ℤ) - ((w : ℤ) - 1 - B)) (by omega)
  rcases min_lt_iff.1 h2 with b1 | b1
  · have q1 := abs_of_neg (a := (v' : ℤ) - ((L + B : ℤ) - μ)) (by omega)
    have q2 := abs_of_nonneg (a := (v' : ℤ) - 0) (by omega)
    rcases hc with e | e
    · refine ⟨0, 0, ?_⟩
      simp only [Matrix.cons_val_zero]
      omega
    · refine ⟨1, 1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      omega
  · have q1 := abs_of_pos (a := (v' : ℤ) - ((w : ℤ) - 1 - B + μ)) (by omega)
    have q2 := abs_of_neg (a := (v' : ℤ) - w) (by omega)
    rcases hc with e | e
    · refine ⟨1, 2, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      omega
    · refine ⟨0, 3, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val]
      omega

/-- The tapered strips of the two overlaps are the sites of small depth. -/
private theorem circle_tapered [NeZero w] {D : Rectangle w} {axis : Bool} {B L p₀ κ κ' : ℕ}
    (G : Chart w w (D.axisLength (!axis))) (hpt : ∀ v y, G.pt v y = raw D axis (p₀ + v) y)
    (hN : D.axisLength axis = w) (hLB : L + 4 * B + 2 ≤ w)
    (hκ : (((κ + B : ℕ) : ZMod w) = ((p₀ + (L + B) : ℕ) : ZMod w) ∧
          ((κ' + B : ℕ) : ZMod w) = ((p₀ + (w - 1 - B) : ℕ) : ZMod w)) ∨
        (((κ + B : ℕ) : ZMod w) = ((p₀ + (w - 1 - B) : ℕ) : ZMod w) ∧
          ((κ' + B : ℕ) : ZMod w) = ((p₀ + (L + B) : ℕ) : ZMod w)))
    (u : ℕ → ℕ) (hu : ∀ y < D.axisLength (!axis), u y ≤ B) :
    D.tapered axis κ κ' B u = G.region fun v y =>
      -(u y : ℤ) ≤ min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ∧
        min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ≤ u y := by
  ext x
  rw [mem_tapered D axis κ κ' B u hu, G.mem_region]
  have key : ∀ y < D.axisLength (!axis),
      ((∃ p, κ + B ≤ p + u y ∧ p ≤ κ + B + u y ∧ raw D axis p y = x) ∨
        (∃ p, κ' + B ≤ p + u y ∧ p ≤ κ' + B + u y ∧ raw D axis p y = x)) ↔
      ∃ v < w, (-(u y : ℤ) ≤ min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ∧
        min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ≤ u y) ∧ G.pt v y = x := by
    intro y hy
    have hμ := hu y hy
    have split : (∃ v < w, (-(u y : ℤ) ≤ min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ∧
        min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ≤ u y) ∧ G.pt v y = x) ↔
        (∃ v < w, (L + B ≤ v + u y ∧ v ≤ L + B + u y) ∧ raw D axis (p₀ + v) y = x) ∨
        (∃ v < w, (w - 1 - B ≤ v + u y ∧ v ≤ w - 1 - B + u y) ∧
          raw D axis (p₀ + v) y = x) := by
      have iff : ∀ v < w, (-(u y : ℤ) ≤ min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ∧
          min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v) ≤ u y) ↔
          (L + B ≤ v + u y ∧ v ≤ L + B + u y) ∨
          (w - 1 - B ≤ v + u y ∧ v ≤ w - 1 - B + u y) := by
        intro v hv
        simp only [le_min_iff, min_le_iff]
        omega
      simp only [hpt]
      constructor
      · rintro ⟨v, hv, h1, e⟩
        rcases (iff v hv).1 h1 with h2 | h2
        · exact .inl ⟨v, hv, h2, e⟩
        · exact .inr ⟨v, hv, h2, e⟩
      · rintro (⟨v, hv, h1, e⟩ | ⟨v, hv, h1, e⟩)
        · exact ⟨v, hv, (iff v hv).2 (.inl h1), e⟩
        · exact ⟨v, hv, (iff v hv).2 (.inr h1), e⟩
    rw [split]
    rcases hκ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [circle_strip D axis p₀ κ B _ (u y) y e1 hμ (by omega) (by omega),
        circle_strip D axis p₀ κ' B _ (u y) y e2 hμ (by omega) (by omega)]
    · rw [circle_strip D axis p₀ κ B _ (u y) y e1 hμ (by omega) (by omega),
        circle_strip D axis p₀ κ' B _ (u y) y e2 hμ (by omega) (by omega), or_comm]
  constructor
  · rintro ⟨o, ho, y, hy, p, hp⟩
    have : (∃ p, κ + B ≤ p + u y ∧ p ≤ κ + B + u y ∧ raw D axis p y = x) ∨
        (∃ p, κ' + B ≤ p + u y ∧ p ≤ κ' + B + u y ∧ raw D axis p y = x) := by
      rcases ho with rfl | ⟨-, rfl⟩
      · exact .inl ⟨p, hp⟩
      · exact .inr ⟨p, hp⟩
    obtain ⟨v, hv, h1⟩ := (key y hy).1 this
    exact ⟨v, hv, y, hy, h1⟩
  · rintro ⟨v, hv, y, hy, h1⟩
    rcases (key y hy).2 ⟨v, hv, h1⟩ with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact ⟨κ, .inl rfl, y, hy, p, hp⟩
    · exact ⟨κ', .inr ⟨hN, rfl⟩, y, hy, p, hp⟩

/-- The conclusion on a circle. -/
theorem circle_case [NeZero w] {D : Rectangle w} {axis : Bool} {b B : ℕ} {C c S : ℝ}
    (H : Data D axis w b B C c S) (fwd : Bool) (k t : ℕ) (htb : t + 4 * B ≤ b) (C₁ : ℝ) :
    Goal D axis fwd k b t B C c (C * (36 * S ^ 3)) C₁ := by
  have hB1 := H.one_le
  have hbN := H.half
  have hbq := H.quarter
  have hN := H.along
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = if fwd then k + b - t else k + w / 2 + b - t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = if fwd then w / 2 - b + 2 * t else w - w / 2 - b + 2 * t :=
    ⟨_, rfl⟩
  have hLB : L + 4 * B + 2 ≤ w := by cases fwd <;> simp at hL <;> omega
  have hLq : w / 4 ≤ L := by cases fwd <;> simp at hL <;> omega
  have hLq' : L + 4 * B + 2 + w / 4 ≤ w := by cases fwd <;> simp at hL <;> omega
  let G : Chart w w (D.axisLength (!axis)) :=
    { pt := fun v y => raw D axis (p₀ + v) y
      dist := fun v _ y _ v' _ y' _ => by
        rw [dist_raw]
        congr 2
        push_cast
        ring
      width := le_rfl
      height := H.across_le }
  have hpt : ∀ v y, G.pt v y = raw D axis (p₀ + v) y := fun _ _ => rfl
  let δ : ℕ → ℤ := fun v => min ((v : ℤ) - (L + B)) ((w : ℤ) - 1 - B - v)
  have slice := circle_slice G D axis rfl p₀ hpt
  have N0 : (w : ZMod w) = 0 := ZMod.natCast_self w
  have cast : ∀ m n : ℕ, m = n ∨ m = n + w → (m : ZMod w) = n := by
    rintro m n (rfl | rfl)
    · rfl
    · rw [Nat.cast_add, N0, add_zero]
  have hD : D.sites = G.region fun _ _ => True := by
    ext x
    rw [mem_sites D axis, G.mem_region, hN]
    constructor
    · rintro ⟨p, _, y, hy, rfl⟩
      refine ⟨((p : ZMod w) - p₀).val, ZMod.val_lt _, y, hy, trivial, ?_⟩
      refine raw_congr D axis ?_ y
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    · rintro ⟨v, _, y, hy, -, rfl⟩
      refine ⟨(p₀ + v) % w, Nat.mod_lt _ (by omega), y, hy, ?_⟩
      exact raw_congr D axis (ZMod.natCast_mod _ _) y
  have hahead : ∀ s, t ≤ s → s ≤ b →
      ∃ a len, D.ahead axis fwd k b s = D.slice axis a len ∧
        (a : ZMod w) = ((p₀ + (L + s - t) : ℕ) : ZMod w) ∧ L + s - t + len = w - (s - t) := by
    intro s hts hsb
    cases fwd
    · simp only [Bool.false_eq_true, ite_false] at hp₀ hL
      refine ⟨k + s, w / 2 + b - 2 * s, ?_, ?_, by omega⟩
      · unfold Rectangle.ahead
        simp [hN]
      · exact (cast _ _ (.inr (by omega))).symm
    · simp only [ite_true] at hp₀ hL
      refine ⟨k + w / 2 + s, w - w / 2 + b - 2 * s, ?_, ?_, by omega⟩
      · unfold Rectangle.ahead
        simp [hN]
      · exact cast _ _ (.inl (by omega))
  have hA : (D.ahead axis fwd k b t).sites = G.region fun v _ => -(B : ℤ) ≤ δ v := by
    obtain ⟨a, len, e, ha, hlen⟩ := hahead t le_rfl (by omega)
    rw [e]
    refine slice a (L + t - t) len ha (by omega) _ fun v hv => ?_
    simp only [δ, le_min_iff]
    omega
  have hA' : (D.ahead axis fwd k b (t + (2 * B + 1))).sites =
      G.region fun v _ => (B : ℤ) < δ v := by
    obtain ⟨a, len, e, ha, hlen⟩ := hahead (t + (2 * B + 1)) (by omega) (by omega)
    rw [e]
    refine slice a _ len ha (by omega) _ fun v hv => ?_
    simp only [δ, lt_min_iff]
    omega
  have F1 : ∀ μ ≤ B, ∀ v < w, ∀ v' < w, 0 < δ v → δ v' < -(μ : ℤ) →
      ∃ i j, (μ : ℤ) + |(v : ℤ) - (![(L + B : ℤ), (w : ℤ) - 1 - B, w] : Fin 3 → ℤ) i| +
        |(v' : ℤ) - (![(L + B : ℤ) - μ, 0, (w : ℤ) - 1 - B + μ, w] : Fin 4 → ℤ) j| ≤
        cyc w ((v : ℤ) - v') :=
    fun μ hμ v hv v' hv' h1 h2 => circle_near hμ hv hv' h1 h2
  have F2 : ∀ v < w, ∀ v' < w, (B : ℤ) < δ v → δ v' < 0 → B ≤ cyc w ((v : ℤ) - v') := by
    intro v hv v' hv' h1 h2
    simp only [δ, lt_min_iff] at h1
    simp only [δ, min_lt_iff] at h2
    have z := abs_cases ((v : ℤ) - v')
    rcases cyc_cases (w := w) (z := (v : ℤ) - v') (by omega) (by omega) with e | e <;> omega
  have ends : ∀ κ κ' : ℕ, D.trialEnds axis κ κ' (2 * B + 1) =
      ((D.slice axis (κ + (2 * B + 1)) (κ' - κ - (2 * B + 1))).sites,
        (D.slice axis (κ' + (2 * B + 1)) (κ + w - κ' - (2 * B + 1))).sites) := by
    intro κ κ'
    unfold Rectangle.trialEnds
    simp [hN]
  have endAt : D.ends axis k b =
      ((D.slice axis (k + b) (w / 2 - b)).sites,
        (D.slice axis (k + w / 2 + b) (w - w / 2 - b)).sites) := by
    unfold Rectangle.ends
    simp [hN]
  have far : ∀ (a s len : ℕ), (a : ZMod w) = ((p₀ + s : ℕ) : ZMod w) → L + 2 * B + 1 ≤ s →
      s + len + 2 * B + 1 ≤ w →
      (D.slice axis a len).sites ⊆ G.region fun v _ => (B : ℤ) < δ v := by
    intro a s len ha h1 h2
    rw [slice a s len ha (by omega) (fun v => s ≤ v ∧ v < s + len) fun v _ => Iff.rfl]
    refine G.region_mono fun v _ _ _ h => ?_
    simp only [δ, lt_min_iff]
    omega
  have legal : ∀ κ κ' : ℕ, κ < w → κ + (2 * B + 1) + w / 4 ≤ κ' →
      κ' + (2 * B + 1) + w / 4 ≤ κ + w → D.trialLegal axis κ κ' (2 * B + 1) := by
    intro κ κ' h1 h2 h3
    unfold Rectangle.trialLegal
    refine ⟨H.allowed, hN.trans H.longest.symm, by omega, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hN), hN]
    exact ⟨h1, h2, h3⟩
  cases fwd
  · simp only [Bool.false_eq_true, ite_false] at hp₀ hL
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (p₀ + L) % w := ⟨_, rfl⟩
    obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = κ + (w - L - (2 * B + 1)) := ⟨_, rfl⟩
    have hκc : (κ : ZMod w) = ((p₀ + L : ℕ) : ZMod w) := by rw [hκ, ZMod.natCast_mod]
    have hκN : κ < w := hκ ▸ Nat.mod_lt _ (by omega)
    refine assemble H G false k t κ κ' false C₁ δ _ _ F1 F2 hD hA hA' ?_
      (circle_tapered G hpt hN hLB (.inl ⟨?_, ?_⟩))
      (legal κ κ' hκN (by omega) (by omega)) ?_
    · simp only [Bool.false_eq_true, ite_false, ends]
      refine slice _ 0 _ ?_ (by omega) _ fun v hv => ?_
      · rw [show κ' + (2 * B + 1) = κ + (w - L) by omega, Nat.cast_add, hκc, ← Nat.cast_add]
        exact cast _ _ (.inr (by omega))
      · simp only [δ, min_lt_iff]
        omega
    · rw [Nat.cast_add, hκc, ← Nat.cast_add, Nat.add_assoc]
    · rw [show κ' + B = κ + (w - L - (B + 1)) by omega, Nat.cast_add, hκc, ← Nat.cast_add]
      exact cast _ _ (.inl (by omega))
    · change (D.ends axis k b).1 ⊆ _
      rw [endAt]
      exact far _ (w - w / 2 + t) _ (cast _ _ (.inr (by omega))).symm (by omega) (by omega)
  · simp only [ite_true] at hp₀ hL
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (p₀ + w - (2 * B + 1)) % w := ⟨_, rfl⟩
    obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = κ + (2 * B + 1) + L := ⟨_, rfl⟩
    have hκc : (κ : ZMod w) = ((p₀ + w - (2 * B + 1) : ℕ) : ZMod w) := by
      rw [hκ, ZMod.natCast_mod]
    have hκN : κ < w := hκ ▸ Nat.mod_lt _ (by omega)
    have shift : ∀ m n : ℕ, m + (p₀ + w - (2 * B + 1)) = n ∨
        m + (p₀ + w - (2 * B + 1)) = n + w → ((κ + m : ℕ) : ZMod w) = n := by
      intro m n hmn
      rw [Nat.cast_add, hκc, ← Nat.cast_add]
      exact cast _ _ (by omega)
    refine assemble H G true k t κ κ' true C₁ δ _ _ F1 F2 hD hA hA' ?_
      (circle_tapered G hpt hN hLB (.inr ⟨?_, ?_⟩))
      (legal κ κ' hκN (by omega) (by omega)) ?_
    · simp only [ite_true, ends]
      refine slice _ 0 _ ?_ (by omega) _ fun v hv => ?_
      · exact shift _ _ (.inr (by omega))
      · simp only [δ, min_lt_iff]
        omega
    · exact shift _ _ (.inl (by omega))
    · rw [show κ' + B = κ + (3 * B + 1 + L) by omega]
      exact shift _ _ (.inr (by omega))
    · change (D.ends axis k b).2 ⊆ _
      rw [endAt]
      exact far _ (w / 2 + t) _ (cast _ _ (.inl (by omega))) (by omega) (by omega)

end SigmaModel.GapOverlapTails
