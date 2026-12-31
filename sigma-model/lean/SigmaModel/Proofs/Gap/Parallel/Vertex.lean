module

public import SigmaModel.Defs.Cal.Sampling
public import SigmaModel.Defs.Compact.Grid
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# GapParallel: positions of the vertices on the terminal spin grid

P2:L5796. Vertex spacings lie in `[K, 2K)`. The faces at a vertex, enlarged by `ρ` spin sites,
lie between the neighbouring vertex positions, widened by `ρ`. Positions are read on an integer
lift of the vertex coordinate.
-/

public section

namespace SigmaModel.GapParallel

open Compact Cal

/-- The position of a lifted vertex coordinate: `K v + (R % K) ⌈v / w⌉` with `w = R / K`. -/
@[expose] def pos (K R : ℕ) (v : ℤ) : ℤ :=
  (K : ℤ) * v + ((R % K : ℕ) : ℤ) * ((v + ((R / K : ℕ) : ℤ) - 1) / ((R / K : ℕ) : ℤ))

variable {K R : ℕ} (hK : 0 < K) (hw : 0 < R / K)

include hK hw in
theorem pos_step (v : ℤ) : pos K R v + K ≤ pos K R (v + 1) ∧
    pos K R (v + 1) ≤ pos K R v + 2 * K := by
  have hw' : (0 : ℤ) < (R / K : ℕ) := by exact_mod_cast hw
  have hm : ((R % K : ℕ) : ℤ) ≤ K := by exact_mod_cast (Nat.mod_lt R hK).le
  have h0 : (0 : ℤ) ≤ (R % K : ℕ) := Int.natCast_nonneg _
  set w : ℤ := ((R / K : ℕ) : ℤ)
  have h1 : (v + w - 1) / w ≤ (v + 1 + w - 1) / w := Int.ediv_le_ediv hw' (by omega)
  have h2 : (v + 1 + w - 1) / w ≤ (v + w - 1) / w + 1 := by
    have h3 : (v + 1 + w - 1) / w ≤ (v + w - 1 + 1 * w) / w :=
      Int.ediv_le_ediv hw' (by omega)
    rwa [Int.add_mul_ediv_right _ _ hw'.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 h0
  have h5 := mul_le_mul_of_nonneg_left h2 h0
  rw [mul_add, mul_one] at h5
  unfold pos
  rw [mul_add, mul_one]
  constructor <;> linarith

include hK hw in
theorem pos_le_pos {v v' : ℤ} (h : v ≤ v') : pos K R v + K * (v' - v) ≤ pos K R v' := by
  have key : ∀ n : ℕ, pos K R v + K * n ≤ pos K R (v + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (pos_step hK hw (v + n)).1
      push_cast
      rw [← add_assoc, mul_add, mul_one]
      linarith
  obtain ⟨n, rfl⟩ := Int.le.dest h
  simpa using key n

include hK hw in
theorem pos_le_add {v v' : ℤ} (h : v ≤ v') : pos K R v' ≤ pos K R v + 2 * K * (v' - v) := by
  have key : ∀ n : ℕ, pos K R (v + n) ≤ pos K R v + 2 * K * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (pos_step hK hw (v + n)).2
      push_cast
      rw [← add_assoc, mul_add, mul_one]
      linarith
  obtain ⟨n, rfl⟩ := Int.le.dest h
  simpa using key n

include hw in
theorem pos_add_mul (v m : ℤ) : pos K R (v + m * (R / K : ℕ)) = pos K R v + m * R := by
  have hw' : ((R / K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  have hR : (K : ℤ) * (R / K : ℕ) + (R % K : ℕ) = R := by exact_mod_cast Nat.div_add_mod R K
  unfold pos
  rw [show v + m * (R / K : ℕ) + (R / K : ℕ) - 1 = v + (R / K : ℕ) - 1 + m * (R / K : ℕ) by ring,
    Int.add_mul_ediv_right _ _ hw']
  linear_combination m * hR

include hw in
/-- The spin position and the face width of a vertex coordinate, on any lift. -/
theorem terminalStart_eq (z : ZMod (R / K)) (v : ℤ) (hv : (v : ZMod (R / K)) = z) :
    (terminalStart K R z.val : ZMod R) = (pos K R v : ZMod R) ∧
      (axisWidth K R z.val : ℤ) = pos K R (v + 1) - pos K R v := by
  have : NeZero (R / K) := ⟨hw.ne'⟩
  have hu := z.val_lt
  set u := z.val with hudef
  have hdvd : ((R / K : ℕ) : ℤ) ∣ v - u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hv, hudef,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := hdvd
  have e : v = (u : ℤ) + m * (R / K : ℕ) := by rw [mul_comm]; omega
  have hw' : (0 : ℤ) < (R / K : ℕ) := by exact_mod_cast hw
  have hceil : ∀ t : ℤ, 0 < t → t ≤ (R / K : ℕ) →
      (t + (R / K : ℕ) - 1) / (R / K : ℕ) = 1 := by
    intro t h1 h2
    rw [show t + ((R / K : ℕ) : ℤ) - 1 = (t - 1) + 1 * (R / K : ℕ) by ring,
      Int.add_mul_ediv_right _ _ hw'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  have hpos : pos K R u = terminalStart K R u := by
    unfold pos terminalStart
    split_ifs with h
    · rw [h, Nat.cast_zero, mul_zero, zero_add, zero_add,
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      simp
    · rw [hceil u (by omega) (by omega)]
      push_cast
      ring
  have hsucc : pos K R (u + 1) = K * ((u : ℤ) + 1) + (R % K : ℕ) := by
    unfold pos
    rw [hceil _ (by omega) (by omega), mul_one]
  constructor
  · rw [e, pos_add_mul hw, hpos]
    simp
  · have e1 : v + 1 = ((u : ℤ) + 1) + m * (R / K : ℕ) := by rw [e]; ring
    rw [e1, e, pos_add_mul hw, pos_add_mul hw, hsucc, hpos]
    unfold axisWidth terminalStart
    split_ifs with h
    · rw [h]; push_cast; ring
    · push_cast; ring

include hw in
/-- The sites of one face lie between the positions of its two vertex coordinates. -/
theorem mem_faceSites [NeZero R] (y : Site (R / K) (R / K)) (x : Site R R)
    (hx : x ∈ faceSites (R := R) (K := K) y) :
    (∀ v : ℤ, (v : ZMod (R / K)) = y.1 →
      ∃ c : ℤ, x.1 = (c : ZMod R) ∧ pos K R v ≤ c ∧ c ≤ pos K R (v + 1)) ∧
    ∀ v : ℤ, (v : ZMod (R / K)) = y.2 →
      ∃ c : ℤ, x.2 = (c : ZMod R) ∧ pos K R v ≤ c ∧ c ≤ pos K R (v + 1) := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 : z.1.val ≤ axisWidth K R y.1.val := Nat.lt_succ_iff.mp z.1.isLt
  have h2 : z.2.val ≤ axisWidth K R y.2.val := Nat.lt_succ_iff.mp z.2.isLt
  constructor
  · intro v hv
    obtain ⟨e1, e2⟩ := terminalStart_eq hw y.1 v hv
    refine ⟨pos K R v + z.1.val, ?_, by omega, by omega⟩
    simp only [spinSite, Prod.fst_add, Int.cast_add, Int.cast_natCast, e1]
  · intro v hv
    obtain ⟨e1, e2⟩ := terminalStart_eq hw y.2 v hv
    refine ⟨pos K R v + z.2.val, ?_, by omega, by omega⟩
    simp only [spinSite, Prod.snd_add, Int.cast_add, Int.cast_natCast, e1]

include hK hw in
/-- The sites of the faces at a vertex lie between the neighbouring vertex positions. -/
theorem mem_incident [NeZero R] (y : Site (R / K) (R / K)) (x : Site R R)
    (hx : x ∈ incident (R := R) (K := K) y) :
    (∀ v : ℤ, (v : ZMod (R / K)) = y.1 →
      ∃ c : ℤ, x.1 = (c : ZMod R) ∧ pos K R (v - 1) ≤ c ∧ c ≤ pos K R (v + 1)) ∧
    ∀ v : ℤ, (v : ZMod (R / K)) = y.2 →
      ∃ c : ℤ, x.2 = (c : ZMod R) ∧ pos K R (v - 1) ≤ c ∧ c ≤ pos K R (v + 1) := by
  have hz : ∃ z : Site (R / K) (R / K), x ∈ faceSites (R := R) (K := K) z ∧
      (z.1 = y.1 ∨ z.1 = y.1 - 1) ∧ (z.2 = y.2 ∨ z.2 = y.2 - 1) := by
    simp only [incident, Finset.mem_union] at hx
    rcases hx with ((h | h) | h) | h
    · exact ⟨_, h, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (by simp [step]), Or.inl (by simp [step])⟩
    · exact ⟨_, h, Or.inl (by simp [step]), Or.inr (by simp [step])⟩
    · exact ⟨_, h, Or.inr (by simp [step]), Or.inr (by simp [step])⟩
  obtain ⟨z, hxz, h1, h2⟩ := hz
  have hf := mem_faceSites hw z x hxz
  have mono : ∀ v v' : ℤ, v ≤ v' → pos K R v ≤ pos K R v' := fun v v' h => by
    have h3 := pos_le_pos hK hw h
    have h4 : (0 : ℤ) ≤ K * (v' - v) := mul_nonneg (Int.natCast_nonneg _) (by omega)
    omega
  have one : ∀ (a b : ZMod (R / K)) (s : ZMod R), (a = b ∨ a = b - 1) →
      (∀ v : ℤ, (v : ZMod (R / K)) = a →
        ∃ c : ℤ, s = (c : ZMod R) ∧ pos K R v ≤ c ∧ c ≤ pos K R (v + 1)) →
      ∀ v : ℤ, (v : ZMod (R / K)) = b →
        ∃ c : ℤ, s = (c : ZMod R) ∧ pos K R (v - 1) ≤ c ∧ c ≤ pos K R (v + 1) := by
    rintro a b s (rfl | rfl) h v hv
    · obtain ⟨c, e, hc1, hc2⟩ := h v hv
      exact ⟨c, e, (mono _ _ (by omega)).trans hc1, hc2⟩
    · obtain ⟨c, e, hc1, hc2⟩ := h (v - 1) (by simp [hv])
      rw [sub_add_cancel] at hc2
      exact ⟨c, e, hc1, hc2.trans (mono _ _ (by omega))⟩
  exact ⟨one _ _ _ h1 hf.1, one _ _ _ h2 hf.2⟩

include hK hw in
/-- The enlarged incident set of a finite set of vertices. -/
theorem mem_neighbourhood_incidentSet [NeZero R] (A : Finset (Site (R / K) (R / K))) (ρ : ℕ)
    (x : Site R R)
    (hx : x ∈ Compact.neighbourhood (incidentSet (R := R) (K := K) A) ρ) :
    ∃ y ∈ A, (∀ v : ℤ, (v : ZMod (R / K)) = y.1 →
      ∃ c : ℤ, x.1 = (c : ZMod R) ∧ pos K R (v - 1) - ρ ≤ c ∧ c ≤ pos K R (v + 1) + ρ) ∧
    ∀ v : ℤ, (v : ZMod (R / K)) = y.2 →
      ∃ c : ℤ, x.2 = (c : ZMod R) ∧ pos K R (v - 1) - ρ ≤ c ∧ c ≤ pos K R (v + 1) + ρ := by
  obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨y, hy, huy⟩ := Finset.mem_biUnion.mp hu
  have h := mem_incident hK hw y u huy
  have one : ∀ a b : ZMod R, (a - b).valMinAbs.natAbs ≤ ρ → ∀ l h : ℤ,
      (∃ c : ℤ, b = (c : ZMod R) ∧ l ≤ c ∧ c ≤ h) →
      ∃ c : ℤ, a = (c : ZMod R) ∧ l - ρ ≤ c ∧ c ≤ h + ρ := by
    rintro a b hab l h ⟨c, e, h1, h2⟩
    refine ⟨c + (a - b).valMinAbs, ?_, by omega, by omega⟩
    rw [Int.cast_add, ZMod.coe_valMinAbs, ← e, add_sub_cancel]
  unfold siteDist at hd
  exact ⟨y, hy, fun v hv => one _ _ (by omega) _ _ (h.1 v hv),
    fun v hv => one _ _ (by omega) _ _ (h.2 v hv)⟩

end SigmaModel.GapParallel
