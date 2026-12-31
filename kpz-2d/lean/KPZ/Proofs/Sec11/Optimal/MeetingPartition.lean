module

public import KPZ.Statements.Sec11.Optimal
import Mathlib.Tactic.Linarith

/-! # Partition estimates for Lemma 11.11 -/

namespace KPZ

public noncomputable section

/-- The cuts used to compare paths, with a nonnegative gain weight on each edge. -/
inductive MeetingPartition : ℝ → ℝ → Type
  | edge {a b : ℝ} (hab : a < b) (w : ℝ) (hw : 0 ≤ w) : MeetingPartition a b
  | join {a b c : ℝ} (left : MeetingPartition a b) (right : MeetingPartition b c) :
      MeetingPartition a c

namespace MeetingPartition

variable {a b : ℝ}

theorem lt (P : MeetingPartition a b) : a < b := by
  induction P with
  | edge hab _ _ => exact hab
  | join _ _ hl hr => exact hl.trans hr

@[expose] def sum : {a b : ℝ} → MeetingPartition a b →
    (∀ a b : ℝ, a < b → ℝ → ℝ) → ℝ
  | _, _, .edge hab w _, f => f _ _ hab w
  | _, _, .join left right, f => left.sum f + right.sum f

@[expose] def AllEdges : {a b : ℝ} → MeetingPartition a b →
    (∀ a b : ℝ, a < b → ℝ → Prop) → Prop
  | _, _, .edge hab w _, p => p _ _ hab w
  | _, _, .join left right, p => left.AllEdges p ∧ right.AllEdges p

@[expose] def HasNode : {a b : ℝ} → MeetingPartition a b → ℝ → Prop
  | a, b, .edge .., u => u = a ∨ u = b
  | _, _, .join left right, u => left.HasNode u ∨ right.HasNode u

theorem first (P : MeetingPartition a b) : P.HasNode a := by
  induction P with
  | edge => exact Or.inl rfl
  | join _ _ hl _ => exact Or.inl hl

theorem last (P : MeetingPartition a b) : P.HasNode b := by
  induction P with
  | edge => exact Or.inr rfl
  | join _ _ _ hr => exact Or.inr hr

theorem node_mem (P : MeetingPartition a b) {u : ℝ} (h : P.HasNode u) : a ≤ u ∧ u ≤ b := by
  induction P with
  | edge hab _ _ =>
    rcases h with rfl | rfl
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  | join left right hl hr =>
    rcases h with h | h
    · exact ⟨(hl h).1, (hl h).2.trans right.lt.le⟩
    · exact ⟨left.lt.le.trans (hr h).1, (hr h).2⟩

theorem all_mono (P : MeetingPartition a b) {p q : ∀ a b : ℝ, a < b → ℝ → Prop}
    (h : P.AllEdges p) (himp : ∀ a b hab w, P.HasNode a → P.HasNode b → 0 ≤ w →
      p a b hab w → q a b hab w) : P.AllEdges q := by
  induction P with
  | edge hab w hw => exact himp _ _ hab w (Or.inl rfl) (Or.inr rfl) hw h
  | join _ _ hl hr =>
    exact ⟨hl h.1 (fun _ _ _ _ hu hv => himp _ _ _ _ (Or.inl hu) (Or.inl hv)),
      hr h.2 (fun _ _ _ _ hu hv => himp _ _ _ _ (Or.inr hu) (Or.inr hv))⟩

theorem sum_le (P : MeetingPartition a b) {f g : ∀ a b : ℝ, a < b → ℝ → ℝ}
    (h : P.AllEdges (fun a b hab w => f a b hab w ≤ g a b hab w)) : P.sum f ≤ P.sum g := by
  induction P with
  | edge => exact h
  | join _ _ hl hr => exact add_le_add (hl h.1) (hr h.2)

theorem sum_eq (P : MeetingPartition a b) {f g : ∀ a b : ℝ, a < b → ℝ → ℝ}
    (h : P.AllEdges (fun a b hab w => f a b hab w = g a b hab w)) : P.sum f = P.sum g := by
  induction P with
  | edge => exact h
  | join _ _ hl hr => exact congrArg₂ (· + ·) (hl h.1) (hr h.2)

theorem sum_eq_sub (P : MeetingPartition a b) (f : ℝ → ℝ) :
    P.sum (fun a b _ _ => f b - f a) = f b - f a := by
  induction P with
  | edge => rfl
  | join left right hl hr =>
    change left.sum _ + right.sum _ = _
    rw [hl, hr]
    ring

theorem sum_mul (P : MeetingPartition a b) (f : ∀ a b : ℝ, a < b → ℝ → ℝ) (c : ℝ) :
    P.sum (fun a b hab w => f a b hab w * c) = P.sum f * c := by
  induction P with
  | edge => rfl
  | join left right hl hr =>
    change left.sum _ + right.sum _ = (left.sum f + right.sum f) * c
    rw [hl, hr, add_mul]

@[expose] def mass (P : MeetingPartition a b) : ℝ := P.sum (fun _ _ _ w => w)

@[expose] def energy (P : MeetingPartition a b) (X : ℝ → Plane) : ℝ :=
  P.sum (fun a b _ _ => ‖X b - X a‖ ^ 2 / (2 * (b - a)))

@[expose] def gain (P : MeetingPartition a b) (L : Landscape) (X : ℝ → Plane) : ℝ :=
  P.sum (fun a b hab _ => landscapeGain L a b hab (X a) (X b))

@[expose] def value (P : MeetingPartition a b) (L : Landscape) (X : ℝ → Plane) : ℝ :=
  P.sum (fun a b hab _ => landscapeValue L a b hab (X a) (X b))

theorem energy_nonneg (P : MeetingPartition a b) (X : ℝ → Plane) : 0 ≤ P.energy X := by
  induction P with
  | @edge a b hab w hw => exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le))
  | join _ _ hl hr => exact add_nonneg hl hr

theorem value_eq_gain_sub_energy (P : MeetingPartition a b) (L : Landscape) (X : ℝ → Plane) :
    P.value L X = P.gain L X - P.energy X := by
  induction P with
  | @edge a b hab w hw =>
    change _ = _ + ‖X a - X b‖ ^ 2 / (2 * (b - a)) - ‖X b - X a‖ ^ 2 / (2 * (b - a))
    rw [norm_sub_rev (X a) (X b), add_sub_cancel_right]
    rfl
  | join left right hl hr =>
    change left.value L X + right.value L X =
      left.gain L X + right.gain L X - (left.energy X + right.energy X)
    rw [hl, hr]
    ring

theorem value_le (P : MeetingPartition a b) {L : Landscape} (X : ℝ → Plane)
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut) :
    P.value L X ≤ landscapeValue L a b P.lt (X a) (X b) := by
  induction P with
  | edge => exact le_rfl
  | @join a b c left right hl hr =>
    exact (add_le_add hl hr).trans ((compose a b c left.lt right.lt (X a) (X c)).1 (X b))

theorem value_eq_sub (P : MeetingPartition a b) {L : Landscape} {X : ℝ → Plane}
    (V : ℝ → ℝ) (h : ∀ u v hab, a ≤ u → v ≤ b →
      landscapeValue L u v hab (X u) (X v) = V v - V u) : P.value L X = V b - V a := by
  have he : P.AllEdges (fun u v huv _ => landscapeValue L u v huv (X u) (X v) = V v - V u) :=
    P.all_mono (p := fun _ _ _ _ => True) (by clear h; induction P with
      | edge => trivial
      | join _ _ hl hr => exact ⟨hl, hr⟩)
      (fun u v huv _ hu hv _ _ => h u v huv (P.node_mem hu).1 (P.node_mem hv).2)
  exact (P.sum_eq he).trans (P.sum_eq_sub V)

private theorem sqrt_add_product_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : Real.sqrt (a * c) + Real.sqrt (b * d) ≤
      Real.sqrt ((a + b) * (c + d)) := by
  let f : Fin 2 → ℝ := ![a, b]
  let g : Fin 2 → ℝ := ![c, d]
  have hf (i : Fin 2) : 0 ≤ f i := by fin_cases i <;> assumption
  have hg (i : Fin 2) : 0 ≤ g i := by fin_cases i <;> assumption
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  simp only [Fin.sum_univ_two] at h
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul (add_nonneg ha hb)]
  exact h

theorem displacement_le (P : MeetingPartition a b) (X : ℝ → Plane) {u : ℝ}
    (hu : P.HasNode u) : ‖X u - X a‖ ≤ Real.sqrt (2 * (u - a) * P.energy X) := by
  induction P generalizing u with
  | @edge a b hab w hw =>
    rcases hu with rfl | rfl
    · simpa only [sub_self, norm_zero] using Real.sqrt_nonneg (2 * (a - a) *
        (MeetingPartition.edge hab w hw).energy X)
    · apply Real.le_sqrt_of_sq_le
      change ‖X u - X a‖ ^ 2 ≤ 2 * (u - a) * (‖X u - X a‖ ^ 2 / (2 * (u - a)))
      have hn : 2 * (u - a) ≠ 0 := by linarith only [hab]
      rw [mul_div_cancel₀ _ hn]
  | @join a b c left right hl hr =>
    change ‖X u - X a‖ ≤ Real.sqrt (2 * (u - a) * (left.energy X + right.energy X))
    rcases hu with hu | hu
    · apply (hl hu).trans
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (right.energy_nonneg X))
        (by linarith only [(left.node_mem hu).1])
    · have htri := norm_add_le (X u - X b) (X b - X a)
      rw [sub_add_sub_cancel] at htri
      have h := sqrt_add_product_le (c := right.energy X) (d := left.energy X)
        (show 0 ≤ 2 * (u - b) by linarith only [(right.node_mem hu).1])
        (show 0 ≤ 2 * (b - a) by linarith only [left.lt])
        (right.energy_nonneg X) (left.energy_nonneg X)
      have hsum : 2 * (u - b) + 2 * (b - a) = 2 * (u - a) := by ring
      rw [hsum, add_comm (right.energy X)] at h
      exact htri.trans ((add_le_add (hr hu) (hl left.last)).trans h)

open scoped InnerProductSpace in
theorem affine_energy (P : MeetingPartition a b) (e : Plane) (X W : ℝ → Plane)
    (hW : ∀ u v, a ≤ u → v ≤ b → W v - W u = (v - u) • e) :
    P.energy X = P.energy (fun u => X u - W u) + (b - a) * ‖e‖ ^ 2 / 2 +
      ⟪(X b - W b) - (X a - W a), e⟫_ℝ := by
  induction P with
  | @edge a b hab w hw =>
    have heq : X b - X a = ((X b - W b) - (X a - W a)) + (b - a) • e := by
      rw [← hW a b le_rfl le_rfl]
      abel
    change ‖X b - X a‖ ^ 2 / (2 * (b - a)) = _
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab),
      real_inner_smul_right]
    change _ = ‖(X b - W b) - (X a - W a)‖ ^ 2 / (2 * (b - a)) + _ + _
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  | @join a b c left right hl hr =>
    change left.energy X + right.energy X =
      left.energy _ + right.energy _ + (c - a) * ‖e‖ ^ 2 / 2 + _
    rw [hl (fun u v hu hv => hW u v hu (hv.trans right.lt.le)),
      hr (fun u v hu hv => hW u v (left.lt.le.trans hu) hv)]
    simp only [inner_sub_left]
    ring

end MeetingPartition

end

end KPZ
