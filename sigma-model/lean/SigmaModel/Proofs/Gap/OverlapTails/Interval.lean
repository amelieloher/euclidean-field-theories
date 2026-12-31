module

public import SigmaModel.Proofs.Gap.OverlapTails.Assemble

/-!
# `GapOverlapTails` on an interval, P2:L6084–6094

The depth coordinate runs from the prescribed end towards the free end, so that the second
direction is the reflection of the first. The one overlap is centred at `L + B`, where `L` is the
number of prescribed columns.
-/

public section

namespace SigmaModel.GapOverlapTails

open Gap

variable {w : ℕ}

/-- A slice of an interval in the chart given by an involution of `[0, N)`. -/
private theorem line_slice {N h : ℕ} (G : Chart w N h) (D : Rectangle w) (axis : Bool)
    (hh : D.axisLength (!axis) = h) (φ : ℕ → ℕ) (hφ : ∀ v < N, φ v < N ∧ φ (φ v) = v)
    (hpt : ∀ v y, G.pt v y = raw D axis (φ v) y) (a len : ℕ) (hlen : a + len ≤ N)
    (P : ℕ → Prop) (hP : ∀ v < N, (a ≤ φ v ∧ φ v < a + len) ↔ P v) :
    (D.slice axis a len).sites = G.region fun v _ => P v := by
  ext x
  rw [mem_slice, G.mem_region, hh]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    have h1 := hφ (a + i) (by omega)
    refine ⟨φ (a + i), h1.1, y, hy, (hP _ h1.1).1 ?_, by rw [hpt, h1.2]⟩
    rw [h1.2]
    omega
  · rintro ⟨v, hv, y, hy, hPv, rfl⟩
    have h1 := (hP v hv).2 hPv
    refine ⟨φ v - a, by omega, y, hy, ?_⟩
    rw [hpt, show a + (φ v - a) = φ v by omega]

/-- The arithmetic of the axial distance on an interval. -/
private theorem line_near [NeZero w] {N B L μ v v' : ℕ} (hw : N + B ≤ w) (hμ : μ ≤ B)
    (hv : v < N) (_ : v' < N) (h1 : 0 < (v : ℤ) - (L + B))
    (h2 : (v' : ℤ) - (L + B) < -(μ : ℤ)) :
    ∃ i j, (μ : ℤ) + |(v : ℤ) - (![(L + B : ℤ), N, N] : Fin 3 → ℤ) i| +
      |(v' : ℤ) - (![(L + B : ℤ) - μ, 0, 0, 0] : Fin 4 → ℤ) j| ≤ cyc w ((v : ℤ) - v') := by
  rcases cyc_cases (w := w) (z := (v : ℤ) - v') (by omega) (by omega) with e | e
  · refine ⟨0, 0, ?_⟩
    simp only [Matrix.cons_val_zero]
    rw [e, abs_of_pos (a := (v : ℤ) - (L + B)) h1,
      abs_of_neg (a := (v' : ℤ) - ((L + B : ℤ) - μ)) (by omega),
      abs_of_pos (a := (v : ℤ) - v') (by omega)]
    omega
  · refine ⟨1, 1, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e, abs_of_neg (a := (v : ℤ) - N) (by omega),
      abs_of_nonneg (a := (v' : ℤ) - 0) (by omega),
      abs_of_pos (a := (v : ℤ) - v') (by omega)]
    omega

/-- The tapered strip of the overlap is the set of sites of small depth. -/
private theorem line_tapered {N B L κ κ' : ℕ} {D : Rectangle w} {axis : Bool}
    (G : Chart w N (D.axisLength (!axis))) (φ : ℕ → ℕ) (hφ : ∀ v < N, φ v < N ∧ φ (φ v) = v)
    (hpt : ∀ v y, G.pt v y = raw D axis (φ v) y) (hN : D.axisLength axis ≠ w)
    (hκN : κ + 2 * B + 1 ≤ N)
    (hκ : ∀ v < N, ∀ μ ≤ B, (κ + B ≤ φ v + μ ∧ φ v ≤ κ + B + μ) ↔
      (L + B ≤ v + μ ∧ v ≤ L + B + μ))
    (u : ℕ → ℕ) (hu : ∀ y < D.axisLength (!axis), u y ≤ B) :
    D.tapered axis κ κ' B u =
      G.region fun v y => -(u y : ℤ) ≤ (v : ℤ) - (L + B) ∧ (v : ℤ) - (L + B) ≤ u y := by
  ext x
  rw [mem_tapered D axis κ κ' B u hu, G.mem_region]
  constructor
  · rintro ⟨o, ho, y, hy, p, h1, h2, rfl⟩
    obtain rfl : o = κ := ho.resolve_right fun e => hN e.1
    have hμ := hu y hy
    have hp : p < N := by omega
    refine ⟨φ p, (hφ p hp).1, y, hy, ?_, by rw [hpt, (hφ p hp).2]⟩
    have := (hκ (φ p) (hφ p hp).1 (u y) hμ).1 (by rw [(hφ p hp).2]; exact ⟨h1, h2⟩)
    omega
  · rintro ⟨v, hv, y, hy, h1, rfl⟩
    have h2 := (hκ v hv (u y) (hu y hy)).2 (by omega)
    exact ⟨κ, .inl rfl, y, hy, φ v, h2.1, h2.2, (hpt v y).symm⟩

/-- The conclusion on an interval. -/
theorem interval_case [NeZero w] {D : Rectangle w} {axis : Bool} {N b B : ℕ} {C c S : ℝ}
    (H : Data D axis N b B C c S) (hNc : N ≠ w) (fwd : Bool) (k t : ℕ) (htb : t + 4 * B ≤ b)
    (hk1 : N / 3 ≤ k) (hk2 : k + b ≤ 2 * N / 3) (C₁ : ℝ) :
    Goal D axis fwd k b t B C c (C * (36 * S ^ 3)) C₁ := by
  have hB1 := H.one_le
  have hbN := H.half
  have hN := H.along
  have hNw := H.width
  have hNc' : D.axisLength axis ≠ w := hN ▸ hNc
  have h5 : 5 * N ≤ 4 * w := by
    obtain ⟨-, h1, h2⟩ := H.allowed
    rw [← hN]
    cases axis
    · exact h2.resolve_left hNc'
    · exact h1.resolve_left hNc'
  have hwB : N + B ≤ w := by omega
  have ends : ∀ κ κ' : ℕ, D.trialEnds axis κ κ' (2 * B + 1) =
      ((D.slice axis 0 κ).sites,
        (D.slice axis (κ + (2 * B + 1)) (N - κ - (2 * B + 1))).sites) := by
    intro κ κ'
    unfold Rectangle.trialEnds Rectangle.ends
    simp [hN, hNc]
  have endAt : D.ends axis k b =
      ((D.slice axis 0 k).sites, (D.slice axis (k + b) (N - k - b)).sites) := by
    unfold Rectangle.ends
    simp [hN, hNc]
  have legal : ∀ κ κ' : ℕ, N / 3 ≤ κ → κ + (2 * B + 1) ≤ 2 * N / 3 →
      D.trialLegal axis κ κ' (2 * B + 1) := by
    intro κ κ' h1 h2
    unfold Rectangle.trialLegal
    refine ⟨H.allowed, hN.trans H.longest.symm, by omega, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hNc'), hN]
    exact ⟨h1, h2⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ, φ = fun v => if fwd then v else N - 1 - v := ⟨_, rfl⟩
  have hφ : ∀ v < N, φ v < N ∧ φ (φ v) = v := by
    intro v hv
    cases fwd <;> simp [hφdef] <;> omega
  obtain ⟨L, hL⟩ : ∃ L, L = if fwd then k + t else N + t - k - b := ⟨_, rfl⟩
  let G : Chart w N (D.axisLength (!axis)) :=
    { pt := fun v y => raw D axis (φ v) y
      dist := fun v hv y _ v' hv' y' _ => by
        rw [dist_raw]
        congr 1
        cases fwd
        · simp only [hφdef, Bool.false_eq_true, ite_false]
          rw [← cyc_neg w ((v : ℤ) - v')]
          congr 1
          omega
        · simp [hφdef]
      width := hNw
      height := H.across_le.trans hNw }
  have hpt : ∀ v y, G.pt v y = raw D axis (φ v) y := fun _ _ => rfl
  let δ : ℕ → ℤ := fun v => (v : ℤ) - (L + B)
  have slice := line_slice G D axis rfl φ hφ hpt
  have hD : D.sites = G.region fun _ _ => True := by
    ext x
    rw [mem_sites D axis, G.mem_region, hN]
    constructor
    · rintro ⟨p, hp, y, hy, rfl⟩
      refine ⟨φ p, (hφ p hp).1, y, hy, trivial, ?_⟩
      rw [hpt, (hφ p hp).2]
    · rintro ⟨v, hv, y, hy, -, rfl⟩
      exact ⟨φ v, (hφ v hv).1, y, hy, rfl⟩
  have F1 : ∀ μ ≤ B, ∀ v < N, ∀ v' < N, 0 < δ v → δ v' < -(μ : ℤ) →
      ∃ i j, (μ : ℤ) + |(v : ℤ) - (![(L + B : ℤ), N, N] : Fin 3 → ℤ) i| +
        |(v' : ℤ) - (![(L + B : ℤ) - μ, 0, 0, 0] : Fin 4 → ℤ) j| ≤ cyc w ((v : ℤ) - v') :=
    fun μ hμ v hv v' hv' h1 h2 => line_near hwB hμ hv hv' h1 h2
  have F2 : ∀ v < N, ∀ v' < N, (B : ℤ) < δ v → δ v' < 0 → B ≤ cyc w ((v : ℤ) - v') := by
    intro v hv v' hv' h1 h2
    simp only [δ] at h1 h2
    have z := abs_cases ((v : ℤ) - v')
    rcases cyc_cases (w := w) (z := (v : ℤ) - v') (by omega) (by omega) with e | e <;> omega
  have strip := fun κ => line_tapered (κ := κ) (κ' := 0) (B := B) (L := L) G φ hφ hpt hNc'
  cases fwd
  · simp only [Bool.false_eq_true, ite_false] at hL
    have hv : ∀ v, φ v = N - 1 - v := fun v => by simp [hφdef]
    have hahead : ∀ s, D.ahead axis false k b s = D.slice axis 0 (k + b - s) := by
      intro s
      unfold Rectangle.ahead
      simp [hN, hNc]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = k + b - t - (2 * B + 1) := ⟨_, rfl⟩
    refine assemble H G false k t κ 0 false C₁ δ _ _ F1 F2 hD ?_ ?_ ?_
      (strip κ (by omega) fun v hvN μ hμ => by rw [hv]; omega)
      (legal κ 0 (by omega) (by omega)) ?_
    · rw [hahead]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · rw [hahead]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · simp only [Bool.false_eq_true, ite_false, ends]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · change (D.ends axis k b).1 ⊆ _
      rw [endAt]
      dsimp only
      rw [slice 0 k (by omega) (fun v => φ v < k) fun v _ => by omega]
      refine G.region_mono fun v hvN _ _ h => ?_
      rw [hv] at h
      simp only [δ]
      omega
  · simp only [ite_true] at hL
    have hv : ∀ v, φ v = v := fun v => by simp [hφdef]
    have hahead : ∀ s, D.ahead axis true k b s = D.slice axis (k + s) (N - k - s) := by
      intro s
      unfold Rectangle.ahead
      simp [hN, hNc]
    refine assemble H G true k t L 0 true C₁ δ _ _ F1 F2 hD ?_ ?_ ?_
      (strip L (by omega) fun v hvN μ hμ => by rw [hv])
      (legal L 0 (by omega) (by omega)) ?_
    · rw [hahead]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · rw [hahead]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · simp only [ite_true, ends]
      refine slice _ _ (by omega) _ fun v hvN => ?_
      rw [hv]
      simp only [δ]
      omega
    · change (D.ends axis k b).2 ⊆ _
      rw [endAt]
      dsimp only
      rw [slice (k + b) (N - k - b) (by omega) (fun v => k + b ≤ φ v) fun v hvN => by
        have := (hφ v hvN).1
        omega]
      refine G.region_mono fun v _ _ _ h => ?_
      rw [hv] at h
      simp only [δ]
      omega

end SigmaModel.GapOverlapTails
