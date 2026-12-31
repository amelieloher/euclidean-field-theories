module

public import SigmaModel.Proofs.Stiff.HistoryInput.Jets

/-!
# `CompactHistoryInput` (u.clk.history-input, P2:L2440–2463, L2800–2817)

The observation energy is the incoming energy plus local terms. The jets of the
incoming energy decay at rate `csp` in sites, hence at rate one in blocks since
`8 ≤ L csp`. Its change is matched by the identity match of `IncrementMatch`,
and the local terms cancel exactly in the double difference.
-/

public section

namespace SigmaModel

open Compact Hist CompactHistoryInput

namespace CompactHistoryInput

variable {n : ℕ} {g : Grid}

/-- A term read on a set of nearby blocks cancels in the double difference. -/
theorem local_double_diff {J : Type} (d : StepData g.X g.Y g.Y J n) (A S : Finset g.Y)
    (s : ℕ) (hS : ∀ a ∈ S, ∀ b ∈ S, siteDist a b ≤ s) (f : State g.X g.Y n → ℝ)
    (hf : ∀ r r', d.Agree S r r' → f r = f r') {r₀ r₁ r₀' r₁' : State g.X g.Y n}
    (h : d.Agree (Finset.univ \ A) r₀ r₁) (h' : d.Agree (Finset.univ \ A) r₀' r₁')
    (h0 : d.Agree (Compact.neighbourhood A s) r₀ r₀')
    (h1 : d.Agree (Compact.neighbourhood A s) r₁ r₁') :
    (f r₁ - f r₀) - (f r₁' - f r₀') = 0 := by
  by_cases ha : ∃ a ∈ S, a ∈ A
  · obtain ⟨a, haS, haA⟩ := ha
    have hsub : S ⊆ Compact.neighbourhood A s := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, hS b hb a haS⟩
    rw [hf r₀ r₀' fun z hz => h0 z (hsub hz), hf r₁ r₁' fun z hz => h1 z (hsub hz), sub_self]
  · have hsub : S ⊆ Finset.univ \ A := fun b hb =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbA => ha ⟨b, hb, hbA⟩⟩
    rw [hf r₀ r₁ fun z hz => h z (hsub hz), hf r₀' r₁' fun z hz => h' z (hsub hz)]
    ring

/-- The identity match of the children of a set of blocks. -/
def selfMatch (A : Finset g.X) (s : ℕ) : Match A A s where
  equiv := Equiv.refl _
  changed _ := Iff.rfl
  adjacency _ _ := Iff.rfl
  sign _ := 1
  shift _ := 0
  sign_ok _ := .inl rfl
  sameGrid := true
  same_side _ := rfl
  cross h := by simp at h
  coordinate x := by
    intro y a b j
    have h : b j = a j := rfl
    simp [h]
  margin _ _ _ h := by simp at h
  target_margin _ _ _ _ h := by simp at h

/-- The increment of the observation energy under a change of blocks. -/
theorem increment_bound (hg : g.Legal) {J : Type} (d : StepData g.X g.Y g.Y J n)
    (hblock : d.block = g.index) (hobs : d.obsBlock = id) (φ : ℝ → ℝ) (t : Tests)
    (U : Config g.X n → ℝ) (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (henergy : ∀ r ∈ d.chart, d.energy r = g.Aincoming φ t U r) {η : ℝ}
    (h8 : 8 ≤ g.L * η) {s₀ : ℕ} (hmatch : IncrementMatch true t.τ 1 η s₀ U U)
    (A : Finset g.Y) (s : ℕ) (hs : 4 ≤ s) (hs0 : s₀ ≤ g.L * (s - 2))
    (r₀ : State g.X g.Y n) (hr₀ : r₀ ∈ d.chart) (r₁ : State g.X g.Y n) (hr₁ : r₁ ∈ d.chart)
    (r₀' : State g.X g.Y n) (hr₀' : r₀' ∈ d.chart) (r₁' : State g.X g.Y n)
    (hr₁' : r₁' ∈ d.chart)
    (h : d.Agree (Finset.univ \ A) r₀ r₁) (h' : d.Agree (Finset.univ \ A) r₀' r₁')
    (h0 : d.Agree (Compact.neighbourhood A s) r₀ r₀')
    (h1 : d.Agree (Compact.neighbourhood A s) r₁ r₁') :
    |(d.energy r₁ - d.energy r₀) - (d.energy r₁' - d.energy r₀')| ≤
      ((g.L : ℝ) + 1) ^ 2 * A.card * Real.exp (-(s : ℝ)) := by
  classical
  have hmem (r : State g.X g.Y n) (hr : r ∈ d.chart) : r.1 ∈ chart t.τ := by
    rw [hchart] at hr; exact hr
  have hof (z : g.X ⊕ g.Y) : d.blockOf z = Sum.elim g.index id z := by
    rw [StepData.blockOf, hblock, hobs]
  let bondVal (e : Bond g.fine) (r : State g.X g.Y n) : ℝ := t.ζ * t.B t.δ (chord r.1 e)
  let blockVal (Y : g.Y) (r : State g.X g.Y n) : ℝ :=
    g.noiseChord φ r.1 r.2 Y ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) (g.noiseChord φ r.1 r.2 Y)
  have hsplit (r : State g.X g.Y n) (hr : r ∈ d.chart) :
      d.energy r = U r.1 + ∑ e, bondVal e r + ∑ Y, blockVal Y r := by
    rw [henergy r hr, Grid.Aincoming]
    simp only [bondVal, blockVal, Finset.sum_add_distrib, ← Finset.mul_sum, Tests.V,
      Grid.Wzero, Grid.Nzero]
    ring
  have hbond (e : Bond g.fine) :
      (bondVal e r₁ - bondVal e r₀) - (bondVal e r₁' - bondVal e r₀') = 0 := by
    have he := (CompactMinimumComparison.index_dist_le g hg e.1 e.tip).trans (siteDist_tip e)
    refine local_double_diff d A {g.index e.1, g.index e.tip} s ?_ _ ?_ h h' h0 h1
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine le_trans (b := 1) ?_ (by omega)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [siteDist]
      · exact he
      · rw [siteDist_comm]; exact he
      · simp [siteDist]
    · intro r r' hr
      have h1 : r.1 e.1 = r'.1 e.1 := hr (Sum.inl e.1) (by rw [hof]; simp)
      have h2 : r.1 e.tip = r'.1 e.tip := hr (Sum.inl e.tip) (by rw [hof]; simp)
      simp only [bondVal, chord, h1, h2]
  have hblockdiff (Y : g.Y) :
      (blockVal Y r₁ - blockVal Y r₀) - (blockVal Y r₁' - blockVal Y r₀') = 0 := by
    refine local_double_diff d A {Y} s ?_ _ ?_ h h' h0 h1
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      simp [siteDist]
    · intro r r' hr
      have h2 : r.2 Y = r'.2 Y := hr (Sum.inr Y) (by rw [hof]; simp)
      have hmean : g.mean φ r.1 Y = g.mean φ r'.1 Y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : g.index x = Y
        · have h1 : r.1 x = r'.1 x := hr (Sum.inl x) (by rw [hof]; simp [hx])
          rw [h1]
        · rw [CompactMargins.Q_zero_of_outside g φ Y x hx, zero_smul, zero_smul]
      simp only [blockVal, Grid.noiseChord, h2, hmean]
  -- the reference energy, with the identity match
  let Af : Finset g.X := Finset.univ.filter fun x => g.index x ∈ A
  have hoff {r r' : State g.X g.Y n} (hr : d.Agree (Finset.univ \ A) r r') (x : g.X)
      (hx : x ∉ Af) : r.1 x = r'.1 x := by
    refine hr (Sum.inl x) ?_
    rw [hof]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)⟩
  have hon {r r' : State g.X g.Y n} (hr : d.Agree (Compact.neighbourhood A s) r r') :
      (selfMatch Af (g.L * (s - 2))).agree r.1 r'.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    refine hr (Sum.inl x) ?_
    rw [hof]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.index y, (Finset.mem_filter.mp hy).2, ?_⟩
    have := index_dist_of_fine hg hxy
    simp only [Sum.elim_inl]
    omega
  have href := hmatch Af Af (g.L * (s - 2)) hs0 (selfMatch Af _) rfl r₀.1 r₁.1 r₀'.1 r₁'.1
    (hmem _ hr₀) (hmem _ hr₁) (hmem _ hr₀') (hmem _ hr₁') (hoff h) (hoff h') (hon h0) (hon h1)
  have hcard : (Af.card : ℝ) ≤ ((g.L : ℝ) + 1) ^ 2 * A.card := by
    exact_mod_cast card_children hg A
  have hexp : Real.exp (-η * (g.L * (s - 2) : ℕ)) ≤ Real.exp (-(s : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have h4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]
    have h9 := mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ s - 2 by linarith)
    nlinarith
  have htotal : (d.energy r₁ - d.energy r₀) - (d.energy r₁' - d.energy r₀') =
      (U r₁.1 - U r₀.1) - (U r₁'.1 - U r₀'.1) := by
    have hB : (∑ e, bondVal e r₁ - ∑ e, bondVal e r₀) -
        (∑ e, bondVal e r₁' - ∑ e, bondVal e r₀') = 0 := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun e _ => hbond e
    have hY : (∑ Y, blockVal Y r₁ - ∑ Y, blockVal Y r₀) -
        (∑ Y, blockVal Y r₁' - ∑ Y, blockVal Y r₀') = 0 := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun Y _ => hblockdiff Y
    rw [hsplit r₀ hr₀, hsplit r₁ hr₁, hsplit r₀' hr₀', hsplit r₁' hr₁']
    linear_combination hB + hY
  rw [htotal]
  refine href.trans ?_
  rw [one_mul]
  exact mul_le_mul hcard hexp (Real.exp_pos _).le (by positivity)

end CompactHistoryInput

theorem CompactHistoryInput.proof : CompactHistoryInput.Stmt := by
  intro n _ φ hφ cK csp η B _ hcsp hη hB L hL h8 t ht M M' p hM' _ s₀ _
  obtain ⟨Cb, hCb, hbond⟩ := bond_bound t n
  obtain ⟨Co, hCo, hblock⟩ := block_bound t n
  obtain ⟨Cr, hCr, hrefjets⟩ := reference_jets n hcsp hB.le M hM' p
  let C₀ : ℝ := Cr * Real.exp 2 + 4 * Cb * Real.exp 1 + Co
  have hC₀ : 0 ≤ C₀ := by positivity
  let C : ℝ := 2 * C₀ * Real.exp 2 + Cr + ((L : ℝ) + 1) ^ 2 + C₀
  have h2C : 0 ≤ 2 * C₀ * Real.exp 2 := by positivity
  have hL2 : 0 < ((L : ℝ) + 1) ^ 2 := by positivity
  have hCpos : 0 < C := by
    change 0 < 2 * C₀ * Real.exp 2 + Cr + ((L : ℝ) + 1) ^ 2 + C₀
    linarith
  refine ⟨C, ⌈p⌉₊, hCpos, ?_⟩
  intro g hg hgL _ d I hb hmean hdblock hobs hchart henergy hreg hK hmatch
  subst hgL
  have h8csp : 8 ≤ (g.L : ℝ) * csp :=
    h8.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (Nat.cast_nonneg _))
  have h8η : 8 ≤ (g.L : ℝ) * η :=
    h8.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (Nat.cast_nonneg _))
  have hmean0 (q : Config g.X n) (hq : q ∈ chart t.τ) (Y : g.Y) : g.mean φ q Y ≠ 0 := by
    rw [← norm_pos_iff]; exact (by norm_num : (0 : ℝ) < 1 / 2).trans (hmean q hq Y)
  have hmem (r : State g.X g.Y n) (hr : r ∈ d.chart) : r.1 ∈ chart t.τ := by
    rw [hchart] at hr; exact hr
  have hE (r : State g.X g.Y n) (hr : r.1 ∈ chart t.τ) :
      d.energy r = g.Aincoming φ t I.U r := henergy r (by rw [hchart]; exact hr)
  have hof : d.blockOf = Sum.elim g.index id := by
    funext z; rw [StepData.blockOf, hdblock, hobs]
  have hsplit (r : State g.X g.Y n) (hr : r ∈ d.chart) (m : ℕ) (J : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb n) : jointJet d.energy r J v =
        refPart I.U r J v + bondSum t r J v + blockSum φ t r J v :=
    jointJet_split φ t I.U d.energy hE hmean0 hreg.1 r (hmem r hr) J v
  have hb1 : (1 : ℝ) ≤ d.b ^ ⌈p⌉₊ := one_le_pow₀ hb
  have hb0 : (0 : ℝ) ≤ d.b := zero_le_one.trans hb
  have href (r : State g.X g.Y n) (hr : r ∈ d.chart) {m : ℕ} (J : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb n) (hJ : admissibleJet J) (hv : ∀ j, ‖v j‖ ≤ 1) :=
    refPart_bounds (b := d.b) (P := ⌈p⌉₊) hg h8csp hCr hb0 I.U
      (hrefjets g.fine t.τ d.b I.U I.K hb hreg hK) r (hmem r hr) J v hJ hv
  have hsize (r : State g.X g.Y n) (hr : r ∈ d.chart) {m : ℕ} (J : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb n) (hJ : admissibleJet J) (hv : ∀ j, ‖v j‖ ≤ 1) :
      |jointJet d.energy r J v| ≤
        C₀ * Real.exp (-(diameter (Sum.elim g.index id ∘ J) : ℝ)) := by
    have h9 : m ≤ 9 := by rcases hJ.2 with h | ⟨h, -⟩ <;> omega
    have hR := (href r hr J v hJ hv).1
    have hB := bondSum_bound hg t hCb hbond r J v hJ.1 h9 hv
    have hY := blockSum_bound hg hL hφ t hblock hCo r (hmean r.1 (hmem r hr)) J v hJ.1 h9 hv
    rw [hsplit r hr]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    refine (add_le_add (add_le_add hR hB) hY).trans_eq ?_
    simp only [C₀]; ring
  have hCC₀ : C₀ ≤ C := by
    change C₀ ≤ 2 * C₀ * Real.exp 2 + Cr + ((g.L : ℝ) + 1) ^ 2 + C₀
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro r hr m J v hJ hv
    rw [hof, neg_one_mul]
    refine (hsize r hr J v hJ hv).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact hCC₀.trans (le_mul_of_one_le_right hCpos.le hb1)
  · intro r hr r' hr' m J v hJ hv i l hag hball
    rw [neg_one_mul]
    by_cases hl : 3 ≤ l
    swap
    · have hsmall (s : State g.X g.Y n) (hs : s ∈ d.chart) : |jointJet d.energy s J v| ≤ C₀ :=
        (hsize s hs J v hJ hv).trans
          (mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.mpr (by simp)))
      have hexp : 1 ≤ Real.exp 2 * Real.exp (-(l : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (l : ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
        linarith
      have h2 : 2 * C₀ * Real.exp 2 ≤ C * d.b ^ ⌈p⌉₊ := by
        refine le_trans ?_ (le_mul_of_one_le_right hCpos.le hb1)
        change _ ≤ 2 * C₀ * Real.exp 2 + Cr + ((g.L : ℝ) + 1) ^ 2 + C₀
        linarith
      calc |jointJet d.energy r J v - jointJet d.energy r' J v| ≤ 2 * C₀ := by
            rw [two_mul]
            exact (abs_sub _ _).trans (add_le_add (hsmall r hr) (hsmall r' hr'))
        _ ≤ 2 * C₀ * (Real.exp 2 * Real.exp (-(l : ℝ))) :=
            le_mul_of_one_le_right (by positivity) hexp
        _ = 2 * C₀ * Real.exp 2 * Real.exp (-(l : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hnear (z : g.X ⊕ g.Y)
        (hz : Sum.elim g.index id z ∈ ball (Sum.elim g.index id (J i)) l) :
        joinState r z = joinState r' z := hball z (by rw [hof]; exact hz)
    have hB : bondSum t r J v = bondSum t r' J v :=
      bondSum_congr hg t J v i (show 1 ≤ l by omega) hnear
    have hY : blockSum φ t r J v = blockSum φ t r' J v := by
      refine blockSum_congr φ t (hmean0 _ (hmem r hr)) (hmean0 _ (hmem r' hr')) J v i ?_
      intro z hz
      obtain ⟨j, hj⟩ := hz
      exact hag z (by rw [hof]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [hsplit r hr, hsplit r' hr', hB, hY, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    refine ((href r hr J v hJ hv).2 r' (hmem r' hr') i l hl hnear).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.exp_pos _).le
    change Cr ≤ 2 * C₀ * Real.exp 2 + Cr + ((g.L : ℝ) + 1) ^ 2 + C₀
    linarith
  · intro A s hs r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h h' h0 h1
    have hs4 : 4 ≤ s := le_trans (Nat.le_add_right _ _) hs
    have hs0 : s₀ ≤ g.L * (s - 2) := by
      have hL0 : 0 < g.L := by omega
      have hceil := Nat.lt_div_mul_add (a := s₀ + g.L - 1) hL0
      set k := (s₀ + g.L - 1) / g.L with hk
      have h1 : s₀ ≤ g.L * k := by rw [mul_comm]; omega
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    rw [neg_one_mul]
    refine (increment_bound hg d hdblock hobs φ t I.U hchart henergy h8η hmatch A s hs4 hs0
      r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h h' h0 h1).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Real.exp_pos _).le
    refine le_trans ?_ (le_mul_of_one_le_right hCpos.le hb1)
    change _ ≤ 2 * C₀ * Real.exp 2 + Cr + ((g.L : ℝ) + 1) ^ 2 + C₀
    linarith

end SigmaModel
