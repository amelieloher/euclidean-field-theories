module

public import SigmaModel.Proofs.Hist.BirthScore.Score

/-!
# Pointwise bounds for the score of one birth

The logarithmic derivative of the local factor, and the change of the derivative
of the exponent when a history is added (P2:L2110–2124).
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ} {r : State X Y n} {E : Set d.Word}

/-- The number of moves of the block `x` in the inverse of a collection. -/
@[expose] def hits (x : Site R R) (γ : d.Collection) : ℕ :=
  ((memberList γ).flatMap fun g => g.attempts.reverse).countP (moves x)

/-- The derivative of the exponent along tracked curves. -/
theorem DE_eq (hF : Facts d C P c₀ cPath r) {γ : d.Collection}
    (hu : Collection.undo γ r ∈ d.chart) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) :
    ∃ W₀ W, Tracked d (d.blockOf z) 1 (curve r z v) W₀ ∧
      Tracked d (d.blockOf z) ((C ^ 2) ^ hits (d.blockOf z) γ)
        (fun t => Collection.undo γ (curve r z v t)) W ∧
      DE d r z v γ = -d.b * (dA d (Collection.undo γ r) W - dA d r W₀) := by
  obtain ⟨W₀, h₀⟩ := tracked_curve (d := d) r z v hv
  obtain ⟨W, h₁⟩ := h₀.list hF.rules hF.smooth
    ((memberList γ).flatMap fun g => g.attempts.reverse) zero_le_one
  rw [one_mul] at h₁
  have h₂ : Tracked d (d.blockOf z) ((C ^ 2) ^ hits (d.blockOf z) γ)
      (fun t => Collection.undo γ (curve r z v t)) W := by
    simp only [undoAll_eq]
    exact h₁
  refine ⟨W₀, W, h₀, h₂, ?_⟩
  have he0 : Collection.undo γ (curve r z v 0) = Collection.undo γ r := by
    rw [curve_zero]
  have hA := hasDerivAt_energy hF.rules h₂ (by rw [he0]; exact hu)
  have hB := hasDerivAt_energy hF.rules h₀ (by rw [curve_zero]; exact hF.chart)
  rw [he0] at hA
  rw [curve_zero] at hB
  exact (hasDerivAt_jet (hF.diffExponent hu) z v).unique ((hA.sub hB).const_mul (-d.b))

/-- A bound for the derivative of the exponent at a fixed volume. -/
theorem abs_DE_le (hF : Facts d C P c₀ cPath r) {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ}
    (hi : Incoming d C P α sStar) {γ : d.Collection}
    (hu : Collection.undo γ r ∈ d.chart) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) :
    |DE d r z v γ| ≤
      d.b * (C * (C * d.b ^ P * (C ^ 2) ^ hits (d.blockOf z) γ) + C * (C * d.b ^ P * 1)) := by
  obtain ⟨W₀, W, h₀, h₁, he⟩ := DE_eq hF hu z hv
  have hC : 0 ≤ C := zero_le_one.trans hF.rules.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hF.rules.positive.2.1
  rw [he, abs_mul, abs_neg, abs_of_nonneg hb]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) hb
  · exact abs_dA_le hF.rules hα hi (pow_nonneg (sq_nonneg C) _) h₁ hu
  · exact abs_dA_le hF.rules hα hi zero_le_one h₀ hF.chart

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- A nonempty set realizes its distance from a point. -/
theorem exists_mem_setDistance (x : Site R R) {A : Finset (Site R R)} (hA : A.Nonempty) :
    ∃ y ∈ A, siteDist x y = setDistance {x} A := by
  have hne : (({x} : Finset (Site R R)) ×ˢ A).Nonempty :=
    (Finset.singleton_nonempty x).product hA
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' hne fun p => siteDist p.1 p.2
  rw [Finset.mem_product, Finset.mem_singleton] at hp
  refine ⟨p.2, hp.2, ?_⟩
  rw [setDistance, dite_eq_left hne, he, hp.1]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem setDistance_le_of_mem (x : Site R R) {A : Finset (Site R R)} {y : Site R R}
    (hy : y ∈ A) : setDistance {x} A ≤ siteDist x y := by
  have hne : (({x} : Finset (Site R R)) ×ˢ A).Nonempty :=
    (Finset.singleton_nonempty x).product ⟨y, hy⟩
  rw [setDistance, dite_eq_left hne]
  exact Finset.inf'_le (fun p : Site R R × Site R R => siteDist p.1 p.2)
    (Finset.mk_mem_product (Finset.mem_singleton_self x) hy)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem siteDist_eq_zero' {x y : Site R R} (h : siteDist x y = 0) : x = y := by
  unfold siteDist at h
  rw [Nat.add_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero,
    ZMod.valMinAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact Prod.ext h.1 h.2

/-- Adding a history changes the derivative of the exponent by a term which
decays with the distance to the history (P2:L2116–2119). -/
theorem abs_DE_sub_le (hF : Facts d C P c₀ cPath r) {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ}
    (hi : Incoming d C P α sStar) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) (hne : g.sites.Nonempty) (z : X ⊕ Y) {v : Amb n}
    (hv : ‖v‖ ≤ 1) :
    |DE d r z v (Collection.insert γ g) - DE d r z v γ| ≤
      d.b * (2 * C ^ 2 * d.b ^ P * Real.exp α * (C ^ 2) ^ g.1.count *
        (C ^ 2) ^ hits (d.blockOf z) γ *
        Real.exp (-(α / 2) * setDistance {d.blockOf z} g.sites)) := by
  have hγ := hg.1
  have hh := hg.2.1
  have hc := hg.2.2.2.2
  set x := d.blockOf z with hx
  have hC1 : 1 ≤ C := hF.rules.positive.1
  have hC : 0 ≤ C := zero_le_one.trans hC1
  have hb : 0 ≤ d.b := zero_le_one.trans hF.rules.positive.2.1
  have hu := hF.undo_mem hγ
  have hu' := hF.undo_mem (active_insert hg)
  obtain ⟨W₀, W, h₀, h₁, he⟩ := DE_eq hF hu z hv
  rw [← hx] at h₀ h₁
  set K : ℝ := (C ^ 2) ^ hits x γ with hK
  have hK0 : 0 ≤ K := pow_nonneg (sq_nonneg C) _
  have hcomm : ∀ q, Collection.undo (Collection.insert γ g) q =
      inv g.attempts.reverse (Collection.undo γ q) := fun q =>
    (undo_insert hF.rules hγ.2.1 hh hc q).trans (undo_eq _ _)
  have he0 : Collection.undo (Collection.insert γ g) (curve r z v 0) =
      Collection.undo (Collection.insert γ g) r := by
    rw [curve_zero]
  -- the two derivatives differ only through the energy after the new history
  have hDE : ∀ {K' : ℝ} {W' : X ⊕ Y → Amb n},
      Tracked d x K' (fun t => Collection.undo (Collection.insert γ g) (curve r z v t)) W' →
      DE d r z v (Collection.insert γ g) - DE d r z v γ =
        -d.b * (dA d (Collection.undo (Collection.insert γ g) r) W' -
          dA d (Collection.undo γ r) W) := by
    intro K' W' h'
    have hA := hasDerivAt_energy hF.rules h' (by rw [he0]; exact hu')
    have hB := hasDerivAt_energy hF.rules h₀ (by rw [curve_zero]; exact hF.chart)
    rw [he0] at hA
    rw [curve_zero] at hB
    have h2 : DE d r z v (Collection.insert γ g) =
        -d.b * (dA d (Collection.undo (Collection.insert γ g) r) W' - dA d r W₀) :=
      (hasDerivAt_jet (hF.diffExponent hu') z v).unique ((hA.sub hB).const_mul (-d.b))
    rw [h2, he]
    ring
  set D := setDistance {x} g.sites with hD
  set M : ℝ := 2 * C ^ 2 * d.b ^ P * Real.exp α * (C ^ 2) ^ g.1.count * K *
    Real.exp (-(α / 2) * D) with hM
  have hone : (1 : ℝ) ≤ (C ^ 2) ^ g.1.count := one_le_pow₀ (one_le_pow₀ hC1)
  have hbase : 0 ≤ C ^ 2 * d.b ^ P * K :=
    mul_nonneg (mul_nonneg (sq_nonneg C) (pow_nonneg hb _)) hK0
  suffices h : ∀ (K' : ℝ) (W' : X ⊕ Y → Amb n),
      Tracked d x K' (fun t => Collection.undo (Collection.insert γ g) (curve r z v t)) W' →
      |dA d (Collection.undo (Collection.insert γ g) r) W' - dA d (Collection.undo γ r) W| ≤ M →
      |DE d r z v (Collection.insert γ g) - DE d r z v γ| ≤ d.b * M by
    by_cases hxs : x ∈ g.sites
    · have hD0 : D = 0 := by
        have h1 := setDistance_le_of_mem x hxs
        have h2 : siteDist x x = 0 := by simp [siteDist]
        omega
      obtain ⟨W₁, h₂⟩ := h₁.list hF.rules hF.smooth g.attempts.reverse hK0
      have h₂' : Tracked d x (K * (C ^ 2) ^ g.attempts.reverse.countP (moves x))
          (fun t => Collection.undo (Collection.insert γ g) (curve r z v t)) W₁ := by
        simp only [hcomm]
        exact h₂
      have hK1 : K * (C ^ 2) ^ g.attempts.reverse.countP (moves x) ≤
          (C ^ 2) ^ g.1.count * K := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_pow₀ hC1) (countP_le hh.1 x)) hK0
      refine h _ _ h₂' ?_
      have hA := abs_dA_le hF.rules hα hi (mul_nonneg hK0 (pow_nonneg (sq_nonneg C) _)) h₂' hu'
      have hB := abs_dA_le hF.rules hα hi hK0 h₁ hu
      have hCb : 0 ≤ C ^ 2 * d.b ^ P := mul_nonneg (sq_nonneg C) (pow_nonneg hb _)
      calc _ ≤ _ := (abs_sub _ _).trans (add_le_add hA hB)
        _ = C ^ 2 * d.b ^ P * (K * (C ^ 2) ^ g.attempts.reverse.countP (moves x)) +
              C ^ 2 * d.b ^ P * K := by ring
        _ ≤ C ^ 2 * d.b ^ P * ((C ^ 2) ^ g.1.count * K) +
              C ^ 2 * d.b ^ P * ((C ^ 2) ^ g.1.count * K) :=
          add_le_add (mul_le_mul_of_nonneg_left hK1 hCb)
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hK0 hone) hCb)
        _ = 2 * C ^ 2 * d.b ^ P * (C ^ 2) ^ g.1.count * K * 1 := by ring
        _ ≤ 2 * C ^ 2 * d.b ^ P * (C ^ 2) ^ g.1.count * K * Real.exp α :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hα) (by positivity)
        _ = M := by
          rw [hM, hD0, Nat.cast_zero, mul_zero, Real.exp_zero]
          ring
    · have hstill := still_of_not_mem hF.rules hh.1 hxs
      have h₂ := h₁.list_still hF.rules _ hstill
      have h₂' : Tracked d x K
          (fun t => Collection.undo (Collection.insert γ g) (curve r z v t)) W := by
        simp only [hcomm]
        exact h₂
      refine h _ _ h₂' ?_
      have hD1 : 1 ≤ D := by
        obtain ⟨y, hy, hyd⟩ := exists_mem_setDistance x hne
        by_contra h0
        exact hxs (siteDist_eq_zero' (x := x) (y := y) (by omega) ▸ hy)
      have hagree : ∀ w, d.blockOf w ∉ g.sites →
          joinState (Collection.undo γ r) w =
            joinState (Collection.undo (Collection.insert γ g) r) w := by
        intro w hw
        rw [hcomm]
        exact (inv_off hF.rules _ _ w (still_of_not_mem hF.rules hh.1 hw)).symm
      have hball : ∀ y ∈ ball x ((D - 1) / 2), y ∉ g.sites := by
        intro y hy hys
        have h1 := siteDist_le_of_mem_ball' hy
        have h2 := setDistance_le_of_mem x hys
        omega
      refine (abs_dA_sub_le hF.rules hi hK0 h₁ hu hu' g.sites hagree hxs _ hball).trans ?_
      have hexp : Real.exp (-α * ((D - 1) / 2 : ℕ)) ≤
          Real.exp α * Real.exp (-(α / 2) * D) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : D ≤ 2 * ((D - 1) / 2) + 2 := by omega
        have h2 : (D : ℝ) ≤ 2 * (((D - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        nlinarith
      calc C * (C * d.b ^ P * Real.exp (-α * ((D - 1) / 2 : ℕ)) * K)
          = C ^ 2 * d.b ^ P * K * Real.exp (-α * ((D - 1) / 2 : ℕ)) := by ring
        _ ≤ C ^ 2 * d.b ^ P * K * (Real.exp α * Real.exp (-(α / 2) * D)) :=
          mul_le_mul_of_nonneg_left hexp hbase
        _ ≤ M := by
          have h0 : 0 ≤ C ^ 2 * d.b ^ P * K * (Real.exp α * Real.exp (-(α / 2) * D)) :=
            mul_nonneg hbase (by positivity)
          have h1 : (1 : ℝ) ≤ 2 * (C ^ 2) ^ g.1.count := by linarith
          refine (le_mul_of_one_le_left h0 h1).trans (le_of_eq ?_)
          rw [hM]
          ring
  intro K' W' h' hb'
  rw [hDE h', abs_mul, abs_neg, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left hb' hb

end SigmaModel.HistoryBirthScore
