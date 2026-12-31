module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Compare
public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Frames

/-!
# The three states at two coarse fields

`SpinLiftDifference` (P2:L2684–2691). The states of both fields and the state which has the second
spins in the ball of half the distance to the changed set and the first field elsewhere. The jets
at this state differ from those at the second state by the agreement clause, and from those at the
first state by the size of one more derivative along short arcs.
-/

@[expose] public section

open Set
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- The data of the two fields, with the bounds used in the far case. -/
structure Pair (g : Grid) (d : ℕ) where
  D : ConditionalData g d
  V₀ : Config g.Y (d+1)
  V₁ : Config g.Y (d+1)
  E₀ : Stiff.Frame d g.X
  E₁ : Stiff.Frame d g.X
  z : EuclidCoords g.X d
  F : Config g.X (d+1) × Config g.Y (d+1) → ℝ
  X : ℝ
  Y : ℝ
  rate : ℝ
  C : ℝ
  ρ : ℝ
  Cs : ℝ
  K : ℝ
  S : ℝ
  S' : ℝ
  legal : g.Legal
  τ_pos : 0 < D.tests.τ
  τ_le : D.tests.τ ≤ 1
  X_nonneg : 0 ≤ X
  Y_nonneg : 0 ≤ Y
  rate_nonneg : 0 ≤ rate
  ρ_nonneg : 0 ≤ ρ
  Cs_nonneg : 0 ≤ Cs
  control : FieldControl D.tests.τ F X Y rate
  base₀ : Base D V₀ E₀
  base₁ : Base D V₁ E₁
  unit₀ : ∀ x, ‖D.q V₀ E₀ z x‖ = 1
  unit₁ : ∀ x, ‖D.q V₁ E₁ z x‖ = 1
  chord₀ : ∀ (x : g.X) (μ : Fin 2),
    ‖D.q V₀ E₀ z x - D.q V₀ E₀ z (x + step g.fine g.fine μ)‖ < D.tests.τ / 2
  chord₁ : ∀ (x : g.X) (μ : Fin 2),
    ‖D.q V₁ E₁ z x - D.q V₁ E₁ z (x + step g.fine g.fine μ)‖ < D.tests.τ / 2
  chart₀ : V₀ ∈ chart (2 * D.tests.τ)
  chart₁ : V₁ ∈ chart (2 * D.tests.τ)
  frames : FrameBounds D V₀ E₀ V₁ E₁ C ρ
  spins : ∀ x, 0 < changedDist V₀ V₁ (g.index x) →
    ‖D.q V₁ E₁ z x - D.q V₀ E₀ z x‖ ≤
      2 * Cs * D.tests.τ * Real.exp (-ρ * changedDist V₀ V₁ (g.index x))
  K_one : 1 ≤ K
  fine : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ o : Option (Fin d), ∀ y : Amb d, ∀ k ≤ 8,
    ‖iteratedFDeriv ℝ k (fineFun D.trunc τ o) y‖ ≤ K * fineCost τ y ^ k
  sum_weight : ∀ Y : g.Y, ∑ Y', Real.exp (-(ρ/4) * siteDist Y Y') ≤ S
  sum_rate : ∀ Y : g.Y, ∑ Y', Real.exp (-rate * siteDist Y Y') ≤ S'

namespace Pair

variable (P : Pair g d)

theorem changed_le (Ys Y : g.Y) :
    changedDist P.V₀ P.V₁ Ys - siteDist Ys Y ≤ changedDist P.V₀ P.V₁ Y := by
  rcases isEmpty_or_nonempty {Z // P.V₀ Z ≠ P.V₁ Z} with h | h
  · have h0 (W : g.Y) : changedDist P.V₀ P.V₁ W = 0 := Real.iInf_of_isEmpty _
    rw [h0, h0]
    have : (0 : ℝ) ≤ siteDist Ys Y := Nat.cast_nonneg _
    linarith
  · refine le_ciInf fun Z => ?_
    have h1 : changedDist P.V₀ P.V₁ Ys ≤ siteDist Ys Z.1 :=
      ciInf_le (f := fun W : {Z // P.V₀ Z ≠ P.V₁ Z} => (siteDist Ys W.1 : ℝ)) ⟨0, by
        rintro _ ⟨W, rfl⟩
        exact Nat.cast_nonneg _⟩ Z
    have h2 : (siteDist Ys Z.1 : ℝ) ≤ siteDist Ys Y + siteDist Y Z.1 := by
      exact_mod_cast Bg.PathGeometry.dist_triangle Ys Y Z.1
    linarith

theorem agree_of_near (Ys Y : g.Y) (h : (siteDist Ys Y : ℝ) < changedDist P.V₀ P.V₁ Ys) :
    P.V₀ Y = P.V₁ Y := by
  by_contra hne
  have h1 : changedDist P.V₀ P.V₁ Ys ≤ siteDist Ys Y :=
    ciInf_le (f := fun Z : {Z // P.V₀ Z ≠ P.V₁ Z} => (siteDist Ys Z.1 : ℝ)) ⟨0, by
      rintro _ ⟨W, rfl⟩
      exact Nat.cast_nonneg _⟩ ⟨Y, hne⟩
  linarith

/-- The spins of one field as a configuration. -/
noncomputable def spins₀ : Config g.X (d+1) :=
  fun x => ⟨P.D.q P.V₀ P.E₀ P.z x, by simpa using P.unit₀ x⟩

/-- The spins of the other field. -/
noncomputable def spins₁ : Config g.X (d+1) :=
  fun x => ⟨P.D.q P.V₁ P.E₁ P.z x, by simpa using P.unit₁ x⟩

theorem chart4 {V : Config g.Y (d+1)} (h : V ∈ chart (2 * P.D.tests.τ)) :
    V ∈ chart (4 * P.D.tests.τ) := fun e =>
  lt_of_lt_of_le (h e) (by have := P.τ_pos; linarith)

theorem state₀ : (P.spins₀, P.V₀) ∈ stateDomain g d P.D.tests.τ :=
  ⟨fun e => lt_of_lt_of_le (P.chord₀ e.1 e.2) (by have := P.τ_pos; linarith),
    P.chart4 P.chart₀⟩

theorem state₁ : (P.spins₁, P.V₁) ∈ stateDomain g d P.D.tests.τ :=
  ⟨fun e => lt_of_lt_of_le (P.chord₁ e.1 e.2) (by have := P.τ_pos; linarith),
    P.chart4 P.chart₁⟩

theorem amb₀ : amb (P.spins₀, P.V₀) =
    innerMap P.D P.V₀ P.E₀ (fun Y => (P.V₀ Y : Amb (d+1)), P.z) := by
  funext a
  cases a with
  | inl x => exact (P.base₀.spinMap_eq x P.z).symm
  | inr Y => rfl

theorem amb₁ : amb (P.spins₁, P.V₁) =
    innerMap P.D P.V₁ P.E₁ (fun Y => (P.V₁ Y : Amb (d+1)), P.z) := by
  funext a
  cases a with
  | inl x => exact (P.base₁.spinMap_eq x P.z).symm
  | inr Y => rfl

/-- The second spins in the ball of half the distance, the first field elsewhere. -/
noncomputable def middle (Ys : g.Y) : Config g.X (d+1) × Config g.Y (d+1) :=
  (fun x => if (siteDist Ys (g.index x) : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 2
    then P.spins₁ x else P.spins₀ x, P.V₀)

/-- The change of the spins along the short arcs. -/
noncomputable def arc (Ys : g.Y) (x : g.X) : Amb (d+1) :=
  if (siteDist Ys (g.index x) : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 2
    then P.D.q P.V₁ P.E₁ P.z x - P.D.q P.V₀ P.E₀ P.z x else 0

/-- The size of the change of one spin in the ball. -/
noncomputable def arcSize (Ys : g.Y) : ℝ :=
  2 * P.Cs * P.D.tests.τ * Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2))

theorem arcSize_nonneg (Ys : g.Y) : 0 ≤ P.arcSize Ys :=
  mul_nonneg (mul_nonneg (mul_nonneg zero_le_two P.Cs_nonneg) P.τ_pos.le) (Real.exp_nonneg _)

theorem norm_arc (Ys : g.Y) (hr : 0 < changedDist P.V₀ P.V₁ Ys) (x : g.X) :
    ‖P.arc Ys x‖ ≤ P.arcSize Ys := by
  unfold arc
  split
  swap
  · rw [norm_zero]
    exact P.arcSize_nonneg Ys
  rename_i h
  have h1 := P.changed_le Ys (g.index x)
  have h2 : changedDist P.V₀ P.V₁ Ys / 2 ≤ changedDist P.V₀ P.V₁ (g.index x) := by linarith
  refine (P.spins x (by linarith)).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg zero_le_two P.Cs_nonneg) P.τ_pos.le))
  refine Real.exp_le_exp.mpr ?_
  exact mul_le_mul_of_nonpos_left h2 (by linarith [P.ρ_nonneg])

theorem amb_middle (Ys : g.Y) :
    amb (P.middle Ys) = amb (P.spins₀, P.V₀) +
      (∑ x, Pi.single (Sum.inl x) (P.arc Ys x) : g.X ⊕ g.Y → Amb (d+1)) := by
  funext a
  rw [Pi.add_apply, Finset.sum_apply]
  cases a with
  | inl y =>
    rw [Finset.sum_eq_single y]
    · rw [Pi.single_eq_same]
      by_cases h : (siteDist Ys (g.index y) : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 2
      · have h1 : (P.middle Ys).1 y = P.spins₁ y := ite_eq_left h
        have h2 : P.arc Ys y = P.D.q P.V₁ P.E₁ P.z y - P.D.q P.V₀ P.E₀ P.z y := ite_eq_left h
        change ((P.middle Ys).1 y : Amb (d+1)) = P.D.q P.V₀ P.E₀ P.z y + P.arc Ys y
        rw [h1, h2]
        change P.D.q P.V₁ P.E₁ P.z y = _
        abel
      · have h1 : (P.middle Ys).1 y = P.spins₀ y := ite_eq_right h
        have h2 : P.arc Ys y = 0 := ite_eq_right h
        change ((P.middle Ys).1 y : Amb (d+1)) = P.D.q P.V₀ P.E₀ P.z y + P.arc Ys y
        rw [h1, h2, add_zero]
        rfl
    · intro x _ hx
      exact Pi.single_eq_of_ne (fun h => hx (Sum.inl.inj h).symm) _
    · simp
  | inr W =>
    rw [Finset.sum_eq_zero, add_zero]
    · rfl
    · intro x _
      exact Pi.single_eq_of_ne (by simp) _

/-- The segment from the first state stays near the spheres and in the chart. -/
theorem segment (Ys : g.Y) (hr : 0 < changedDist P.V₀ P.V₁ Ys)
    (hsmall : 16 * P.Cs * Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2)) ≤ 1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : g.X ⊕ g.Y → Amb (d+1))
    (hw : w = amb (P.spins₀, P.V₀) +
      s • (∑ x, Pi.single (Sum.inl x) (P.arc Ys x) : g.X ⊕ g.Y → Amb (d+1))) :
    (∀ a, 1/2 ≤ ‖w a‖) ∧ ∃ r ∈ stateDomain g d P.D.tests.τ,
      ∀ a, amb r a = ‖w a‖⁻¹ • w a := by
  have hτ := P.τ_pos
  have hτ1 := P.τ_le
  have hε : P.arcSize Ys ≤ P.D.tests.τ / 8 := by
    have h := mul_le_mul_of_nonneg_left hsmall hτ.le
    unfold arcSize
    linarith
  have hfine (x : g.X) : w (.inl x) = P.D.q P.V₀ P.E₀ P.z x + s • P.arc Ys x := by
    rw [hw, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_single x]
    · rw [Pi.single_eq_same]
      rfl
    · intro y _ hy
      exact Pi.single_eq_of_ne (fun h => hy (Sum.inl.inj h).symm) _
    · simp
  have hcoarse (W : g.Y) : w (.inr W) = (P.V₀ W : Amb (d+1)) := by
    rw [hw, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_zero, smul_zero,
      add_zero]
    · rfl
    · intro y _
      exact Pi.single_eq_of_ne (by simp) _
  have hdev (x : g.X) : ‖w (.inl x) - P.D.q P.V₀ P.E₀ P.z x‖ ≤ P.arcSize Ys := by
    rw [hfine, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (P.norm_arc Ys hr x)
  have hsphere (W : g.Y) : ‖(P.V₀ W : Amb (d+1))‖ = 1 := by simp
  have hhalf (a : g.X ⊕ g.Y) : 1/2 ≤ ‖w a‖ := by
    cases a with
    | inl x =>
      have h1 := norm_le_norm_add_norm_sub (w (.inl x)) (P.D.q P.V₀ P.E₀ P.z x)
      have h2 := hdev x
      rw [P.unit₀] at h1
      linarith
    | inr W =>
      rw [hcoarse, hsphere]
      norm_num
  have hne (a : g.X ⊕ g.Y) : w a ≠ 0 := by
    intro h
    have h1 := hhalf a
    rw [h, norm_zero] at h1
    norm_num at h1
  have hnear (x : g.X) : ‖hat (w (.inl x)) - P.D.q P.V₀ P.E₀ P.z x‖ ≤ 2 * P.arcSize Ys :=
    (ConditionalTaylor.norm_hat_sub_unit (hne _) (P.unit₀ x)).trans
      (mul_le_mul_of_nonneg_left (hdev x) zero_le_two)
  have hchart : (fun x => unitSpin (w (.inl x)) (hne _)) ∈ chart P.D.tests.τ := by
    intro e
    change ‖hat (w (.inl e.1)) - hat (w (.inl (e.1 + step g.fine g.fine e.2)))‖ < P.D.tests.τ
    have h1 := hnear e.1
    have h2 := hnear (e.1 + step g.fine g.fine e.2)
    have h3 := P.chord₀ e.1 e.2
    rw [norm_sub_rev] at h2
    have h4 := norm_sub_le_norm_sub_add_norm_sub (hat (w (.inl e.1))) (P.D.q P.V₀ P.E₀ P.z e.1)
      (hat (w (.inl (e.1 + step g.fine g.fine e.2))))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (P.D.q P.V₀ P.E₀ P.z e.1)
      (P.D.q P.V₀ P.E₀ P.z (e.1 + step g.fine g.fine e.2))
      (hat (w (.inl (e.1 + step g.fine g.fine e.2))))
    linarith
  refine ⟨hhalf, (fun x => unitSpin (w (.inl x)) (hne _), P.V₀),
    ⟨hchart, P.chart4 P.chart₀⟩, fun a => ?_⟩
  cases a with
  | inl x => rfl
  | inr W =>
    rw [hcoarse, hsphere, inv_one, one_smul]
    rfl

theorem state_middle (Ys : g.Y) (hr : 0 < changedDist P.V₀ P.V₁ Ys)
    (hsmall : 16 * P.Cs * Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2)) ≤ 1) :
    P.middle Ys ∈ stateDomain g d P.D.tests.τ := by
  obtain ⟨_, r, hr', hrw⟩ := P.segment Ys hr hsmall 1 ⟨zero_le_one, le_rfl⟩ (amb (P.middle Ys))
    (by rw [one_smul]; exact P.amb_middle Ys)
  have h : joinState (P.middle Ys) = joinState r := by
    funext a
    have h2 : ‖amb (P.middle Ys) a‖ = 1 := by simp [amb]
    have h3 := hrw a
    rw [h2, inv_one, one_smul] at h3
    exact Subtype.ext h3.symm
  have h' : P.middle Ys = r :=
    Prod.ext (funext fun x => congrFun h (.inl x)) (funext fun Y => congrFun h (.inr Y))
  rw [h']
  exact hr'

/-- The jets at the second state and at the middle state. -/
theorem near_bound (Ys : g.Y) (hr : 0 < changedDist P.V₀ P.V₁ Ys)
    (hsmall : 16 * P.Cs * Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2)) ≤ 1)
    {κ : ℝ} (hκr : κ ≤ P.rate / 4) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (J : Fin k → g.X ⊕ g.Y) (t0 : Fin k) (a : Fin k → Amb (d+1)) (b : Fin k → ℝ)
    (ha : ∀ t, ‖a t‖ ≤ b t)
    (hcases : a t0 = 0 ∨
      (siteDist (blockLabel g (J t0)) Ys : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 4 ∨
      ‖a t0‖ ≤ Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) * b t0) :
    |outerJet P.F (amb (P.spins₁, P.V₁)) J a - outerJet P.F (amb (P.middle Ys)) J a| ≤
      (P.Y * Real.exp P.rate + 2 * P.X) * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) *
        ∏ t, b t := by
  have hX := P.X_nonneg
  have hY := P.Y_nonneg
  have hmid := P.state_middle Ys hr hsmall
  have hr0 : 0 ≤ changedDist P.V₀ P.V₁ Ys := hr.le
  have he0 := Real.exp_nonneg (-κ * changedDist P.V₀ P.V₁ Ys)
  have hb0 (t : Fin k) : 0 ≤ b t := (norm_nonneg _).trans (ha t)
  have hPb : 0 ≤ ∏ t, b t := Finset.prod_nonneg fun t _ => hb0 _
  have hPa : 0 ≤ ∏ t, ‖a t‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hPab : ∏ t, ‖a t‖ ≤ ∏ t, b t :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ha _
  have hR : 0 ≤ (P.Y * Real.exp P.rate + 2 * P.X) *
      Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) * ∏ t, b t :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hY (Real.exp_nonneg _))
      (mul_nonneg zero_le_two hX)) he0) hPb
  rcases hcases with h0 | hnear | hfar
  · rw [ContinuousMultilinearMap.map_coord_zero _ t0 h0,
      ContinuousMultilinearMap.map_coord_zero _ t0 h0, sub_self, abs_zero]
    exact hR
  · have hag : ∀ q : g.X ⊕ g.Y,
        siteDist (blockLabel g q) (blockLabel g (J t0)) ≤
          ⌊changedDist P.V₀ P.V₁ Ys / 4⌋₊ →
        joinState (P.spins₁, P.V₁) q = joinState (P.middle Ys) q := by
      intro q hq
      have h1 : (siteDist (blockLabel g q) (blockLabel g (J t0)) : ℝ) ≤
          changedDist P.V₀ P.V₁ Ys / 4 :=
        (Nat.cast_le.mpr hq).trans (Nat.floor_le (by linarith))
      have h2 : (siteDist (blockLabel g q) Ys : ℝ) ≤
          siteDist (blockLabel g q) (blockLabel g (J t0)) +
            siteDist (blockLabel g (J t0)) Ys := by
        exact_mod_cast Bg.PathGeometry.dist_triangle (blockLabel g q) (blockLabel g (J t0)) Ys
      have h3 : (siteDist Ys (blockLabel g q) : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 2 := by
        rw [Bg.PathGeometry.dist_comm]
        linarith
      cases q with
      | inl x =>
        change P.spins₁ x = (P.middle Ys).1 x
        exact (ite_eq_left (show (siteDist Ys (g.index x) : ℝ) ≤
          changedDist P.V₀ P.V₁ Ys / 2 from h3)).symm
      | inr W =>
        change P.V₁ W = P.V₀ W
        change (siteDist Ys W : ℝ) ≤ changedDist P.V₀ P.V₁ Ys / 2 at h3
        exact (P.agree_of_near Ys W (by linarith)).symm
    have h := outerJet_agree P.control P.state₁ hmid hk1 hk7 J t0 _ hag a
    have hexp : Real.exp (-P.rate * (⌊changedDist P.V₀ P.V₁ Ys / 4⌋₊ : ℝ)) ≤
        Real.exp P.rate * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := Nat.sub_one_lt_floor (changedDist P.V₀ P.V₁ Ys / 4)
      have h2 := mul_le_mul_of_nonneg_left h1.le P.rate_nonneg
      have h3 := mul_le_mul_of_nonneg_right hκr hr0
      linarith
    refine h.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp hY) hPab hPa
      (mul_nonneg hY (mul_nonneg (Real.exp_nonneg _) he0))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hPb
    have : 0 ≤ 2 * P.X * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) :=
      mul_nonneg (mul_nonneg zero_le_two hX) he0
    linarith
  · have hprod : ∏ t, ‖a t‖ ≤ Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) * ∏ t, b t := by
      have h : ∏ t, ‖a t‖ ≤ ∏ t, (if t = t0 then
          Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) else 1) * b t := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
        split
        · rename_i ht
          subst ht
          exact hfar
        · rw [one_mul]
          exact ha _
      rwa [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ t0
        fun _ => Real.exp (-κ * changedDist P.V₀ P.V₁ Ys),
        ite_eq_left (Finset.mem_univ t0)] at h
    have hsize (st : Config g.X (d+1) × Config g.Y (d+1))
        (hst : st ∈ stateDomain g d P.D.tests.τ) :
        |outerJet P.F (amb st) J a| ≤ P.X * ∏ t, ‖a t‖ := by
      refine (outerJet_size P.control hst hk1 (by omega) J a).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hX ?_) hPa
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.rate_nonneg) (Nat.cast_nonneg _)
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (hsize _ P.state₁) (hsize _ hmid)).trans ?_
    have h := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two hX)
    have : 0 ≤ P.Y * Real.exp P.rate * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) * ∏ t, b t :=
      mul_nonneg (mul_nonneg (mul_nonneg hY (Real.exp_nonneg _)) he0) hPb
    linarith

/-- The jets at the middle state and at the first state. -/
theorem arc_bound (Ys : g.Y) (hr : 0 < changedDist P.V₀ P.V₁ Ys)
    (hsmall : 16 * P.Cs * Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2)) ≤ 1)
    {κ : ℝ} (hκρ : κ ≤ P.ρ / 2) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (J : Fin k → g.X ⊕ g.Y) (w : Fin k → Amb (d+1)) :
    |outerJet P.F (amb (P.middle Ys)) J w - outerJet P.F (amb (P.spins₀, P.V₀)) J w| ≤
      P.X * 256 * ((g.L + 1 : ℝ)^2 * P.S') *
        (2 * P.Cs * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys)) * ∏ t, ‖w t‖ := by
  have hX := P.X_nonneg
  have hCs := P.Cs_nonneg
  have : NeZero g.coarse := g.coarse_pos
  have hS'0 : 0 ≤ P.S' := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (P.sum_rate 0)
  have hS₁0 : 0 ≤ (g.L + 1 : ℝ)^2 * P.S' := mul_nonneg (sq_nonneg _) hS'0
  have h := outerJet_segment P.control hX P.rate_nonneg (P.spins₀, P.V₀) (P.middle Ys)
    (P.arc Ys) (P.norm_arc Ys hr) _ rfl (P.amb_middle Ys)
    (fun s hs => P.segment Ys hr hsmall s hs _ rfl) hk1 hk7 J ⟨0, hk1⟩ w
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hsum : ∑ x : g.X, Real.exp (-P.rate * siteDist (blockLabel g (J ⟨0, hk1⟩)) (g.index x)) ≤
      (g.L + 1 : ℝ)^2 * P.S' := by
    refine (ConditionalTaylor.sum_block_le g P.legal
      (fun W => Real.exp (-P.rate * siteDist (blockLabel g (J ⟨0, hk1⟩)) W))
      fun _ => Real.exp_nonneg _).trans ?_
    exact mul_le_mul_of_nonneg_left (P.sum_rate _) (sq_nonneg _)
  have hstep : P.arcSize Ys ≤ 2 * P.Cs * Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) := by
    have h1 : Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ Ys / 2)) ≤
        Real.exp (-κ * changedDist P.V₀ P.V₁ Ys) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hκρ hr.le
      linarith
    exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg zero_le_two hCs) P.τ_le) h1
      (Real.exp_nonneg _) (mul_nonneg zero_le_two hCs)
  have hpow : (2 : ℝ)^(k+1) ≤ 256 := by
    refine (pow_le_pow_right₀ one_le_two (show k + 1 ≤ 8 by omega)).trans_eq ?_
    norm_num
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hX) hsum
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (mul_nonneg hX (by norm_num))) hstep
    (P.arcSize_nonneg Ys) (mul_nonneg (mul_nonneg hX (by norm_num)) hS₁0)

end Pair

end SigmaModel.SpinLiftDifference
