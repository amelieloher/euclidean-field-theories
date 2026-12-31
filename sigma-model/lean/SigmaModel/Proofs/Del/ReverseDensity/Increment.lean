module

public import SigmaModel.Proofs.Del.ReverseDensity.Analysis
public import SigmaModel.Defs.Compact.Moves
import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.LocalCentres.Pullback
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# The increment of the incoming energy for u.del.reverseDensity (P2:L3790–3796)
The increment of the incoming energy and of the noise energy under the rotation
hardly depends on the field: the far exterior through the increment bound
(e.clk.inc), the neighbourhood through first derivatives.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.DelReverseDensity

/-- Sitewise action of a family of orthogonal maps. -/
@[expose] def rotField {X : Type*} (O : X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Config X 3) :
    Config X 3 := fun x => rotSpin (O x) (q x)

theorem norm_rotField_sub {X : Type*} (O : X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q q' : Config X 3)
    (x : X) : ‖(rotField O q x : Amb 3) - rotField O q' x‖ = ‖(q x : Amb 3) - q' x‖ := by
  change ‖O x (q x : Amb 3) - O x (q' x : Amb 3)‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem identity_match {R s : ℕ} [NeZero R] (A : Finset (Site R R)) :
    ∃ m : Match A A s, m.sameGrid = true ∧
      ∀ {n : ℕ} (q q' : Config (Site R R) n),
        (∀ x ∈ Compact.neighbourhood A s, q x = q' x) → m.agree q q' := by
  refine ⟨{ equiv := Equiv.refl _, changed := fun _ => Iff.rfl, adjacency := fun _ _ => Iff.rfl,
            sign := fun _ => 1, shift := fun _ => 0, sign_ok := fun _ => Or.inl rfl,
            sameGrid := true, same_side := fun _ => rfl, cross := fun h => by simp at h,
            coordinate := ?_, margin := ?_, target_margin := ?_ }, rfl, ?_⟩
  · intro x
    simp
  · intro x _ j h
    simp at h
  · intro y _ j _ h
    simp at h
  · intro n q q' h x
    exact h x x.2

theorem energy_increment_match {R n s s₀ : ℕ} [NeZero R] {τ agr : ℝ}
    {U : Config (Site R R) n → ℝ} (hinc : IncrementMatch true τ 1 agr s₀ U U) (hs : s₀ ≤ s)
    (A : Finset (Site R R)) (q₀ q₁ v₀ v₁ : Config (Site R R) n)
    (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ) (h₂ : v₀ ∈ chart τ) (h₃ : v₁ ∈ chart τ)
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A, v₀ x = v₁ x)
    (ha : ∀ x ∈ Compact.neighbourhood A s, q₀ x = v₀ x)
    (hb : ∀ x ∈ Compact.neighbourhood A s, q₁ x = v₁ x) :
    |(U q₁ - U q₀) - (U v₁ - U v₀)| ≤ A.card * Real.exp (-agr * s) := by
  obtain ⟨m, hm, hag⟩ := identity_match (s := s) A
  have h := hinc A A s hs m hm q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ hq hv (hag _ _ ha) (hag _ _ hb)
  rwa [one_mul] at h

/-- A regular energy with bounded first jets and a quadratic part of bounded rows
is Lipschitz along short arcs. -/
theorem energy_lipschitz {R : ℕ} [NeZero R] {τ S M v : ℝ} (hτ : τ < 1)
    {U : Config (Site R R) 3 → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hK : K.transpose = K) (hS : ∀ x, ∑ y, |K x y| ≤ S) (hM : 0 ≤ M)
    (hjet : ∀ q ∈ chart τ, ∀ x (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (remainder K U) q ![x] ![w]| ≤ M)
    (hv0 : 0 ≤ v) (hv : v ≤ τ / 100)
    (r r' : Config (Site R R) 3) (hr' : r' ∈ chart (τ / 4))
    (hclose : ∀ x, ‖(r x : Amb 3) - r' x‖ ≤ 2 * v) :
    r ∈ chart τ ∧ |U r - U r'| ≤ (S + 2 * M) * ∑ x, ‖(r x : Amb 3) - r' x‖ := by
  have hτ0 : 0 ≤ τ := by linarith
  have hchord : ∀ e, chord r e ≤ τ / 4 + 4 * v := by
    intro e
    have h1 := (hr' e).le
    have h2 := hclose e.1
    have h3 := hclose e.tip
    rw [norm_sub_rev] at h3
    unfold chord at h1 ⊢
    have h4 := norm_sub_le_norm_sub_add_norm_sub (r e.1 : Amb 3) (r' e.1) (r e.tip)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (r' e.1 : Amb 3) (r' e.tip) (r e.tip)
    linarith
  have hr : r ∈ chart τ := by
    intro e
    have h1 := hchord e
    have h2 : 0 ≤ chord r' e := norm_nonneg _
    have h3 := hr' e
    linarith
  refine ⟨hr, ?_⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (remainder K U))
      (ambientChart (chart τ)) := by
    rw [CompactQuartic.remainder_extension]
    exact hU.sub (CompactQuartic.quadratic_smooth K)
  have hrem := abs_sub_le_of_jet (remainder K U) (chart τ)
    (CompactLocalCentres.isOpen_chart τ) hsm r r'
    (fun x => (hclose x).trans (by linarith)) (by
      intro t ht u hu e
      have hux : ∀ x, ‖(u x : Amb 3) - r x‖ ≤ 4 * v := by
        intro x
        have h1 : ‖((1 - t) • (r x : Amb 3) + t • (r' x : Amb 3)) - r x‖ ≤ 2 * v := by
          have h2 : ((1 - t) • (r x : Amb 3) + t • (r' x : Amb 3)) - r x =
              t • ((r' x : Amb 3) - r x) := by module
          rw [h2, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hclose x)
        have h3 := norm_hat_sub_unit_le (norm_eq_of_mem_sphere (r x))
          (h1.trans (by linarith))
        rw [← hu] at h3
        linarith
      have h1 := hchord e
      have h2 := hux e.1
      have h3 := hux e.tip
      rw [norm_sub_rev] at h3
      unfold chord at h1 ⊢
      have h4 := norm_sub_le_norm_sub_add_norm_sub (u e.1 : Amb 3) (r e.1) (u e.tip)
      have h5 := norm_sub_le_norm_sub_add_norm_sub (r e.1 : Amb 3) (r e.tip) (u e.tip)
      have h6 : 0 ≤ chord r' e := norm_nonneg _
      have h7 := hr' e
      linarith) M hM hjet
  have hquad := abs_spinQuadratic_sub_le K hK S hS r r'
  have he : U r - U r' = (remainder K U r - remainder K U r') +
      (spinQuadratic K r - spinQuadratic K r') := by
    unfold remainder; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  linarith

variable {g : Grid}

/-- The noise chord term depends only on the block of the spins. -/
theorem norm_mean_sub_le (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (q q' : Config g.X 3) (Y : g.Y) {η : ℝ}
    (h : ∀ x, g.index x = Y → ‖(q x : Amb 3) - q' x‖ ≤ η) :
    ‖g.mean φ q Y - g.mean φ q' Y‖ ≤ η := by
  unfold Grid.mean
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖g.Q φ Y x • (q x : Amb 3) - g.Q φ Y x • (q' x : Amb 3)‖ ≤
      g.Q φ Y x * η := by
    intro x
    have hQ := CompactGridFacts.Q_nonneg hφ g Y x
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hQ]
    by_cases hx : g.index x = Y
    · exact mul_le_mul_of_nonneg_left (h x hx) hQ
    · have h0 : g.Q φ Y x = 0 := by
        unfold Grid.Q Grid.raw
        rw [ite_eq_right hx, zero_div]
      rw [h0, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [← Finset.sum_mul, CompactGridFacts.Q_sum hφ hg hL, one_mul]

theorem noise_term_eq {φ : ℝ → ℝ} (q : Config g.X 3) (V : Config g.Y 3) (Y : g.Y)
    (h : g.mean φ q Y ≠ 0) :
    g.noiseChord φ q V Y ^ 2 / 2 = 1 - inner ℝ (V Y : Amb 3) (hat (g.mean φ q Y)) := by
  have h1 : ‖hat (g.mean φ q Y)‖ = 1 := by
    unfold hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  unfold Grid.noiseChord
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere (V Y), h1]
  ring

/-- The noise energy increment changes by at most `16 v` for each rotated block. -/
theorem noise_increment_le (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ} (hφ : IsBump φ)
    {τ v : ℝ} (hmean : ∀ q : Config g.X 3, q ∈ chart τ → ∀ Y, 1 / 2 < ‖g.mean φ q Y‖)
    (P₀ : Finset g.Y) (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (hO : ∀ x, g.index x ∉ P₀ → ∀ s, rotSpin (O x) s = s)
    (V V' : Config g.Y 3) (hVV : ∀ Y ∉ P₀, V Y = V' Y)
    (q q' : Config g.X 3) (hq : q ∈ chart τ) (hq' : q' ∈ chart τ)
    (hTq : rotField O q ∈ chart τ) (hTq' : rotField O q' ∈ chart τ)
    (hclose : ∀ x, g.index x ∈ P₀ → ‖(q x : Amb 3) - q' x‖ ≤ 2 * v) :
    |(g.Wzero φ (rotField O q) V' - g.Wzero φ q V) -
        (g.Wzero φ (rotField O q') V' - g.Wzero φ q' V)| ≤ 16 * P₀.card * v := by
  have hne : ∀ r : Config g.X 3, r ∈ chart τ → ∀ Y, g.mean φ r Y ≠ 0 := by
    intro r hr Y h
    have := hmean r hr Y
    rw [h, norm_zero] at this
    linarith
  have hfix : ∀ r : Config g.X 3, ∀ Y ∉ P₀,
      g.noiseChord φ (rotField O r) V' Y = g.noiseChord φ r V Y := by
    intro r Y hY
    have hm : g.mean φ (rotField O r) Y = g.mean φ r Y := by
      unfold Grid.mean
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : g.index x = Y
      · have h := hO x (hx ▸ hY) (r x)
        change g.Q φ Y x • (rotSpin (O x) (r x) : Amb 3) = _
        rw [h]
      · have h0 : g.Q φ Y x = 0 := by
          unfold Grid.Q Grid.raw
          rw [ite_eq_right hx, zero_div]
        rw [h0, zero_smul, zero_smul]
    unfold Grid.noiseChord
    rw [hm, hVV Y hY]
  set t : Config g.X 3 → g.Y → ℝ := fun r Y =>
    g.noiseChord φ (rotField O r) V' Y ^ 2 / 2 - g.noiseChord φ r V Y ^ 2 / 2 with ht
  have hsum : ∀ r : Config g.X 3,
      g.Wzero φ (rotField O r) V' - g.Wzero φ r V = ∑ Y ∈ P₀, t r Y := by
    intro r
    unfold Grid.Wzero
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ P₀) fun Y _ hY => ?_).symm
    rw [hfix r Y hY, sub_self]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ Y ∈ P₀, |t q Y - t q' Y| ≤ 16 * v := by
    intro Y hY
    have h1 : ‖g.mean φ q Y - g.mean φ q' Y‖ ≤ 2 * v :=
      norm_mean_sub_le hg hL hφ q q' Y fun x hx => hclose x (hx ▸ hY)
    have h2 : ‖g.mean φ (rotField O q) Y - g.mean φ (rotField O q') Y‖ ≤ 2 * v :=
      norm_mean_sub_le hg hL hφ _ _ Y fun x hx => by
        rw [norm_rotField_sub]; exact hclose x (hx ▸ hY)
    have h3 := norm_hat_sub_le (hmean q hq Y).le (hmean q' hq' Y).le
    have h4 := norm_hat_sub_le (hmean _ hTq Y).le (hmean _ hTq' Y).le
    simp only [ht]
    rw [noise_term_eq _ V' Y (hne _ hTq Y), noise_term_eq _ V Y (hne _ hq Y),
      noise_term_eq _ V' Y (hne _ hTq' Y), noise_term_eq _ V Y (hne _ hq' Y)]
    have h5 : ∀ (u : Sph 3) (a b : Amb 3),
        |inner ℝ (u : Amb 3) a - inner ℝ (u : Amb 3) b| ≤ ‖a - b‖ := by
      intro u a b
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_of_mem_sphere u, one_mul]
    have h6 := h5 (V Y) (hat (g.mean φ q Y)) (hat (g.mean φ q' Y))
    have h7 := h5 (V' Y) (hat (g.mean φ (rotField O q) Y)) (hat (g.mean φ (rotField O q') Y))
    rw [abs_le] at h6 h7 ⊢
    constructor <;> linarith
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The data of the oscillation estimate of the transport increment. -/
structure IncrementData (g : Grid) where
  φ : ℝ → ℝ
  U : Config g.X 3 → ℝ
  K : Matrix g.X g.X ℝ
  τ : ℝ
  agr : ℝ
  S : ℝ
  M : ℝ
  s₀ : ℕ
  legal : g.Legal
  L : 10 ≤ g.L
  bump : IsBump φ
  τ_lt : τ < 1
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ))
  sym : K.transpose = K
  rows : ∀ x, ∑ y, |K x y| ≤ S
  M_nonneg : 0 ≤ M
  jets : ∀ q ∈ chart τ, ∀ x (w : Amb 3), ‖w‖ ≤ 1 → |jet (remainder K U) q ![x] ![w]| ≤ M
  inc : IncrementMatch true τ 1 agr s₀ U U
  mean : ∀ q : Config g.X 3, q ∈ chart τ → ∀ Y, 1 / 2 < ‖g.mean φ q Y‖

/-- The fine sites of a set of blocks. -/
@[expose] def fineSites (P : Finset g.Y) : Finset g.X := Finset.univ.filter fun x => g.index x ∈ P

/-- Two fields close near the rotated blocks give nearly equal increments. -/
theorem increment_osc (I : IncrementData g) {w : ℕ} (hw : I.s₀ ≤ w) {v : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ I.τ / 100)
    (P₀ : Finset g.Y) (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (hO : ∀ x, g.index x ∉ P₀ → ∀ s, rotSpin (O x) s = s)
    (V V' : Config g.Y 3) (hVV : ∀ Y ∉ P₀, V Y = V' Y)
    (q q' X X' : Config g.X 3)
    (hq : q ∈ chart (I.τ / 4)) (hq' : q' ∈ chart (I.τ / 4))
    (hTq : rotField O q ∈ chart (I.τ / 4)) (hTq' : rotField O q' ∈ chart (I.τ / 4))
    (hX : X ∈ chart I.τ) (hX' : X' ∈ chart I.τ)
    (hTX : rotField O X ∈ chart I.τ) (hTX' : rotField O X' ∈ chart I.τ)
    (hXq : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w, X x = q x)
    (hXq' : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w, X' x = q' x)
    (hclose : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w,
      ‖(q x : Amb 3) - q' x‖ ≤ 2 * v) :
    |(I.U (rotField O X) - I.U X +
          g.Wzero I.φ (rotField O q) V' - g.Wzero I.φ q V) -
        (I.U (rotField O X') - I.U X' +
          g.Wzero I.φ (rotField O q') V' - g.Wzero I.φ q' V)| ≤
      3 * (fineSites P₀).card * Real.exp (-I.agr * w) +
        4 * (I.S + 2 * I.M) * (Compact.neighbourhood (fineSites P₀) w).card * v +
        16 * P₀.card * v := by
  classical
  set A := fineSites P₀ with hA
  set N := Compact.neighbourhood A w with hN
  have hτ0 : 0 ≤ I.τ := by
    have := hv0.trans hv
    linarith
  have hmono : ∀ r : Config g.X 3, r ∈ chart (I.τ / 4) → r ∈ chart I.τ :=
    fun r hr e => (hr e).trans_le (by linarith)
  have hfix : ∀ r : Config g.X 3, ∀ x ∉ A, r x = rotField O r x := by
    intro r x hx
    exact (hO x (fun h => hx (by simpa [hA, fineSites] using h)) (r x)).symm
  have hrot : ∀ r r' : Config g.X 3, ∀ x, r x = r' x → rotField O r x = rotField O r' x :=
    fun r r' x h => congrArg (rotSpin (O x)) h
  -- the outputs of the histories
  have h1 := energy_increment_match I.inc hw A X (rotField O X) q (rotField O q) hX hTX
    (hmono _ hq) (hmono _ hTq) (hfix X) (hfix q) hXq (fun x hx => hrot _ _ _ (hXq x hx))
  have h1' := energy_increment_match I.inc hw A X' (rotField O X') q' (rotField O q') hX' hTX'
    (hmono _ hq') (hmono _ hTq') (hfix X') (hfix q') hXq'
    (fun x hx => hrot _ _ _ (hXq' x hx))
  -- the splice of the two fields
  set r : Config g.X 3 := fun x => if x ∈ N then q x else q' x with hr
  have hrN : ∀ x ∈ N, q x = r x := fun x hx => (ite_eq_left hx).symm
  have hrq' : ∀ x, ‖(r x : Amb 3) - q' x‖ ≤ if x ∈ N then 2 * v else 0 := by
    intro x
    by_cases hx : x ∈ N
    · rw [ite_eq_left hx, ← hrN x hx]; exact hclose x hx
    · rw [ite_eq_right hx]
      simp only [hr, ite_eq_right hx, sub_self, norm_zero, le_refl]
  have hrq2 : ∀ x, ‖(r x : Amb 3) - q' x‖ ≤ 2 * v := fun x =>
    (hrq' x).trans (by split <;> linarith)
  have hsum : ∑ x, ‖(r x : Amb 3) - q' x‖ ≤ N.card * (2 * v) := by
    refine (Finset.sum_le_sum fun x _ => hrq' x).trans_eq ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hL1 := energy_lipschitz I.τ_lt I.smooth I.sym I.rows I.M_nonneg I.jets hv0 hv r q' hq' hrq2
  have hL2 := energy_lipschitz I.τ_lt I.smooth I.sym I.rows I.M_nonneg I.jets hv0 hv
    (rotField O r) (rotField O q') hTq' (fun x => by rw [norm_rotField_sub]; exact hrq2 x)
  simp only [norm_rotField_sub] at hL2
  have h2 := energy_increment_match I.inc hw A q (rotField O q) r (rotField O r) (hmono _ hq)
    (hmono _ hTq) hL1.1 hL2.1 (hfix q) (hfix r) hrN (fun x hx => hrot _ _ _ (hrN x hx))
  have h3 := noise_increment_le I.legal I.L I.bump I.mean P₀ O hO V V' hVV q q' (hmono _ hq)
    (hmono _ hq') (hmono _ hTq) (hmono _ hTq') (v := v) (fun x hx => hclose x
      (DelPairedReverse.self_nbhd A w (by simpa [hA, fineSites] using hx)))
  have hS0 : 0 ≤ I.S + 2 * I.M := by
    have h0 := I.rows 0
    have h4 : (0 : ℝ) ≤ ∑ y : g.X, |I.K 0 y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := I.M_nonneg
    linarith
  have h4 := hL1.2.trans (mul_le_mul_of_nonneg_left hsum hS0)
  have h5 := hL2.2.trans (mul_le_mul_of_nonneg_left hsum hS0)
  rw [abs_le] at h1 h1' h2 h3 h4 h5 ⊢
  constructor <;> linarith [h1.1, h1.2, h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2]

end SigmaModel.DelReverseDensity
