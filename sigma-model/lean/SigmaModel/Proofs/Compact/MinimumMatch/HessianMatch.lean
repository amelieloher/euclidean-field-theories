module

public import SigmaModel.Proofs.Compact.MinimumMatch.AlignmentIncrement
public import SigmaModel.Proofs.Compact.MinimumMatch.Neighbourhood

/-!
# Match the scalar Hessians using small one-site increments, P2:L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- Updating corresponding sites preserves agreement on the neighbourhood. -/
theorem match_update {R R' n : ℕ} [NeZero R] [NeZero R']
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    (m : Match A A' s) (q : Config (Site R R) n) (q' : Config (Site R' R') n)
    (h : m.agree q q') (x : neighbourhood A s) (e : Sph n) :
    m.agree (Function.update q x.val e) (Function.update q' (m.equiv x).val e) := by
  intro y
  by_cases hy : y = x
  · subst y
    simp
  · have h₁ : (y : Site R R) ≠ x.val := fun he => hy (Subtype.ext he)
    have h₂ : (m.equiv y : Site R' R') ≠ (m.equiv x).val :=
      fun he => hy (m.equiv.injective (Subtype.ext he))
    simpa only [Function.update_of_ne h₁, Function.update_of_ne h₂] using h y

private theorem close_chart {R n : ℕ} [NeZero R] (e : Sph n)
    (q : Config (Site R R) n) {h τ : ℝ} (hh : 4 * h < τ)
    (hq : ∀ x, ‖(q x : Amb n) - e‖ ≤ 2 * h) : q ∈ chart τ := by
  intro bond
  unfold chord
  calc
    _ ≤ ‖(q bond.1 : Amb n) - e‖ + ‖(e : Amb n) - q bond.tip‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * h := by rw [norm_sub_rev (e : Amb n)]; linarith [hq bond.1, hq bond.tip]
    _ < τ := hh

/-- A comparison of corresponding entries of the scalar tangent Hessians.
The error is uniform in the labels, including repeated labels. -/
theorem hessian_match_entry {R R' n : ℕ} [NeZero R] [NeZero R']
    (U : Config (Site R R) n → ℝ) (U' : Config (Site R' R') n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ)
    {τ h D C agr : ℝ} (hh : 0 < h) (hτ : 4 * h < τ) (hh1 : h < 1 / 4) (hD : 0 ≤ D)
    (_hC : 0 ≤ C)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (hU' : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U') (ambientChart (chart τ)))
    (hs : K.transpose = K) (hs' : K'.transpose = K')
    (hr : ∀ x, ∑ y, K x y = 0) (hr' : ∀ x, ∑ y, K' x y = 0)
    (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ = 1)
    (x : Site R R) (x' : Site R' R') (s s₀ : ℕ) (hs₀ : s₀ ≤ s) (sameGrid : Bool)
    (m : Match ({x} : Finset (Site R R)) ({x'} : Finset (Site R' R')) s)
    (hm : m.sameGrid = sameGrid) (hinc : IncrementMatch sameGrid τ C agr s₀ U U')
    (hjet : ∀ q ∈ chart τ, (∀ bond, chord q bond ≤ 4 * h) →
      ∀ w : Amb n, ‖w‖ ≤ 1 → |jet (remainder K U) q ![x] ![w]| ≤ D * (4 * h) ^ 3)
    (hjet' : ∀ q ∈ chart τ, (∀ bond, chord q bond ≤ 4 * h) →
      ∀ w : Amb n, ‖w‖ ≤ 1 → |jet (remainder K' U') q ![x'] ![w]| ≤ D * (4 * h) ^ 3)
    (y : neighbourhood ({x} : Finset (Site R R)) s) :
    |K x y - K' x' (m.equiv y)| ≤ 2 * C * Real.exp (-agr * s) / h ^ 2 + 768 * D * h ^ 2 := by
  classical
  let q := tiltedSpin e v h (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le, hv, mul_one]; linarith)
  have hq : h ≤ ‖(q : Amb n) - e‖ ∧ ‖(q : Amb n) - e‖ ≤ 2 * h :=
    tilted_chord e v hh.le hv _
  let a : Config (Site R R) n := fun _ => e
  let a' : Config (Site R' R') n := fun _ => e
  have hx : x ∈ neighbourhood ({x} : Finset (Site R R)) s := by simp [neighbourhood, siteDist]
  have hx' : (m.equiv ⟨x, hx⟩ : Site R' R') = x' :=
    Finset.mem_singleton.mp ((m.changed ⟨x, hx⟩).mp (Finset.mem_singleton_self _))
  have ha : m.agree a a' := fun _ => rfl
  let a₁ := Function.update a x q
  let a₁' := Function.update a' x' q
  have ha₁ : m.agree a₁ a₁' := by
    have h := match_update m a a' ha ⟨x, hx⟩ q
    rwa [hx'] at h
  have hnear : ∀ z, ‖(a z : Amb n) - e‖ ≤ 2 * h := by
    intro z; simp [a, hh.le]
  have hnear' : ∀ z, ‖(a' z : Amb n) - e‖ ≤ 2 * h := by
    intro z; simp [a', hh.le]
  have hupd {S : ℕ} [NeZero S] (b : Config (Site S S) n)
      (hb : ∀ z, ‖(b z : Amb n) - e‖ ≤ 2 * h) (z : Site S S) :
      ∀ j, ‖(Function.update b z q j : Amb n) - e‖ ≤ 2 * h := by
    intro j
    by_cases hj : j = z
    · subst j; simpa using hq.2
    · simpa [Function.update_of_ne hj] using hb j
  have hU₀ := hinc {x} {x'} s hs₀ m hm a a₁ a' a₁'
    (close_chart e a hτ hnear) (close_chart e a₁ hτ (hupd a hnear x))
    (close_chart e a' hτ hnear') (close_chart e a₁' hτ (hupd a' hnear' x'))
    (fun z hz => by simp [a₁, Function.update_of_ne (by simpa using hz : z ≠ x)])
    (fun z hz => by simp [a₁', Function.update_of_ne (by simpa using hz : z ≠ x')]) ha ha₁
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hU₀
  have hR₀ := remainder_alignment_increment U K hh hτ hh1 hD hU e v hv a x rfl hnear hjet
  have hR₀' := remainder_alignment_increment U' K' hh hτ hh1 hD hU' e v hv a' x'
    rfl hnear' hjet'
  have hK₀ :
      |(spinQuadratic K a₁ - spinQuadratic K a) -
        (spinQuadratic K' a₁' - spinQuadratic K' a')| ≤
        C * Real.exp (-agr * s) + 384 * D * h ^ 4 := by
    change |remainder K U a₁ - remainder K U a| ≤ _ at hR₀
    change |remainder K' U' a₁' - remainder K' U' a'| ≤ _ at hR₀'
    unfold remainder at hR₀ hR₀'
    rw [abs_le] at hU₀ hR₀ hR₀' ⊢
    constructor <;> linarith [hU₀.1, hU₀.2, hR₀.1, hR₀.2, hR₀'.1, hR₀'.2]
  have hsq : h ^ 2 ≤ ‖(q : Amb n) - e‖ ^ 2 := (sq_le_sq₀ hh.le (norm_nonneg _)).2 hq.1
  by_cases hy : (y : Site R R) = x
  · have hy' : (m.equiv y : Site R' R') = x' := by
      have hey : y = ⟨x, hx⟩ := Subtype.ext hy
      rwa [hey]
    rw [hy, hy']
    have he : |K x x - K' x' x'| * ‖(q : Amb n) - e‖ ^ 2 / 2 ≤
        C * Real.exp (-agr * s) + 384 * D * h ^ 4 := by
      simpa [a₁, a₁', a, a', spinQuadratic_site K hs hr, spinQuadratic_site K' hs' hr',
        spinQuadratic_constant K hr, spinQuadratic_constant K' hr', ← sub_mul, ← sub_div,
        abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖(q : Amb n) - e‖)] using hK₀
    have hmul := mul_le_mul_of_nonneg_left hsq (abs_nonneg (K x x - K' x' x'))
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hh)).mp
    have he' : (2 * C * Real.exp (-agr * s) / h ^ 2 + 768 * D * h ^ 2) * h ^ 2 =
        2 * C * Real.exp (-agr * s) + 768 * D * h ^ 4 := by field_simp
    rw [he']
    linarith
  · have hy' : (m.equiv y : Site R' R') ≠ x' := by
      intro h
      exact hy (Finset.mem_singleton.mp ((m.changed y).mpr (Finset.mem_singleton.mpr h)))
    let b := Function.update a y.val q
    let b' := Function.update a' (m.equiv y).val q
    let b₁ := Function.update b x q
    let b₁' := Function.update b' x' q
    have hb := match_update m a a' ha y q
    have hb₁ : m.agree b₁ b₁' := by
      have h := match_update m b b' hb ⟨x, hx⟩ q
      rwa [hx'] at h
    have hnearB := hupd a hnear y.val
    have hnearB' := hupd a' hnear' (m.equiv y).val
    have hU₁ := hinc {x} {x'} s hs₀ m hm b b₁ b' b₁'
      (close_chart e b hτ hnearB) (close_chart e b₁ hτ (hupd b hnearB x))
      (close_chart e b' hτ hnearB') (close_chart e b₁' hτ (hupd b' hnearB' x'))
      (fun z hz => by simp [b₁, Function.update_of_ne (by simpa using hz : z ≠ x)])
      (fun z hz => by simp [b₁', Function.update_of_ne (by simpa using hz : z ≠ x')]) hb hb₁
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hU₁
    have hR₁ := remainder_alignment_increment U K hh hτ hh1 hD hU e v hv b x
      (by simp [b, a, Function.update_of_ne (Ne.symm hy)]) hnearB hjet
    have hR₁' := remainder_alignment_increment U' K' hh hτ hh1 hD hU' e v hv b' x'
      (by simp [b', a', Function.update_of_ne (Ne.symm hy')]) hnearB' hjet'
    have hK₁ :
        |(spinQuadratic K b₁ - spinQuadratic K b) -
          (spinQuadratic K' b₁' - spinQuadratic K' b')| ≤
          C * Real.exp (-agr * s) + 384 * D * h ^ 4 := by
      change |remainder K U b₁ - remainder K U b| ≤ _ at hR₁
      change |remainder K' U' b₁' - remainder K' U' b'| ≤ _ at hR₁'
      unfold remainder at hR₁ hR₁'
      rw [abs_le] at hU₁ hR₁ hR₁' ⊢
      constructor <;> linarith [hU₁.1, hU₁.2, hR₁.1, hR₁.2, hR₁'.1, hR₁'.2]
    have hpair := spinQuadratic_pair K hs hr e q x y.val (Ne.symm hy)
    have hpair' := spinQuadratic_pair K' hs' hr' e q x' (m.equiv y).val (Ne.symm hy')
    change spinQuadratic K b₁ - spinQuadratic K b -
      (spinQuadratic K a₁ - spinQuadratic K a) = _ at hpair
    change spinQuadratic K' b₁' - spinQuadratic K' b' -
      (spinQuadratic K' a₁' - spinQuadratic K' a') = _ at hpair'
    have hdiff : |(K x y - K' x' (m.equiv y)) * ‖(q : Amb n) - e‖ ^ 2| ≤
        2 * C * Real.exp (-agr * s) + 768 * D * h ^ 4 := by
      rw [abs_le] at hK₁ hK₀ ⊢
      constructor <;> nlinarith [hK₁.1, hK₁.2, hK₀.1, hK₀.2]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(q : Amb n) - e‖)] at hdiff
    have hmul := mul_le_mul_of_nonneg_left hsq (abs_nonneg (K x y - K' x' (m.equiv y)))
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hh)).mp
    have he : (2 * C * Real.exp (-agr * s) / h ^ 2 + 768 * D * h ^ 2) * h ^ 2 =
        2 * C * Real.exp (-agr * s) + 768 * D * h ^ 4 := by field_simp
    rw [he]
    exact hmul.trans hdiff

end SigmaModel.CompactMinimumComparison

