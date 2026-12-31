module

public import SigmaModel.Proofs.Screen.SlowEnergy.Sources

/-!
# ScreenSlowEnergy

The first inequality of e.scr.slow, L5827–L5833. The positive-part cutoff
vanishes at every source label and its bond error is absorbed.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open FormCalc Bg ScreenEnergy

private theorem slow_absorb {ι : Type} [Fintype ι] (s e : ι → ℝ) (m : ℝ)
    (_hm : 0 < m) (hs : ∀ x, 0 ≤ s x) (he : ∀ x, 0 ≤ e x)
    (h : (∑ x, max (s x - m) 0 ^ 2 * e x) ≤ 4 * (1 / 100 : ℝ) ^ 2 * ∑ x, s x ^ 2 * e x) :
    (∑ x, s x ^ 2 * e x) ≤ 4 * m ^ 2 * ∑ x, e x := by
  have hx (x : ι) : s x ^ 2 ≤ 2 * m ^ 2 + 2 * max (s x - m) 0 ^ 2 := by
    have h₁ : s x ≤ m + max (s x - m) 0 := by linarith [le_max_left (s x - m) 0]
    have h₂ : s x ^ 2 ≤ (m + max (s x - m) 0) ^ 2 := by gcongr; exact hs x
    nlinarith only [h₂, sq_nonneg (m - max (s x - m) 0)]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_right (hx x) (he x)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hb
  have hnon : 0 ≤ ∑ x, s x ^ 2 * e x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (he x)
  nlinarith only [hb, h, hnon]

private theorem slow_score_deriv_vanishes {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {β : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n} {K : (ι → Amb n) → ℝ} {P : Set ι}
    {s : ι → ℝ} (data : IsScoreData β c g K P (fun _ => 0) s) (D : Finset ι)
    (m : ℝ) (hD : ∀ x ∈ D, s x ≤ m ∧ ∀ y, c x y ≠ 0 → s y ≤ m)
    (hP : ∀ x ∈ P, ∀ y ∈ P, s x = s y) (A : RotationMatrix n) (hA : A.transpose = -A)
    (q : Config ι n) (x : ι) (i : Fin n) (hx : m < s x) :
    fderiv ℝ (fullScore (pairPotential β c g + K)
      ((pairPotential_contDiff β c g).add data.weight_smooth) (indicatorProfile D) A).toFun
      (ambient q) (frame q (x, i)) = 0 := by
  have hD₀ (y : ι) (hy : s y > m) : y ∉ D := fun h => (not_lt_of_ge (hD y h).1) hy
  have hN (y : ι) (hy : c x y ≠ 0) : y ∉ D :=
    fun h => (not_lt_of_ge ((hD y h).2 x (data.bond_symm x y ▸ hy))) hx
  have hW : x ∉ P ∨ ∀ y ∈ P, indicatorProfile D y = 0 := by
    by_cases h : x ∈ P
    · right
      intro y hy
      have hh : m < s y := (hP x h y hy) ▸ hx
      simp [indicatorProfile, hD₀ y hh]
    · exact Or.inl h
  rw [fullScore_deriv_frame_eq β c g K data.weight_smooth P data.weight_local _ A hA q x i hW]
  apply rotScore_deriv_frame_eq_zero β c g data.bond_symm _ A hA q x i
  · simp [indicatorProfile, hD₀ x hx]
  · intro y hy
    simp [indicatorProfile, hN y hy]

/-- Slow-label energy bound, using the open general localisation identity. -/
theorem ScreenSlowEnergy.proof_of (hloc : Bg.LocalisationPair.Stmt) : ScreenSlowEnergy.Stmt := by
  intro n hn
  refine ⟨4, by norm_num, ?_⟩
  intro ι _ _ β c g K P s data hrow hb hP a D m _ hm hD
  let ν := scoreLaw β c g K
  let w := fun x => s x / √β
  let f := indicatorProfile D
  let A := planeGen a.1 a.2
  let φ := fun x => max (s x - m) 0
  let U := pairPotential β c g + K
  let hU := (pairPotential_contDiff β c g).add data.weight_smooth
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  have hA : A.transpose = -A := planeGen_skew a.1 a.2
  have hw (x : ι) : w x ≠ 0 :=
    (div_pos (data.speed_pos x) (Real.sqrt_pos.mpr data.beta_pos)).ne'
  have hφ (x : ι) (hx : s x ≤ m) : φ x = 0 := max_eq_right (sub_nonpos.mpr hx)
  let R := rotationForm (fun x => f x / w x) A
  let Z := scoreForm (fullScore U hU f A)
  let V := cls ν R.val
  let G := cls ν (Z.ext w)
  have hV : screenRotation ν β s D A = V := screenRotation_eq D data.beta_pos s A hA
  obtain ⟨hR, _, _⟩ := (SmoothFormClass.proof ℝ ι n 1 R w).2.2 ν
  obtain ⟨_, hZ, hSZ⟩ := (SmoothFormClass.proof ℝ ι n 0 Z w).2.2 ν
  obtain ⟨hgraph, htest⟩ := rotation_graph_cut (ν := ν) φ (fun x => f x / w x) w A hA
  have hVS : GraphAdjoint (extGraph ℝ ν w 0) V (cls ν Z.val) :=
    rotationForm_adjoint U hU w f A hA hw
  have hPV : cutOne φ V = 0 := by
    apply cutOne_eq_zero φ hR
    intro q I
    change φ (I 0).1 * (rotationForm _ A).val q I = _
    rw [rotationForm_val _ A hA]
    by_cases hx : (I 0).1 ∈ D
    · rw [hφ _ (hD _ hx).1, zero_mul]
    · simp [rotArr, oneArr, f, indicatorProfile, hx]
  have hPG : cutOne φ G = 0 := by
    apply cutOne_eq_zero φ hZ
    intro q I
    by_cases hx : s (I 0).1 ≤ m
    · rw [hφ _ hx, zero_mul]
    · change φ (I 0).1 * (scoreForm (fullScore U hU f A)).ext w q I = 0
      rw [scoreForm_ext, slow_score_deriv_vanishes data D m hD hP A hA q _ _ (lt_of_not_ge hx),
        mul_zero, mul_zero]
  have hloc' := pair_localisation hloc (by omega : 2 ≤ n) data hrow φ s (1 / 100)
    (fun x hx y hy => congrArg (fun z => max (z - m) 0) (hP x hx y hy))
    (fun x => by positivity [(data.speed_pos x).le])
    (fun x y h => by
      have hh := (abs_sub_posPart_le (s x) (s y) m).trans (hb x y h)
      exact (mul_le_mul_of_nonneg_left hh (data.speed_pos x).le).trans_eq (mul_comm _ _))
    V G (cls ν (R.ext w)) (cls ν Z.val) hVS hSZ hgraph htest
  dsimp only at hloc'
  rw [hPV, hPG, norm_zero, zero_pow (by decide : 2 ≠ 0), inner_zero_right, zero_add, zero_add]
    at hloc'
  have hn₀ (x : ι) : 0 ≤ labelCost w V x :=
    add_nonneg (siteEnergy_nonneg _ _) (siteEnergy_nonneg _ _)
  have htotal : ∑ x, labelCost w V x = minCost w V := by
    unfold labelCost minCost
    rw [Finset.sum_add_distrib, sum_siteEnergy, sum_siteEnergy, WithLp.prod_norm_sq_eq_of_L2]
  change screenLabelEnergy β s (screenRotation ν β s D A) Finset.univ ≤
    4 * m ^ 2 * minCost w (screenRotation ν β s D A)
  rw [hV, ← htotal]
  exact slow_absorb s (labelCost w V) m hm (fun x => (data.speed_pos x).le) hn₀ hloc'

end SigmaModel

