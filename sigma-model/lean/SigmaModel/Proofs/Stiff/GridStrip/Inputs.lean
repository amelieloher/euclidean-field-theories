module

public import SigmaModel.Statements.Stiff.Grids
public import SigmaModel.Proofs.Stiff.GridStrip.Change
public import SigmaModel.Proofs.Stiff.GridStrip.Fold

/-!
# Inputs of the strip bound from the matrix estimates (towards `GridStrip`)

P2:L2897, L2912–2938: the scale conditions, the bounds on the segment of precisions, the data of
the two inverses, and the output Hessian at the rate read by the localized comparison.
-/

public section

namespace SigmaModel.GridStrip

open Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix

/-- The conditions on the strip scale used by the estimates. -/
structure Scale (L : ℕ) (E r cK α aH as : ℝ) : Prop where
  ten : 10 ≤ L
  amplitude : E ≤ L
  path : r / L ≤ cK / 8
  hessian : 2 * α / L ≤ aH
  shift : 2 * α / L ≤ as / 4

theorem exists_scale {E r cK α aH as : ℝ} (hcK : 0 < cK) (haH : 0 < aH) (has : 0 < as)
    (N : ℕ) : ∃ Lm : ℕ, N ≤ Lm ∧ ∀ L ≥ Lm, Scale L E r cK α aH as := by
  refine ⟨N + 10 + ⌈E⌉₊ + ⌈8 * r / cK⌉₊ + ⌈2 * α / aH⌉₊ + ⌈8 * α / as⌉₊, by omega,
    fun L hL => ?_⟩
  have key (t : ℝ) (ht : ⌈t⌉₊ ≤ L) : t ≤ L := (Nat.le_ceil t).trans (by exact_mod_cast ht)
  have h10 : 10 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨h10, key E (by omega), ?_, ?_, ?_⟩
  · have h := key (8 * r / cK) (by omega)
    rw [div_le_iff₀ hcK] at h
    rw [div_le_iff₀ hL0]
    linarith only [h]
  · have h := key (2 * α / aH) (by omega)
    rw [div_le_iff₀ haH] at h
    rw [div_le_iff₀ hL0]
    linarith only [h]
  · have h := key (8 * α / as) (by omega)
    rw [div_le_iff₀ has] at h
    rw [div_le_iff₀ hL0]
    linarith only [h]

theorem planeForm_mono {c B B' rate : ℝ} {K : Lattice → Lattice → ℝ} (hB : B ≤ B')
    (h : PlaneForm c B rate K) : PlaneForm c B' rate K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun x y => (h3 x y).trans (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)),
    fun f hf => ⟨(h4 f hf).1, (h4 f hf).2.trans (mul_le_mul_of_nonneg_right hB ?_)⟩⟩
  exact tsum_nonneg fun _ => sq_nonneg _

theorem liftedK_self (R : ℕ) (κ : Lattice → ℝ) :
    liftedK R κ (planeFold R (convKer κ)) = convKer κ := by
  funext x y
  simp [liftedK, shortestLift]

theorem stripBound_self {R L : ℕ} {α A E rate : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (K : Matrix (Site R R) (Site R R) ℝ) : StripBound L α A E rate K K := by
  intro x y
  rw [sub_self, abs_zero]
  unfold stripWeight
  positivity

/-- The bound of the output Hessian at rate `2 cK` used by the localized comparison. -/
theorem output_hessian {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) {K : Matrix g.X g.X ℝ} {K' : Matrix g.Y g.Y ℝ} {r D C_L b θ cK : ℝ}
    (hD : 0 ≤ D) (hCL : 0 ≤ C_L) (hb : 1 ≤ b) (hθ1 : 1 / 2 ≤ θ) (hcK : 0 ≤ cK)
    (hr : 2 * cK ≤ r) (hp : g.PredictionBound φ K r D)
    (hS : ∀ Y Z, |(θ • K' - GridSchur g φ K) Y Z| ≤
      C_L / b * Real.exp (-4 * cK * siteDist Y Z)) (x y : g.Y) :
    |K' x y| ≤ 2 * (C_L + 1 + D) * Real.exp (-2 * cK * siteDist x y) := by
  have hθ0 : 0 < θ := by linarith only [hθ1]
  have hdd : (0 : ℝ) ≤ siteDist x y := Nat.cast_nonneg _
  have h1 : |θ * K' x y - GridSchur g φ K x y| ≤
      C_L * Real.exp (-2 * cK * siteDist x y) := by
    refine (hS x y).trans (mul_le_mul (div_le_self hCL hb) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) hCL)
    exact mul_le_mul_of_nonneg_right (by linarith only [hcK]) hdd
  have h2 : |GridSchur g φ K x y| ≤ (1 + D) * Real.exp (-2 * cK * siteDist x y) := by
    refine (schur_entry hφ hg hL hp x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith only [hD]))
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) hdd
  have h3 : |θ * K' x y| ≤ (C_L + 1 + D) * Real.exp (-2 * cK * siteDist x y) := by
    have h := abs_add_le (θ * K' x y - GridSchur g φ K x y) (GridSchur g φ K x y)
    rw [sub_add_cancel] at h
    refine h.trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  rw [abs_mul, abs_of_pos hθ0] at h3
  have h4 := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg (K' x y))
  linarith only [h3, h4]

/-- Invertibility and prediction bounds on the segment of precisions. -/
theorem segment_bounds {φ : ℝ → ℝ} {g : Grid} (hg : g.Legal) {κ : Lattice → ℝ}
    {K₀ K : Matrix g.X g.X ℝ} {L : ℕ} {c B h α A E cK r D : ℝ}
    (hK₀ : K₀ = planeFold g.fine (convKer κ)) (hplane : PlaneForm c B (h / 2) (convKer κ))
    (hpred : ∀ g : Grid, g.Legal → L ≤ g.L →
      ∀ (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ), PlaneForm c B (h / 2) (convKer κ) →
        K.transpose = K → (∀ x, ∑ y, K x y = 0) →
        StripBound g.L α A E cK K (planeFold g.fine (convKer κ)) →
        IsUnit (K + (g.Q φ).transpose * g.Q φ) ∧ g.PredictionBound φ K r D)
    (hL : L ≤ g.L) (h0 : K₀.transpose = K₀) (h0s : ∀ x, ∑ y, K₀ x y = 0)
    (h1 : K.transpose = K) (h1s : ∀ x, ∑ y, K x y = 0)
    (hstrip : StripBound g.L α A E cK K K₀) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (K₀ + t • (K - K₀) + (g.Q φ).transpose * g.Q φ) ∧
      g.PredictionBound φ (K₀ + t • (K - K₀)) r D := by
  obtain ⟨ht1, ht2, ht3⟩ := cutSegment_strip K K₀ t ht.1 ht.2 h1 h0 h1s h0s hstrip
  exact hpred g hg hL κ _ hplane ht1 ht2 (hK₀ ▸ ht3)

/-- The reference grid with the weakened constants. -/
theorem reference_of {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (hr : g.remainder = 0) {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {c B h a as Bs : ℝ} (hB : 0 < B) (hh : 0 < h) (has : 0 < as) (hBs : B ≤ Bs)
    (haa : as ≤ a) (hplane : PlaneForm c B (h / 2) (convKer κ))
    (hinv : g.IsLiftInverse φ (convKer κ) C) (hp : PlanePredictionBound g φ C a B)
    (hC : ∀ x y, |C x y| ≤ B * (g.L : ℝ) ^ 2 * Real.exp (-a * stepNorm (x - y) / g.L)) :
    Reference φ g κ C as Bs := by
  have hBs0 : 0 < Bs := hB.trans_le hBs
  refine ⟨hφ, hg, hL, hr, has, hBs0, hplane.1, ⟨h / 2, B, by positivity, hB.le,
    hplane.2.2.1⟩, hinv, fun x Y μ => (hp x Y μ).trans ?_, fun x y => (hC x y).trans ?_⟩
  · refine mul_le_mul hBs (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hBs0.le
    exact mul_le_mul_of_nonneg_right (by linarith only [haa]) (Nat.cast_nonneg _)
  · refine mul_le_mul (mul_le_mul_of_nonneg_right hBs (by positivity))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith only [haa]) (Nat.cast_nonneg _)

/-- The comparison of the two predictions for the homogeneous precision. -/
theorem homogeneous_comparison {φ : ℝ → ℝ} {g gbar : Grid} {κ : Lattice → ℝ}
    {K₀ : Matrix g.X g.X ℝ} {G Cbar : Lattice → Lattice → ℝ}
    {c B h a as Bs a₁ C₁ r D β rc C₂ : ℝ}
    (hcmp : ∀ (K : Matrix g.X g.X ℝ) (κ : Lattice → ℝ),
      PlaneForm c Bs (h / 2) (convKer κ) → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound g.L β 1 1 (h / 8) K (planeFold g.fine (convKer κ)) →
      ∀ C C' : Lattice → Lattice → ℝ,
        g.IsLiftInverse φ (liftedK g.fine κ K) C → gbar.IsLiftInverse φ (convKer κ) C' →
        PlanePredictionBound g φ C as Bs → PlanePredictionBound gbar φ C' as Bs →
        (∀ x y, |C x y| + |C' x y| ≤
          Bs * (g.L : ℝ) ^ 2 * Real.exp (-as * stepNorm (x - y) / g.L)) →
        PredictionComparison g gbar φ C C' β rc C₂)
    (hK₀ : K₀ = planeFold g.fine (convKer κ)) (hplane : PlaneForm c B (h / 2) (convKer κ))
    (h0 : K₀.transpose = K₀) (h0s : ∀ x, ∑ y, K₀ x y = 0)
    (hG : g.IsLiftInverse φ (convKer κ) G) (hinv : gbar.IsLiftInverse φ (convKer κ) Cbar)
    (hGp : PlanePredictionBound g φ G r D)
    (hGb : ∀ x y, |G x y| ≤ C₁ * (g.L : ℝ) ^ 2 * Real.exp (-a₁ * stepNorm (x - y) / g.L))
    (href : PlanePredictionBound gbar φ Cbar as Bs)
    (hCbar : ∀ x y, |Cbar x y| ≤
      B * (g.L : ℝ) ^ 2 * Real.exp (-a * stepNorm (x - y) / g.L))
    (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (haa : as ≤ a) (haa₁ : as ≤ a₁) (har : as ≤ r)
    (hD : 0 ≤ D) (hBs : B + C₁ + D = Bs) :
    PredictionComparison g gbar φ G Cbar β rc C₂ := by
  have hrate {a' B' N : ℝ} (ha' : as ≤ a') (hB' : B' ≤ Bs) (hN : 0 ≤ N) (n : ℕ)
      (L : ℝ) (hL : 0 ≤ L) (hN' : N = L) :
      B' * N ^ 2 * Real.exp (-a' * n / L) ≤ B' * N ^ 2 * Real.exp (-as * n / L) ∨ B' < 0 := by
    rcases lt_or_ge B' 0 with h | h
    · exact Or.inr h
    refine Or.inl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    apply div_le_div_of_nonneg_right _ hL
    exact mul_le_mul_of_nonneg_right (by linarith only [ha']) (Nat.cast_nonneg _)
  have hself : StripBound g.L β 1 1 (h / 8) K₀ (planeFold g.fine (convKer κ)) :=
    hK₀ ▸ stripBound_self zero_le_one zero_le_one _
  refine hcmp K₀ κ (planeForm_mono (by linarith only [hC₁, hD, hBs]) hplane) h0 h0s hself
    G Cbar ?_ hinv ?_ href ?_
  · rw [hK₀, liftedK_self]
    exact hG
  · intro x Y μ
    refine (hGp x Y μ).trans (mul_le_mul (by linarith only [hB, hC₁, hBs])
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith only [hB, hC₁, hD, hBs]))
    exact mul_le_mul_of_nonneg_right (by linarith only [har]) (Nat.cast_nonneg _)
  · intro x y
    have hL : (0 : ℝ) ≤ g.L := Nat.cast_nonneg _
    have h1 : |G x y| ≤ C₁ * (g.L : ℝ) ^ 2 * Real.exp (-as * stepNorm (x - y) / g.L) := by
      refine (hGb x y).trans ((hrate (B' := C₁) haa₁ (by linarith only [hB, hD, hBs]) hL
        (stepNorm (x - y)) _ hL rfl).resolve_right (not_lt.mpr hC₁))
    have h2 : |Cbar x y| ≤ B * (g.L : ℝ) ^ 2 * Real.exp (-as * stepNorm (x - y) / g.L) := by
      refine (hCbar x y).trans ((hrate (B' := B) haa (by linarith only [hC₁, hD, hBs]) hL
        (stepNorm (x - y)) _ hL rfl).resolve_right (not_lt.mpr hB))
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hD, hBs]) (by positivity)) (Real.exp_nonneg _)

end SigmaModel.GridStrip
