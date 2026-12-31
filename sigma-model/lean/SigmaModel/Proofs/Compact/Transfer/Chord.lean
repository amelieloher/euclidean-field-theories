module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Transfer.Retraction
public import SigmaModel.Proofs.Compact.Transfer.CentreBounds
import Mathlib.Tactic.FinCases

/-! CompactChordTransfer, P2:L1120–1129. -/

public section

namespace SigmaModel
open Compact CompactTransfer

namespace CompactTransfer

private theorem noise_bound {g : Grid} {n : ℕ} {φ : ℝ → ℝ} (hφ : IsBump φ)
    (q S : Config g.X n) (V : Config g.Y n) (Y : g.Y)
    (hm : 1 / 2 < ‖g.mean φ q Y‖) {u : ℝ} (_hu : 0 ≤ u)
    (h : ∀ x, g.Q φ Y x ≠ 0 → ‖(S x : Amb n) - V Y‖ ≤ u) :
    g.noiseChord φ q V Y ≤ 4 * u + ∑ x, 4 * g.Q φ Y x * residualChord q S x := by
  have hs := Q_sum_of_mean_ne_zero g φ q Y (by
    intro he
    rw [he, norm_zero] at hm
    linarith)
  have he : g.mean φ q Y - (V Y : Amb n) =
      ∑ x, g.Q φ Y x • ((q x : Amb n) - V Y) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  have hmean : ‖g.mean φ q Y - (V Y : Amb n)‖ ≤
      u + ∑ x, g.Q φ Y x * residualChord q S x := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x, g.Q φ Y x * (u + residualChord q S x) := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_smul, Real.norm_of_nonneg (Q_nonneg g hφ Y x)]
        by_cases hx : g.Q φ Y x = 0
        · simp [hx]
        · apply mul_le_mul_of_nonneg_left _ (Q_nonneg g hφ Y x)
          exact (norm_sub_le_norm_sub_add_norm_sub _ (S x : Amb n) _).trans
            (by have := h x hx; unfold residualChord; linarith)
      _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  have hh := normalize_distance (g.mean φ q Y) (V Y : Amb n) hm (by simp)
  change ‖(V Y : Amb n) - hat (g.mean φ q Y)‖ ≤ _
  rw [norm_sub_rev]
  simp only [hat, show ‖(V Y : Amb n)‖ = 1 by simp, inv_one, one_smul] at hh ⊢
  calc
    _ ≤ 4 * ‖g.mean φ q Y - (V Y : Amb n)‖ := hh
    _ ≤ 4 * (u + ∑ x, g.Q φ Y x * residualChord q S x) :=
      mul_le_mul_of_nonneg_left hmean (by norm_num)
    _ = _ := by rw [mul_add, Finset.mul_sum]; simp only [mul_assoc]

private theorem fine_residual_bound {g : Grid} {n : ℕ} (hg : g.Legal)
    (φ : ℝ → ℝ) (C : ℝ) (q S : Config g.X n) (e : Bond g.fine) :
    chord q e ≤ chord S e + ∑ x, g.bCoeff φ C (.inl e) x * residualChord q S x := by
  classical
  have hne : e.1 ≠ e.tip := by
    intro he
    have ht : step g.fine g.fine e.2 = 0 := by
      unfold Bond.tip at he
      exact add_left_cancel (by simpa only [add_zero] using he.symm)
    have hR : 1 < g.fine := by
      obtain ⟨hco, hL, hmul, _, _⟩ := hg
      nlinarith
    have : Fact (1 < g.fine) := ⟨hR⟩
    rcases e with ⟨x, i⟩
    fin_cases i <;> simp [step] at ht
  have hs : (∑ x, g.bCoeff φ C (.inl e) x * residualChord q S x) =
      residualChord q S e.1 + residualChord q S e.tip := by
    simp only [Grid.bCoeff, ite_mul, one_mul, zero_mul]
    simp_rw [show ∀ x : g.X, (if x = e.1 ∨ x = e.tip then residualChord q S x else 0) =
        (if x = e.1 then residualChord q S x else 0) +
        (if x = e.tip then residualChord q S x else 0) by
      intro x
      by_cases h : x = e.1 <;> by_cases h' : x = e.tip <;> simp_all]
    rw [Finset.sum_add_distrib]
    simp
  rw [hs]
  unfold chord residualChord
  have h := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb n) (S e.1 : Amb n) (q e.tip : Amb n)
  have h' := norm_sub_le_norm_sub_add_norm_sub (S e.1 : Amb n) (S e.tip : Amb n) (q e.tip : Amb n)
  rw [norm_sub_rev (S e.tip : Amb n)] at h'
  linarith

private theorem centre_fixed {g : Grid} {n : ℕ} {τ : ℝ} {j : ℕ}
    {S : Config g.Y n → Config g.X n} (hS : g.LocalCentres τ j S)
    (V : Config g.Y n) (z : g.Y) (f : g.Y → g.Y)
    (hfix : ∀ y ∈ ball z (j + 1), f y = y)
    (x : g.X) (hx : siteDist z (g.index x) ≤ 1) :
    S (fun y => V (f y)) x = S V x := by
  apply hS.2.1
  intro y hy
  have hm := (ball_iff _ _ _).mp hy
  have hd := ScreenChains.maxDist_triangle z (g.index x) y
  have ht := maxDist_le_dist z (g.index x)
  have hmem : y ∈ ball z (j + 1) := (ball_iff _ _ _).mpr (by omega)
  simp [hfix y hmem]

private theorem localized_mass {g : Grid} {n : ℕ} {c : ℝ} (hc : 0 < c)
    (V : Config g.Y n) (a : g.InputChord) (z : g.Y)
    (hz : ∀ e, g.inputDistance a e ≤ bondDistance z e) (j : ℕ) :
    (∑ e : Bond g.coarse, if bondDistance z e ≤ 4 * (j + 1) + 1 then
      Real.exp (-c * bondDistance z e) * chord V e else 0) ≤
    ∑ e : Bond g.coarse, if g.inputDistance a e ≤ 10 * (j + 2) then
      Real.exp (-c * g.inputDistance a e) * chord V e else 0 := by
  apply Finset.sum_le_sum
  intro e _
  split
  · rename_i h
    have he : g.inputDistance a e ≤ 10 * (j + 2) := by have := hz e; omega
    rw [ite_eq_left he]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hh : (g.inputDistance a e : ℝ) ≤ bondDistance z e := by exact_mod_cast hz e
    nlinarith
  · split <;> simp [chord, mul_nonneg, Real.exp_nonneg, norm_nonneg]

end CompactTransfer

theorem CompactChordTransfer.proof : CompactChordTransfer.Stmt := by
  intro n hn φ hφ c C hc hC
  obtain ⟨A,hA,hcentre⟩ := centre_bounds hc hC
  obtain ⟨R₁,hR₁,hr₁⟩ := retract_mass (half_pos hc)
  refine ⟨c / 4, A * R₁, by positivity, by positivity, ?_⟩
  intro L hL D η hD hη
  obtain ⟨B,τ₀,hB,hτ₀,hbounds⟩ := hcentre D η hD hη
  let d := min (c / 2) η
  have hd : 0 < d := lt_min (half_pos hc) hη
  obtain ⟨R₂,hR₂,hr₂⟩ := retract_mass hd
  let C₂ := 4 * B * R₂ + 4
  refine ⟨d / 2, C₂, τ₀, by positivity, by positivity, hτ₀, ?_⟩
  intro τ hτ hτle j g K hg hgL hP hs S hS hclose V hV q hm a
  let z : g.Y := a.elim (fun e => g.index e.1) id
  have hz (e : Bond g.coarse) : g.inputDistance a e ≤ bondDistance z e := by
    cases a <;> simp [z, Grid.inputDistance]
  obtain ⟨f,hfix,hstep,hrad,hbound⟩ := retraction hg.1 z (j + 1)
  let W : Config g.Y n := fun y => V (f y)
  have hW : W ∈ chart (4 * τ) := retract_preserves_chart (by positivity) V hV f hstep
  have hlocal (x : g.X) (hx : siteDist z (g.index x) ≤ 1) :
      S W x = S V x := centre_fixed hS V z f hfix x hx
  have hVz : W z = V z := by
    have h : z ∈ ball z (j+1) := (ball_iff _ _ _).mpr (by simp [siteMaxDist])
    exact congrArg V (hfix z h)
  let mass (k : ℝ) := ∑ e : Bond g.coarse,
    if g.inputDistance a e ≤ 10 * (j + 2) then
      Real.exp (-k * g.inputDistance a e) * chord V e else 0
  have hm0 (k : ℝ) : 0 ≤ mass k := Finset.sum_nonneg fun e _ => by
    split <;> simp [chord, mul_nonneg, Real.exp_nonneg, norm_nonneg]
  have hmass₁ : edgeMass (c / 2) W z ≤ R₁ * mass (c / 4) := by
    apply (hr₁ g.coarse n z (j+1) f hstep hrad hbound V).trans
    apply mul_le_mul_of_nonneg_left _ hR₁.le
    convert localized_mass (show 0 < c / 4 by positivity) V a z hz j using 1; ring_nf
  have hmass₂ : edgeMass d W z ≤ R₂ * mass (d / 2) :=
    (hr₂ g.coarse n z (j+1) f hstep hrad hbound V).trans
      (mul_le_mul_of_nonneg_left (localized_mass (half_pos hd) V a z hz j) hR₂.le)
  have hcent := hbounds g φ K hg hP hs n τ hτ hτle S hclose W hW
  have hC₂ : 4 ≤ C₂ := by dsimp [C₂]; linarith [show 0 ≤ 4 * B * R₂ by positivity]
  cases a with
  | inl e =>
    have hx : z = g.index e.1 := rfl
    have hy : siteDist z (g.index e.tip) ≤ 1 := index_step g hg e.1 e.2
    have hl₁ := hlocal e.1 (by simp [hx, siteDist])
    have hl₂ := hlocal e.tip hy
    have hch : chord (S W) e = chord (S V) e := by simp [chord, hl₁, hl₂]
    have h := hcent.2 e
    rw [hch, ← hx] at h
    have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
    have hpow : (g.L : ℝ)⁻¹ ≤ (g.L : ℝ) ^ (-9 / 10 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have he : edgeMass η W z ≤ R₂ * mass (d / 2) :=
      (edgeMass_mono (min_le_right _ _) W z).trans hmass₂
    have h1 : A * (g.L : ℝ)⁻¹ * edgeMass (c / 2) W z ≤
        (A * R₁) * (g.L : ℝ) ^ (-9 / 10 : ℝ) * mass (c / 4) := by
      calc
        _ ≤ A * (g.L : ℝ) ^ (-9 / 10 : ℝ) * (R₁ * mass (c / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hA.le) hmass₁
            (edgeMass_nonneg _ _ _) (by positivity)
        _ = _ := by ring
    have h2 : B * τ * edgeMass η W z ≤ C₂ * τ * mass (d / 2) := by
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      dsimp [C₂]
      nlinarith [mul_nonneg (show 0 ≤ B * R₂ * τ by positivity) (hm0 (d/2)),
        mul_nonneg hτ.le (hm0 (d/2))]
    have hsum : (∑ f, g.aCoeff (A*R₁) (c/4) C₂ (d/2) τ
        (10 * (j + 2)) (.inl e) f * chord V f) =
        (A * R₁) * (g.L : ℝ) ^ (-9 / 10 : ℝ) * mass (c/4) +
          C₂ * τ * mass (d/2) := by
      unfold mass
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      simp only [Grid.aCoeff]
      by_cases h : g.inputDistance (.inl e) f ≤ 10 * (j + 2)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; ring
    change chord q e ≤ _
    rw [hsum]
    linarith [fine_residual_bound hg φ C₂ q (S V) e]
  | inr Y =>
    have hzY : z = Y := rfl
    have hnear (x : g.X) (hx : g.Q φ Y x ≠ 0) :
        ‖(S V x : Amb n) - V Y‖ ≤ B * R₂ * mass (d / 2) := by
      have hidx := Q_support g φ Y x hx
      have hfixx := hlocal x (by simp [hzY, hidx, siteDist])
      have h := hcent.1 x
      rw [hfixx, hidx, ← hzY, hVz] at h
      dsimp [d] at hmass₂ ⊢
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hmass₂ hB.le])
    have hnoise := noise_bound hφ q (S V) V Y (hm Y)
      (mul_nonneg (by positivity : 0 ≤ B * R₂) (hm0 (d/2))) hnear
    have hsum : (∑ e, g.aCoeff (A*R₁) (c/4) C₂ (d/2) τ
        (10 * (j + 2)) (.inr Y) e * chord V e) = C₂ * mass (d/2) := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Grid.aCoeff]
      by_cases h : g.inputDistance (.inr Y) e ≤ 10 * (j + 2)
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    have hb : (∑ x, 4 * g.Q φ Y x * residualChord q (S V) x) ≤
        ∑ x, g.bCoeff φ C₂ (.inr Y) x * residualChord q (S V) x := by
      apply Finset.sum_le_sum
      intro x _
      unfold Grid.bCoeff
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₂ (Q_nonneg g hφ Y x)) (norm_nonneg _)
    change g.noiseChord φ q V Y ≤ _
    rw [hsum]
    have hcoef : 4 * (B * R₂ * mass (d / 2)) ≤ C₂ * mass (d / 2) := by
      dsimp [C₂]
      nlinarith [hm0 (d/2)]
    linarith

end SigmaModel



