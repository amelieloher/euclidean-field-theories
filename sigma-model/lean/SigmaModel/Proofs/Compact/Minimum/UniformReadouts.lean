module

public import SigmaModel.Proofs.Compact.Minimum.GraphBounds

/-!
# Uniform derivative bounds for the readouts of the conditional energy
(P2:L1053). Constants are independent of the period and the chart radius.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact LiftFlatScore

noncomputable section

theorem fine_site_massBound (g : Grid) {n L : ℕ} (hn : 1 ≤ n)
    (hB : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2) {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ x, Real.exp (-a * siteDist (g.index x) Y) ≤ massBound n L a := by
  apply (fine_exp_mass g _ hB ha Y).trans
  unfold massBound
  push_cast
  have h := DriftHighPrediction.latticeExpSum_pos ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 ≤ ((L : ℝ) + 1) ^ 2 * DriftHighPrediction.latticeExpSum a := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') hh]

theorem coarse_site_massBound (g : Grid) {n L : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ Z, Real.exp (-a * siteDist Y Z) ≤ massBound n L a := by
  apply (site_exp_mass ha _ Y).trans
  unfold massBound
  have h := DriftHighPrediction.latticeExpSum_pos ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') h.le,
    mul_nonneg (show 0 ≤ (n : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 by positivity) h.le]

theorem predicted_norm_bound {n L : ℕ} (hn : 1 ≤ n)
    (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (p : CoarseArray g n)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hP : g.PredictionBound φ K a C) (hp : ∀ Y, ambientArray p Y ≠ 0) (x : g.X) :
    ‖predicted g φ K p x‖ ≤ C * massBound n L a := by
  unfold predicted
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ Y, C * Real.exp (-a * siteDist (g.index x) Y) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [norm_smul, Real.norm_eq_abs, inputSpin, hat_norm (hp Y), mul_one]
      exact (le_add_of_nonneg_right (by positivity : 0 ≤
        g.L * |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)).trans
        (hP x Y 0)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (coarse_site_massBound g hn ha _) hC

/-- All four local readouts have uniform anchored derivatives through order
four. The hypotheses on lengths are supplied by the coordinate domain. -/
theorem uniform_readouts (n L : ℕ) (hn : 1 ≤ n) (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (b : ℝ) (u : JointArray g n),
      1 ≤ b → g.PredictionBound φ K a C →
      (∀ Y, (g.block Y).card ≤ (L + 1) ^ 2) →
      (∀ Y x, 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ 1) →
      (∀ Y, 1 / 2 ≤ ‖ambientArray u.2 Y‖ ∧ ‖ambientArray u.2 Y‖ ≤ 2) →
      (∀ x, ‖ambientArray u.1 x‖ ≤ 1 / 4) →
      (∀ x, 1 / 2 ≤ ‖predicted g φ K u.2 x‖) →
      (∀ Y, 1 / 2 ≤ ‖blockRead g φ K u Y‖ ∧ ‖blockRead g φ K u Y‖ ≤ 1) →
      (∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → JointLabels g n, ∀ j,
        (∀ x, ‖iteratedFDeriv ℝ k (fun u => graphRead g φ K u x) u
          (implicitDirection ∘ I)‖ ≤ B *
          Real.exp (-(a / 4) * siteDist (g.index x) (jointLabel g (I j)))) ∧
        (∀ x, ‖iteratedFDeriv ℝ k (fun u => areaTerm g φ K b u x) u
          (implicitDirection ∘ I)‖ ≤ B *
          Real.exp (-(a / 4) * siteDist (g.index x) (jointLabel g (I j)))) ∧
        (∀ x, ‖iteratedFDeriv ℝ k (fun u => normalTerm g φ K u x) u
          (implicitDirection ∘ I)‖ ≤ B *
          Real.exp (-(a / 4) * siteDist (g.index x) (jointLabel g (I j)))) ∧
        (∀ Y, ‖iteratedFDeriv ℝ k (fun u => observationTerm g φ K u Y) u
          (implicitDirection ∘ I)‖ ≤ B *
          Real.exp (-(a / 4) * siteDist Y (jointLabel g (I j))))) := by
  let κ := massBound n L
  obtain ⟨Cn, hCn, hnorm⟩ := hat_jet_bound n (max 2 (C * κ a))
  obtain ⟨Cl, hCl, hlocal, hobs⟩ := local_maps_jet_bound n
  let B₁ := partitionBudget * Cn
  let B₂ := max 1 (C * B₁ * κ (a / 2))
  let B₃ := partitionBudget * Cn * B₂ ^ 4
  let B₄ := partitionBudget * Cl * B₃ ^ 4
  let B₅ := max B₁ (B₄ * κ (a / 4))
  let B₆ := partitionBudget * Cl * B₅ ^ 4
  have hbudget := partitionBudget_ge_one
  have hB₁ : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le hbudget hCn
  have hB₂ : 1 ≤ B₂ := le_max_left _ _
  have hB₃ : 1 ≤ B₃ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hbudget hCn) (one_le_pow₀ hB₂)
  have hB₄ : 1 ≤ B₄ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hbudget hCl) (one_le_pow₀ hB₃)
  have hB₅ : 1 ≤ B₅ := hB₁.trans (le_max_left _ _)
  have hB₆ : 1 ≤ B₆ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hbudget hCl) (one_le_pow₀ hB₅)
  let B := max B₄ B₆
  have hBpos : 0 ≤ B := (by linarith : 0 ≤ B₄).trans (le_max_left _ _)
  refine ⟨B, hB₄.trans (le_max_left _ _), ?_⟩
  intro g φ K b u hb hP hblock hQ hp hz hpred hm
  have hp' (Y : g.Y) : ambientArray u.2 Y ≠ 0 := by
    intro he
    have h := (hp Y).1
    norm_num [he] at h
  have hpred' (x : g.X) : predicted g φ K u.2 x ≠ 0 := by
    intro he
    have h := hpred x
    norm_num [he] at h
  have hinput (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k)
      (Y : g.Y) :=
    inputSpin_bound g u Y ha.le (by linarith : 0 ≤ Cn)
      (hnorm _ (hp Y).1 ((hp Y).2.trans (le_max_left _ _))) k hk hk4 I j
  have hpole (x : g.X) (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4)
      (I : Fin k → JointLabels g n) (j : Fin k) :
      ‖iteratedFDeriv ℝ k (fun u : JointArray g n => pole g φ K u.2 x) u
        (implicitDirection ∘ I)‖ ≤
        B₃ * Real.exp (-(a / 2) * siteDist (g.index x) (jointLabel g (I j))) := by
    apply pole_bound g φ K u x (by positivity) hB₂ (by linarith : 0 ≤ Cn) hp'
      (hnorm _ (hpred x) ((predicted_norm_bound hn g φ K u.2 ha hC.le
        hP hp' x).trans (le_max_right _ _))) _ k hk hk4 I j
    intro m hm hm4 J i
    have he := predicted_bound g φ K u x ha.le (by linarith : 0 ≤ B₁) hC.le
      (fun Y => (le_add_of_nonneg_right (by positivity : 0 ≤
        g.L * |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)).trans
        (hP x Y 0)) (coarse_site_massBound g (L := L) hn (by positivity : 0 < a / 2) _)
      hp' m hm4 J i (fun Y => hinput m hm hm4 J i Y)
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  have hloc (x : g.X) := hlocal (pole g φ K u.2 x, ambientArray u.1 x)
    (by rw [pole, hat_norm (hpred' x)]) (hz x)
  have htan (x : g.X) : ‖tangentPart g φ K u x‖ < 1 :=
    (localTangent_small (pole g φ K u.2 x, ambientArray u.1 x)
      (by rw [pole, hat_norm (hpred' x)]) (hz x)).trans_lt (by norm_num)
  have hgraph (x : g.X) (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4)
      (I : Fin k → JointLabels g n) (j : Fin k) :
      ‖iteratedFDeriv ℝ k (fun u => graphRead g φ K u x) u (implicitDirection ∘ I)‖ ≤
      B₄ * Real.exp (-(a / 2) * siteDist (g.index x) (jointLabel g (I j))) :=
    fine_local_bound g φ K u x localGraph (by positivity) hB₃ (by linarith)
      hp' (hpred' x) (hloc x).1 (hpole x) k hk hk4 I j
  have hmean (Y : g.Y) (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4)
      (I : Fin k → JointLabels g n) (j : Fin k) :
      ‖iteratedFDeriv ℝ k (fun u => blockRead g φ K u Y) u (implicitDirection ∘ I)‖ ≤
      B₅ * Real.exp (-(a / 4) * siteDist Y (jointLabel g (I j))) := by
    have h := blockRead_bound g φ K u Y (a := a / 2) (by positivity) (by linarith : 0 ≤ B₄)
      hp' hpred' htan (fun x => (hQ Y x).1) (fun x => (hQ Y x).2)
      (by
        simp only [show a / 2 / 2 = a / 4 by ring, Bg.PathGeometry.dist_comm Y]
        exact fine_site_massBound g hn hblock (by positivity) Y) k hk4 I j
      (fun x => hgraph x k hk hk4 I j)
    apply h.trans
    rw [show a / 2 / 2 = a / 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hrate (d : ℕ) : Real.exp (-(a / 2) * d) ≤ Real.exp (-(a / 4) * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) d)]
  have hrate' (d : ℕ) : Real.exp (-a * d) ≤ Real.exp (-(a / 4) * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) d)]
  intro k hk hk4 I j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hgraph x k hk hk4 I j).trans
      (mul_le_mul (le_max_left _ _) (hrate _) (Real.exp_nonneg _) hBpos)
  · intro x
    have h := fine_local_bound g φ K u x localArea (a := a / 2) (by positivity)
      hB₃ (by linarith : 0 ≤ Cl) hp' (hpred' x) (hloc x).2.1 (hpole x) k hk hk4 I j
    exact (area_deriv_le_local g φ K u x b hb hp' (hpred' x) (htan x)
      k (implicitDirection ∘ I)).trans (h.trans
        (mul_le_mul (le_max_left _ _) (hrate _) (Real.exp_nonneg _) hBpos))
  · intro x
    have h := fine_local_bound g φ K u x localNormal (a := a / 2) (by positivity)
      hB₃ (by linarith : 0 ≤ Cl) hp' (hpred' x) (hloc x).2.2 (hpole x) k hk hk4 I j
    exact h.trans (mul_le_mul (le_max_left _ _) (hrate _) (Real.exp_nonneg _) hBpos)
  · intro Y
    have hobs' := hobs (inputSpin g u.2 Y, blockRead g φ K u Y)
      (by rw [inputSpin, hat_norm (hp' Y)]) (hm Y).1 (hm Y).2
    have h := observation_bound g φ K u Y (a := a / 4) (by positivity)
      hB₅ (by linarith : 0 ≤ Cl) hp' hpred' htan hobs'
      (fun m hm hm4 J i => (hinput m hm hm4 J i Y).trans
        (mul_le_mul (le_max_left _ _) (hrate' _) (Real.exp_nonneg _) (by linarith)))
      (hmean Y) k hk hk4 I j
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end

end SigmaModel.CompactMinimumTools
