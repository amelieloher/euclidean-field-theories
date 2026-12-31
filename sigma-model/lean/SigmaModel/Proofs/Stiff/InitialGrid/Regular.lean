module

public import SigmaModel.Proofs.Stiff.InitialGrid.Weights
public import SigmaModel.Proofs.Stiff.InitialGrid.Energy
import SigmaModel.Proofs.Stiff.InitialGrid.Remainder

/-!
# Regularity and increments of the initial energies

For CompactInitialGrid (P2:L2817, L2993). The energy of unit strength plus a small multiple of the
logarithm of a history weight satisfies `StepRegular`, and matched increments of the logarithms
give matched increments of the energies.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.CompactQuartic

namespace SigmaModel.CompactInitialGrid

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- The jets of the energy after subtraction of its scalar Hessian are those of the logarithm and
of a small quadratic form. -/
private theorem remainder_jet (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (R : ℕ) [NeZero R] (τ δ b : ℝ) (F : Config (Site R R) n → ℝ)
      (H : Matrix (Site R R) (Site R R) ℝ), 1 ≤ b → 0 ≤ δ → Hess τ δ v F H →
      (∀ q ∈ chart (R := R) τ, ∀ m, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → Site R R)
        (w : Fin m → Amb n), (∀ j, ‖w j‖ ≤ 1) →
        |jet F q I w| ≤ δ * Real.exp (-v * diameter I) ∧
        ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
          |jet F q I w - jet F q' I w| ≤ δ * Real.exp (-v * l)) →
      ∀ csp ≤ v / 2, ∀ m, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → Site R R) (w : Fin m → Amb n),
      (∀ j, ‖w j‖ ≤ 1) → ∀ q ∈ chart τ,
      |jet (remainder (lap R + (-b⁻¹) • H) (fun q => torusEnergy 1 q + (-b⁻¹) * F q)) q I w| ≤
          (1 + Q) * δ * Real.exp (-csp * diameter I) ∧
      ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
        |jet (remainder (lap R + (-b⁻¹) • H) (fun q => torusEnergy 1 q + (-b⁻¹) * F q)) q I w -
          jet (remainder (lap R + (-b⁻¹) • H) (fun q => torusEnergy 1 q + (-b⁻¹) * F q)) q' I w|
          ≤ (1 + Q) * δ * Real.exp (-csp * l) := by
  obtain ⟨Q, hQ, hquad⟩ := quadratic_jets n (half_pos hv)
  refine ⟨Q, hQ, fun R _ τ δ b F H hb hδ hH hj csp hcsp m hm hm' I w hw q hq => ?_⟩
  have hi : 0 ≤ b⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have habs (z : ℝ) : |(-b⁻¹) * z| ≤ |z| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hi]
    exact mul_le_of_le_one_left (abs_nonneg _) hi1
  let K₁ := (-b⁻¹) • H
  have hK₁ (x y : Site R R) : |K₁ x y| ≤ δ * Real.exp (-(2 * (v / 2)) * siteDist x y) := by
    have e : -(2 * (v / 2)) = -v := by ring
    rw [e]
    exact (habs (H x y)).trans (hH.entry x y)
  have hrem : remainder (lap R + K₁) (fun q => torusEnergy 1 q + (-b⁻¹) * F q) =
      fun q : Config (Site R R) n => (-b⁻¹) * F q + (-1) * spinQuadratic K₁ q := by
    funext q
    have hadd : spinQuadratic (lap R + K₁) q = spinQuadratic (lap R) q + spinQuadratic K₁ q := by
      simp only [spinQuadratic, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    unfold remainder
    dsimp only
    rw [hadd, torusEnergy_eq_quadratic]
    ring
  have z : normalizedExtension (fun _ : Config (Site R R) n => (0 : ℝ)) = 0 := by
    funext p
    unfold normalizedExtension
    split_ifs <;> rfl
  have zs : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun _ : Config (Site R R) n => (0 : ℝ))) (ambientChart (chart τ)) := by
    rw [z]
    exact contDiffOn_const
  have h0 : (fun q => (-b⁻¹) * F q) = fun q => (fun _ => (0 : ℝ)) q + (-b⁻¹) * F q := by simp
  have hbF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (-b⁻¹) * F q))
      (ambientChart (chart τ)) := by
    rw [h0]
    exact smooth_add_mul zs hH.inv.smooth _
  have hjet (q : Config (Site R R) n) (hq : q ∈ chart τ) :
      jet (remainder (lap R + K₁) (fun q => torusEnergy 1 q + (-b⁻¹) * F q)) q I w =
        (-b⁻¹) * jet F q I w - jet (spinQuadratic K₁) q I w := by
    rw [hrem, jet_add_mul hbF (quadratic_smooth K₁) _ hq, h0, jet_add_mul zs hH.inv.smooth _ hq]
    have j0 : jet (fun _ : Config (Site R R) n => (0 : ℝ)) q I w = 0 := by
      unfold jet
      rw [z, show (0 : (Site R R → Amb n) → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
      rfl
    rw [j0]
    ring
  have hrate (t : ℕ) : Real.exp (-v * t) ≤ Real.exp (-csp * t) ∧
      Real.exp (-(v / 2) * t) ≤ Real.exp (-csp * t) := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    constructor <;> rw [Real.exp_le_exp] <;> nlinarith
  have hδQ : 0 ≤ Q * δ := mul_nonneg hQ.le hδ
  refine ⟨?_, fun q' hq' j l hag => ?_⟩
  · change |jet (remainder (lap R + K₁) _) q I w| ≤ _
    rw [hjet q hq]
    have h1 := ((habs _).trans (hj q hq m hm hm' I w hw).1).trans
      (mul_le_mul_of_nonneg_left (hrate (diameter I)).1 hδ)
    have h2 := ((hquad R K₁ δ hδ hK₁ m hm hm' I w hw q).1).trans
      (mul_le_mul_of_nonneg_left (hrate (diameter I)).2 hδQ)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · change |jet (remainder (lap R + K₁) _) q I w - jet (remainder (lap R + K₁) _) q' I w| ≤ _
    rw [hjet q hq, hjet q' hq']
    have h1 : |(-b⁻¹) * jet F q I w - (-b⁻¹) * jet F q' I w| ≤ δ * Real.exp (-csp * l) := by
      rw [← mul_sub]
      exact ((habs _).trans ((hj q hq m hm hm' I w hw).2 q' hq' j l hag)).trans
        (mul_le_mul_of_nonneg_left (hrate l).1 hδ)
    have h2 := (((hquad R K₁ δ hδ hK₁ m hm hm' I w hw q).2 q' j l hag)).trans
      (mul_le_mul_of_nonneg_left (hrate l).2 hδQ)
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The energy of one step of the history is regular once the weight is close enough to a
constant. The constant `Q` depends on the number of components and on the rate alone. -/
theorem step_regular (n : ℕ) (hn : 3 ≤ n) {v : ℝ} (hv : 0 < v) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (τ b δ csp p M' : ℝ) (M : ℕ → ℝ),
      0 < τ → 1 ≤ b → 0 < p → csp ≤ v / 2 → 0 ≤ δ →
      (∀ m, 4 ≤ m → m ≤ 8 → 2 * (1 + Q) * δ ≤ M m) →
      2 * (1 + Q) * δ ≤ M' → 2 * (1 + Q) * δ ≤ 1 →
      ∀ (F : Config (Site R R) n → ℝ) (H : Matrix (Site R R) (Site R R) ℝ), Hess τ δ v F H →
      (∀ q ∈ chart (R := R) τ, ∀ m, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → Site R R)
        (w : Fin m → Amb n), (∀ j, ‖w j‖ ≤ 1) →
        |jet F q I w| ≤ δ * Real.exp (-v * diameter I) ∧
        ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
          |jet F q I w - jet F q' I w| ≤ δ * Real.exp (-v * l)) →
      StepRegular τ csp b M M' p (fun q => torusEnergy 1 q + (-b⁻¹) * F q)
        (lap R + (-b⁻¹) • H) := by
  obtain ⟨Q, hQ, hrem⟩ := remainder_jet n hv
  refine ⟨Q, hQ, ?_⟩
  intro R _ hR τ b δ csp p M' M hτ hb hp hcsp hδ hM hM' h1 F H hH hj
  have hE := torusEnergy_invariant (R := R) (n := n) τ
  refine ⟨smooth_add_mul hE.smooth hH.inv.smooth _, fun a q hq => ?_, fun e x y s t => ?_, ?_⟩
  · simp only [torusEnergy_rot, hH.inv.rot a q hq]
  · rw [jet_add_mul hE.smooth hH.inv.smooth _ (aligned_mem_chart e hτ),
      torusEnergy_hessian hR hn hτ e x y s t, hH.scalar e x y s t, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  intro m hm hm' I w hw q hq
  have h := hrem R τ δ b F H hb hδ hH hj csp hcsp m hm hm' I w hw q hq
  have h0 : (1 + Q) * δ ≤ 2 * (1 + Q) * δ := by
    have : 0 ≤ (1 + Q) * δ := by positivity
    linarith
  refine ⟨?_, fun q' hq' j l hag => (h.2 q' hq' j l hag).trans ?_⟩
  · exact h.1.trans (mul_le_mul_of_nonneg_right
      (h0.trans (hM _ (le_max_left _ _) (max_le (by norm_num) hm'))) (Real.exp_nonneg _))
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    split_ifs
    · exact h0.trans hM'
    · exact (h0.trans h1).trans (Real.one_le_rpow hb hp.le)

/-- Increments of the initial energies on matched neighbourhoods. -/
theorem energy_increment (hR : 3 ≤ R) (hR' : 3 ≤ R') {same : Bool} {τ b δ v η : ℝ}
    {s₀ : ℕ} (hb : 1 ≤ b) (hδ : δ ≤ 1) (hη : η ≤ v) (hs₀ : 1 ≤ s₀)
    {F : Config (Site R R) n → ℝ} {G : Config (Site R' R') n → ℝ}
    (h : IncrementMatch same τ δ v 0 F G) :
    IncrementMatch same τ 1 η s₀ (fun q => torusEnergy 1 q + (-b⁻¹) * F q)
      (fun q => torusEnergy 1 q + (-b⁻¹) * G q) := by
  intro A A' s hs m hm q₀ q₁ v₀ v₁ c₀ c₁ d₀ d₁ e e' a₀ a₁
  have hE := torusEnergy_match hR hR' (hs₀.trans hs) m e e' a₀ a₁
  have hF := h A A' s (Nat.zero_le _) m hm q₀ q₁ v₀ v₁ c₀ c₁ d₀ d₁ e e' a₀ a₁
  have hi : 0 ≤ b⁻¹ := inv_nonneg.mpr (by linarith)
  have he : (torusEnergy 1 q₁ + -b⁻¹ * F q₁ - (torusEnergy 1 q₀ + -b⁻¹ * F q₀)) -
      (torusEnergy 1 v₁ + -b⁻¹ * G v₁ - (torusEnergy 1 v₀ + -b⁻¹ * G v₀)) =
      -b⁻¹ * ((F q₁ - F q₀) - (G v₁ - G v₀)) := by
    linear_combination hE
  dsimp only
  rw [he, abs_mul, abs_neg, abs_of_nonneg hi, one_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb)).trans
    (hF.trans ?_)
  refine mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)
    (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hη) (Nat.cast_nonneg _)

end SigmaModel.CompactInitialGrid
