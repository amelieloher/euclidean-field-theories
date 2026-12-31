module

public import SigmaModel.Proofs.Grad.PositiveForms.Integrate
public import SigmaModel.Proofs.Grad.PathEstimates.Proof
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Convolution sums for GradVelocityPositiveForms
P2:L3352–3355,L3437–3445. The leading sums cancel the fine block-volume
factor against the indicated inverse powers of the block side.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Compact Grad Stiff GradVelocityCost

variable {g : Grid} {d : ℕ}

structure PathSums (r C p τ : ℝ) (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) : Prop where
  edges : (∑ x, gradB r V w x ^ 2) ≤ C * (g.L : ℝ)^2 * edgeForm V w
  chords : (∑ x, chordAverage r V x ^ p * ‖w (g.index x)‖ ^ 2) ≤
    C * (g.L : ℝ)^2 * (τ ^ (p - 5/2) * chordForm V w + τ ^ p * edgeForm V w)

theorem path_bounds (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 5/2 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Grid) (d : ℕ) (τ : ℝ),
      g.Legal → 0 < τ → 8 * τ < r → ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
      ∀ w : g.Y → Amb (d+1), Tangent V w → (∀ x, chordAverage r V x ≤ 1) →
        CoarsePathBound r C V w ∧ PathSums r C p τ V w := by
  obtain ⟨C, hC, h⟩ := GradPathEstimates.proof r (9*r) p hr (by linarith) hp
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro g d τ hg hτ hτr V hV w hw ht
  obtain ⟨hP, hE, hS⟩ := h g d τ 0 hg hτ hτr le_rfl V hV w hw (by simpa [chordAverage] using ht)
  have hG : 0 ≤ edgeForm V w := Finset.sum_nonneg (fun _ _ => projected_nonneg V w _)
  have hS₀ : 0 ≤ chordForm V w := Finset.sum_nonneg (fun Y _ =>
    mul_nonneg (Real.rpow_nonneg (edgeVariation_nonneg _ _) _) (sq_nonneg _))
  refine ⟨⟨le_max_left _ _, ht, fun x Y => ?_⟩, ⟨?_, ?_⟩⟩
  · have hh := hP x Y (g.index x)
    dsimp only at hh
    have hxx : siteDist (g.index x) (g.index x) = 0 := by simp [siteDist]
    simp only [hxx, max_eq_left (Nat.zero_le _), zero_add] at hh
    have hp' := (le_abs_self _).trans hh
    exact hp'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
      (show 0 ≤ gradB r V w x ^ 2 +
        chordAverage r V x ^ 3 * ‖w (g.index x)‖ ^ 2 by
        have := edgeAverage_nonneg r (Bg.ambientConfig V) (g.index x)
        unfold chordAverage
        positivity))
  · exact hE.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hG)
  · exact hS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (by positivity))

theorem sum_children (hg : g.Legal) {f : g.Y → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (∑ x : g.X, f (g.index x)) ≤ ((g.L : ℝ) + 1)^2 * ∑ y, f y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  calc
    _ = ∑ _x ∈ g.block y, f y := by
      apply Finset.sum_congr rfl
      intro x hx
      change x ∈ Finset.univ.filter (fun x => g.index x = y) at hx
      rw [(Finset.mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hf y)
      exact_mod_cast CompactMargins.block_card g hg y

@[expose] noncomputable def leadingConstant (N A Cs : ℝ) : ℝ :=
  1 + (2 * N * A^2 + 2 * 2 ^ (5 / 2 : ℝ) * (N*A) ^ (5 / 2 : ℝ)) * Cs

@[expose] noncomputable def errorConstant (N A C Cp T L : ℝ) : ℝ :=
  1 + integratedError N A C * ((T^2 + 1) * Cp * L^2 + (L+1)^2)

theorem global_bound {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)}
    {α β A C Cs Cp N T K τ noise : ℝ}
    (hg : g.Legal) (hL : (1 : ℝ) ≤ g.L) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hnoise : 0 ≤ noise)
    (hstar : PathSums β Cs (5/2) τ V w) (hslow : PathSums α Cp 3 τ V w) :
    K * (2 * N * A^2 / (g.L : ℝ)^2) * (∑ x, gradB β V w x ^ 2) +
      (2 * 2 ^ (5 / 2 : ℝ) * (N*A) ^ (5 / 2 : ℝ)) * (g.L : ℝ)^(-(5 / 2 : ℝ)) *
        (∑ x, chordAverage β V x ^ (5 / 2 : ℝ) * ‖w (g.index x)‖^2) +
      K * integratedError N A C * (∑ x, (T^2 * τ^2 * gradB α V w x ^ 2 +
        (chordAverage α V x ^ 3 + noise ^ (5 / 2 : ℝ)) * ‖w (g.index x)‖^2))
    ≤ leadingConstant N A Cs * K * edgeForm V w +
      leadingConstant N A Cs * (g.L : ℝ)^(-(1 / 2 : ℝ)) * chordForm V w +
      errorConstant N A C Cp T g.L * K * (Real.sqrt τ * (edgeForm V w + chordForm V w) +
        noise ^ (5 / 2 : ℝ) * countSq w) := by
  let L : ℝ := g.L
  let G := edgeForm V w
  let S := chordForm V w
  let p : ℝ := 5 / 2
  let ℓ := L ^ (-(1/2 : ℝ))
  let A₁ := 2 * N * A^2
  let A₂ := 2 * 2 ^ p * (N*A) ^ p
  let C₁ := integratedError N A C
  let E := (T^2 + 1) * Cp * L^2
  let D := (L+1)^2
  have hl : 0 < L := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => projected_nonneg V w _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun Y _ =>
    mul_nonneg (Real.rpow_nonneg (edgeVariation_nonneg _ _) _) (sq_nonneg _))
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, integratedError]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD : 0 ≤ D := sq_nonneg _
  have hτ₂ : τ ^ 2 ≤ Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by norm_num)
  have hτ₃ : τ ^ (3 : ℝ) ≤ Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by norm_num)
  have hτp : τ ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hτ.le hτ1 (by norm_num [p] : 0 ≤ p)
  have hℓ : ℓ ≤ 1 := by
    dsimp [ℓ]
    rw [Real.rpow_neg hl.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL (by norm_num))
  have hℓ₀ : 0 ≤ ℓ := Real.rpow_nonneg hl.le _
  have h₁ := mul_le_mul_of_nonneg_left hstar.edges
    (show 0 ≤ K * (A₁ / L^2) by positivity)
  have h₁' : K * (A₁ / L^2) * (∑ x, gradB β V w x^2) ≤ K * A₁ * Cs * G := by
    refine h₁.trans_eq ?_
    change K * (A₁ / L^2) * (Cs * L^2 * G) = _
    field_simp
  have h₂₀ := hstar.chords
  rw [sub_self, Real.rpow_zero, one_mul] at h₂₀
  have h₂ := mul_le_mul_of_nonneg_left h₂₀ (show 0 ≤ A₂ * L ^ (-p) by positivity)
  have hpow : L ^ (-p) * L^2 = ℓ := by
    rw [← Real.rpow_two, ← Real.rpow_add hl]
    norm_num [p, ℓ]
  have h₂' : A₂ * L ^ (-p) * (∑ x, chordAverage β V x ^ p * ‖w (g.index x)‖^2) ≤
      A₂ * Cs * (ℓ * S + G) := by
    refine h₂.trans ?_
    change A₂ * L ^ (-p) * (Cs * L^2 * (S + τ ^ p * G)) ≤ _
    rw [show A₂ * L ^ (-p) * (Cs * L^2 * (S + τ ^ p * G)) =
      A₂ * Cs * ((L ^ (-p) * L^2) * (S + τ ^ p * G)) by ring, hpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := mul_le_mul hℓ hτp (Real.rpow_nonneg hτ.le p) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right hh hG]
  have hsum : (∑ x, ‖w (g.index x)‖^2) ≤ D * countSq w :=
    sum_children hg (fun y => sq_nonneg ‖w y‖)
  have hslowS := hslow.chords
  rw [show (3 : ℝ) - 5/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hslowS
  simp only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hslowS
  change (∑ x, chordAverage α V x ^ 3 * ‖w (g.index x)‖ ^ 2) ≤
    Cp * L ^ 2 * (Real.sqrt τ * S + τ ^ 3 * G) at hslowS
  have hslowG := mul_le_mul_of_nonneg_left hslow.edges (show 0 ≤ T^2 * τ^2 by positivity)
  have hsumNoise := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hnoise p)
  have herr : (∑ x, (T^2 * τ^2 * gradB α V w x ^ 2 +
      (chordAverage α V x ^ 3 + noise ^ p) * ‖w (g.index x)‖^2)) ≤
        E * (Real.sqrt τ * (G + S)) + D * (noise ^ p * countSq w) := by
    simp only [Finset.sum_add_distrib, add_mul, ← Finset.mul_sum]
    have hτG := mul_le_mul_of_nonneg_right hτ₂ (show 0 ≤ T^2 * Cp * L^2 * G by positivity)
    have hτS := mul_le_mul_of_nonneg_right hτ₃ (show 0 ≤ Cp * L^2 * G by positivity)
    change T^2 * τ^2 * (∑ x, gradB α V w x ^ 2) ≤ T^2 * τ^2 * (Cp * L^2 * G) at hslowG
    have hEg := hslowG.trans (show T^2 * τ^2 * (Cp * L^2 * G) ≤
      Real.sqrt τ * (T^2 * Cp * L^2 * G) by
        convert hτG using 1
        ring)
    have hEs := hslowS.trans (show Cp * L^2 * (Real.sqrt τ * S + τ^3 * G) ≤
      Cp * L^2 * (Real.sqrt τ * (S + G)) by
        rw [mul_add (Real.sqrt τ)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by simpa only [Real.rpow_ofNat] using hτ₃) hG)) (by positivity))
    refine (add_le_add hEg (add_le_add hEs hsumNoise)).trans ?_
    dsimp [E]
    nlinarith only [show 0 ≤ T^2 * Cp * L^2 * (Real.sqrt τ * S) by positivity]
  have hmain := add_le_add (add_le_add h₁' h₂')
    (mul_le_mul_of_nonneg_left herr (show 0 ≤ K * C₁ by positivity))
  refine hmain.trans ?_
  have hcount : 0 ≤ countSq w := Finset.sum_nonneg (fun Y _ => sq_nonneg ‖w Y‖)
  have hK₂ := mul_le_mul_of_nonneg_right hK (show 0 ≤ A₂ * Cs * G by positivity)
  have hp₁ : 0 ≤ K * G + ℓ * S := by positivity
  have hp₂ : 0 ≤ C₁ * K * (E * (noise ^ p * countSq w) +
      D * (Real.sqrt τ * (G+S))) := by positivity
  have hp₃ : 0 ≤ K * (Real.sqrt τ * (G+S) + noise ^ p * countSq w) := by positivity
  have hp₄ : 0 ≤ A₁ * Cs * ℓ * S := by positivity
  change _ ≤ (1 + (A₁ + A₂) * Cs) * K * G + (1 + (A₁ + A₂) * Cs) * ℓ * S +
    (1 + C₁ * (E+D)) * K * (Real.sqrt τ * (G+S) + noise ^ p * countSq w)
  nlinarith only [hK₂, hp₁, hp₂, hp₃, hp₄]

end SigmaModel.GradVelocityPositiveForms
