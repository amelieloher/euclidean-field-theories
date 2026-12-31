module

public import SigmaModel.Proofs.Stiff.RegularSize.PureLift
public import SigmaModel.Proofs.Stiff.RegularSize.LiftByOrder
public import SigmaModel.Proofs.Stiff.RegularSize.SpatialSums

/-! # A uniform coefficient for the pure incoming jets of RegularSizeEstimate
(P2:L2654–2668). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor

private theorem finset_le_sum_abs {f : ℕ → ℝ} {n : ℕ} (hn : n < 9) :
    f n ≤ 1 + ∑ i ∈ Finset.range 9, |f i| :=
  ((le_abs_self _).trans (Finset.single_le_sum (s := Finset.range 9) (fun i _ => abs_nonneg (f i))
    (Finset.mem_range.mpr hn))).trans (by linarith)

private theorem pure_coefficients {C R P B A q t : ℝ} (h : 0 ≤ B*C*A) :
    t + R*A*q + (B*A)*P ≤ t + (R*q+B*(C+P))*A := by
  calc
    _ ≤ (t + R*A*q + (B*A)*P) + B*C*A := le_add_of_nonneg_right h
    _ = _ := by ring

private theorem pure_small_coefficients {t R L B C P A : ℝ} (ht : 0 ≤ t)
    (h : 0 ≤ (R*L^2+B*P)*A) :
    C*(B*A) ≤ t + (R*L^2+B*(C+P))*A := by
  linarith only [ht, h,
    show (t + (R*L^2+B*(C+P))*A) - C*(B*A) = t + (R*L^2+B*P)*A by ring]

/-- Uniformise the pure jet bound across all eight orders. -/
theorem incoming_pure_budget {K : Consts} (d : ℕ) (hr : 0 < K.r) {csp : ℝ} (hcsp : 0 < csp) :
    ∃ Ctop > 0, ∀ L : ℕ, 1 ≤ L → 8 ≤ L*csp → 112*K.a ≤ L*csp →
      ∃ C > 0, ∀ (G : Geo K d), G.g.L = L → G.τ ≤ (L : ℝ)⁻¹ →
        (∀ e, chord G.V e ≤ G.τ) →
      ∀ (m : ℕ), 4 ≤ m → m ≤ 8 →
      ∀ F : Config G.g.X (d+1) → ℝ,
        ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart (chart G.τ)) →
        (∀ r q, q ∈ chart G.τ → F (rotConfig r q) = F q) →
      ∀ M A : ℝ, 0 ≤ M → 0 ≤ A →
      (∀ q ∈ chart (G.τ/2), ∀ (Z : Fin m → G.g.X) (u : Fin m → Amb (d+1)),
        (∀ i, ‖u i‖ ≤ 1) → |jet F q Z u| ≤ M * Real.exp (-csp * diameter Z)) →
      (∀ q ∈ chart (G.τ/2), ∀ k, 1 ≤ k → k < m → ∀ (Z : Fin k → G.g.X)
        (u : Fin k → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
          |jet F q Z u| ≤ A * Real.exp (-(csp/8) * diameter Z)) →
      ∀ k, 1 ≤ k → max 4 k = m → ∀ (I : Fin k → G.g.Y)
        (v : Fin k → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) → ∀ z : EuclidCoords G.g.X d,
      |conditionalJet (G.D.spinLift G.V G.E (fun r => F r.1)) G.V z (Sum.inr ∘ I)
          (fun i => (0,v i))| ≤
        (Ctop*M*(L : ℝ)^(3-(m : ℤ)) + C*A) * Real.exp (-(K.r/32) * diameter I) := by
  -- Define all coefficients on the finite set of orders where the contraction is used.
  let J := {n : ℕ // n+2 ≤ 8}
  have hpos : 0 < csp/8 := by positivity
  have hb (n : J) := pure_lift_highest_envelope d n.val n.property hr hcsp hpos
  choose C₀ C₁ C₂ hC₀ hC₁ hC₂ hBound using hb
  let c₀ (n : ℕ) := if h : n+2 ≤ 8 then C₀ ⟨n,h⟩ else 0
  let c₁ (n : ℕ) := if h : n+2 ≤ 8 then C₁ ⟨n,h⟩ else 0
  let c₂ (n : ℕ) := if h : n+2 ≤ 8 then C₂ ⟨n,h⟩ else 0
  let Ctop := 1 + ∑ n ∈ Finset.range 9, |c₀ n|
  let R := 1 + ∑ n ∈ Finset.range 9, |c₁ n|
  let S := 1 + ∑ n ∈ Finset.range 9, |c₂ n|
  have hCt : 0 < Ctop := by dsimp [Ctop]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨Ctop, hCt, ?_⟩
  intro L hL hLc hLbig
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨C, hC, hsmall⟩ := incoming_lift_size d hr L
  let H := ((L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16))
  let P := 1 + ∑ j ∈ Finset.range 9, (Fintype.card (OrderedFinpartition j) : ℝ)
  let B := Real.exp (2*(K.r/8))
  have hH : 0 ≤ H :=
    mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (by positivity)).le
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := Real.exp_pos _
  refine ⟨R*(L : ℝ)^2+B*(C+P*(1+S*H)^8), by positivity, ?_⟩
  intro G hGL hτL hV m hm₄ hm₈ F hF hrot M A hM hA hhigh hlow k hk hkm I v hv z
  let Pt₀ : Pt K d := ⟨G, z, k, Sum.inr ∘ I, fun i => (0,v i), fun i => ⟨by simp,hv i⟩⟩
  have hqnorm (x) : ‖Pt₀.qx x Pt₀.p₀‖ = 1 := Pt₀.norm_qx Pt₀.Q.mem x
  let q : Config G.g.X (d+1) := fun x => ⟨Pt₀.qx x Pt₀.p₀, by simpa using hqnorm x⟩
  have hq (x) : (q x : Amb (d+1)) = G.D.q G.V G.E z x := Pt₀.qx_base x
  have hqc := (G.chart_and_means z q hq).1
  have hqc' : q ∈ chart G.τ := fun e => (hqc e).trans (by linarith [G.τ_pos])
  have hsite : K.r/8 ≤ (csp/8)*G.g.L := by
    rw [hGL]
    nlinarith only [K.r_le', hLc]
  have hcoarse (q : Config G.g.X (d+1)) (hq : q ∈ chart (G.τ/2)) (j : ℕ)
      (hj : 1 ≤ j) (hjm : j < m) (Z : Fin j → G.g.X) (u : Fin j → Amb (d+1))
      (hu : ∀ i, ‖u i‖ ≤ 1) :
      |jet F q Z u| ≤ B*A * Real.exp (-(K.r/8) * diameter (G.g.index ∘ Z)) := by
    have hb := hlow q hq j hj hjm Z u hu
    exact (hb.trans (mul_le_mul_of_nonneg_left (coarse_diameter_decay G.legal
      (show 0 ≤ K.r/8 by positivity) hsite Z) hA)).trans_eq (by dsimp [B]; ring)
  have hcut : cutLoss G.τ z (Sum.inr ∘ I) = 1 := by
    unfold cutLoss
    rw [ite_eq_right]
    rintro ⟨x, ⟨i, hi⟩, _⟩
    cases hi
  by_cases hk4 : k < 4
  · have h := hsmall Pt₀ hGL hk (show k ≤ 8 by omega) F hF (B*A) (mul_nonneg hB.le hA)
        (fun q hq j hj hjk => hcoarse q hq j hj (by
          change j ≤ k at hjk
          omega))
    change _ ≤ C * (B*A) * cutLoss G.τ z (Sum.inr ∘ I) *
      Real.exp (-(K.r/32) * diameter I) at h
    rw [hcut, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have h₁ : 0 ≤ Ctop*M*(L : ℝ)^(3-(m : ℤ)) := by positivity
    have h₂ : 0 ≤ (R*(L : ℝ)^2+B*(P*(1+S*H)^8))*A := by positivity
    exact pure_small_coefficients h₁ h₂
  have hkm' : k = m := by omega
  rw [← hkm'] at hm₈ hhigh hlow hcoarse ⊢
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  have hn : n+2 ≤ 8 := hm₈
  have hn₀ : n < 9 := by omega
  let j : J := ⟨n,hn⟩
  have h₀ : C₀ j ≤ Ctop := by
    simpa only [c₀, dite_eq_left hn] using finset_le_sum_abs (f := c₀) hn₀
  have h₁ : C₁ j ≤ R := by
    simpa only [c₁, dite_eq_left hn] using finset_le_sum_abs (f := c₁) hn₀
  have h₂ : C₂ j ≤ S := by
    simpa only [c₂, dite_eq_left hn] using finset_le_sum_abs (f := c₂) hn₀
  have hn₆ : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
  have hmul := mul_le_mul_of_nonneg_right hn₆ K.a_pos.le
  have hscale : 2*((n+1 : ℕ) : ℝ)*K.a ≤ csp*G.g.L := by
    rw [hGL]
    push_cast
    nlinarith only [hmul, hLbig, K.a_pos]
  have hscale' : (n : ℝ)*(K.a/G.g.L) ≤ (csp/8)/2 := by
    rw [hGL, ← mul_div_assoc, div_le_iff₀ hL']
    nlinarith only [hmul, hLbig, K.a_pos]
  have hτG : G.τ ≤ (G.g.L : ℝ)⁻¹ := by rw [hGL]; exact hτL
  have hqn (x) : (q x : Amb (d+1)) = Pt₀.qx x Pt₀.p₀ := rfl
  have hh := hBound j G z I v hv hV hτG hscale hscale' F q hqn hF hrot hqc'
    M A (B*A) hM hA (mul_nonneg hB.le hA) (hhigh q hqc)
    (hlow q hqc (n+1) (by omega) (by omega))
    (fun l hl hl' => hcoarse q hqc l hl (show l < n+2 from hl'))
  have hH' : ((G.g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16)) = H := by
    rw [hGL]
  let hsize := ((G.g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16))
  change _ ≤ (C₀ j*M*(G.g.L : ℝ)^(3-((n+2 : ℕ) : ℤ)) + C₁ j*A*(G.g.L : ℝ)^2 +
    (B*A)*((Fintype.card (OrderedFinpartition (n+2)) : ℝ)*(1+C₂ j*hsize)^(n+2))) *
      Real.exp (-(K.r/32) * diameter I) at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  rw [show hsize = H from hH', hGL]
  have hcard : (Fintype.card (OrderedFinpartition (n+2)) : ℝ) ≤ P := by
    have h := Finset.single_le_sum (s := Finset.range 9)
      (fun i _ => show 0 ≤ (Fintype.card (OrderedFinpartition i) : ℝ) from Nat.cast_nonneg _)
      (Finset.mem_range.mpr (show n+2 < 9 by omega))
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hbase : 0 ≤ 1+C₂ j*H := zero_le_one.trans
    (le_add_of_nonneg_right (mul_nonneg (hC₂ j) hH))
  have hpow : (1+C₂ j*H)^(n+2) ≤ (1+S*H)^8 := by
    exact (pow_le_pow_left₀ hbase
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hH)) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hS.le hH)) hn)
  have hgeom : (Fintype.card (OrderedFinpartition (n+2)) : ℝ)*(1+C₂ j*H)^(n+2) ≤
      P*(1+S*H)^8 := mul_le_mul hcard hpow (pow_nonneg hbase _) hP.le
  have ht₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hM)
    (by positivity : 0 ≤ (L : ℝ)^(3-((n+2 : ℕ) : ℤ)))
  have ht₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hA)
    (by positivity : 0 ≤ (L : ℝ)^2)
  have ht₂ := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hB.le hA)
  have hsum := add_le_add (add_le_add ht₀ ht₁) ht₂
  exact hsum.trans (pure_coefficients (show 0 ≤ B*C*A by positivity))

end SigmaModel.RegularSizeEstimate
