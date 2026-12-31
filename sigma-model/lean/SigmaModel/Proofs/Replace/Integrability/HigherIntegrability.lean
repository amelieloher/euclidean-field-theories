module

public import SigmaModel.Proofs.Replace.Integrability.Geometry
public import SigmaModel.Proofs.Replace.Integrability.Moments
public import SigmaModel.Proofs.Replace.Sobolev.DiscreteSobolev

/-! CompactReplaceHigherIntegrability, P2:L1351–1364. -/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Replace SigmaModel.Replace.Integrability

noncomputable section

namespace Replace.Integrability

private theorem weighted_norm_sq (lam : ℝ) (hlam : 0 ≤ lam) (a : Amb 3) :
    ‖weightedGradient lam a‖^2 = W lam ‖a‖ := by
  have hs : 0 ≤ scale lam ‖a‖ := by unfold scale; positivity
  rw [weightedGradient, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hs]
  unfold scale W p
  by_cases ha : ‖a‖ = 0
  · simp [ha]
  · have hp : ‖a‖^(5/2:ℝ) = ‖a‖^(1/2:ℝ)*‖a‖^2 := by
      rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_add
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha))]
      norm_num
    rw [Real.sqrt_eq_rpow, hp]
    ring

private theorem period_bound {R : ℕ} [NeZero R] (P : Problem R) (hP : P.Local)
    (hu : P.u ≤ 1) (l : ℝ) (hl : 64 ≤ l) (hlu : l ≤ 1/P.u) :
    2*(radius (l/4)+1) < R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hδ,_⟩ := hP.1
  have hδu := hP.2.2.1
  have hδ1 := hδu.trans hu
  have hpow := Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    (show (-5/4:ℝ) ≤ -1 by norm_num)
  rw [Real.rpow_neg_one] at hpow
  have hl' : l ≤ P.d.δ^(-5/4:ℝ) :=
    hlu.trans ((one_div_le_one_div_of_le hδ hδu).trans (by simpa [one_div] using hpow))
  have hr : (radius (l/4):ℝ) ≤ l/4 := Nat.floor_le (by linarith)
  have hR := hP.2.2.2.1
  have ht : (2:ℝ)*((radius (l/4):ℝ)+1) < R := by
    linarith [show (0:ℝ) ≤ P.s₀ by positivity]
  exact_mod_cast ht

private theorem energy_eq_localized {R : ℕ} [NeZero R] (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Site R R → Amb 3) (x : Site R R) (l m : ℝ) (hl : 0 < l) (hm : 16 ≤ m) :
    E lam v x (l/m) =
      ∑ e ∈ insideBonds (ball x (radius (l/m))),
        ‖localizedGradient lam l x v e.2 e.1‖^2 := by
  unfold E energy
  apply Finset.sum_congr rfl
  intro e he
  have hy := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  rw [localizedGradient, cutoff_eq_one_on_small_ball x e.1 l m hl hm hy, one_smul,
    weighted_norm_sq lam hlam]

private theorem sum_bond_moments {R : ℕ} [NeZero R] (φ : Fin 2 → Site R R → Amb 3)
    (k : ℕ) (H : ℝ) (hφ : ∀ i, ∑ y, ‖φ i y‖^(2*k) ≤ H)
    (s : Finset (Bond R)) :
    ∑ e ∈ s, (‖φ e.2 e.1‖^2)^k ≤ 2*H := by
  rw [show (∑ e ∈ s, (‖φ e.2 e.1‖^2)^k) =
    ∑ e ∈ s, ‖φ e.2 e.1‖^(2*k) by simp only [pow_mul]]
  calc
    _ ≤ ∑ e : Bond R, ‖φ e.2 e.1‖^(2*k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = ∑ i : Fin 2, ∑ y : Site R R, ‖φ i y‖^(2*k) := by
      rw [← Finset.univ_product_univ, Finset.sum_product_right]
    _ ≤ ∑ _i : Fin 2, H := Finset.sum_le_sum fun i _ => hφ i
    _ = _ := by simp [two_mul]

private theorem scale_identity (k : ℕ) (hk : 1 ≤ k) (A l m T : ℝ)
    (hA : 0 < A) (hl : 0 < l) (hm : 0 < m) (hT : 0 ≤ T) :
    (18*(l/m)^2)^(1-1/(k:ℝ)) * (2*A*l^2*T^k)^(1/(k:ℝ)) =
      (18^(1-1/(k:ℝ))*(2*A)^(1/(k:ℝ))) *
        m^(-2+2/(k:ℝ)) * l^2 * T := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  rw [Real.mul_rpow (by norm_num : 0 ≤ (18:ℝ)) (sq_nonneg _),
    Real.mul_rpow (by positivity : 0 ≤ 2*A*l^2) (pow_nonneg hT k),
    Real.mul_rpow (by positivity : 0 ≤ 2*A) (sq_nonneg _),
    ← Real.rpow_natCast_mul (div_nonneg hl.le hm.le) 2,
    ← Real.rpow_natCast_mul hl.le 2,
    ← Real.rpow_natCast_mul hT k]
  norm_num only [Nat.cast_ofNat]
  rw [show (k:ℝ)*(1/(k:ℝ)) = 1 by field_simp, Real.rpow_one,
    Real.div_rpow hl.le hm.le,
    div_eq_mul_inv (l^(2*(1-1/(k:ℝ)))) (m^(2*(1-1/(k:ℝ))))]
  have he : l^(2*(1-1/(k:ℝ))) * l^(2*(1/(k:ℝ))) = l^2 := by
    rw [← Real.rpow_add hl, show 2*(1-1/(k:ℝ))+2*(1/(k:ℝ)) = 2 by ring]
    norm_num
  have hm' : (m^(2*(1-1/(k:ℝ))))⁻¹ = m^(-2+2/(k:ℝ)) := by
    rw [← Real.rpow_neg hm.le]
    congr 1
    ring
  rw [← hm']
  calc
    _ = 18^(1-1/(k:ℝ))*(2*A)^(1/(k:ℝ)) *
        (m^(2*(1-1/(k:ℝ))))⁻¹ *
        (l^(2*(1-1/(k:ℝ))) * l^(2*(1/(k:ℝ)))) * T := by ring
    _ = _ := by rw [he]


private theorem normalized_h1 (B l X Y : ℝ) (hB : 0 < B) (hl : 0 < l)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let T := (B+1)*l⁻¹^2*(X+l^2*Y)
    0 ≤ T ∧ X ≤ l^2*T ∧ B*l⁻¹^2*X+B*Y ≤ T ∧
      l^2*T = (B+1)*(X+l^2*Y) := by
  dsimp only
  have hi : l^2*l⁻¹^2 = 1 := by field_simp
  have he : l^2*((B+1)*l⁻¹^2*(X+l^2*Y)) = (B+1)*(X+l^2*Y) := by
    calc
      _ = (B+1)*(l^2*l⁻¹^2)*(X+l^2*Y) := by ring
      _ = _ := by rw [hi, mul_one]
  refine ⟨by positivity, ?_, ?_, he⟩
  · rw [he]
    nlinarith [mul_nonneg hB.le hX, mul_nonneg (sq_nonneg l) hY,
      mul_nonneg hB.le (mul_nonneg (sq_nonneg l) hY)]
  · have he' : l⁻¹^2*(X+l^2*Y) = l⁻¹^2*X+Y := by
      calc
        _ = l⁻¹^2*X+(l^2*l⁻¹^2)*Y := by ring
        _ = _ := by rw [hi, one_mul]
    rw [mul_assoc (B+1), he']
    nlinarith [mul_nonneg (sq_nonneg l⁻¹) hX]

end Replace.Integrability

theorem CompactReplaceHigherIntegrability.proof_of
    (hCac : CompactReplaceCaccioppoli.Stmt) :
    CompactReplaceHigherIntegrability.Stmt := by
  intro c C rate hc hC hr k hk
  obtain ⟨B, η, hB, hη, hCac⟩ := hCac c C rate hc hC hr
  obtain ⟨A, hA, hMom⟩ := torus_moment CompactDiscreteSobolev.proof k (by omega)
  let K : ℝ := 18^(1-1/(k:ℝ))*(2*A)^(1/(k:ℝ))
  refine ⟨K*(B+1), η, by dsimp [K]; positivity, hη, ?_⟩
  intro ε hε R inst P hquad hlocal hu l hl hlu v hv hEuler m hm hml
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨_,_,hζ,_,_,_,_,_,_,_,_,_,_,hδ,_⟩ := hlocal.1
  let lam := lambda P.d
  have hlam : 0 ≤ lam := by dsimp [lam, lambda]; positivity
  let X := E lam v P.x l
  let Y := P.u^2*Real.exp (-η*l)
  let T := (B+1)*l⁻¹^2*(X+l^2*Y)
  have hX : 0 ≤ X := by
    dsimp [X, E, energy]
    exact Finset.sum_nonneg fun e _ => by unfold W; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  obtain ⟨hT, hmass, hdiff, hscale⟩ := normalized_h1 B l X Y hB hl0 hX hY
  let φ := fun i => localizedGradient lam l P.x v i
  have hR := period_bound P hlocal hu l hl hlu
  have hMoment : ∀ i, (∑ y, ‖φ i y‖^(2*k)) ≤ A*l^2*T^k := by
    intro i
    obtain ⟨h₁,h₂⟩ := hCac ε hε R P hquad hlocal hu l hl hlu v hv hEuler i
    exact hMom P.x (φ i) (radius (l/4)) hR
      (fun y hy => localizedGradient_support P.x v lam l hl0 i y hy)
      (l^2) T (sq_nonneg _) hT (h₁.trans hmass) (h₂.trans (by
        dsimp [X,Y] at hdiff
        convert hdiff using 1
        ring))
  let s := insideBonds (ball P.x (radius (l/m)))
  have ht : 1 ≤ l/m := (le_div_iff₀ hm0).mpr (by simpa using hml)
  have hcard := insideBonds_card_le P.x ht
  have hmoment := sum_bond_moments φ k (A*l^2*T^k) hMoment s
  have hmoment' : ∑ e ∈ s, (‖φ e.2 e.1‖^2)^k ≤ 2*A*l^2*T^k := by
    convert hmoment using 1
    ring
  rw [energy_eq_localized lam hlam v P.x l m hl0 hm]
  calc
    _ ≤ (18*(l/m)^2)^(1-1/(k:ℝ))*(2*A*l^2*T^k)^(1/(k:ℝ)) :=
      sum_le_card_moment s (fun e => ‖φ e.2 e.1‖^2) (fun _ _ => by positivity)
        k (by omega) _ _ hcard hmoment'
    _ = K*m^(-2+2/(k:ℝ))*l^2*T := scale_identity k (by omega) A l m T hA hl0 hm0 hT
    _ = _ := by
      calc
        _ = K*m^(-2+2/(k:ℝ))*(l^2*T) := by ring
        _ = _ := by rw [hscale]; dsimp only [X,Y]; ring

end
end SigmaModel

