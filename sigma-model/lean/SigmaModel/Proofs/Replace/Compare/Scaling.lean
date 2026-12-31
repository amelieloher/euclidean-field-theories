module

public import SigmaModel.Proofs.Replace.Compare.Absorption
public import SigmaModel.Defs.Replace.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Scaling the scalar comparison test, P2:L1315–1317. -/

public section

namespace SigmaModel.Replace.Compare

private theorem normalize_sqrt {x L u l : ℝ} (_hx : 0 ≤ x) (hL : 0 < L)
    (hu : 0 < u) (hl : 0 < l) :
    Real.sqrt (L*l^2*u^2*x) = Real.sqrt L*l*u*Real.sqrt x := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hL.le,
    Real.sqrt_sq hl.le, Real.sqrt_sq hu.le]

private theorem normalized_poincare {X l u S j : ℝ}
    (hX : 0 ≤ X) (hl : 1 ≤ l) (hu : 0 < u) (hS : 0 ≤ S) (hj : 1 ≤ j)
    (h : S ≤ 2*l^2*u^j*X) :
    (2*l)^(3-2/j)*S^(1/j) ≤ 16*l^3*u*X^(1/j) := by
  have hl0 : 0 < l := by linarith
  have hj0 : 0 < j := by linarith
  have h1 : 0 ≤ 3-2/j := by
    have := (div_le_iff₀ hj0).mpr (show 2 ≤ 3*j by linarith)
    linarith
  have h2 : 3-2/j ≤ 3 := sub_le_self _ (by positivity)
  have h3 : 1/j ≤ 1 := (div_le_iff₀ hj0).mpr (by simpa)
  have hpow : (2:ℝ)^ (3-2/j) ≤ 8 := by
    calc
      _ ≤ (2:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      _ = 8 := by norm_num
  have hp2 : (2:ℝ)^(1/j) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) h3
  calc
    _ ≤ (2*l)^(3-2/j)*(2*l^2*u^j*X)^(1/j) := by
      gcongr
    _ = (2:ℝ)^(3-2/j) * (2:ℝ)^(1/j) * l^3 * u * X^(1/j) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl0.le,
        Real.mul_rpow (by positivity) hX, Real.mul_rpow (by positivity)
          (Real.rpow_nonneg hu.le _),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg l),
        ← Real.rpow_mul hu.le, show j*(1/j) = 1 by field_simp,
        Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
      rw [show ((l:ℝ)^(3:ℕ)) = l^(3:ℝ) by norm_num]
      rw [show (3:ℝ) = (3-2/j)+(2*(1/j)) by ring, Real.rpow_add hl0]
      ring_nf
    _ ≤ _ := by
      gcongr
      exact (mul_le_mul hpow hp2 (by positivity) (by norm_num)).trans_eq (by norm_num)

/-- Final comparison estimate in scalar counting norms. -/
theorem scale_comparison {a D F : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B : ℝ, 0 < B ∧ ∀ E S T Z l u lam eps : ℝ,
      0 ≤ E → 0 ≤ S → 0 ≤ T → 0 ≤ Z → 1 ≤ l → 0 < u → l*u ≤ 1 →
      0 < lam → 0 ≤ eps →
      S ≤ E → lam*T ≤ E →
      Z ≤ (2*l)^(3-2/(2:ℝ))*S^(1/(2:ℝ)) →
      Z ≤ (2*l)^(3-2/(5/2:ℝ))*T^(1/(5/2:ℝ)) →
      a*E ≤ D*eps*Real.sqrt l*u*Real.sqrt S + F*scale lam u*u^2*Z →
      E ≤ B*scale lam u*l^2*u^2*(eps^2/l+(l*u)^(5/3:ℝ)) := by
  obtain ⟨B,hB,hab⟩ := absorb_normalized ha hD (show 0 ≤ 16*F by positivity)
  refine ⟨B,hB,?_⟩
  intro E S T Z l u lam eps hE hS hT hZ hl hu hlu hlam heps hs ht hz2 hzp h
  let L := scale lam u
  have hL1 : 1 ≤ L := by
    unfold L scale
    linarith [mul_nonneg hlam.le (Real.sqrt_nonneg u)]
  have hL : 0 < L := by linarith
  let N := L*l^2*u^2
  have hN : 0 < N := by dsimp [N]; positivity
  let X := E/N
  have hX : 0 ≤ X := div_nonneg hE hN.le
  have hE' : E = L*l^2*u^2*X := by dsimp [X,N]; field_simp
  have hsqrt : Real.sqrt S ≤ L*l*u*Real.sqrt X := by
    calc
      _ ≤ Real.sqrt E := Real.sqrt_le_sqrt hs
      _ = Real.sqrt L*l*u*Real.sqrt X := by rw [hE', normalize_sqrt hX hL hu (by linarith)]
      _ ≤ _ := by
        gcongr
        apply (Real.sqrt_le_iff).mpr
        exact ⟨hL.le, by nlinarith⟩
  have hDef : D*eps*Real.sqrt l*u*Real.sqrt S ≤
      N*(D*(eps/Real.sqrt l)*X^(1/2:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ D*eps*Real.sqrt l*u)).trans
    rw [← Real.sqrt_eq_rpow]
    dsimp [N]
    have hl0 : 0 < Real.sqrt l := Real.sqrt_pos_of_pos (by linarith)
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ l by linarith)]
  have hForce : ∃ r : ℝ, (r = 1/2 ∨ r = 2/5) ∧
      Z ≤ 16*l^3*u*X^r := by
    by_cases hsmall : L ≤ 2
    · refine ⟨1/2, Or.inl rfl, hz2.trans ?_⟩
      apply normalized_poincare hX hl hu hS (by norm_num : (1:ℝ) ≤ 2)
      rw [Real.rpow_two]
      calc
        S ≤ E := hs
        _ = L*(l^2*u^2*X) := by rw [hE']; ring
        _ ≤ 2*(l^2*u^2*X) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = _ := by ring
    · refine ⟨2/5, Or.inr rfl, hzp.trans ?_⟩
      have hh : T ≤ 2*l^2*u^(5/2:ℝ)*X := by
        apply (mul_le_mul_iff_right₀ hlam).mp
        have hLL : L ≤ 2*lam*Real.sqrt u := by
          dsimp [L, scale] at *
          linarith
        have huPow : u^(5/2:ℝ) = Real.sqrt u*u^2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_add hu]
          norm_num
        calc
          _ ≤ E := ht
          _ = L*(l^2*u^2*X) := by rw [hE']; ring
          _ ≤ (2*lam*Real.sqrt u)*(l^2*u^2*X) :=
            mul_le_mul_of_nonneg_right hLL (by positivity)
          _ = _ := by rw [huPow]; ring
      have hp := normalized_poincare hX hl hu hT (by norm_num : (1:ℝ) ≤ 5/2) hh
      convert hp using 1; norm_num
  obtain ⟨r,hr,hz⟩ := hForce
  have hf : F*scale lam u*u^2*Z ≤ N*(16*F*(l*u)*X^r) := by
    calc
      _ ≤ F*L*u^2*(16*l^3*u*X^r) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by dsimp [N]; ring
  have hnorm : a*X ≤ D*(eps/Real.sqrt l)*X^(1/2:ℝ) + (16*F)*(l*u)*X^r := by
    apply (mul_le_mul_iff_right₀ hN).mp
    rw [mul_add]
    calc
      _ = a*E := by rw [hE']; dsimp [N]; ring
      _ ≤ _ := h.trans (add_le_add hDef hf)
  have hbound := hab X (eps/Real.sqrt l) (l*u) hX (by positivity) (by positivity) hlu r hr hnorm
  rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ l)] at hbound
  calc
    E = N*X := hE'
    _ ≤ N*(B*(eps^2/l+(l*u)^(5/3:ℝ))) := mul_le_mul_of_nonneg_left hbound hN.le
    _ = _ := by dsimp [N,L]; ring

end SigmaModel.Replace.Compare
