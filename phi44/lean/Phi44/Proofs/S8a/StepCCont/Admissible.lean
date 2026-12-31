module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepCCont.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The admissibility bounds at the coarse level

Apply Lemma 8.5 after the mass and remainder estimates, with its size
enlarged to include the fitted mass. This supplies the Hessian estimate
at zero used in paper line 2109.
-/

open Matrix Real Finset

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {cst : AdmConstants} {H : TorusField N → ℝ}
variable {t ν r gm g' K K' Cr Cexp Ch : ℝ}

/-- The fitted reference itself can be used in Definition 7.3 (i).
The allowance only enters the constant for the order-two bound. -/
public theorem stepCCont_admBase (hρ : 0 < cst.ϱ') (hK : 0 < K) (hK' : 0 ≤ K')
    (hCr : 0 ≤ Cr) (hCexp : 0 ≤ Cexp) (hCh : 0 ≤ Ch) (hgm : 0 < gm)
    (hglo : 9 / 10 * gm ≤ g') (hghi : g' ≤ 2 * gm)
    (hsmall : K' * gm ≤ 1) (hr : |r| ≤ Cr * gm)
    (hRem : RemainderLE b m N cst.ϱ' cst.θ t H ν r g' (K' * g'^2))
    (hExp : ∀ L : ℝ, 0 ≤ L → RemainderLE b m N cst.ϱ' cst.θ t H ν r g' (L * g'^2) →
      |r| ≤ L * g'^2 → ∀ z x y,
      |hessian H z x y - (refCov b m N ν t)⁻¹ x y| ≤
        Cexp * (1 + L * g') * g' * envGrowth cst.ϱ' 1 ![x, y] z)
    (h4 : DerivBound (2 * cst.ϱ') 4 H (Ch * gm))
    (h5 : DerivBound (2 * cst.ϱ') 5 H (Ch * K' * gm^2))
    (hK4 : Ch * convexExpMass (2 * cst.ϱ') ≤ cst.ς^2 * K^2 * (9 / 10))
    (hK2 : (Cexp * (6 + Cr) * convexExpMass cst.ϱ') * sqrt gm ≤ 9 / 10 * K)
    (hK5 : Ch * K' * sqrt gm ≤ (9 / 10 * K)^3) :
    AdmBase cst b m N (K * sqrt g') H ν t := by
  have hc := hRem.1.2.2.2.2
  have hg' : 0 < g' := by linarith only [hglo, hgm]
  have hroot := sq_sqrt hgm.le
  have hroot' := sq_sqrt hg'.le
  have hlow : 9 / 10 * sqrt gm ≤ sqrt g' := by
    apply (le_sqrt (by positivity) hg'.le).2
    nlinarith only [hroot, hglo, hgm.le]
  let L := K' + |r| / g'^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLg : L * g'^2 = K' * g'^2 + |r| := by
    dsimp [L]
    field_simp
  have hRemL : RemainderLE b m N cst.ϱ' cst.θ t H ν r g' (L * g'^2) :=
    RemainderLE.mono b m N hRem (by rw [hLg]; exact le_add_of_nonneg_right (abs_nonneg _))
  have hrL : |r| ≤ L * g'^2 := by rw [hLg]; exact le_add_of_nonneg_left (mul_nonneg hK' (sq_nonneg _))
  have hLg' : (1 + L * g') * g' ≤ (6 + Cr) * gm := by
    rw [show (1 + L * g') * g' = g' + L * g'^2 by ring, hLg]
    have hkp : K' * g'^2 ≤ 4 * gm := by
      have hsq := pow_le_pow_left₀ hg'.le hghi 2
      have h1 := mul_le_mul_of_nonneg_left hsq hK'
      have h2 := mul_le_mul_of_nonneg_right hsmall hgm.le
      nlinarith only [h1, h2]
    linarith only [hghi, hkp, hr]
  refine ⟨hc.2.1, hc.1.1, ?_, ?_, ?_⟩
  · intro x y
    have H2 := hExp L hL hRemL hrL 0 x y
    have hzero := stepCCont_growth_zero ![x, y] hρ
    have hen := stepCCont_env_nonneg (r := cst.ϱ') ![x, y]
    calc
      _ ≤ Cexp * ((1 + L * g') * g') * envGrowth cst.ϱ' 1 ![x, y] 0 := by
        simpa only [mul_assoc] using H2
      _ ≤ (Cexp * (6 + Cr) * convexExpMass cst.ϱ') * gm * env cst.ϱ' 1 ![x, y] := by
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hLg' hCexp) hzero
          (by
            exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by simp) (exp_nonneg _))
              (sum_nonneg fun _ _ => exp_nonneg _)) (by positivity)
        exact hprod.trans_eq (by ring)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hen
        have h := mul_le_mul_of_nonneg_right hK2 (sqrt_nonneg gm)
        calc
          _ ≤ (9 / 10 * K) * sqrt gm := by rwa [mul_assoc, ← pow_two, hroot] at h
          _ ≤ _ := by
            simpa only [mul_left_comm K (9 / 10 : ℝ), ← mul_assoc] using mul_le_mul_of_nonneg_left hlow hK.le
  · intro xs
    have hzero := (stepCCont_growth_zero xs (by positivity : 0 < 2 * cst.ϱ')).trans <|
      mul_le_mul_of_nonneg_left
        (stepCCont_env_mono xs (by linarith only [hρ.le] : cst.ϱ' ≤ 2 * cst.ϱ'))
        (convexExpMass_pos (by positivity : 0 < 2 * cst.ϱ')).le
    calc
      _ ≤ Ch * gm * envGrowth (2 * cst.ϱ') 1 xs 0 := h4 0 xs
      _ ≤ (Ch * convexExpMass (2 * cst.ϱ')) * gm * env cst.ϱ' 1 xs := by
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left hzero (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (stepCCont_env_nonneg xs)
        have h := mul_le_mul_of_nonneg_right hK4 hgm.le
        calc
          _ ≤ cst.ς^2 * K^2 * (9 / 10 * gm) := by simpa only [mul_assoc] using h
          _ ≤ _ := by
            rw [mul_pow, hroot']
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left hglo (show 0 ≤ cst.ς^2 * K^2 by positivity)
  · intro z xs
    have henv := stepCCont_envGrowth_mono xs (by linarith only [hρ.le] : cst.ϱ' ≤ 2 * cst.ϱ') z
    have hen : 0 ≤ envGrowth cst.ϱ' 1 xs z := by
      exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by simp) (exp_nonneg _))
        (sum_nonneg fun _ _ => exp_nonneg _)
    refine (h5 z xs).trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans ?_)
    apply mul_le_mul_of_nonneg_right _ hen
    have h := mul_le_mul_of_nonneg_right hK5 (pow_nonneg (sqrt_nonneg gm) 3)
    calc
      _ ≤ (9 / 10 * K)^3 * (sqrt gm)^3 := by
        have he : Ch * K' * sqrt gm * (sqrt gm)^3 = Ch * K' * gm^2 := by
          calc
            _ = Ch * K' * ((sqrt gm)^2)^2 := by ring
            _ = _ := by rw [hroot]
        rwa [he] at h
      _ ≤ _ := by
        rw [← mul_pow, show (9 / 10 * K) * sqrt gm = K * (9 / 10 * sqrt gm) by ring]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlow hK.le) _

end Phi44.Proofs
