module

public import YMFlow.M1.Proofs.Fluctuation.KBnd
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Torus.Torus06

/-!
# Statement 4.9(ii): the symbol of `K'` is comparable with `K̂₀` (helper of Fluctuation)

`c x*K̂'x ≤ |h|²|Πx|² ≤ C x*K̂'x` at `k ∈ [-π,π]⁴ \ {0}`, from `C_{K'} = Π(1+S)Π`, the bounds on `S`
(Legendre for `K` and for `(η⁻¹+1)K₀ - K`, `Proj`, `Green`) and `|h|² ≤ 16`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

include D G in
theorem symb_prime_bounds (H : SymbHyp p K) {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν)
    (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ} (hcG : 0 < cG)
    (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG) {k : Dir → ℝ} (hk : k ∈ kbox)
    (hk0 : k ≠ 0) (x : Dir → ℂ) :
    cG / (η⁻¹ + 1) * Lib.Torus.qf ((K.prime p).symbolK k) x ≤ hsq k * Lib.Torus.nsq (piK k *ᵥ x) ∧
      hsq k * Lib.Torus.nsq (piK k *ᵥ x) ≤ (16 + η⁻¹ * CG) * Lib.Torus.qf ((K.prime p).symbolK k) x := by
  have hh := Lib.Misc.hvec_ne_zero hk hk0
  have hp := Lib.Misc.hsq_pos_of_ne hh
  set S := conjSymbol p.b p.r 1 K.transInv k
  have hSH : S.IsHermitian := conjSymbol_herm _ _ _ _ fun z hz => by
    rw [pow_one] at hz
    obtain ⟨-, -, -, -, h5, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 _
      (fineMom_mem H.odd hk hz) (fineMom_ne H.odd hk hk0 z)
    exact (Matrix.nonneg_iff_posSemidef.1 h5).isHermitian
  have hσ : 0 ≤ cG * (hsq k)⁻¹ / (η⁻¹ + 1) := by positivity
  have hτ : 0 ≤ η⁻¹ * (CG * (hsq k)⁻¹) := by positivity
  have hSl : ∀ u, piOf (hvec k) *ᵥ u = u → cG * (hsq k)⁻¹ / (η⁻¹ + 1) * Lib.Torus.nsq u ≤ Lib.Torus.qf S u :=
    fun u hu => by
    have h1 := G_le_S H.odd H.proj hη hν hK hL hk hk0 hu
    have h2 := (green_qf hG hp.ne' u).1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hSu : ∀ u, piOf (hvec k) *ᵥ u = u → Lib.Torus.qf S u ≤ η⁻¹ * (CG * (hsq k)⁻¹) * Lib.Torus.nsq u :=
    fun u hu => by
    have h1 := S_le_G H.odd H.proj hη hν hK hL hk hk0 hu
    have h2 := mul_le_mul_of_nonneg_left (green_qf hG hp.ne' u).2 (inv_nonneg.2 hη.le)
    linarith
  have hb := prime_bounds (D.prime_herm G H k) (D.prime_hvec G H k) hSH (D.prime_X0 G H hk hk0)
    hσ hτ hSl hSu x
  change cG * (hsq k)⁻¹ / (η⁻¹ + 1) * Lib.Torus.qf ((K.prime p).symbolK k) x ≤ Lib.Torus.nsq (piK k *ᵥ x) ∧
    Lib.Torus.nsq (piK k *ᵥ x) ≤ (1 + η⁻¹ * (CG * (hsq k)⁻¹)) * Lib.Torus.qf ((K.prime p).symbolK k) x at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hn := Lib.Torus.nsq_nonneg (piK k *ᵥ x)
  have hq : 0 ≤ Lib.Torus.qf ((K.prime p).symbolK k) x := by
    by_contra hneg
    push Not at hneg
    have : (1 + η⁻¹ * (CG * (hsq k)⁻¹)) * Lib.Torus.qf ((K.prime p).symbolK k) x < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have e1 : hsq k * (cG * (hsq k)⁻¹ / (η⁻¹ + 1)) = cG / (η⁻¹ + 1) := by
    field_simp
  have e2 : hsq k * (1 + η⁻¹ * (CG * (hsq k)⁻¹)) = hsq k + η⁻¹ * CG := by
    field_simp
  have h16 := Lib.Misc.hsq_le k
  constructor
  · have := mul_le_mul_of_nonneg_left hb1 hp.le
    rw [← mul_assoc, e1] at this
    exact this
  · have := mul_le_mul_of_nonneg_left hb2 hp.le
    rw [← mul_assoc, e2] at this
    nlinarith

end Setup

end YMFlow.M1.Fluctuation
