module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Frames
public import YMFlow.M3.Proofs.Insert.Gc
public import YMFlow.M3.Proofs.Insert.Nk

/-!
# l.insert (Lemma B.13): `𝒢^χ - G̊^χ` and `𝒩^χ - N̊^χ` in transport frames

`𝒢^χ` (helpers Cl, Sc, Dc, Ga, Gb, Gc): the coefficients of `t^j` of `𝔄 = 𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)` are differences of
`χ_R` at `z ± ½e_i` times explicit polynomials, so `𝔄` vanishes for `|z| ≤ R - 1` and `|z| ≥ 2R + 1`; Taylor's
formula with remainder leaves `G̊^χ` and scaled remainders of order `R^{-4+2j}`.
`𝒩^χ = -(χ_Rℳ̇)𝒦` (helpers Na-Nk): the frame of `𝒦` (Pg, from l.polygen) gives
`[t^j]𝒩^χ = -Σ_eχ_R(z + d_e)[t^j](E(φt)P(m₁,m₂)(t)K(t)ᵀ)`; Taylor in `d_e`, the moments of `K` (from the symbols of
x.spin) and the identities `Q1_eq`, `Q2_eq` leave `N̊^χ` and series of remainders of order `R^{-5+2j}`; near `0`
the sum with `χ_R` is the sum with `χ_R - 1` (l.polygen: `ℳ̇𝒦 = 0`), and near and far only `|d_e| ≳ R` contribute.
-/

public section

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.LocalTerms YMFlow.M3

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.PolyGen.Stmt N ε K) →
    (_root_.YMFlow.M3.Reduction.Stmt N ε K) → (_root_.YMFlow.M3.Spin.Stmt N ε K) →
    _root_.YMFlow.M3.Insert.Stmt N ε K := by
  intro N ε K hP _ hSp q hq Fd χ hχ
  obtain ⟨CdG, hG⟩ := G_main (N := N) χ hχ
  obtain ⟨CdN, Cs, _, hCs, hN⟩ := N_main (Fd.Winf 0).toLocalTerms χ hχ
  obtain ⟨C, hC⟩ := hSp q hq Fd
  refine ⟨fun m => max (CdG m) (CdN m), Cs, fun X hX => ?_⟩
  intro W0
  have hX1 : ‖X‖ ≤ 1 := hX.le
  obtain ⟨FG, g1, g2, g3, g4, g5⟩ := hG X hX1
  have hSB : SpinB W0 X C := fun e i' α β m k hk => by
    have h := (hC X hX1).2.2.2.2 e i' α β m k hk
    exact ⟨h.1, h.2.1⟩
  obtain ⟨FN, n1, n2, n3, n4⟩ := hN X hX1 C hSB (hP q hq Fd X hX).2.2.1
  refine ⟨FG, FN, g1, n1, g2, n2, fun m R hR j i i' α β x => ⟨?_, ?_⟩,
    fun k R hR j => ⟨fun e e' α β hz => ?_, fun x e' α β hz => n4 k R hR j x e' α β hz⟩, g5⟩
  · exact (g3 m R hR j i i' α β x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (by linarith) _).le)
  · exact (n3 m R hR j i' α β x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos (by linarith) _).le)
  · rw [g4 R hR j e e' α β hz, abs_zero]
    exact mul_nonneg (hCs k) (Real.rpow_pos_of_pos (by linarith) _).le

end YMFlow.M3.Proofs.Insert
