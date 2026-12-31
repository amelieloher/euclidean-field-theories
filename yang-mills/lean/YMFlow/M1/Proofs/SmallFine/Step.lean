module

public import YMFlow.M1.Proofs.SmallFine.Bad

/-!
# SmallFine, helper: the bad event is contained in the complement of `𝒢` (note:1507-1513)

If no plaquette of `Ỹ` has `|U(p)| > θ` and no link of `Y` has `|ζ_e| > θ`, then no point of the
pair space `(U, ζ, ω)` is bad: `|A_e| ≤ (log α)^{2D+7}` on `bY`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The Lie algebra norm of `A_f` on `bY` from the bound of `|U'_f|`. -/
theorem norm_Afld_le (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (f : Link (Torus (F.side m))) (hf : LinkOfCellsT (F.side_succ hm1) S.o S.RY f) (B : ℝ)
    (hB : absSU (gaugeAct (S.gPrime U V) U f) ≤ B) (hBc : B < c₁) (hs : 0 < S.s) :
    ‖S.Afld U V f‖ ≤ S.s⁻¹ * (Real.pi / 2) * B := by
  have hlt : absSU (gaugeAct (S.gPrime U V) U f) < c₁ := lt_of_le_of_lt hB hBc
  simp only [EventSetting.Afld, hf, if_true, hlt]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  have := (hL.2.2.1 _ hlt).2.2
  have hs' : 0 ≤ S.s⁻¹ := inv_nonneg.2 hs.le
  calc S.s⁻¹ * ‖logSU (gaugeAct (S.gPrime U V) U f)‖
      ≤ S.s⁻¹ * (Real.pi / 2 * absSU (gaugeAct (S.gPrime U V) U f)) :=
        mul_le_mul_of_nonneg_left this hs'
    _ ≤ S.s⁻¹ * (Real.pi / 2 * B) := by
        gcongr
    _ = S.s⁻¹ * (Real.pi / 2) * B := by ring

/-- **Steps 1-3, the deterministic part**: a pair `(U, ζ, ω)` whose image is bad has a plaquette of `Ỹ`
with `|U(p)| > θ` or a link of `Y` with `|ζ_e| > θ`. -/
theorem bad_sub (hSU : AbsAx N) (hN : 0 < N) (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) (CG θ : ℝ) (hCGpos : 0 ≤ CG)
    (hα1 : 1 ≤ F.βs m) (hCG : CGBody K CG)
    (d : ℕ) (hd : d = 2 * K.b * (S.RY + K.R₀ + 2) + 1) (hdL : 2 * d < (F.side m : ℕ))
    (hθ : 0 ≤ θ) (hCd : CG * d * θ ≤ 1)
    (hfin1 : (8 * K.b + 1) * (3 * d * θ) + (θ + CG * d * θ) +
        (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D < c₁)
    (hfin2 : S.s⁻¹ * (Real.pi / 2) * ((8 * K.b + 1) * (3 * d * θ) + (θ + CG * d * θ) +
        (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D) ≤ Real.log (F.βs m) ^ (2 * D + 7))
    (q : Field (Torus (F.side m)) (SU N) × (Field (Torus (F.side (m + 1))) (SU N) ×
      Ω (F.side (m + 1))))
    (hq : F.pairMap m hm1 q ∈ S.bad) :
    (∃ p : Plaq (Torus (F.side m)), PlaqWithin (fun x => ∀ α,
        (x α - cornerPt (F.side_succ hm1) S.o S.RY K.R₀ α).val < d) p ∧ θ < absSU (hol q.1 p)) ∨
    ∃ e : Link (Torus (F.side (m + 1))), LinkOfCubeT S.o S.RY e ∧ θ < absSU (q.2.1 e) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hU, hζ⟩ := hcon
  obtain ⟨hV, f, hf, hgt⟩ := hq
  have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _
  have hdet := bad_det hSU hN hexp hL S CG θ hCGpos hα1 hCG d hd hdL hθ hCd q.1 q.2.1 q.2.2 hU hζ hV f hf
  have := norm_Afld_le hL S q.1 (fun e => q.2.1 e * K.Q (F.side_succ hm1) q.1 q.2.2 e) f hf _ hdet hfin1 hs
  exact absurd (lt_of_lt_of_le hgt (this.trans hfin2)) (lt_irrefl _)

end YMFlow.M1.SmallFine
