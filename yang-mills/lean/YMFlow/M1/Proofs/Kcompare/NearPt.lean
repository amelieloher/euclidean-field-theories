module

public import YMFlow.M1.Proofs.Kcompare.CondSide
public import YMFlow.M1.Proofs.Kcompare.Gap
public import YMFlow.M1.Proofs.Kcompare.ZG
public import YMFlow.M1.Proofs.Kcompare.CMeas

/-!
# Kcompare, helper: the pointwise bound on `𝒰` (Step 4 of the note, before integration)

For `V ∈ 𝒰`, `|K'^Λ(e₁,e₂) - (β'/α) K̃^Λ(e₁,e₂)|` is at most a constant plus a combination of the
five error functions `errZ` (the errors of `⟨1⟩` and of the local polynomials, the coordinate
derivatives of the gap) and of the Hessian error `hessZ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The five error functions of the pointwise bound. -/
def errZ (S : EventSetting F m hm1 c₁ χ₀ D) (e₁ e₂ : Link (Torus (F.side (m + 1)))) (M : ℝ) :
    Fin 5 → Field (Torus (F.side (m + 1))) (SU N) → ℝ :=
  ![fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1,
    fun V => S.avg (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M)) (S.Bfld V),
    fun V => S.avg (localEval (polyF (Lf := F.side m) K.params e₁ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₁ S.Xstar M)) (S.Bfld V),
    fun V => S.avg (localEval (polyF (Lf := F.side m) K.params e₂ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₂ S.Xstar M)) (S.Bfld V),
    coordSum F m hm1 e₁ e₂]

/-- Their coefficients. -/
def errK (M E P₀ PZ CE s : ℝ) : Fin 5 → ℝ := ![1, M ^ 2, M * (P₀ + E), PZ * M, CE * s ^ 2]

/-- The error of Statement 6.15. -/
def hessZ (H : HaarChart N) (S : EventSetting F m hm1 c₁ χ₀ D) (e₁ e₂ : Link (Torus (F.side (m + 1))))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![S.Xstar, S.Xstar] -
    (S.avg (Hessian.scoreL2 F m hm1 H S.s e₁ e₂ S.Xstar S.Xstar) V -
      S.avg (fun A B => Hessian.scoreL F m hm1 H S.s e₁ S.Xstar A B *
        Hessian.scoreL F m hm1 H S.s e₂ S.Xstar A B) V +
      S.avg (Hessian.scoreL F m hm1 H S.s e₁ S.Xstar) V *
        S.avg (Hessian.scoreL F m hm1 H S.s e₂ S.Xstar) V)

/-- The real combination. -/
theorem comb_real {p q Kt d HF T1 T2 : ℝ} (h1 : |HF - p| ≤ T1) (h2 : |d - q * Kt| ≤ T2) :
    |p - q * Kt| ≤ T1 + |d - HF| + T2 := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp (le_refl |d - HF|)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem near_point (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e₁ e₂ : Link (Torus (F.side (m + 1))))
    {E P₀ PZ M CE EC : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hP : 0 ≤ P₀) (hCE : 0 ≤ CE)
    (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef)
    (hflat : ∀ U, S.chi U V ≠ 0 → ∀ q : Plaq (Torus (F.side m)),
      absSU (hol (expField (S.s • S.Afld U V)) q) ≤ K.δ₀)
    (hsc : ∀ U, S.chi U V ≠ 0 →
      |Hessian.scoreL F m hm1 H S.s e₁ S.Xstar (S.Afld U V) (S.Bfld V) -
          fF K.params e₁ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL F m hm1 H S.s e₂ S.Xstar (S.Afld U V) (S.Bfld V) -
          fF K.params e₂ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL2 F m hm1 H S.s e₁ e₂ S.Xstar S.Xstar (S.Afld U V) (S.Bfld V) -
          (if e₁ = e₂ then inner ℝ S.Xstar S.Xstar else 0)| ≤ E)
    (hF : ∀ U, S.chi U V ≠ 0 →
      |fF K.params e₁ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ P₀ ∧
        |fF K.params e₂ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ P₀)
    (hZ : |∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ f *
      inner ℝ S.Xstar (S.Bfld V f)| ≤ PZ)
    (hen : |dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![S.Xstar, S.Xstar] -
        F.βs (m + 1) / F.βs m *
          (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ *
            inner ℝ S.Xstar S.Xstar)| ≤
      CE * S.s ^ 2 * coordSum F m hm1 e₁ e₂ V + EC) :
    |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂ -
        F.βs (m + 1) / F.βs m * perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂| ≤
      (E + E * (2 * P₀ + E) + E * (P₀ + E) + PZ * E + EC) +
        ∑ j, errK M E P₀ PZ CE S.s j * |errZ S e₁ e₂ M j V| + |hessZ H S e₁ e₂ V| := by
  have hc := cond_side hL hχ H S V e₁ e₂ S.Xstar S.Xstar_norm hM hE hP hpsd hflat hsc hF hZ
  have hinn : inner ℝ S.Xstar S.Xstar = 1 := by
    rw [real_inner_self_eq_norm_sq, S.Xstar_norm]; norm_num
  rw [hinn, mul_one] at hen
  have key := comb_real hc hen
  have hcs : CE * S.s ^ 2 * coordSum F m hm1 e₁ e₂ V ≤
      CE * S.s ^ 2 * |coordSum F m hm1 e₁ e₂ V| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  unfold hessZ
  set a := |S.avg (fun _ _ => (1 : ℝ)) V - 1|
  set z1 := |S.avg (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M)) (S.Bfld V)|
  set z2 := |S.avg (localEval (polyF (Lf := F.side m) K.params e₁ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₁ S.Xstar M)) (S.Bfld V)|
  set z3 := |S.avg (localEval (polyF (Lf := F.side m) K.params e₂ S.Xstar M)) V -
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₂ S.Xstar M)) (S.Bfld V)|
  have hsum : ∑ j, errK M E P₀ PZ CE S.s j * |errZ S e₁ e₂ M j V| =
      1 * a + M ^ 2 * z1 + M * (P₀ + E) * z2 + PZ * M * z3 +
        CE * S.s ^ 2 * |coordSum F m hm1 e₁ e₂ V| := by
    rw [Fin.sum_univ_five]; rfl
  rw [hsum]
  have hT : E + a + E * (2 * P₀ + E) + M ^ 2 * z1 + (E + M * z2) * (P₀ + E) + PZ * (E + M * z3) =
      (E + E * (2 * P₀ + E) + E * (P₀ + E) + PZ * E) +
        (1 * a + M ^ 2 * z1 + M * (P₀ + E) * z2 + PZ * M * z3) := by ring
  linarith

end YMFlow.M1.Kcompare
