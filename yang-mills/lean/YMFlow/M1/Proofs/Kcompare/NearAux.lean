module

public import YMFlow.M1.Proofs.Kcompare.CondSide
public import YMFlow.M1.Proofs.Kcompare.Esplit
public import YMFlow.M1.Proofs.Kcompare.Geom
public import YMFlow.M1.Proofs.Kcompare.Integ

/-!
# Kcompare, helper: auxiliary facts for the assembly of Steps 1-3

* where `χ ≠ 0`, `exp(sA)` is close to flat (`|hol| ≤ δ₀`), so `Q_f(exp sA) = Q_f(exp sA, ω)`;
* `V(B') = ι(exp(sB'))` with `ι` the field `g(V)V` off the cube (`Vof_eq`);
* the rows of `K'^Λ` are bounded (4.9(vi), `torusWnorm`);
* the bounds `|f_i(A,B)| ≤ |B| + C_T |A|` and `|Σ_f K'^Λ(e,f)⟨X,B_f⟩| ≤ C_p |B|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **Flatness where `χ ≠ 0`.** -/
theorem flat_of_chi (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 1 < F.βs m)
    (hδ : 8 * S.s * Real.log (F.βs m) ^ (2 * D + 7) ≤ K.δ₀)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (h : S.chi U V ≠ 0) (q : Plaq (Torus (F.side m))) :
    absSU (hol (expField (S.s • S.Afld U V)) q) ≤ K.δ₀ := by
  have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < Real.log (F.βs m) := Real.log_pos hα
  have hU : ∀ e, absSU (expField (S.s • S.Afld U V) e) ≤ S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7)) := by
    intro e
    refine (hexp _).trans ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (norm_Afld_lt hχ S hL U V h e).le hs.le
  have := absSU_hol_le hmul hinv _ q hU
  linarith

open Classical in
theorem Vof_eq (S : EventSetting F m hm1 c₁ χ₀ D) (B' : Field (Torus (F.side (m + 1))) (Lie N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.Vof B' V = iotaV (LinkOfCubeT S.o S.RY) (gaugeAct (S.g V) V)
      (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B')) := by
  funext e
  unfold EventSetting.Vof iotaV
  rfl

open Classical in
theorem hOf_eq (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    (fun B' => S.hOf B' V) = fun B' => F.energyAt (m + 1) hm1
      (iotaV (LinkOfCubeT S.o S.RY) (gaugeAct (S.g V) V) (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B'))) := by
  funext B'
  unfold EventSetting.hOf
  rw [Vof_eq]

/-! ## Rows of `K'^Λ` -/

theorem row_of_torusWnorm {L : ℕ+} {ν C : ℝ} (hν : 0 ≤ ν) {Kk : Link (Torus L) → Link (Torus L) → ℝ}
    (h : torusWnorm ν Kk ≤ ENNReal.ofReal C) (e : Link (Torus L)) :
    ∑ e', |Kk e e'| ≤ max C 0 := by
  have h1 : (∑ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kk e e'‖₊ : ℝ≥0∞)) ≤
      ENNReal.ofReal C :=
    (le_max_left _ _).trans ((le_iSup (fun e => max (∑ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) *
      (‖Kk e e'‖₊ : ℝ≥0∞)) (∑ e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) *
        (‖Kk e' e‖₊ : ℝ≥0∞))) e).trans h)
  have h2 : ENNReal.ofReal (∑ e', |Kk e e'|) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine le_trans (Finset.sum_le_sum fun e' _ => ?_) h1
    have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν * ldist e e')) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    calc ENNReal.ofReal |Kk e e'| = 1 * (‖Kk e e'‖₊ : ℝ≥0∞) := by
          rw [one_mul, ← Real.enorm_eq_ofReal_abs]; rfl
      _ ≤ _ := mul_le_mul_left he _
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h2) with h3 | h3
  · exact h3.trans (le_max_left _ _)
  · exact h3.trans (le_max_right _ _)

theorem primeT_rows (hFl : Fluctuation.Stmt N ε K) (hKF : KForm.Stmt N ε K) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (f : Link (Torus (F.side (m + 1)))),
      ∑ f', |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f f'| ≤ Cp := by
  obtain ⟨η₀, ν₀, hη, hη1, hν, hall⟩ := hKF
  obtain ⟨c, C, hc, hbody⟩ := hFl η₀ ν₀ hη hη1 hν
  refine ⟨max C 0, le_max_right _ _, fun F m hm1 f => ?_⟩
  have hVI := (hbody _ (hall F m hm1.prev).1).2.2.2.2.2 (F.side (m + 1)) (F.side m) (F.side_succ hm1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hW⟩ := hVI
  exact row_of_torusWnorm hc.le hW f

/-! ## Bounds of `f_i` and of its mean -/

theorem abs_fF_le {Lc Lf : ℕ+} (p : BlockParams) (f₀ : Link (Torus Lc)) {X : Lie N} (hX : ‖X‖ ≤ 1)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {r ρ : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ r) (hB : ‖B f₀‖ ≤ ρ) (hr : 0 ≤ r) :
    |fF p f₀ X A B| ≤ ρ + CT p * r := by
  unfold fF
  have h1 : |inner ℝ X (B f₀)| ≤ ρ :=
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg (B f₀)])
  have h2 : |∑ e : FreeT p.b Lf, TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1)| ≤ CT p * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfree : ∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1| ≤ CT p := by
      refine le_trans ?_ (sum_abs_TbT_le p Lc Lf f₀)
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => |TbT p Lc Lf f₀ e|)
        (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype fun e => ¬ inTreeT p.b e)))
        (fun _ _ _ => abs_nonneg _)
      simpa using this
    calc ∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1)|
        ≤ ∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1| * r := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg (A e.1), hA e.1])
      _ = (∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1|) * r := by rw [Finset.sum_mul]
      _ ≤ CT p * r := mul_le_mul_of_nonneg_right hfree hr
  calc |inner ℝ X (B f₀) - ∑ e : FreeT p.b Lf, TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1)|
      ≤ |inner ℝ X (B f₀)| + |∑ e : FreeT p.b Lf, TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1)| :=
        abs_sub _ _
    _ ≤ ρ + CT p * r := add_le_add h1 h2

theorem abs_Z_le {L : ℕ+} (Kk : Link (Torus L) → Link (Torus L) → ℝ) (f₀ : Link (Torus L))
    {X : Lie N} (hX : ‖X‖ ≤ 1) {B : Field (Torus L) (Lie N)} {ρ Cp : ℝ} (hB : ∀ f, ‖B f‖ ≤ ρ)
    (hρ : 0 ≤ ρ) (hrow : ∑ f, |Kk f₀ f| ≤ Cp) :
    |∑ f, Kk f₀ f * inner ℝ X (B f)| ≤ Cp * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ f, |Kk f₀ f * inner ℝ X (B f)| ≤ ∑ f, |Kk f₀ f| * ρ := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg (B f), hB f])
    _ = (∑ f, |Kk f₀ f|) * ρ := by rw [Finset.sum_mul]
    _ ≤ Cp * ρ := mul_le_mul_of_nonneg_right hrow hρ

/-! ## `Γ^Λ` is positive semidefinite (as in `Interpolation/Psd.lean`) -/

section Psd

open scoped Matrix

end Psd

end YMFlow.M1.Kcompare
