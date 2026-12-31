module

public import YMFlow.M1.Proofs.Kcompare.NearPt
public import YMFlow.M1.Proofs.Kcompare.NearAux
public import YMFlow.M1.Proofs.Kcompare.Integ
public import YMFlow.M1.Proofs.Kcompare.Geom
public import YMFlow.M1.Proofs.Kcompare.Poly
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc20

/-!
# Kcompare, helper: integration of the pointwise bound over `𝒰` (Step 4 of the note)

In one setting with centre `o = e₁`, the constant `|K'^Λ(e₁,e₂) - (β'/α)K̃^Λ(e₁,e₂)|` is at most the
constant of the pointwise bound plus the coefficients times the `L¹(𝒰)` bounds of the error
functions (Statements 6.14, 6.15 and 5.10).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_fF_joint {Lc Lf : ℕ+} (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) :
    Measurable (fun q : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => fF p f₀ X q.1 q.2) := by
  unfold fF
  refine Continuous.measurable ?_
  refine (continuous_const.inner ((continuous_apply f₀).comp continuous_snd)).sub ?_
  exact continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_const.inner ((continuous_apply e.1).comp continuous_fst))

theorem meas_ZExp1 (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ) :
    Measurable (fun V => F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params f₀ X M)) (S.Bfld V)) := by
  simp only [ZExp_polyF]
  refine measurable_const.mul (Finset.measurable_sum _ fun f _ => measurable_const.mul ?_)
  have h1 : Measurable (fun B : Field (Torus (F.side (m + 1))) (Lie N) => inner ℝ X (B f)) :=
    (continuous_const.inner (continuous_apply f)).measurable
  have h2 := h1.comp (Lib.Misc.measurable_Bfld hL S)
  exact h2

theorem meas_avg1 (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ) :
    Measurable (fun V => S.avg (localEval (polyF (Lf := F.side m) K.params f₀ X M)) V) := by
  refine Lib.Misc.measurable_avg hL hχ.1.continuous S _ ?_
  have he : (fun q : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      localEval (polyF (Lf := F.side m) K.params f₀ X M) q.1 q.2) =
      fun q => M⁻¹ * fF K.params f₀ X q.1 q.2 :=
    funext fun q => localEval_polyF _ _ _ _ _ _
  rw [he]
  exact measurable_const.mul (measurable_fF_joint _ _ _)

theorem meas_avg2 (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f₁ f₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ) :
    Measurable (fun V => S.avg (localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M)) V) := by
  refine Lib.Misc.measurable_avg hL hχ.1.continuous S _ ?_
  have he : (fun q : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M) q.1 q.2) =
      fun q => M⁻¹ * fF K.params f₁ X q.1 q.2 * (M⁻¹ * fF K.params f₂ X q.1 q.2) :=
    funext fun q => localEval_polyF2 _ _ _ _ _ _ _
  rw [he]
  exact (measurable_const.mul (measurable_fF_joint _ _ _)).mul
    (measurable_const.mul (measurable_fF_joint _ _ _))

theorem errZ_meas (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef)
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (M : ℝ)
    (hcsm : AEMeasurable (coordSum F m hm1 e₁ e₂) (F.law (m + 1) hm1)) (j : Fin 5) :
    AEMeasurable (errZ S e₁ e₂ M j) (F.law (m + 1) hm1) := by
  fin_cases j
  · have h := (Lib.Misc.measurable_avg hL hχ.1.continuous S (fun _ _ => (1 : ℝ)) measurable_const).sub_const 1
    exact h.aemeasurable
  · have hZ : (fun V => F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M))
        (S.Bfld V)) = fun V =>
        F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₁ S.Xstar M)) (S.Bfld V) *
          F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params e₂ S.Xstar M)) (S.Bfld V) +
        M⁻¹ * M⁻¹ * (‖S.Xstar‖ ^ 2 * ((if e₁ = e₂ then 1 else 0) -
          primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂)) :=
      funext fun V => ZExp_polyF2 F m hm1 hpsd e₁ e₂ S.Xstar M (S.Bfld V)
    have h2 : Measurable (fun V => F.ZExp m hm1
        (localEval (polyF2 (Lf := F.side m) K.params e₁ e₂ S.Xstar M)) (S.Bfld V)) := by
      rw [hZ]
      exact ((meas_ZExp1 hL S e₁ S.Xstar M).mul (meas_ZExp1 hL S e₂ S.Xstar M)).add_const _
    exact ((meas_avg2 hL hχ S e₁ e₂ S.Xstar M).sub h2).aemeasurable
  · exact ((meas_avg1 hL hχ S e₁ S.Xstar M).sub (meas_ZExp1 hL S e₁ S.Xstar M)).aemeasurable
  · exact ((meas_avg1 hL hχ S e₂ S.Xstar M).sub (meas_ZExp1 hL S e₂ S.Xstar M)).aemeasurable
  · exact hcsm

theorem admissible_pair (S : EventSetting F m hm1 c₁ χ₀ D) {e₁ e₂ : Link (Torus (F.side (m + 1)))}
    (he₁ : e₁.1 = S.o) (he₂ : (pdist e₁.1 e₂.1 : ℝ) ≤ Real.log (F.βs m) ^ 4)
    (hRY : Real.log (F.βs m) ^ 4 ≤ (S.RY : ℝ)) :
    AdmissibleCentres S.o S.RY (F.βs m) {e₁.1, e₂.1} := by
  have hl0 : (0 : ℝ) ≤ Real.log (F.βs m) ^ 4 := le_trans (by positivity) he₂
  refine ⟨Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp), fun y hy => ?_⟩
  have hb : (pdist y S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 := by
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h, he₁, Lib.LatticeSym.pdist_self]; simpa using hl0
    · rw [Finset.mem_singleton.1 h, ← he₁, Lib.LatticeSym.pdist_comm]; exact he₂
  refine ⟨Lib.LatticeSym.inCube_of_pdist ?_, hb⟩
  exact_mod_cast hb.trans hRY

theorem errK_nonneg {M E P₀ PZ CE s : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hP : 0 ≤ P₀) (hPZ : 0 ≤ PZ)
    (hCE : 0 ≤ CE) (j : Fin 5) : 0 ≤ errK M E P₀ PZ CE s j := by
  fin_cases j
  · exact zero_le_one
  · exact sq_nonneg M
  · exact mul_nonneg hM (add_nonneg hP hE)
  · exact mul_nonneg hPZ hM
  · exact mul_nonneg hCE (sq_nonneg s)

theorem vec5_nonneg {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (j : Fin 5) : 0 ≤ (![a, b, c, d, e] : Fin 5 → ℝ) j := by
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

end YMFlow.M1.Kcompare
