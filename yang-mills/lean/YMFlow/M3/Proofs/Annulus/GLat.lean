module

public import YMFlow.M3.Proofs.Annulus.GMainPt
public import YMFlow.M3.Proofs.Annulus.MainLines

/-!
# l.annulus, helper: the ghost integrand and its lattice sum (B:984-986)

`latSum_fun`: `latSum_le` with a global bound of the third derivatives. `bdT_loopT`: the loop of three families of
power series with bounds `BdT`. `ghostF`: `ψ·[t²]gCont`, with `BdR (OA (1/8) 8) (-4) 0` (`bdR_ghostF`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

/-- **The lattice sum of a function on `ℝ⁴`** with bounded third derivatives. -/
lemma latSum_fun {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) {ρ B₃ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ y, ρ < ‖y‖ → f y = 0) (hB3 : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ B₃) (c : Dir → ℝ) :
    |∑' v : Pt ℤ, f (ptR v + c) - ∫ y, f y| ≤ 4 * ((2 * ρ + 3) ^ 4 * B₃) := by
  have hg : ContDiff ℝ 3 (fun p : Sp ℝ ℝ => f p.1) := hf.comp contDiff_fst
  have hB : ∀ p : Sp ℝ ℝ, ‖iteratedFDeriv ℝ 3 (fun p : Sp ℝ ℝ => f p.1) p‖ ≤ B₃ := fun p => by
    have e : (fun p : Sp ℝ ℝ => f p.1) = f ∘ (ContinuousLinearMap.fst ℝ (Dir → ℝ) (ℝ × ℝ)) := rfl
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf p le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _i : Fin 3, ‖ContinuousLinearMap.fst ℝ (Dir → ℝ) (ℝ × ℝ)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _
    calc ‖iteratedFDeriv ℝ 3 f ((ContinuousLinearMap.fst ℝ (Dir → ℝ) (ℝ × ℝ)) p)‖ *
          ∏ _i : Fin 3, ‖ContinuousLinearMap.fst ℝ (Dir → ℝ) (ℝ × ℝ)‖ ≤ B₃ * 1 :=
          mul_le_mul (hB3 _) h1 (by positivity) ((norm_nonneg _).trans (hB3 0))
      _ = B₃ := mul_one _
  exact latSum_pair hg hρ (fun p hp => hsupp p.1 hp) hB (0 : ℝ) (0 : ℝ) c

/-- The entries of a continuum line as power series. -/
lemma bdT_line {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N} (hL : CLine m L) (α β : LieIdx N) :
    BdT (OA (1 / 8) 8) (-(m : ℤ)) 0 (fun R y => tM (fun t => L t R y) α β) := fun n =>
  hL.2 n α β

lemma isOpen_OA' : ∀ R : ℝ, 32 ≤ R → IsOpen (OA (1 / 8) 8 R) := fun R _ => isOpen_OA _ _ R

/-- **The loop of three families** with bounds `BdT`. -/
lemma bdT_loopT {O : ℝ → Set (Dir → ℝ)} (hO : ∀ R, 32 ≤ R → IsOpen (O R)) {e₃ e₂ e₁ : ℤ}
    {F A₂ A₁ : ℝ → (Dir → ℝ) → TM N} (h₃ : ∀ a b, BdT O e₃ 0 (fun R y => F R y a b))
    (h₂ : ∀ a b, BdT O e₂ 0 (fun R y => A₂ R y a b)) (h₁ : ∀ a b, BdT O e₁ 0 (fun R y => A₁ R y a b)) :
    BdT O (e₃ + (e₂ + e₁)) 0 (fun R y => loopT (F R y) (A₂ R y) (A₁ R y)) := by
  unfold loopT trT
  refine BdT.smul (BdT.sum _ hO fun γ _ => BdT.sum _ hO fun ε _ => ?_) _
  refine (BdT.mul (h₃ γ ε) (BdT.sum _ hO fun β₁ _ => BdT.sum _ hO fun α₂ _ => BdT.sum _ hO fun β₂ _ =>
    BdT.sum _ hO fun α₁ _ => BdT.smul (BdT.mul (h₂ α₂ β₂) (h₁ α₁ β₁)) _))

lemma cline_Ncirc_neg (X : Lie N) (a : Dir) : CLine 3 (fun t R y => Ncirc X t R a (-y)) := by
  refine cline_of (fun t R w hR hw => ?_) fun R hR p hp => ?_
  · rw [← smul_neg]; exact Ncirc_scale X t hR a (neg_ne_zero.2 hw)
  · have h := sm_Ncirc X hR a (p := (p.1, p.2.1, -p.2.2)) (neg_ne_zero.2 hp)
    exact h.comp (g := fun q : P3 => (q.1, q.2.1, -q.2.2)) (by fun_prop) rfl

/-- The ghost integrand of one pair of directions. -/
def ghostF (χ : ℝ → ℝ) (X : Lie N) (a d : Dir) (R : ℝ) (y : Dir → ℝ) : ℝ :=
  psi1 χ R y * taylorCoeff 2 (gCont X R a d y)

lemma ghostF_eq (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) {y : Dir → ℝ} (hy : y ≠ 0) :
    taylorCoeff 2 (gCont X R a d y) =
      loopT (tM fun t => Gcirc X t R a d y) (tM fun t => Ncirc X t R d y) (tM fun t => Ncirc X t R a (-y)) 2 := by
  have := tT_loop ((cline_Gcirc X a d).1 R hR y hy) ((cline_Ncirc X d).1 R hR y hy)
    ((cline_Ncirc_neg X a).1 R hR y hy)
  rw [← this]; rfl

lemma bdR_ghostF (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) : BdR (OA (1 / 8) 8) (-4) 0 (ghostF χ X a d) := by
  have hψ : BdR (OA (1 / 8) 8) 0 0 (psi1 χ) := (bdR_psi1 hχ).mono_set isOpen_OA' fun R _ y hy =>
    ⟨by have := hy.1; linarith [(by positivity : (0 : ℝ) ≤ R)], by have := hy.2; linarith⟩
  have hL := bdT_loopT isOpen_OA' (fun α β => bdT_line (cline_Gcirc X a d) α β)
    (fun α β => bdT_line (cline_Ncirc X d) α β) (fun α β => bdT_line (cline_Ncirc_neg X a) α β)
  have h2 := ((hψ.mul (hL 2)).of_eq (e' := -4) (by push_cast; norm_num)).of_eqk (k' := 0) (by norm_num)
  refine h2.congr fun R hR y hy => ?_
  have hy0 : y ≠ 0 := ne_zero_of_enorm4 ((by positivity : (0 : ℝ) < 1 / 8 * R).trans hy.1)
  simp only [ghostF, ghostF_eq X a d hR hy0]

end YMFlow.M3.Proofs.Annulus
