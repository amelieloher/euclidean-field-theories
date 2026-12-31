module

public import YMFlow.M3.Proofs.Compositions.Gain
import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor37
import YMFlow.Lib.Torus.Torus09

/-!
# l.compositions, helper: products with a lead (clause 3)

`F = (F - L) + L` with `L = leadK(|s|χF_i)`: `F - L` is `O_{a-2}` (`F - leadL` is, and the lead cut off by `ψ` is
in every class), so `J(F - L)` is `O_{a-2}` by the closure; the coefficients of `JL` are `Ψ_j` with
`G_k = |s'|χF_{i'}`, which gain `W^{-1}` or `W^{-2}` (`Gain`). If `J` reproduces the affine fields, `JL` has the lead
`leadK(|s|χF_i)`, which is `leadL` up to the lead cut off by `ψ`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ} {S S' : Type}

theorem fc_sub' (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (A B : TKer N S S') (j : Fin 3) (s : S)
    (s' : S') : Lib.Taylor.fc X dS dS' (A - B) j s s' = Lib.Taylor.fc X dS dS' A j s s' - Lib.Taylor.fc X dS dS' B j s s' := by
  simp only [Lib.Taylor.fc]
  rw [show (fun t => (A - B).frame X dS dS' t s s') = fun t => A.frame X dS dS' t s s' - B.frame X dS dS' t s s'
    from funext fun t => Lib.Gaussian.frame_sub X dS dS' A B t s s']
  exact Lib.Taylor.tcM_sub (Lib.Taylor.smM_frame X dS dS' A s s') (Lib.Taylor.smM_frame X dS dS' B s s') (by omega)

/-- The lead functions cut off by `χ`. -/
def PhiC (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (R : ℝ) : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ :=
  fun k o τ γ β w => Lib.Resolvent.chi w * Fl o R k τ γ β w

theorem fc_leadC (X : Lie N) (b : ℕ) (κ₀ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (k : Fin 3) (s' : κ₀.Ty) (s'' : κ'.Ty) (γ β : LieIdx N) :
    Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) (Lib.Resolvent.leadK X b κ₀ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ₀ κ' Fl R)) k s' s'' γ β =
      Gof b κ₀ κ' (PhiC Fl R) k s' s'' γ β ((κ₀.sites b).pos s' - (κ'.sites b).pos s'') := by
  rw [Lib.Resolvent.fc_leadK]
  rfl

/-- **The data of the cut lead functions.** -/
theorem leadSetup {X : Lie N} {a : ℤ}
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hFl : Compositions.IsLeadFun X a Fl) :
    ∃ C : ℝ, ∃ Kp : Fin 3 → ℕ → ℝ, 0 ≤ C ∧ (∀ k q, 0 ≤ Kp k q) ∧ ∀ R : ℝ, 2 ≤ R →
      (∀ o j τ y, Commute (Matrix.of fun α β => Fl o R j τ α β y) (adMat X)) ∧
      ∀ (k : Fin 3) o τ γ β, Lib.Resolvent.DBound ((a : ℝ) - 4 + 2 * (k : ℕ)) C R (Kp k) (PhiC Fl R k o τ γ β) := by
  obtain ⟨C, Cq, hC1, hCq, hF⟩ := Lib.Resolvent.leadData hFl
  obtain ⟨A, hA0, hA⟩ := Lib.Resolvent.chi_bound
  refine ⟨C, fun k => Lib.Resolvent.chiK A Cq ((a : ℝ) - 4 + 2 * (k : ℕ)) C, by linarith, fun k q =>
    Finset.sum_nonneg fun i _ => by have := hA0 i; have := hCq (q - i); positivity,
    fun R hR => ⟨fun o j τ y => (hF o R j τ hR).1 y, fun k o τ γ β => ?_⟩⟩
  have h := (hF o R k τ hR).2 γ β
  exact Lib.Resolvent.dbound_chi_mul hR (by linarith) hCq h.1 h.2.2 hA0 hA

/-- **Clause 3 of l.compositions.** -/
theorem lead_left (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (a : ℤ) (J : TKer N κ.Ty κ₀.Ty)
    (hJE : J.ExpDecay X (κ.sites b) (κ₀.sites b)) (hJM : J.CommMagnetic X (κ.sites b) (κ₀.sites b))
    (hJC : J.CommColourX X) (F : ℝ → TKer N κ₀.Ty κ'.Ty)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hFl : Compositions.IsLeadFun X a Fl)
    (hF : IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) a F)
    (hF2 : IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) (a - 2)
      (fun R => F R - Compositions.leadL b X κ₀ κ' Fl R)) :
    (∀ R : ℝ, 2 ≤ R → J.MulSummable (F R)) ∧
    ((∀ c, J.MapsAtZero (Compositions.jAffine b κ₀ c 0) 0) →
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 1) (fun R => J.mul (F R))) ∧
    ((∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) 0) →
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 2) (fun R => J.mul (F R))) ∧
    ((∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) (Compositions.jAffine b κ c d)) →
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 2)
        (fun R => J.mul (F R) - Compositions.leadL b X κ κ' Fl R)) := by
  obtain ⟨C, Kp, hC, hKp, hL⟩ := leadSetup hFl
  obtain ⟨CJ, cJ, hCJ, hcJ, hJ⟩ := jDecay_of hJE
  set L : ℝ → TKer N κ₀.Ty κ'.Ty := fun R => Lib.Resolvent.leadK X b κ₀ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ₀ κ' Fl R) with hLd
  have hH : ∀ R : ℝ, 2 ≤ R → GHyp X b κ κ₀ J R C ((a : ℝ) - 4) CJ cJ Kp (PhiC Fl R) := fun R hR =>
    ⟨hb, hR, hC, (hL R hR).2, hKp, hCJ, hcJ, hJ⟩
  have hLs : ∀ R : ℝ, 2 ≤ R → J.MulSummable (L R) := fun R hR =>
    mulSummable_of_G X hb κ κ₀ κ' J (L R) (Gof b κ₀ κ' (PhiC Fl R)) hR hC
      (fun k s' r γ β => (hH R hR).dbound_G k s' r γ β) hKp hCJ hcJ hJ
      (fun k s' s'' γ β => fc_leadC X b κ₀ κ' Fl R k s' s'' γ β)
  have hJLc : ∀ R : ℝ, 2 ≤ R → (J.mul (L R)).CommMagnetic X (κ.sites b) (κ'.sites b) ∧
      (J.mul (L R)).CommColourX X := fun R hR =>
    Lib.Resolvent.comm_mul hb hJM hJC (Lib.Resolvent.comm_leadC hb Lib.Resolvent.chi (hL R hR).1).1 (Lib.Resolvent.comm_leadC hb Lib.Resolvent.chi (hL R hR).1).2 (hLs R hR)
  have hrep : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r s'' α β, κ'.typ b s'' = κ'.typ b r →
      Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (J.mul (L R)) j s s'' α β =
        Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β ((κ.sites b).pos s - (κ'.sites b).pos s'') :=
    fun R hR j s r s'' α β h => fc_mul_eq_psi X hb κ κ₀ κ' J (L R) (Gof b κ₀ κ' (PhiC Fl R)) hR hC
      (fun k s' r γ β => (hH R hR).dbound_G k s' r γ β) hKp hCJ hcJ hJ hJC (hLs R hR)
      (fun k s' s'' h' γ β => by rw [fc_leadC]; simp only [Gof, h']) j s h α β
  have hFL : IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) (a - 2) (fun R => F R - L R) := by
    refine Lib.Resolvent.isClassO_congr (fun R hR => ?_)
      (Lib.Resolvent.isClassO_add hF2 (Lib.Resolvent.isClassO_short (κ := κ₀) (κ' := κ') hb hFl (a - 2)))
    simp only [hLd]
    rw [Lib.Resolvent.leadL_eq, ← lamL_sub_lamC, ← Lib.Resolvent.leadK_sub]
    abel
  obtain ⟨hsFL, hJFL⟩ := closure_left X hb κ κ₀ κ' (a - 2) J hJE hJM hJC _ hFL
  have hsplit : ∀ R : ℝ, 2 ≤ R → J.mul (F R - L R) + J.mul (L R) = J.mul (F R) := fun R hR => by
    rw [← Lib.Resolvent.mul_add_ker (hsFL R hR) (hLs R hR), sub_add_cancel]
  refine ⟨(closure_left X hb κ κ₀ κ' a J hJE hJM hJC F hF).1, fun hA => ?_, fun hB => ?_, fun hR' => ?_⟩
  · have hK := constMom_of J hA
    have hΨ : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r α β,
        ContDiff ℝ ∞ (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) ∧ ∀ (q : ℕ) w,
          ‖iteratedFDeriv ℝ q (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) w‖ ≤
            PA X κ₀ hb hcJ CJ ((a : ℝ) - 4) C Kp q * Lib.Series.Wt w ^ (((a - 1 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - q) *
              Lib.Series.LRw R w ^ C := by
      intro R hR j s r α β
      have hg := (hH R hR).gainA (κ' := κ') hK j s r α β
      refine ⟨hg.1, fun q w => ?_⟩
      have ex : ((a - 1 : ℤ) : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - q = (a : ℝ) - 4 + 2 * (j : ℕ) - 1 - q := by
        push_cast; ring
      rw [ex]
      exact hg.2 q w
    have hJL := Lib.Resolvent.isClassO_of_psi X hb κ κ' (a - 1) (fun R => J.mul (L R)) hJLc
      (fun R j s r α β => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) hC _
      (PA_nonneg hCJ hKp) hΨ hrep
    exact Lib.Resolvent.isClassO_congr hsplit (Lib.Resolvent.isClassO_add (Lib.Resolvent.isClassO_mono (by omega) hJFL) hJL)
  · have hK := affMom_zero J hB
    have hΨ : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r α β,
        ContDiff ℝ ∞ (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) ∧ ∀ (q : ℕ) w,
          ‖iteratedFDeriv ℝ q (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) w‖ ≤
            PB X κ₀ hb hcJ CJ ((a : ℝ) - 4) C Kp q * Lib.Series.Wt w ^ (((a - 2 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - q) *
              Lib.Series.LRw R w ^ C := by
      intro R hR j s r α β
      have hg := (hH R hR).gainB (κ' := κ') hK j s r α β
      have e : (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β w -
          0 * κ.len b s * PhiC Fl R j (κ.dir s) (κ'.typ b r) α β w) =
          Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β := by
        funext w; ring
      rw [e] at hg
      refine ⟨hg.1, fun q w => ?_⟩
      have ex : ((a - 2 : ℤ) : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - q = (a : ℝ) - 4 + 2 * (j : ℕ) - 2 - q := by
        push_cast; ring
      rw [ex]
      exact hg.2 q w
    have hJL := Lib.Resolvent.isClassO_of_psi X hb κ κ' (a - 2) (fun R => J.mul (L R)) hJLc
      (fun R j s r α β => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β) hC _
      (PB_nonneg hCJ hKp) hΨ hrep
    exact Lib.Resolvent.isClassO_congr hsplit (Lib.Resolvent.isClassO_add hJFL hJL)
  · have hK := affMom_one J hR'
    have hΨ : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r α β,
        ContDiff ℝ ∞ (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β w -
          1 * κ.len b s * PhiC Fl R j (κ.dir s) (κ'.typ b r) α β w) ∧ ∀ (q : ℕ) w,
          ‖iteratedFDeriv ℝ q (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β w -
            1 * κ.len b s * PhiC Fl R j (κ.dir s) (κ'.typ b r) α β w) w‖ ≤
            PB X κ₀ hb hcJ CJ ((a : ℝ) - 4) C Kp q * Lib.Series.Wt w ^ (((a - 2 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - q) *
              Lib.Series.LRw R w ^ C := by
      intro R hR j s r α β
      have hg := (hH R hR).gainB (κ' := κ') hK j s r α β
      refine ⟨hg.1, fun q w => ?_⟩
      have ex : ((a - 2 : ℤ) : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - q = (a : ℝ) - 4 + 2 * (j : ℕ) - 2 - q := by
        push_cast; ring
      rw [ex]
      exact hg.2 q w
    have hcomm : ∀ R : ℝ, 2 ≤ R →
        (J.mul (L R) - Lib.Resolvent.leadK X b κ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ κ' Fl R)).CommMagnetic X (κ.sites b) (κ'.sites b) ∧
          (J.mul (L R) - Lib.Resolvent.leadK X b κ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ κ' Fl R)).CommColourX X := fun R hR =>
      ⟨Lib.Torus.commMagnetic_sub (hJLc R hR).1 (Lib.Resolvent.comm_leadC hb Lib.Resolvent.chi (hL R hR).1).1,
        Lib.Misc.commColourX_sub (hJLc R hR).2 (Lib.Resolvent.comm_leadC hb Lib.Resolvent.chi (hL R hR).1).2⟩
    have hrep' : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r s'' α β, κ'.typ b s'' = κ'.typ b r →
        Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (J.mul (L R) - Lib.Resolvent.leadK X b κ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ κ' Fl R)) j s s'' α β =
          Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β ((κ.sites b).pos s - (κ'.sites b).pos s'') -
            1 * κ.len b s * PhiC Fl R j (κ.dir s) (κ'.typ b r) α β ((κ.sites b).pos s - (κ'.sites b).pos s'') := by
      intro R hR j s r s'' α β h
      rw [fc_sub', Matrix.sub_apply, hrep R hR j s r s'' α β h, Lib.Resolvent.fc_leadK]
      simp only [Lib.Resolvent.lamC, Matrix.of_apply, PhiC, h]
      ring
    have hJLC := Lib.Resolvent.isClassO_of_psi X hb κ κ' (a - 2)
      (fun R => J.mul (L R) - Lib.Resolvent.leadK X b κ κ' (Lib.Resolvent.lamC Lib.Resolvent.chi b κ κ' Fl R)) hcomm
      (fun R j s r α β w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' (PhiC Fl R)) j s r α β w -
        1 * κ.len b s * PhiC Fl R j (κ.dir s) (κ'.typ b r) α β w) hC _ (PB_nonneg hCJ hKp) hΨ hrep'
    refine Lib.Resolvent.isClassO_congr (fun R hR => ?_)
      (Lib.Resolvent.isClassO_sub (Lib.Resolvent.isClassO_add hJFL hJLC) (Lib.Resolvent.isClassO_short (κ := κ) (κ' := κ') hb hFl (a - 2)))
    rw [← hsplit R hR, Lib.Resolvent.leadL_eq, ← lamL_sub_lamC, ← Lib.Resolvent.leadK_sub]
    abel

end YMFlow.M3.Proofs.Compositions
