module

public import YMFlow.M3.Proofs.Annulus.Piece
public import YMFlow.Lib.Taylor.Taylor04

/-!
# l.annulus, helper: the line data of `𝒢_R` (l.kernels (i), B:976-978)

In transport frames, at displacements `|z| ≥ 1`, `[tʲ]𝒢_R = [tʲ]G̊_R + FG_j` (`IsFundSol` (i)). The line data
`FGmain` has `BdT OL (-2) 1` and agrees with the lattice frames on `OL R` (`R ≥ 32`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

/-- The remainders of l.kernels (i) for `𝒢_R`. -/
abbrev FGRem (N : ℕ) : Type := Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- **The line data of `𝒢_R`**: `[tʲ]G̊_R(z) + FG_j(z)`. -/
def FGmain (X : Lie N) (FG : FGRem N) : LineDataD N :=
  fun i i' _ R w γ ρ => T3.mk fun j => taylorCoeff j (fun t => Gcirc X t R i i' w.2 γ ρ) + FG j i i' γ ρ w.2

lemma bdR_Gcirc (X : Lie N) (i i' : Dir) (j : ℕ) (γ ρ : LieIdx N) :
    BdR OL (-2 + 2 * (j : ℤ)) 0 (fun R w => taylorCoeff j (fun t => Gcirc X t R i i' w.2 γ ρ)) :=
  (BdR.lineM (L := fun t R y => Gcirc X t R i i' y) (m := 2) (fun t _ w hR _ => Gcirc_scale X t hR i i' w)
    (fun _ hp => sm_Gcirc X one_ne_zero i i' hp) (a := 1 / 23) (b := 10) (by norm_num) j γ ρ).snd ⟨rfl, rfl⟩

lemma bdT_FGmain (X : Lie N) {FG : FGRem N} (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β))
    (i i' : Dir) (b : Fin 3) (γ ρ : LieIdx N) : BdT OL (-2) 1 (fun R w => FGmain X FG i i' b R w γ ρ) := by
  intro n
  have h1 := (bdR_Gcirc X i i' n γ ρ).mono le_rfl (Nat.zero_le 1)
  have h2 := ((BdR.fund (hFG n i i' γ ρ) (a := 1 / 23) (b := 10) (by norm_num)).snd ⟨rfl, rfl⟩).mono
    (e' := -2 + 2 * ((n : ℕ) : ℤ)) (by omega) le_rfl
  exact (h1.add h2).congr fun R _ w _ => rfl

lemma cda_Gcirc_t (X : Lie N) {R : ℝ} (hR : R ≠ 0) (i i' : Dir) {z : Dir → ℝ} (hz : z ≠ 0) (γ ρ : LieIdx N)
    (t : ℝ) : ContDiffAt ℝ ∞ (fun t => Gcirc X t R i i' z γ ρ) t :=
  (sm_Gcirc X hR i i' (p := (t, 0, z)) hz γ ρ).comp t (f := fun t : ℝ => ((t, 0, z) : P3)) (by fun_prop)

/-- **Agreement** of `𝒢_R` with `FGmain` on the region of a line. -/
lemma agree_main {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {FG : FGRem N}
    (hFG : ∀ (j : Fin 3) R, 2 ≤ R → ∀ (e e' : Link ℤ) α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((G R).frame X linkSites linkSites t e e' -
        Gcirc X t R e.2 e'.2 (midpt e - midpt e')) α β) = FG j e.2 e'.2 α β (midpt e - midpt e'))
    {R : ℝ} (hR : 32 ≤ R) : AgreeR X R (fun _ _ => G R) (FGmain X FG) := by
  intro x b e f γ ρ hO
  have hz : 1 ≤ enorm4 (midpt e - midpt f) := by have := hO.2.2.1; linarith
  have hz0 : midpt e - midpt f ≠ 0 := ne_zero_of_enorm4 (by linarith)
  refine T3.ext fun j => ?_
  rw [tT_apply]
  simp only [FGmain, T3.mk_apply]
  rw [← hFG j R (by linarith) e f γ ρ hz]
  simp only [Matrix.sub_apply]
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField (contDiff_frame X linkSites linkSites (G R) e f γ ρ).contDiffAt
    ((cda_Gcirc_t X (by linarith) e.2 f.2 hz0 γ ρ 0).of_le (WithTop.coe_le_coe.2 le_top))]
  ring

end YMFlow.M3.Proofs.Annulus
