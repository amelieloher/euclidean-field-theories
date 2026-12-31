module

public import SigmaModel.Statements.Step.Assembly
import SigmaModel.Proofs.Step.InitialHalf.Budget
import SigmaModel.Proofs.Step.InitialHalf.Cover
import SigmaModel.Proofs.Step.InitialHalf.Agreement
import SigmaModel.Proofs.Step.InitialHalf.Covariance

/-!
# InitialDensityHalf

The lower half of the input interval, with the exact unnormalised density
and common plane weights (L1096–L1103 and L2142). The energy cost is valid
at equality in the lower endpoint.
-/

public section

namespace SigmaModel
namespace InitialHalf

private theorem zero_terms {G : Type} [AddCommGroup G] (T : Periods G) {n r M : ℕ}
    (hM : 0 < M) {u s δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : TermFamily ℝ n G).IsRegular T r M u s δ where
  scale_pos := hM
  supp _ _ _ h := absurd rfl h
  isLocal _ _ _ _ _ _ := rfl
  invariant _ _ _ _ _ := rfl
  smooth _ _ _ _ _ _ _ := contDiffAt_const
  bound := ⟨fun _ _ _ => 0, fun o P X => ⟨fun _ => 0, by simp, fun m _ q _ A _ => by
      change ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℝ)) 0 _‖ ≤ 0
      rw [iteratedFDeriv_fun_zero]; simp⟩, fun _ _ => by simpa using hδ⟩

private theorem zero_guard (S : StepGeometry)
    (hS : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    {sym : Finset (Bool × Bool × Bool)} (hsym : sym.Nonempty)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hR : 0 < S.rStar) :
    DensityGuard S 0 sym β u 0 where
  strength := hβ
  threshold := hu
  radius := hR
  symmetry := hsym
  coef := ⟨fun _ _ => 1, 0, by intro p hp; constructor <;> simp⟩
  rows := by
    intro μ
    refine summable_of_ne_finset_zero (s := {((0 : Site 0 0), μ)}) (fun p hp => ?_)
    have h : ¬ (p.1 = 0 ∧ μ = p.2) := by
      rintro ⟨h₁, h₂⟩
      exact hp (Finset.mem_singleton.mpr (Prod.ext h₁ h₂.symm))
    simp [hS, h]

end InitialHalf

open InitialHalf in
theorem InitialDensityHalf.proof : InitialDensityHalf.Stmt := by
  classical
  intro n S hn hd hs hc hR hS L P D hL hP
  obtain ⟨C, hC, hload⟩ := uniform_load_bound
  have hc' : 0 < S.c₀ / 8 := by linarith
  let A := max (2 * S.rStar + 4) ((686 + 64 * C) / (S.c₀ / 8))
  let H₀ := Real.exp A
  have hA : 2 * S.rStar + 4 ≤ A := le_max_left _ _
  have hA' : 0 < A := by linarith
  refine ⟨H₀, Real.one_lt_exp_iff.mpr hA', ?_⟩
  intro H β k hH hβ _
  let h := stepH n L H k
  let M := stepM n L H k
  let u := stepU n L H P k
  let p := stepP n L H P k
  let δ := stepDelta n L H D k
  let ω := stepW n L H P k
  have hh : H₀ ≤ h := hH.trans (stiffness_lower hn hL H k)
  have hh0 : 0 < h := (Real.exp_pos _).trans_le hh
  have hlog : A ≤ Real.log h := by
    simpa only [H₀, Real.log_exp] using Real.log_le_log (Real.exp_pos A) hh
  have hh1 : Real.exp 1 ≤ h := (Real.exp_le_exp.mpr (by linarith : 1 ≤ A)).trans hh
  obtain ⟨hp, hu, hM, hMp, hcost⟩ :=
    scale_bounds (n := n) (L := L) (H := H) (P := P) (k := k) hh1 hP hβ
  have hx : 4 ≤ Real.log h := by linarith
  have hM2 : 2 ≤ M := by
    have hceil : Real.log h ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
    have : (2 : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have hp' : Real.log h ≤ p := by
    have hx' : 1 ≤ Real.log h := by linarith
    simpa only [p, stepP, h, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx' hP
  have hlarge : 686 + 64 * C ≤ S.c₀ / 8 * p := by
    have ha : (686 + 64 * C) / (S.c₀ / 8) ≤ A := le_max_right _ _
    calc
      _ ≤ p * (S.c₀ / 8) := (div_le_iff₀ hc').mp (ha.trans (hlog.trans hp'))
      _ = _ := mul_comm _ _
  have hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ) :=
    mask_range hp hR ((Real.exp_le_exp.mpr hA).trans hh)
  have hβ0 : 0 < β := (show 0 < h / 2 by positivity).trans_le hβ
  have hδ : 0 ≤ δ := by
    unfold δ stepDelta
    exact div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log h) _) (by positivity)
  let K : WeightFamily ℝ n Lattice := weight Periods.plane S M u β
  have reg (G : Type) [AddCommGroup G] (T : Periods G) :
      (weight T S M u β : WeightFamily ℝ n G).IsRegular T M u 64 ω :=
    weight_regular T S hM2 hd hs hc hβ0.le hu.le hcost hp hMp hC hlarge
      (fun J hJ => hload G T M J hM hJ)
  refine ⟨K, ?_, ?_⟩
  · refine ⟨zero_terms Periods.plane (by omega) hδ, reg Lattice Periods.plane, ?_, ?_, ?_⟩
    · intro a o P J q
      refine ⟨rfl, ?_⟩
      dsimp [K]
      convert weight_translate S M u β a P J q using 4
    · intro g hg o P J q
      refine ⟨rfl, ?_⟩
      dsimp [K]
      convert weight_square S M u β g P J q using 4
    · intro o P X e v hv
      exact ⟨rfl, by
        change iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) 0 = 0
        exact iteratedDeriv_fun_const_zero⟩
  · intro sym G _ _ T w hsym hw hT
    refine ⟨0, weight T S M u β, zero_terms T (by omega) hδ, reg G T, ?_,
      zero_guard S hS hsym hβ0 hu hR, ?_⟩
    · intro P J hP hJ q
      exact ⟨fun _ _ => rfl, weight_agrees T hw hM hT S u β hR hu hm P J hP hJ q⟩
    · exact density_identity T S hS hc hR hu hm sym

end SigmaModel
