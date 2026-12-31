module

public import SigmaModel.Proofs.Obs.Initial.Prefix
public import SigmaModel.Proofs.Obs.Initial.GeneralCounting
public import SigmaModel.Proofs.Obs.Initial.GeneralIdentity
public import SigmaModel.Proofs.Obs.Initial.GeneralAgreement

/-!
# InitialDensity (paper L1096–L1103)

The scalar and smooth terms vanish, and the component weights are common to the plane
and to all sufficiently long quotients.
-/

public section

open scoped Classical

namespace SigmaModel.InitialGeneral

private theorem zero_regular {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    {M : ℕ} (hM : 0 < M) (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    TermFamily.IsRegular (0 : TermFamily ℝ n G) T 8 M u 64 δ where
  scale_pos := hM
  supp o P X h := absurd rfl h
  isLocal o P X := fun _ _ _ => rfl
  invariant o P X g q := rfl
  smooth o P X q hq m A := contDiffAt_const
  bound := by
    refine ⟨0, fun o P X => ⟨0, by simp, fun m hm q hq A hA => ?_⟩,
      fun o S => by simpa using hδ⟩
    change ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℝ)) 0
      (fun j => Pi.single j 1)‖ ≤ 0
    rw [iteratedFDeriv_fun_zero]
    simp

private theorem zero_guard (S : StepGeometry) (hR : 0 < S.rStar) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) {sym : Finset (Bool × Bool × Bool)} (hsym : sym.Nonempty)
    (hE : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0) :
    DensityGuard S 0 sym β u 0 where
  strength := hβ
  threshold := hu
  radius := hR
  symmetry := hsym
  coef := by
    refine ⟨fun _ _ => 1, 0, fun p hp => ⟨by norm_num, ?_⟩⟩
    intro X
    simp
  rows μ := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset (Site 0 0)) ×ˢ
      (Finset.univ : Finset (Fin 2))) ?_
    intro p hp
    have hy : p.1 ≠ 0 := by
      rw [Finset.mem_product] at hp
      simpa only [Finset.mem_singleton, Finset.mem_univ, and_true] using hp
    simp [hE, hy]

private theorem prove : InitialDensity.Stmt := by
  intro n S hn hd hd' hc hR hE L P D hL hP
  obtain ⟨H₀, hH1, hsc⟩ := InitialSquare.scales hR hP
  refine ⟨H₀, hH1, fun H β k hH hβ => ?_⟩
  set X := stepH n L H k with hX
  have hXH : H ≤ X := InitialSquare.stepH_ge hn H k
  obtain ⟨hu, hM, hlog, hκ⟩ := hsc X (hH.trans hXH)
  have hX0 : 0 < X := by linarith
  have hβ0 : 0 < β := by linarith
  set M := stepM n L H k with hMdef
  set u := stepU n L H P k with hudef
  have hM13 : 13 ≤ M := hM
  have hlog' : S.rStar * Real.log (2 / u) + 2 ≤ (M : ℝ) := hlog
  have hδ : 0 ≤ stepDelta n L H D k :=
    div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (pow_nonneg hX0.le _)
  have hbu : (Real.log X ^ P) ^ 2 ≤ β * u ^ 2 := by
    have : u ^ 2 = (Real.log X ^ P) ^ 2 / X := by
      rw [hudef, stepU, div_pow, Real.sq_sqrt hX0.le]; rfl
    rw [this, mul_div_assoc', le_div_iff₀ hX0]
    nlinarith [sq_nonneg (Real.log X ^ P)]
  have hκ' : 2 * ((deg M : ℝ) ^ 2 * Real.exp (11520 - β * (7 / 16 * u ^ 2))) ≤
      stepW n L H P k := by
    refine le_trans ?_ hκ
    have : Real.exp (11520 - β * (7 / 16 * u ^ 2)) ≤
        Real.exp (11520 - 7 / 16 * (Real.log X ^ P) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    change 2 * ((deg M : ℝ) ^ 2 * _) ≤ 2 * ((deg M : ℝ) ^ 2 * _)
    gcongr
  have hw1 : stepW n L H P k ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) _))
  have hreg (G : Type) [AddCommGroup G] (T : Periods G) :
      (weight (n := n) T S M β u).IsRegular T M u 64 (stepW n L H P k) :=
    weight_regular Bg.SupportTour.proof Bg.TourCount.proof S hd hd' hc
      (by omega) hu hβ0 hw1 hκ'
  refine ⟨weight Periods.plane S M β u, ?_, ?_⟩
  · refine ⟨zero_regular Periods.plane (by omega) u hδ, hreg Lattice Periods.plane,
      fun a o Q J q => ⟨rfl, plane_translate S M β u a Q J q⟩,
      fun g hg o Q J q => ⟨rfl, plane_square S M β u g Q J q⟩, ?_⟩
    intro o Q J e v h
    refine ⟨rfl, ?_⟩
    change iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) 0 = 0
    simp
  · intro sym G _ _ T w hsym hw hT
    refine ⟨0, weight T S M β u, zero_regular T (by omega) u hδ, hreg G T,
      agrees S hR hu hlog' hw (by omega) hT β, zero_guard S hR hβ0 hu hsym hE, ?_⟩
    intro q
    exact density_identity S hc hR hu hE hlog' β sym q

end SigmaModel.InitialGeneral

namespace SigmaModel

theorem InitialDensity.proof : InitialDensity.Stmt := InitialGeneral.prove

end SigmaModel
