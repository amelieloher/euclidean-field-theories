module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
import Phi44Eps.Proofs.S18A.Stationary.Periodic
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Extension.Main

/-!
# From functions of sources on `ℤ³` to large tori

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5388–5400). The estimates of the row of the energy are made on `ℤ³`. A source on the torus is continued periodically (`liftField`); its amplitude on `ℤ³` is at most that on the torus.
`exists_transfer` gives an estimate on all large tori, for all sources at once: for sources of bounded amplitude by the uniform convergence of the rows, and for the others by a crude linear bound and a higher power of the amplitude.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} {ε R : ℝ}

/-- The periodic extension of a function on the torus. -/
@[expose] def liftField (h : TorusField N) : Field := fun z => h (torusProj N z)

private theorem proj_add (x : Site) (k : Fin 3) : torusProj N (x + Pi.single k 1) = torusProj N x + Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp [torusProj]
  · simp [torusProj, Pi.single_eq_of_ne h]

private theorem lift_diff (L : List (Fin 3)) (h : TorusField N) : iteratedLatticeDiff L (liftField h) = liftField (L.foldr torusDiff h) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have e : iteratedLatticeDiff (k :: L) (liftField h) = latticeDiff k (iteratedLatticeDiff L (liftField h)) := rfl
    rw [e, ih]
    funext x
    simp only [latticeDiff, liftField, List.foldr_cons, torusDiff, proj_add]

theorem restrict_lift (h : TorusField N) : restrictToTorus N (liftField h) = h := funext fun x => by rw [restrictToTorus, liftField, FrozenLimit.torusProj_rep]

section

variable [NeZero N]

private theorem le_amplitude (x : TorusSite N) (h : TorusField N) (z : TorusSite N) : R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + torusNorm (z - x) / R) ≤ torusSourceAmplitude N ε R x h :=
  le_ciSup (f := fun z => R ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + torusNorm (z - x) / R)) (Set.finite_range _).bddAbove z

omit [NeZero N] in
private theorem le_difference (x : TorusSite N) (h : TorusField N) (p : (k : Fin 3) × (Fin k → Fin 3)) :
    torusSourceAmplitude N ε R x (fun z => R ^ (p.1 : ℕ) * (List.ofFn p.2).foldr torusDiff h z) ≤ torusDifferenceAmplitude N ε R x h :=
  le_ciSup (f := fun p : (k : Fin 3) × (Fin k → Fin 3) => torusSourceAmplitude N ε R x fun z => R ^ (p.1 : ℕ) * (List.ofFn p.2).foldr torusDiff h z) (Set.finite_range _).bddAbove p

theorem torusDifferenceAmplitude_nonneg (hR : 0 < R) (x : TorusSite N) (h : TorusField N) : 0 ≤ torusDifferenceAmplitude N ε R x h := by
  refine le_trans ?_ (le_difference x h ⟨0, Fin.elim0⟩)
  refine le_trans ?_ (le_amplitude x _ 0)
  have := LowerKernel.torusNorm_nonneg (0 - x : TorusSite N)
  positivity

/-- The amplitude of the periodic extension. -/
theorem differenceAmplitude_lift_le (hR : 0 < R) (h : TorusField N) : differenceAmplitude ε R 0 (liftField h) ≤ torusDifferenceAmplitude N ε R 0 h := by
  refine ciSup_le fun p => ?_
  refine le_trans ?_ (le_difference 0 h p)
  refine ciSup_le fun z => ?_
  rw [lift_diff]
  simp only [sub_zero]
  refine le_trans ?_ (le_amplitude 0 (fun z => R ^ (p.1 : ℕ) * (List.ofFn p.2).foldr torusDiff h z) (torusProj N z))
  rw [sub_zero]
  have h1 : torusNorm (torusProj N z) ≤ ‖siteToSpace z‖ := LowerKernel.torusNorm_torusProj_le z
  have h2 := LowerKernel.torusNorm_nonneg (torusProj N z)
  refine div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hR.le _) (abs_nonneg _)) (by positivity) ?_
  gcongr

theorem abs_le_amplitude (hε : 0 ≤ ε) (hR : 1 ≤ R) (h : TorusField N) (z : TorusSite N) : |h z| ≤ torusDifferenceAmplitude N ε R 0 h * (1 + torusNorm z) := by
  have hR0 : 0 < R := by linarith
  have h2 := LowerKernel.torusNorm_nonneg z
  have h1 := (le_amplitude (ε := ε) 0 (fun z => R ^ (((⟨0, Fin.elim0⟩ : (k : Fin 3) × (Fin k → Fin 3)).1 : ℕ)) * (List.ofFn (⟨0, Fin.elim0⟩ : (k : Fin 3) × (Fin k → Fin 3)).2).foldr torusDiff h z) z).trans
    (le_difference 0 h ⟨0, Fin.elim0⟩)
  have h3 : 0 < 1 + torusNorm z / R := by positivity
  rw [sub_zero, div_le_iff₀ h3] at h1
  simp only [Fin.val_zero, pow_zero, one_mul, List.ofFn_zero, List.foldr_nil] at h1
  have h4 : 1 ≤ R ^ ((3 + alphaExp ε) / 2) := Real.one_le_rpow hR (by rw [alphaExp]; linarith)
  have h5 : torusNorm z / R ≤ torusNorm z := div_le_self h2 hR
  calc |h z| ≤ R ^ ((3 + alphaExp ε) / 2) * |h z| := le_mul_of_one_le_left (abs_nonneg _) h4
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (torusDifferenceAmplitude_nonneg hR0 0 h)

theorem growth_lift (hε : 0 ≤ ε) (hR : 1 ≤ R) (h : TorusField N) : HasGrowth (torusDifferenceAmplitude N ε R 0 h) 1 (liftField h) := by
  intro x
  rw [pow_one]
  refine (abs_le_amplitude hε hR h _).trans (mul_le_mul_of_nonneg_left ?_ (torusDifferenceAmplitude_nonneg (by linarith) 0 h))
  linarith [LowerKernel.torusNorm_torusProj_le (N := N) x]

end

/-- **From `ℤ³` to large tori**: an estimate of the row of the energy that is of the order `(1+[f]_0)^p` holds on every large torus, up to a constant factor and an arbitrarily small term. -/
theorem exists_transfer : ∃ D : ℝ, 1 ≤ D ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → 2 ≤ R → cutSusceptibility ε g lam R < ⊤ →
    ∀ {L : Field → ℝ} {Q : ℝ} {p : ℕ}, 0 ≤ Q → 2 ≤ p → (∀ f : Space → ℝ, IsC2Source f → |latticeRow ε g lam R (unitSource ε R f) - L (unitSource ε R f)| ≤ Q * (1 + c2Amplitude f 0) ^ p) →
      ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ h : TorusField (n + 1),
        |rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R h - L (liftField h)| ≤ (D ^ p * Q + η) * (1 + torusDifferenceAmplitude (n + 1) ε R 0 h) ^ p := by
  obtain ⟨C, hC⟩ := latticeExtension
  refine ⟨1 + max C 0, by linarith [le_max_right C 0], fun {ε g lam R} hε hg hR hχ {L Q p} hQ hp H {η} hη => ?_⟩
  set D := 1 + max C 0 with hD
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨E, e1, e2, -⟩ := hC ε hε R hR1
  obtain ⟨C₁, hC₁, N₀, hcr⟩ := exists_rowCov_le hε hg R (cutSusceptibility ε g lam R).toReal
  replace hcr := hcr R hR le_rfl (by rw [ENNReal.ofReal_toReal hχ.ne])
  -- the crude bound on `ℤ³`
  have hlat {a : ℝ} (ha : 0 ≤ a) {k : Field} (hk : HasGrowth a 1 k) : |latticeRow ε g lam R k| ≤ C₁ * (1 + a) + 1 := by
    obtain ⟨n, hn, hn'⟩ := ((eventually_rowCov_sub_le hε hg hR0 hχ hR ha one_pos).and (eventually_ge_atTop N₀)).exists
    have h1 := hn k hk
    have h2 := hcr (n + 1) (hn'.trans (Nat.le_succ n)) a ha (restrictToTorus (n + 1) k) fun z => by
      have := hk (torusRep z)
      rwa [pow_one] at this
    have h3 := abs_sub_abs_le_abs_sub (latticeRow ε g lam R k) (rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R (restrictToTorus (n + 1) k))
    rw [abs_sub_comm] at h3
    linarith
  set A₀ := (2 * C₁ + 1) / η with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  filter_upwards [eventually_rowCov_sub_le hε hg hR0 hχ hR hA₀0 hη, eventually_ge_atTop N₀] with n h1 hn h
  set A := torusDifferenceAmplitude (n + 1) ε R 0 h with hA
  have hA0 : 0 ≤ A := torusDifferenceAmplitude_nonneg hR0 0 h
  have hk : HasGrowth A 1 (liftField h) := growth_lift hε.1 hR1 h
  have hW : 1 ≤ 1 + A := by linarith
  have hWp : (1 + A) ^ 2 ≤ (1 + A) ^ p := pow_le_pow_right₀ hW hp
  have hW1 : 1 + A ≤ (1 + A) ^ 2 := by nlinarith
  -- the comparison of the rows
  have hrow : |rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R h - latticeRow ε g lam R (liftField h)| ≤ η * (1 + A) ^ p := by
    rcases le_total A A₀ with h2 | h2
    · have h3 := h1 (liftField h) fun x => (hk x).trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith [FiniteSet.siteNorm_nonneg x]) _))
      rw [restrict_lift] at h3
      nlinarith
    · have h3 := hcr (n + 1) (hn.trans (Nat.le_succ n)) A hA0 h fun z => abs_le_amplitude hε.1 hR1 h z
      have h4 := hlat hA0 hk
      have h5 : 2 * C₁ + 1 ≤ η * (1 + A) := by
        have := (div_le_iff₀ hη).1 h2
        nlinarith
      calc _ ≤ C₁ * (1 + A) + (C₁ * (1 + A) + 1) := (abs_sub _ _).trans (add_le_add h3 h4)
        _ ≤ (2 * C₁ + 1) * (1 + A) := by linarith
        _ ≤ η * (1 + A) * (1 + A) := mul_le_mul_of_nonneg_right h5 (by linarith)
        _ = η * (1 + A) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hWp hη.le
  -- the estimate on `ℤ³`
  obtain ⟨f1, f2⟩ := e2 (liftField h) ⟨A, hk⟩
  have h6 := H _ f1
  rw [e1] at h6
  have h7 : 1 + c2Amplitude (E (liftField h)) 0 ≤ D * (1 + A) := by
    have a1 := f2 0
    rw [smul_zero] at a1
    have a2 : differenceAmplitude ε R 0 (liftField h) ≤ A := differenceAmplitude_lift_le hR0 h
    have a3 : 0 ≤ differenceAmplitude ε R 0 (liftField h) := Real.iSup_nonneg fun p => Real.iSup_nonneg fun z => by positivity
    have a4 : C * differenceAmplitude ε R 0 (liftField h) ≤ max C 0 * A := mul_le_mul (le_max_left _ _) a2 a3 (le_max_right _ _)
    have a5 := le_max_right C 0
    nlinarith
  have h8 : Q * (1 + c2Amplitude (E (liftField h)) 0) ^ p ≤ D ^ p * Q * (1 + A) ^ p := by
    calc _ ≤ Q * (D * (1 + A)) ^ p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [BackPath.c2Amplitude_nonneg (E (liftField h)) 0]) h7 p) hQ
      _ = _ := by rw [mul_pow]; ring
  calc _ ≤ |rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R h - latticeRow ε g lam R (liftField h)| + |latticeRow ε g lam R (liftField h) - L (liftField h)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Phi44Eps.Proofs.SpecificHeat
