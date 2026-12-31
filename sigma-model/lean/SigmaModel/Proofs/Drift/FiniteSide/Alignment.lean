module

public import SigmaModel.Defs.Step.Prefix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The density near alignment for `DriftFiniteSide`

At L2664 the chords tend uniformly to zero on the finite torus. This makes
the cover and all short-bond indicators equal to one in a neighbourhood.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter
open scoped Topology

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

theorem chords_eventually_short (T : Periods G) {u : ℝ}
    (hu : 0 < u) {e v : Amb n} (h : IsFrame e v) :
    ∀ᶠ a : G → ℝ in 𝓝 0, ∀ f : EdgeOf G, ‖T.diff (fun x => tilt h (a x)) f‖ < u := by
  apply eventually_all.mpr
  intro f
  have hcont : Continuous fun a : G → ℝ => ‖T.diff (fun x => tilt h (a x)) f‖ := by
    change Continuous fun a : G → ℝ =>
      ‖(Real.cos (a (T.tip f)) • e + Real.sin (a (T.tip f)) • v) -
        (Real.cos (a f.1) • e + Real.sin (a f.1) • v)‖
    fun_prop
  have he := hcont.continuousAt (x := (0 : G → ℝ))
  have hzero : ‖T.diff (fun _ => tilt h 0) f‖ = 0 := by simp [Periods.diff]
  exact he.eventually_lt (continuousAt_const (y := u)) (hzero.symm ▸ hu)

theorem coverSum_eq_one_of_short (T : Periods G) (K : WeightFamily ℝ n G) (u : ℝ)
    (q : Config G n) (hq : ∀ f : EdgeOf G, ‖T.diff q f‖ ≤ u) :
    T.coverSum K u q = 1 := by
  classical
  have hempty : (Finset.univ.filter fun f : EdgeOf G => u < ‖T.diff q f‖) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact (not_lt_of_ge (hq f)) (Finset.mem_filter.mp hf).2
  have hcover (Γ : Finset (Finset G × Finset (EdgeOf G))) :
      IsSignedCover ∅ Γ ↔ Γ = ∅ := by
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro α hα
      obtain ⟨f, hf⟩ := h.2.1 α hα
      exact Finset.notMem_empty _ ((h.2.2 f).mpr ⟨α, hα, hf⟩)
    · rintro rfl
      simp [IsSignedCover]
  unfold Periods.coverSum
  simp only [hempty, hcover]
  have hΓ : (Finset.univ.filter fun Γ : Finset (Finset G × Finset (EdgeOf G)) => Γ = ∅) =
      {∅} := by ext Γ; simp
  rw [hΓ]
  simp

omit [Fintype G] in
theorem extended_bondDiff (T : Periods G) (q : Config G n) (f : Bond 0) :
    bondDiff (T.extend q) f = T.diff q (T.proj (toLattice f.1), f.2) := by
  have hstep (μ : Fin 2) : toLattice (step 0 0 μ) = unitStep μ := by
    funext i
    fin_cases μ <;> fin_cases i <;> rfl
  have hadd : toLattice (f.1 + step 0 0 f.2) = toLattice f.1 + unitStep f.2 := by
    rw [← hstep f.2]
    funext i
    fin_cases i <;> rfl
  simp only [bondDiff, Periods.extend, Periods.diff, Periods.tip, Bond.tip, hadd, map_add]
  rfl

/-- Kinetic energy with all bond tests passed. -/
@[expose] noncomputable def bareEnergy (T : Periods G) (S : StepGeometry) (j : ℕ)
    (q : Config G n) : ℝ :=
  ∑ f : EdgeOf G, (S.c₀ * ‖T.diff q f‖ ^ 2 +
    ‖S.apply j (bondDiff (T.extend q)) (T.liftBond f)‖ ^ 2) / 2

theorem energy_eq_bareEnergy (T : Periods G) (S : StepGeometry) (j : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hR : 0 < S.rStar) (q : Config G n)
    (hq : ∀ f : EdgeOf G, ‖T.diff q f‖ ≤ u) :
    T.energy S j u q = bareEnergy T S j q := by
  classical
  unfold Periods.energy bareEnergy
  refine Finset.sum_congr rfl fun f _ => ?_
  have hm : T.mask S.rStar u q f = 1 := by
    unfold Periods.mask
    apply ite_eq_left
    intro a
    rw [extended_bondDiff]
    have hd : 0 ≤ bondDist (T.liftBond f) a / S.rStar :=
      div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hR.le
    exact (hq _).trans (le_mul_of_one_le_right hu (Real.one_le_exp hd))
  simp only [surrogate, ite_eq_left (hq f), hm, one_mul, add_div]

/-- The polynomial sum without the short-bond tests. -/
@[expose] noncomputable def barePoly (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) (b : ℝ) (q : Config G n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : G,
    ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      a p.1 p.2 r * polyTermOn sym r (toPlane (T.lift o)) (T.extend q)

theorem polySum_eq_barePoly (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) (b u : ℝ) (q : Config G n)
    (hq : ∀ f : EdgeOf G, ‖T.diff q f‖ ≤ u) :
    T.polySum sym a b u q = barePoly T sym a b q := by
  classical
  have hs (X : Finset (Bond 0)) : IsShort u X (T.extend q) :=
    fun f _ => (extended_bondDiff T q f).symm ▸ hq _
  simp only [Periods.polySum, barePoly, ite_eq_left (hs _)]

/-- The negative logarithm of the density formula where every chord is short. -/
theorem log_densityForm_of_short (T : Periods G) (S : StepGeometry) (j : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (b u vol : ℝ)
    (F : TermFamily ℝ n G) (K : WeightFamily ℝ n G) (q : Config G n)
    (hu : 0 ≤ u) (hR : 0 < S.rStar) (hq : ∀ f : EdgeOf G, ‖T.diff q f‖ ≤ u) :
    -Real.log (T.densityForm S j sym b u a vol F K q) =
      b * bareEnergy T S j q + barePoly T sym a b q +
        (∑ o, ∑ P, ∑ X, F o P X q) - vol * Fintype.card G := by
  classical
  have hs (X : Finset (EdgeOf G)) : T.Short u X q := fun f _ => hq f
  unfold Periods.densityForm
  simp only [coverSum_eq_one_of_short T K u q hq, mul_one, RCLike.ofReal_real_eq_id, id_eq,
    energy_eq_bareEnergy T S j hu hR q hq, polySum_eq_barePoly T sym a b u q hq,
    ite_eq_left (hs _), ← Real.exp_eq_exp_ℝ, ← Real.exp_add, Real.log_exp]
  ring

/-- The regular density supplies an unmasked formula for the potential near alignment. -/
theorem levelPotential_eventually_eq {L w : ℕ} [NeZero L] [NeZero w]
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ) (S : StepGeometry)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (u vol : ℝ)
    (F : TermFamily ℝ n (Site w w)) (K : WeightFamily ℝ n (Site w w))
    {e v : Amb n} (h : IsFrame e v) (hu : 0 < u) (hR : 0 < S.rStar)
    (hd : ∀ q, obsIter φ L w j b (fun r => Real.exp (-torusEnergy β r)) q =
      (Periods.square w w).densityForm S j sym (b j) u a vol F K q) :
    (fun θ : Site w w → ℝ => levelPotential φ L w β j b (fun x => tilt h (θ x)))
      =ᶠ[𝓝 0] fun θ =>
        let q := fun x => tilt h (θ x)
        let T := Periods.square w w
        b j * bareEnergy T S j q + barePoly T sym a (b j) q +
          (∑ o, ∑ P, ∑ X, F o P X q) - vol * Fintype.card (Site w w) := by
  filter_upwards [chords_eventually_short (Periods.square w w) hu h] with θ hθ
  rw [levelPotential, hd]
  exact log_densityForm_of_short _ _ _ _ _ _ _ _ _ _ _ hu.le hR fun f => (hθ f).le

end SigmaModel.DriftFiniteSide
