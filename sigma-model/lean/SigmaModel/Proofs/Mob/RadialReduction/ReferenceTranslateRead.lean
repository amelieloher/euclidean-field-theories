module

public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceTranslation
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Defs.Spin.Means

/-! L5173–L5177. Translation of both factors and their products of amplitudes.
The degree-one coordinate computation follows this repository's Mob/Reference/Harmonic.lean. -/

public section

namespace SigmaModel.MobRadialReduction

open Bg
open scoped Matrix

/-- The degree-one tests and amplitudes are translated by the ordinary grid dilation. -/
theorem reference_translate_read {n L j : ℕ} [NeZero L] (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (hg : g = fun _ => ordinaryGrid φ L)
    (hlaw : ∀ u, (g u).IsLawful)
    (hC : ∀ u Z x y, C u (x + (g u).mat *ᵥ Z) (y + (g u).mat *ᵥ Z) = C u x y)
    (T : SpinPredictionData n 1 g b 0)
    (aux : ∀ u, SpinAuxiliary L (spinRadius 1 (b (0+u))) n)
    (hnext : ∀ u < j, SpinNextTest C T aux u)
    (hT : SpinPredictionTests C B j A K T) :
    ∀ r ≤ j, ∀ (x z : Lattice) (q : Config Lattice n),
      T.test r (x+((L:ℤ)^r) • z) (fun y => q y.1) =
        T.test r x (fun y => q (y.1+z)) ∧
      T.amplitude r (x+((L:ℤ)^r) • z) = T.amplitude r x := by
  classical
  have hn0 : NeZero n := ⟨by omega⟩
  let e : Sph n := ⟨EuclideanSpace.single 0 1,by simp⟩
  have hH : harmonic 1 (e : Amb n) ≠ 0 := by
    intro he
    have hh : ‖harmonic 1 (e : Amb n)‖ = 1 := by
      rw [CostAngleChord.harmonic_one_eq,LinearIsometryEquiv.norm_map]
      simp
    rw [he,norm_zero] at hh
    exact zero_ne_one hh
  have ht := reference_translate hlaw hC ⟨e,hH⟩ T aux
    (fun x q y hy => (hT 0 (by omega) x).2.2.1 rfl q y hy) j hnext
  intro r hr x z q
  have h := ht r hr x z q
  rw [show up g 0 r z = ((L:ℤ)^r) • z by rw [hg,up_ordinary]] at h
  refine ⟨h.1,?_⟩
  unfold SpinPredictionData.amplitude
  exact Finset.prod_congr rfl fun v hv => h.2 v (Finset.mem_range.mp hv)

private theorem harmonic_coord {n : ℕ} (q : Sph n) (J : Fin 1 → Fin n) :
    harmonic 1 (q : Amb n) J = (q : Amb n) (J 0) := by
  have hs : symTraceless n 1 = ⊤ := by
    apply top_unique
    intro T _
    constructor
    · intro σ I
      rw [show I ∘ σ = I from funext fun a => congrArg I (Subsingleton.elim (σ a) a)]
    · intro a b hab
      exact (hab (Subsingleton.elim a b)).elim
  have hp := Submodule.starProjection_eq_self_iff.mpr
    (show tensorPow 1 (q : Amb n) ∈ symTraceless n 1 by rw [hs]; trivial)
  have hz : ‖tensorPow 1 (q : Amb n)‖ = 1 := by
    have hiso : tensorPow 1 (q : Amb n) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.funUnique (Fin 1) (Fin n)).symm (q : Amb n) := by
      ext I
      change (∏ a : Fin 1, (q : Amb n) (I a)) = (q : Amb n) (I default)
      exact Fin.prod_univ_one _
    rw [hiso,LinearIsometryEquiv.norm_map]
    simp
  unfold harmonic
  rw [hp,hz,inv_one,one_smul]
  change (∏ a : Fin 1, (q : Amb n) (J a)) = (q : Amb n) (J 0)
  exact Fin.prod_univ_one _

/-- The reference estimate has zero error when no prediction is made. -/
theorem reference_at_zero {n j d : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (T : SpinPredictionData n 1 g b 0) (hT : SpinPredictionTests C B j A K T)
    (Z : ℝ) (a : Lattice) (q : Config (X.Grp 0) n) :
    spinMeanVector 0 d Z X a none q =
      Z⁻¹ • spinCellMean d a none (fun x => T.amplitude 0 x •
        (WithLp.toLp 2 fun j : Fin n => T.eval (X.per 0) 0 x q (fun _ => j))) := by
  classical
  unfold spinMeanVector spinCellMean
  dsimp only
  apply congrArg (fun v : Amb n => Z⁻¹ • (((spinDescendants d a none).card:ℝ)⁻¹ • v))
  apply Finset.sum_congr rfl
  intro x hx
  have hzero := (hT 0 (by omega) x).2.2.1 rfl
    (spinRestrict (X.per 0) (spinPredWindow g b 0 0 x) q)
    ⟨x,spinWindow_centre _ _⟩ rfl
  rw [SpinPredictionData.amplitude,Finset.range_zero,Finset.prod_empty,one_smul,
    SpinPredictionData.eval,hzero]
  ext j
  exact (harmonic_coord _ (fun _ => j)).symm

end SigmaModel.MobRadialReduction
