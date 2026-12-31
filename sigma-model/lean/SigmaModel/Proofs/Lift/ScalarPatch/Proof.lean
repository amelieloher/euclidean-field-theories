module

public import SigmaModel.Proofs.Lift.ScalarPatch.Matrix
public import SigmaModel.Proofs.Lift.ScalarPatch.Angle

/-!
# LiftScalarPatch (L3917, L3950)
The source arguments expand by the covariance range plus the score range at each
perturbation step. An additional covariance buffer gives exact restriction.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftScalarPatch

open Bg Bg.Homotopy
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem extend_restrict_on (U : Finset I) (z : I → ℝ) {i : I} (hi : i ∈ U) :
    liftZeroExtend U (fun j : U => z j) i = z i := by
  simp [liftZeroExtend, hi]

omit [Fintype I] in
private theorem restrict_extend (U : Finset I) (z : U → ℝ) :
    (fun j : U => liftZeroExtend U z j) = z := by
  funext j
  simp [liftZeroExtend, j.property]

private theorem jets_step (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  let g (i : I) (z : I → ℝ) := coordDeriv i W z * gaussianG0 P m f z i
  have hg : HasPolynomialJets (∑ i, g i) :=
    jets_sum _ fun i _ => jets_mul (jets_coordDeriv hW i) (jets_gaussianG0 P m hf i)
  have he : spinInverseStep P m W f = (fun _ => 0) - ∑ i, g i := by
    funext z
    simp [spinInverseStep, g, Finset.sum_apply]
  rw [he]
  exact jets_sub (jets_const _) hg

/-- The score contraction enlarges the source arguments only by the two ranges. -/
private theorem step_depends (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} {A B : Finset I} (hAB : A ⊆ B)
    (hf : DependsOn f (A : Set I))
    (hlocal : ∀ i, (∀ z, gaussianG0 P m f z i = 0) ∨
      DependsOn (coordDeriv i W) (B : Set I)) :
    DependsOn (spinInverseStep P m W f) (B : Set I) := by
  intro x y hxy
  unfold spinInverseStep
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hlocal i with hz | hs
  · simp [hz]
  · rw [hs hxy]
    have he : gaussianG0 P m f x i = gaussianG0 P m f y i :=
      angle_depends P m hf i (fun j hj => hxy j (hAB hj))
    rw [he]

private theorem step_restrict {U B : Finset I} (hBU : B ⊆ U)
    (P : Matrix I I ℝ) (Q : Matrix U U ℝ) (m : I → ℝ) (m' : U → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W)
    (hlocal : ∀ i, (∀ z, gaussianG0 P m f z i = 0) ∨
      (i ∈ B ∧ DependsOn (coordDeriv i W) (B : Set I)))
    (hangle : ∀ z (i : U), gaussianG0 P m f z i =
      gaussianG0 Q m' (f ∘ liftZeroExtend U) (fun k : U => z k) i) :
    ∀ z, spinInverseStep P m W f z =
      spinInverseStep Q m' (W ∘ liftZeroExtend U) (f ∘ liftZeroExtend U)
        (fun k : U => z k) := by
  intro z
  unfold spinInverseStep
  congr 1
  have hs : ∑ i, coordDeriv i W z * gaussianG0 P m f z i =
      ∑ i ∈ U, coordDeriv i W z * gaussianG0 P m f z i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rcases hlocal i with hz | h
    · simp [hz]
    · exact (hi (hBU h.1)).elim
  rw [hs, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hangle z i]
  rcases hlocal i with hz | h
  · simp [hz]
  · rw [coord_extend (hW.1.differentiable (by simp))]
    rw [h.2 (fun j hj => (extend_restrict_on U z (hBU hj)).symm)]

end
end SigmaModel.LiftScalarPatch

namespace SigmaModel

open LiftScalarPatch Bg Bg.Homotopy

/-- Exact scalar inverse agreement on the prescribed enlarged patch. -/
theorem LiftScalarPatch.proof : LiftScalarPatch.Stmt := by
  intro I _ _ d R hR hd hdiag htri S U s c C J hU H linear W f hc hcC hH hlocal hW hf hS
  classical
  let D := 2 * (⌈s ^ 2⌉₊ : ℝ) * R
  let K := D + R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := add_nonneg hD hR
  have hrad : ((J : ℝ) + 2) * (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * R =
      ((J : ℝ) + 2) * K := by dsimp [K, D]; ring
  rw [hrad] at hU
  let P := liftGaussianCov s C H
  let Q := liftGaussianCov s C (H.submatrix (Subtype.val : U → I) Subtype.val)
  let m := liftGaussianMean P linear
  let m' := liftGaussianMean Q (fun i : U => linear i)
  have hP : P.PosDef := (LiftGaussian.proof c C hc hcC H s hH).1
  have hQ : Q.PosDef := (LiftGaussian.proof c C hc hcC _ s (spectral_submatrix hH U)).1
  obtain ⟨hzero, hrow⟩ := covariance_local d R hR hdiag htri H hlocal.1 s C
  let A (n : ℕ) := Finset.univ.filter fun i => i ∈ LiftWithin d S ((n : ℝ) * K)
  have hA (n : ℕ) (i : I) : i ∈ A n ↔ ∃ j ∈ S, d j i ≤ (n : ℝ) * K := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hAU (n : ℕ) (hn : n ≤ J + 1) : A n ⊆ U := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := (hA n i).1 hi
    apply hU
    refine ⟨j, hj, hij.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ hK
    have hh : (n : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hAB (n : ℕ) : A n ⊆ A (n + 1) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := (hA n i).1 hi
    exact (hA (n + 1) i).2 ⟨j, hj, hij.trans (by push_cast; linarith)⟩
  have hball (n : ℕ) (hn : n ≤ J) (a : A n) (k : I) (hk : d a k ≤ D) : k ∈ U := by
    obtain ⟨j, hj, hja⟩ := (hA n a).1 a.property
    apply hU
    refine ⟨j, hj, ?_⟩
    have hh : (n : ℝ) ≤ J := by exact_mod_cast hn
    have ht := mul_le_mul_of_nonneg_right hh hK
    linarith [htri j a k]
  have hcolumns (n : ℕ) (hn : n ≤ J) (i : U) (a : A n) :
      P i a = Q i ⟨a, hAU n (by omega) a.property⟩ := by
    have h := hrow U (⟨a, hAU n (by omega) a.property⟩ : U) i (hball n hn a)
    calc
      P i a = P a i := by simpa only [star_trivial] using hP.isHermitian.apply a i
      _ = _ := h.trans (by simpa only [star_trivial] using
        hQ.isHermitian.apply i (⟨a, hAU n (by omega) a.property⟩ : U))
  have hmeans (n : ℕ) (hn : n ≤ J) (a : A n) :
      m a = m' ⟨a, hAU n (by omega) a.property⟩ :=
    mean_eq_of_row linear ⟨a, hAU n (by omega) a.property⟩
      (fun k hk => hzero a k (lt_of_not_ge fun h => hk (hball n hn a k h)))
      (fun k => hrow U ⟨a, hAU n (by omega) a.property⟩ k (hball n hn a))
  have ha (n : ℕ) (hn : n ≤ J) (g : (I → ℝ) → ℝ)
      (hg : HasPolynomialJets g) (hdep : DependsOn g (A n : Set I)) :
      ∀ z (i : U), gaussianG0 P m g z i =
        gaussianG0 Q m' (g ∘ liftZeroExtend U) (fun k : U => z k) i :=
    angle_restrict (hAU n (by omega)) hP hQ m m' (hmeans n hn) (hcolumns n hn) hg hdep
  have hloc (n : ℕ) (g : (I → ℝ) → ℝ)
      (hg : HasPolynomialJets g) (hdep : DependsOn g (A n : Set I)) (i : I) :
      (∀ z, gaussianG0 P m g z i = 0) ∨
        (i ∈ A (n + 1) ∧ DependsOn (coordDeriv i W) (A (n + 1) : Set I)) := by
    by_cases h : ∃ a ∈ A n, d i a ≤ D
    · right
      obtain ⟨a, ha, hia⟩ := h
      obtain ⟨j, hj, hja⟩ := (hA n a).1 ha
      have hji : d j i ≤ (n : ℝ) * K + D := by
        linarith [htri j a i, hd a i]
      refine ⟨(hA (n + 1) i).2 ⟨j, hj, by push_cast; linarith⟩, ?_⟩
      apply (hlocal.2 i).mono
      intro k hk
      exact (hA (n + 1) k).2 ⟨j, hj, by
        push_cast
        have hk' : d i k ≤ R := hk
        linarith [htri j i k]⟩
    · left
      exact angle_eq_zero hP m hg hdep i (fun a ha =>
        hzero i a (lt_of_not_ge fun hia => h ⟨a, ha, hia⟩))
  let T := spinInverseStep P m W
  let T' := spinInverseStep Q m' (W ∘ liftZeroExtend U)
  have hiter (n : ℕ) (hn : n ≤ J) :
      HasPolynomialJets (T^[n] f) ∧ DependsOn (T^[n] f) (A n : Set I) ∧
        (T'^[n] (f ∘ liftZeroExtend U)) = (T^[n] f) ∘ liftZeroExtend U := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      refine ⟨hf, hS.mono ?_, trivial⟩
      intro i hi
      exact (hA 0 i).2 ⟨i, hi, by simp [hdiag]⟩
    | succ n ih =>
      obtain ⟨hg, hdep, he⟩ := ih (by omega)
      simp only [Function.iterate_succ_apply']
      rw [he]
      refine ⟨jets_step P m hW hg, step_depends P m (hAB n) hdep
        (fun i => (hloc n _ hg hdep i).imp id And.right), ?_⟩
      funext z
      have h := step_restrict (hAU (n + 1) (by omega)) P Q m m' hW
        (hloc n _ hg hdep) (ha n (by omega) _ hg hdep) (liftZeroExtend U z)
      simpa only [restrict_extend, Function.comp_apply, T, T'] using h.symm
  change (∀ z (i : U), spinInverse P m W f J z i =
      spinInverse Q m' (W ∘ liftZeroExtend U) (f ∘ liftZeroExtend U) J
        (fun k : U => z k) i) ∧
    ∀ z i, i ∉ U → spinInverse P m W f J z i = 0
  constructor
  · intro z i
    unfold spinInverse
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ J := by simpa using Finset.mem_range.mp hn
    obtain ⟨hg, hdep, he⟩ := hiter n hn'
    rw [he]
    exact ha n hn' _ hg hdep z i
  · intro z i hi
    unfold spinInverse
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' : n ≤ J := by simpa using Finset.mem_range.mp hn
    obtain ⟨hg, hdep, _⟩ := hiter n hn'
    rcases hloc n _ hg hdep i with hz | h
    · exact hz z
    · exact (hi (hAU (n + 1) (by omega) h.1)).elim

end SigmaModel

