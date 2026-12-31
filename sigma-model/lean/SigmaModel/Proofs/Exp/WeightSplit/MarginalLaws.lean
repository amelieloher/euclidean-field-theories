module

public import SigmaModel.Proofs.Exp.WeightSplit.Component

/-!
# Joint retained Gaussian law for WeightSplit (L1505)

The two retained Gaussian marginals have the isolated covariances
and zero cross covariance.
-/

@[expose] public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals MeasureTheory Bg

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

variable {X} {C D : Finset (StepLabel G G')}
  (h : LocalData X C D (readBlocks X C))

local notation "S" => supportUnion X.supp C
local notation "T" => supportUnion X.supp D
local notation "B" => S ∪ T
local notation "m" => StepOn.patternOf C
local notation "mU" => StepOn.patternOf (C ∪ D)

include h

theorem readFree_subset {B₀ : Finset G'} {m₀ : Finset (Mark G G')}
    (hB : B₀ = B) (hm : m₀ = mU) : readFree X C ⊆ X.free B₀ m₀ := by
  subst B₀ m₀
  intro x hx
  have hmem := Finset.mem_inter.mp hx
  exact (free_union_iff X h.grid h.coarse h.scale h.disj
    (sites_mono X (ExpRegion.read_subset_support X h.grid h.scale C) hmem.2)).mpr hmem.1

noncomputable def joinedIncl {B₀ : Finset G'} {m₀ : Finset (Mark G G')}
    (hB : B₀ = B) (hm : m₀ = mU) :
    readFree X C × Fin n → X.free B₀ m₀ × Fin n :=
  fun p => (⟨p.1.val, readFree_subset h hB hm p.1.property⟩,p.2)

theorem joined_cov_eq {B₀ : Finset G'} {m₀ : Finset (Mark G G')}
    (hB : B₀ = B) (hm : m₀ = mU) :
    (Matrix.kronecker (X.matC B₀ m₀) (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (joinedIncl h hB hm) (joinedIncl h hB hm) = readCov X C := by
  subst B₀ m₀
  ext p q
  change X.covK B mU p.1.val q.1.val * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 =
    X.covK S m p.1.val q.1.val * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2
  rw [cov_union_eq X h.grid h.coarse h.scale h.disj (ExpRegion.read_buffer X h.grid h.scale C)
    (Finset.mem_inter.mp p.1.property).2 (Finset.mem_inter.mp q.1.property).2]

theorem joined_noise_map (h' : LocalData X D C (readBlocks X D))
    (hPSD : (X.matC B mU).PosSemidef) :
    (X.noise n B mU).map (fun Z =>
      (Z ∘ joinedIncl h rfl rfl,
        Z ∘ joinedIncl h' (Finset.union_comm S T) (congrArg StepOn.patternOf
          (Finset.union_comm C D)))) =
      (gaussianCoords 0 (readCov X C)).prod (gaussianCoords 0 (readCov X D)) := by
  let P := Matrix.kronecker (X.matC B mU) (1 : Matrix (Fin n) (Fin n) ℝ)
  let i := joinedIncl h rfl rfl
  let j := joinedIncl h' (Finset.union_comm S T)
    (congrArg StepOn.patternOf (Finset.union_comm C D))
  have hP : P.PosSemidef := hPSD.kronecker Matrix.PosSemidef.one
  have hcross (a : readFree X C × Fin n) (b : readFree X D × Fin n) :
      P (i a) (j b) = 0 := by
    change X.covK B mU a.1.val b.1.val * (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2 = 0
    rw [cov_union_cross X h.grid h.coarse h.scale h.disj (ExpRegion.read_buffer X h.grid h.scale C)
      (Finset.mem_inter.mp a.1.property).2
      (sites_mono X (ExpRegion.read_subset_support X h.grid h.scale D)
        (Finset.mem_inter.mp b.1.property).2),
      zero_mul]
  have hmap := gaussian_restrict_indep P hP i j hcross
  change (gaussianCoords 0 P).map (fun Z => (Z ∘ i,Z ∘ j)) = _
  rw [hmap]
  congr 1 <;> congr 1
  · exact joined_cov_eq h rfl rfl
  · exact joined_cov_eq h' (Finset.union_comm S T)
      (congrArg StepOn.patternOf (Finset.union_comm C D))

end SigmaModel.ExpWeightSplit

