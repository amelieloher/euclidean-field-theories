module

public import SigmaModel.Proofs.Step.WindowRetained.RotationDomination
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Defs.Step.Over

/-! Finite-read local domination of mixed rotations, LowWindowRetainedBound, L2028–L2034.
The finite read reduction adapts Exp/LogSmooth/Grouping.lean of this project. -/

public section

namespace SigmaModel.WindowRetained

open Classical Filter Set Metric
open scoped Topology

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- A common pointwise tested jet bound and a common finite read set give a neighborhood
where every function has all ordinary parameter jets dominated by the same multiplier. -/
theorem local_rotation_domination {J : Type} (S : Finset G) (hS : T.sites E ⊆ S)
    (f : J → Config G n → 𝕜) (b : J → ℝ) (hu : 0 < u) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, DependsOn (f i) (S : Set G))
    (hj : ∀ i, T.SmoothLe r u o E (f i) (b i))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (m : ℕ) (A : Fin m → G → Skew n) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧ ∀ i z, z ∈ ball (0 : Fin m → ℝ) R →
      ContDiffAt ℝ r (fun y => f i (rotateSpins A y q)) z ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun y => f i (rotateSpins A y q)) z‖ ≤ K * b i := by
  classical
  let I := {x // x ∈ S}
  let extend (p : Config I n) : Config G n := fun x =>
    if hx : x ∈ S then p ⟨x, hx⟩ else q x
  let restr (p : Config G n) : Config I n := fun x => p x
  let good (p : Config I n) : Prop := ∀ e ∈ E, ‖T.diff (extend p) e‖ < 4 * u
  let f' (i : J) (p : Config I n) := f i (extend p)
  let B : Fin m → I → Skew n := fun j x => A j x
  let w := min u 1
  have hw : 0 < w ∧ w ≤ 1 := ⟨lt_min hu zero_lt_one, min_le_right _ _⟩
  have he (p : Config G n) : ∀ x ∈ S, extend (restr p) x = p x := by
    intro x hx
    simp [extend, restr, hx]
  have hr (z : Fin m → ℝ) : rotateSpins B z (restr q) = restr (rotateSpins A z q) := rfl
  have hg : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), good (rotateSpins B z (restr q)) := by
    filter_upwards [LogSmooth.rotate_good hu q hq m A] with z hz
    intro e he'
    have hread : ∀ x ∈ T.sites E, extend (restr (rotateSpins A z q)) x =
        rotateSpins A z q x := fun x hx => he _ x (hS hx)
    rw [hr, LogSmooth.chord_local E hread e he']
    exact hz e he'
  have hres (i : J) : (fun z => f' i (rotateSpins B z (restr q))) =
      fun z => f i (rotateSpins A z q) := by
    funext z
    exact hl i (hr z ▸ he (rotateSpins A z q))
  have hpath (i : J) (p : Config I n) (k : ℕ) (D : Fin k → I → Skew n) :
      ∃ D' : Fin k → G → Skew n,
        (∀ j x, (∃ hx : x ∈ S, D' j x = D j ⟨x, hx⟩) ∨ D' j x = 0) ∧
        (fun z => f' i (rotateSpins D z p)) = fun z => f i (rotateSpins D' z (extend p)) := by
    let D' : Fin k → G → Skew n := fun j x =>
      if hx : x ∈ S then D j ⟨x, hx⟩ else 0
    refine ⟨D', fun j x => ?_, ?_⟩
    · by_cases hx : x ∈ S
      · exact Or.inl ⟨hx, by simp [D', hx]⟩
      · exact Or.inr (by simp [D', hx])
    · funext z
      apply hl i
      intro x hx
      change x ∈ S at hx
      simp [extend, D', rotateSpins, hx]
  have hsm (i : J) (p : Config I n) (hp : good p)
      (k : ℕ) (D : Fin k → I → Skew n) :
      ContDiffAt ℝ r (fun z => f' i (rotateSpins D z p)) 0 := by
    obtain ⟨D', _, hD'⟩ := hpath i p k D
    rw [hD']
    exact (hj i).1 (extend p) hp k D'
  have hbd (i : J) (p : Config I n) (hp : good p) (k : ℕ) (hk : k ≤ r)
      (D : Fin k → I → Skew n)
      (hD : ∀ j x v, ‖Matrix.toEuclideanLin (D j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
      ‖iteratedFDeriv ℝ k (fun z => f' i (rotateSpins D z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i := by
    obtain ⟨D', hD', he'⟩ := hpath i p k D
    rw [he']
    obtain ⟨a, ha, hj'⟩ := (hj i).2
    have hnon := Tools.jetLe_coeff_nonneg (r := r) (o := o) (f := f i)
      hu.le (extend p) hp a hj'
    have hh : ∀ j x v, ‖Matrix.toEuclideanLin (D' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
      intro j x v
      have hu' : u ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 := by
        have h1 : 1 ≤ (1 + (T.graphDist x o : ℝ)) ^ 8 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x o)])
        nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
      rcases hD' j x with ⟨hx, h⟩ | h
      · rw [h]
        exact (hD j ⟨x, hx⟩ v).trans (mul_le_mul_of_nonneg_right
          ((min_le_left u 1).trans hu') (norm_nonneg _))
      · rw [h]
        simp
        positivity
    exact (hj' k hk (extend p) hp D' hh).trans
      ((Finset.single_le_sum (f := a) (fun j hj => hnon j (by simpa using hj))
        (Finset.mem_range.mpr (by omega : k < r + 1))).trans ha)
  obtain ⟨R, K, hR, hK, h⟩ := rotation_local_majorant (restr q) B good hw hb hg hsm hbd
  exact ⟨R, K, hR, hK, fun i z hz => hres i ▸ h i z hz⟩

end SigmaModel.WindowRetained
