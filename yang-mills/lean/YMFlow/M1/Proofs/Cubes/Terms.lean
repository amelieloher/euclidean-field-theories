module

public import YMFlow.M1.Proofs.Cubes.Depth
public import YMFlow.M1.Proofs.Cubes.MVT
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Cubes: the contribution of one term (Step 1 of the proof of Statement 5.8)

For a term `F` of `S` with support `X_F` (vanishing at the flat field, depending only on `X_F`, `C¹`):
`F(U) - Σ_k F(U_{[k]})` vanishes if `X_F` consists of links internal to one cube, and is at most
`(1 + |X_F|) 2C ‖DF‖_∞` in any case (`F(U_{[k]}) ≠ 0` for at most `|X_F|` cubes; `|F(V)| ≤ 2C‖DF‖_∞`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- A term whose support is internal to one cube contributes nothing. -/
theorem contrib_good {R : ℕ} {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hflat : f 1 = 0) (hdep : DependsOn f (X : Set (Link (Torus L))))
    (hgood : ∃ k : CubeIdx (L : ℕ) R, ∀ e ∈ X, InternalK R k e) (U : Field (Torus L) (SU N)) :
    f U - ∑ k, f (Lib.Resolvent.restrictK R k U) = 0 := by
  obtain ⟨k0, hk0⟩ := hgood
  have h1 : f (Lib.Resolvent.restrictK R k0 U) = f U :=
    hdep _ _ fun e he => by simp [Lib.Resolvent.restrictK, hk0 e (Finset.mem_coe.mp he)]
  have h2 : ∀ k, k ≠ k0 → f (Lib.Resolvent.restrictK R k U) = 0 := by
    intro k hk
    rw [← hflat]
    refine hdep _ _ fun e he => ?_
    have : ¬ InternalK R k e := fun h => hk (Lib.Misc.cube_unique h.1 (hk0 e (Finset.mem_coe.mp he)).1)
    simp [Lib.Resolvent.restrictK, this]
  rw [Finset.sum_eq_single k0 (fun k _ hk => h2 k hk) (by simp), h1, sub_self]

open Classical in
/-- The number of cubes which contain a link of `X` as an internal link is at most `|X|`. -/
theorem card_cubes_le {R : ℕ} (X : Finset (Link (Torus L))) :
    (Finset.univ.filter fun k : CubeIdx (L : ℕ) R => ∃ e ∈ X, InternalK R k e).card ≤ X.card := by
  have hsub : (Finset.univ.filter fun k : CubeIdx (L : ℕ) R => ∃ e ∈ X, InternalK R k e) ⊆
      X.biUnion fun e => Finset.univ.filter fun k : CubeIdx (L : ℕ) R => InternalK R k e := by
    intro k hk
    obtain ⟨e, he, hke⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, hke⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ e ∈ X, (Finset.univ.filter fun k : CubeIdx (L : ℕ) R => InternalK R k e).card
      ≤ ∑ _e ∈ X, 1 := Finset.sum_le_sum fun e _ => Finset.card_le_one.2 fun a ha b hb =>
        Lib.Misc.cube_unique (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    _ = X.card := by simp

/-- The contribution of one term is at most `(1 + |X|) ‖Df‖_∞ 2C`. -/
theorem contrib_le {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) {R : ℕ} {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hflat : f 1 = 0) (hdep : DependsOn f (X : Set (Link (Torus L)))) (hCk : IsCk 1 f X)
    (U : Field (Torus L) (SU N)) :
    ENNReal.ofReal |f U - ∑ k : CubeIdx (L : ℕ) R, f (Lib.Resolvent.restrictK R k U)| ≤
      (1 + X.card) * (supDeriv f X 1 * ENNReal.ofReal (Clog * 2)) := by
  classical
  set B := supDeriv f X 1 * ENNReal.ofReal (Clog * 2) with hB
  have hb : ∀ V, ENNReal.ofReal |f V| ≤ B := by
    intro V
    have := mvt hlog hC f X hdep hCk 1 V 2 fun e _ => by
      simpa using Lib.Misc.absSU_le_two (V e)
    simpa [hflat] using this
  set Ks := Finset.univ.filter fun k : CubeIdx (L : ℕ) R => ∃ e ∈ X, InternalK R k e with hKs
  have hz : ∀ k ∉ Ks, f (Lib.Resolvent.restrictK R k U) = 0 := by
    intro k hk
    rw [← hflat]
    refine hdep _ _ fun e he => ?_
    have : ¬ InternalK R k e := fun h =>
      hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, Finset.mem_coe.mp he, h⟩)
    simp [Lib.Resolvent.restrictK, this]
  have hsum : ∑ k, f (Lib.Resolvent.restrictK R k U) = ∑ k ∈ Ks, f (Lib.Resolvent.restrictK R k U) :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hz k hk).symm
  have habs : |f U - ∑ k, f (Lib.Resolvent.restrictK R k U)| ≤ |f U| + ∑ k ∈ Ks, |f (Lib.Resolvent.restrictK R k U)| := by
    rw [hsum]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  calc ENNReal.ofReal |f U - ∑ k, f (Lib.Resolvent.restrictK R k U)|
      ≤ ENNReal.ofReal (|f U| + ∑ k ∈ Ks, |f (Lib.Resolvent.restrictK R k U)|) := ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal |f U| + ∑ k ∈ Ks, ENNReal.ofReal |f (Lib.Resolvent.restrictK R k U)| := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    _ ≤ B + ∑ _k ∈ Ks, B := add_le_add (hb U) (Finset.sum_le_sum fun k _ => hb _)
    _ = (1 + Ks.card) * B := by rw [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
    _ ≤ (1 + X.card) * B := by
        gcongr
        exact_mod_cast card_cubes_le X

end YMFlow.M1.Cubes
