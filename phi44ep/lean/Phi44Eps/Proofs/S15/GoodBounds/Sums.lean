module

public import Phi44Eps.Defs.S15.Good
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Limits.Torus

/-!
# Sums over a torus and sums over `ℤ³`

Paper `paper/phi44eps.tex`, lines 5492–5497 and 5519–5526. A site of the torus is identified with its representative in the cube, and `G_r`, `V₂` of the torus vanish outside the cube.

* `weighted_sum_le`: a weighted sum of `F` over the torus is at most the weighted sum of `|F - G|` and that of `G` over `ℤ³`, if the weight on the torus is the smaller one.
* `abs_sum_sub_tsum_le`: the total sums differ by at most the sum of `|F - G|`.
* `twoPoint_rep`, `twoPoint_notMem`, `signedCumulant_rep`: the law on the torus as a law of fields on `ℤ³`.
* `repFamily`, `torusDiam_le`: families of sites with the first point at the origin; the diameter on the torus is at most the diameter in `ℤ³`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.GoodBounds

/-! ### Two abstract comparisons -/

section Abstract

variable {T S : Type*} [Fintype T] {ρ : T → S} {F G : S → ℝ}

private theorem sum_le_tsum_rep (hρ : Function.Injective ρ) {f : S → ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : Summable f) : ∑ t, f (ρ t) ≤ ∑' x, f x := by
  have h := hf.sum_le_tsum (univ.map ⟨ρ, hρ⟩) fun x _ => h0 x
  rwa [sum_map] at h

theorem weighted_sum_le (hρ : Function.Injective ρ) (hG : ∀ x, 0 ≤ G x) {w : T → ℝ} {W₁ W₂ : S → ℝ} {A B : ℝ} (hw : ∀ t, 0 ≤ w t) (hW₁ : ∀ x, 0 ≤ W₁ x) (hW₂ : ∀ x, 0 ≤ W₂ x)
    (h1 : ∀ t, w t ≤ W₁ (ρ t)) (h2 : ∀ t, w t ≤ W₂ (ρ t)) (s1 : Summable fun x => W₁ x * |F x - G x|) (b1 : ∑' x, W₁ x * |F x - G x| ≤ A)
    (s2 : Summable fun x => W₂ x * G x) (b2 : ∑' x, W₂ x * G x ≤ B) : ∑ t, w t * F (ρ t) ≤ A + B := by
  calc ∑ t, w t * F (ρ t) ≤ ∑ t, (W₁ (ρ t) * |F (ρ t) - G (ρ t)| + W₂ (ρ t) * G (ρ t)) := sum_le_sum fun t _ => by
        calc w t * F (ρ t) = w t * (F (ρ t) - G (ρ t)) + w t * G (ρ t) := by ring
          _ ≤ w t * |F (ρ t) - G (ρ t)| + w t * G (ρ t) := by gcongr; exacts [hw t, le_abs_self _]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (h1 t) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (h2 t) (hG _))
    _ = ∑ t, W₁ (ρ t) * |F (ρ t) - G (ρ t)| + ∑ t, W₂ (ρ t) * G (ρ t) := sum_add_distrib
    _ ≤ A + B := add_le_add ((sum_le_tsum_rep (f := fun x => W₁ x * |F x - G x|) hρ (fun x => mul_nonneg (hW₁ x) (abs_nonneg _)) s1).trans b1)
        ((sum_le_tsum_rep (f := fun x => W₂ x * G x) hρ (fun x => mul_nonneg (hW₂ x) (hG x)) s2).trans b2)

theorem abs_sum_sub_tsum_le (hρ : Function.Injective ρ) (hF : ∀ x, x ∉ Set.range ρ → F x = 0) {W : S → ℝ} {A χ : ℝ} (hW : ∀ x, 1 ≤ W x) (hG : HasSum G χ)
    (s1 : Summable fun x => W x * |F x - G x|) (b1 : ∑' x, W x * |F x - G x| ≤ A) : |∑ t, F (ρ t) - χ| ≤ A := by
  have hle (x : S) : |F x - G x| ≤ W x * |F x - G x| := le_mul_of_one_le_left (abs_nonneg _) (hW x)
  have s2 : Summable fun x => |F x - G x| := s1.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have h1 : HasSum F (∑ t, F (ρ t)) := (hρ.hasSum_iff hF).1 (hasSum_fintype _)
  rw [← (h1.sub hG).tsum_eq]
  refine le_trans ?_ ((s2.tsum_le_tsum hle s1).trans b1)
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun x => F x - G x) s2

end Abstract

/-! ### The torus as a cube -/

section Torus

variable {N : ℕ} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

private theorem cube_rep (v : TorusSite N) : InTorusCube N (torusRep v) := by rw [InTorusCube, torusProj_torusRep]

theorem rep_zero : torusRep (0 : TorusSite N) = 0 := by
  funext k
  simp [torusRep]

theorem twoPoint_rep [NeZero N] (v : TorusSite N) : twoPoint (torusFieldLaw N ε g lam R 0) (torusRep v) = twoPoint (torusCutLawTop N ε g lam R 0) v := by
  have h := Limits.spinMoment_torusFieldLaw (ε := ε) (g := g) (lam := lam) (R := R) univ (x := ![torusRep 0, torusRep v]) fun j _ => by
    fin_cases j <;> exact cube_rep _
  rw [spinMoment_pair, spinMoment_pair] at h
  rw [twoPoint_eq_pairMoment, twoPoint_eq_pairMoment, ← rep_zero (N := N)]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, torusProj_torusRep] using h

theorem twoPoint_notMem [NeZero N] {x : Site} (hx : x ∉ Set.range (torusRep : TorusSite N → Site)) : twoPoint (torusFieldLaw N ε g lam R 0) x = 0 := by
  have h := Limits.spinMoment_torusFieldLaw_of_notMem (N := N) (ε := ε) (g := g) (lam := lam) (R := R) (x := ![0, x]) (mem_univ (1 : Fin 2))
    fun h => hx ⟨torusProj N x, h⟩
  rwa [spinMoment_pair] at h

/-- A family of sites of the torus with the first point at the origin, as a family in the cube. -/
@[expose] def repFamily {m : ℕ} (x : PinnedFamily (TorusSite N) m) : PinnedFamily Site m :=
  ⟨fun i => torusRep (x.1 i), fun i hi => (congrArg torusRep (x.2 i hi)).trans rep_zero⟩

theorem repFamily_injective {m : ℕ} : Function.Injective (repFamily : PinnedFamily (TorusSite N) m → PinnedFamily Site m) := fun _ _ h =>
  Subtype.ext (funext fun i => FiniteSet.torusRep_injective (congrFun (congrArg Subtype.val h) i))

theorem signedCumulant_rep [NeZero N] {m : ℕ} (x : PinnedFamily (TorusSite N) m) :
    signedCumulant (torusFieldLaw N ε g lam R 0) (repFamily x).1 = signedCumulant (torusCutLawTop N ε g lam R 0) x.1 := by
  refine (Limits.signedCumulant_torusFieldLaw fun j => cube_rep (x.1 j)).trans ?_
  simp only [torusProj_torusRep]

/-- "The diameter is that on the torus, which is at most the diameter in `ℤ³`" (line 5525). -/
theorem torusDiam_le [NeZero N] {m : ℕ} (x : PinnedFamily (TorusSite N) m) : torusDiam x.1 ≤ siteDiam (repFamily x).1 := by
  refine Real.iSup_le (fun p => ?_) Metric.diam_nonneg
  have h := FiniteSet.torusNorm_torusProj_le (N := N) (torusRep (x.1 p.1) - torusRep (x.1 p.2))
  rw [FiniteSet.torusProj_sub, torusProj_torusRep, torusProj_torusRep, siteNorm_sub, ← dist_eq_norm] at h
  exact h.trans (Metric.dist_le_diam_of_mem (Set.finite_range fun i => siteToSpace ((repFamily x).1 i)).isBounded ⟨p.1, rfl⟩ ⟨p.2, rfl⟩)

end Torus

end Phi44Eps.Proofs.GoodBounds
