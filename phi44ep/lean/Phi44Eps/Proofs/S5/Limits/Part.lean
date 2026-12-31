module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.Comparison.Moments
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.Moments

/-!
# All moments: a part of the sites with its own law against the whole

Paper `paper/phi44eps.tex`, lines 1049–1053: "Let `J` belong to `E^{(k)}`, and `J'` to the free law in `Λ` with independent spins outside. The last factor is bounded, and so are the row sums of `J - J'`."
Here `f` is an injection of the finite set `X` into the finite set `Y`, for instance of `Λ` into a larger finite set or into a torus.

* `momentConst`, `spinMoment_le_const`: a bound of all moments of order `m` by a bound of the second moments.
* `spinMoment_sub_le_part`: the display of lines 1050–1052, with a bound `D` of the row sums of the difference of the two matrices.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Limits

/-- A bound of the moments of order `m`, if the second moments are at most `M`. -/
@[expose] noncomputable def momentConst (m : ℕ) (M : ℝ) : ℝ := m * (1 + (2 * m - 1).doubleFactorial * M ^ m)

theorem momentConst_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ momentConst m M := by
  unfold momentConst
  positivity

private theorem prod_le_sum {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) : ∏ i, a i ≤ ∑ i, (1 + a i ^ (2 * m)) := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image univ (fun i => |a i|) hne
  calc ∏ i, a i ≤ |∏ i, a i| := le_abs_self _
    _ = ∏ i, |a i| := abs_prod univ a
    _ ≤ |a k| ^ m := (prod_le_prod₀ (fun i _ => abs_nonneg _) hmax).trans_eq (by simp)
    _ ≤ 1 + a k ^ (2 * m) := by
        rw [mul_comm, pow_mul, ← sq_abs, abs_pow]
        nlinarith [sq_nonneg (|a k| ^ m - 1), pow_nonneg (abs_nonneg (a k)) m]
    _ ≤ ∑ i, (1 + a i ^ (2 * m)) := single_le_sum (f := fun i => 1 + a i ^ (2 * m))
        (fun i _ => add_nonneg zero_le_one ((even_two_mul _).pow_nonneg _)) hk

/-- All moments of order `m ≥ 1` are bounded by the second moments. -/
theorem spinMoment_le_const {X : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hG : GaussianMomentBounds μ) {M : ℝ}
    (hM : ∀ x, pairMoment μ x x ≤ M) {m : ℕ} (hm : 1 ≤ m) (x : Fin m → X) : spinMoment μ univ x ≤ momentConst m M := by
  have hP := hμ.1
  have h0 (y : X) : 0 ≤ pairMoment μ y y := integral_nonneg fun φ => mul_self_nonneg (φ y)
  have hi (i : Fin m) : Integrable (fun φ : X → ℝ => φ (x i) ^ (2 * m)) μ := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using FreeInequalities.integrable_prod hμ (univ : Finset (Fin (2 * m))) fun _ => x i
  have hpow (i : Fin m) : ∫ φ, φ (x i) ^ (2 * m) ∂μ ≤ (2 * m - 1).doubleFactorial * M ^ m := by
    have h := (hG {x i} fun _ => 1).1 m hm
    simp only [linearSum, absQuadratic, sum_singleton, one_mul, abs_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 _) (hM _) m) (Nat.cast_nonneg _))
  calc spinMoment μ univ x ≤ ∫ φ, ∑ i, (1 + φ (x i) ^ (2 * m)) ∂μ :=
        integral_mono (FreeInequalities.integrable_prod hμ univ x) (integrable_finsetSum _ fun i _ => (integrable_const 1).add (hi i)) fun φ => prod_le_sum hm _
    _ = ∑ i, (1 + ∫ φ, φ (x i) ^ (2 * m) ∂μ) := by
        rw [integral_finsetSum univ (f := fun i (φ : X → ℝ) => 1 + φ (x i) ^ (2 * m)) fun i _ => (integrable_const 1).add (hi i)]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_add (integrable_const 1) (hi i)]
        simp
    _ ≤ ∑ _i : Fin m, (1 + (2 * m - 1).doubleFactorial * M ^ m) := sum_le_sum fun i _ => add_le_add le_rfl (hpow i)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The law on `X` is a marginal of a ferromagnet on `Y` with couplings at most `K`; the rows of the difference. -/
private theorem exists_decoupled {f : X → Y} (hf : Function.Injective f) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} {K : Matrix Y Y ℝ}
    (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K) (hle : ∀ u v, J u v ≤ K (f u) (f v)) :
    ∃ L : Matrix Y Y ℝ, IsFerromagnetic L ∧ (∀ y z, L y z ≤ K y z) ∧ (ferroLaw g b L 0).map (fun φ u => φ (f u)) = ferroLaw g b J 0 ∧
      (∀ u, ∑ v, (K (f u) v - L (f u) v) = ∑ v, K (f u) v - ∑ v, J u v) ∧ ∀ y ∉ Set.range f, ∑ v, (K y v - L y v) ≤ ∑ v, K y v - K y y := by
  classical
  let p : Y → Prop := fun y => y ∈ Set.range f
  let instFintypeLimitsRange : Fintype {y // p y} := Subtype.fintype p
  let e : X ≃ {y // p y} := Equiv.ofInjective f hf
  let L : Matrix Y Y ℝ := fun y z => if hy : p y then (if hz : p z then J (e.symm ⟨y, hy⟩) (e.symm ⟨z, hz⟩) else 0) else (if p z then 0 else K y z)
  have hp (u : X) : p (f u) := ⟨u, rfl⟩
  have hLf (u v : X) : L (f u) (f v) = J u v := by
    have he (u : X) : e.symm ⟨f u, hp u⟩ = u := e.symm_apply_apply u
    simp only [L, hp, dite_true, he]
  have hL : IsFerromagnetic L := by
    refine ⟨Matrix.IsSymm.ext fun y z => ?_, fun y z hyz => ?_⟩
    · by_cases hy : p y <;> by_cases hz : p z <;> simp only [L, hy, hz, dite_true, dite_false, ite_true, ite_false]
      · exact hJ.1.apply _ _
      · exact hK.1.apply _ _
    · by_cases hy : p y <;> by_cases hz : p z <;> simp only [L, hy, hz, dite_true, dite_false, ite_true, ite_false, le_refl]
      · exact hJ.2 _ _ fun h => hyz (congrArg Subtype.val (e.symm.injective h))
      · exact hK.2 _ _ hyz
  refine ⟨L, hL, fun y z => ?_, ?_, fun u => ?_, fun y hy => ?_⟩
  · by_cases hy : p y <;> by_cases hz : p z
    · obtain ⟨u, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hz
      rw [hLf]
      exact hle u v
    · simp only [L, hy, hz, dite_true, dite_false]
      exact hK.2 _ _ fun h => hz (h ▸ hy)
    · simp only [L, hy, hz, dite_false, ite_true]
      exact hK.2 _ _ fun h => hy (h ▸ hz)
    · simp only [L, hy, hz, dite_false, ite_false, le_refl]
  · have h1 := (ferroLawDecoupled Y p g b L 0 hg fun y z hy hz => by simp only [L, hy, hz, dite_true, dite_false, ite_true, and_self]).1
    have h2 := FreeInequalities.ferroLaw_map_equiv e g b (L.submatrix Subtype.val Subtype.val) fun _ => 0
    have h3 : (L.submatrix Subtype.val Subtype.val).submatrix e e = J := by
      ext u v
      exact hLf u v
    rw [h3] at h2
    refine Eq.trans ?_ h2
    have h4 : (ferroLaw g b L 0).map (fun φ (y : {y // p y}) => φ y) = ferroLaw g b (L.submatrix Subtype.val Subtype.val) fun _ => 0 := h1
    rw [← h4, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  · rw [sum_sub_distrib]
    congr 1
    refine (Fintype.sum_of_injective f hf _ _ (fun v hv => ?_) fun v => (hLf u v).symm).symm
    have hv' : ¬p v := hv
    simp only [L, hp, hv', dite_true, dite_false]
  · have hy' : ¬p y := hy
    have h1 : L y y = K y y := by simp only [L, hy', dite_false, ite_false]
    rw [sum_sub_distrib]
    have h2 : L y y ≤ ∑ v, L y v := by
      rw [← add_sum_erase univ (fun v => L y v) (mem_univ y)]
      exact le_add_of_nonneg_right (sum_nonneg fun v hv => hL.2 _ _ (ne_of_mem_erase hv).symm)
    linarith

/-- **The display of lines 1050–1052** for a ferromagnet on `Y` and the law on the part `X`, independent of the rest. `D` bounds the row sums of the difference of the matrices. -/
theorem spinMoment_sub_le_part {f : X → Y} (hf : Function.Injective f) {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} {K : Matrix Y Y ℝ}
    (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K) (hle : ∀ u v, J u v ≤ K (f u) (f v)) {D : Y → ℝ}
    (hD : ∀ u, ∑ v, K (f u) v - ∑ v, J u v ≤ D (f u)) (hD' : ∀ y ∉ Set.range f, ∑ v, K y v - K y y ≤ D y) {M : ℝ}
    (hM : ∀ y, pairMoment (ferroLaw g b K 0) y y ≤ M) {m : ℕ} (x : Fin m → X) :
    spinMoment (ferroLaw g b K 0) univ (f ∘ x) - spinMoment (ferroLaw g b J 0) univ x ≤
      ∑ j, ∑ u, momentConst m M * (pairMoment (ferroLaw g b K 0) (f (x j)) u * D u) := by
  classical
  obtain ⟨L, hL, hLK, hmap, hrow, hrow'⟩ := exists_decoupled hf hgb.1 b hJ hK hle
  rw [← hmap, FreeLaws.spinMoment_map]
  refine (momentComparison Y g b K L hgb hK hL hLK m (f ∘ x)).2.trans (sum_le_sum fun j _ => sum_le_sum fun u _ => ?_)
  obtain ⟨hμ, hGr⟩ := (correlationInequalitiesGriffiths Y g).1 b K hgb hK
  have hG := (correlationInequalitiesMoments Y g b K hgb hK).2.2.1
  have hm : 1 ≤ m := by have := j.2; omega
  have hpair (y z : Y) : 0 ≤ pairMoment (ferroLaw g b K 0) y z := by
    rw [FreeInequalities.pairMoment_eq]
    exact (hGr 2 0 _ ![]).1
  have hM0 : 0 ≤ M := (hpair u u).trans (hM u)
  have hlast (v : Y) : ∫ φ, φ v * ∏ i' ∈ univ.erase j, φ ((f ∘ x) i') ∂ferroLaw g b K 0 ≤ momentConst m M := by
    refine le_trans (le_of_eq ?_) (spinMoment_le_const hμ hG hM hm (Function.update (f ∘ x) j v))
    refine integral_congr_ae (.of_forall fun φ => ?_)
    change _ = ∏ i, φ (Function.update (f ∘ x) j v i)
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have hDu : ∑ v, (K u v - L u v) ≤ D u := by
    by_cases hu : u ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hu
      exact (hrow u).trans_le (hD u)
    · exact (hrow' u hu).trans (hD' u hu)
  calc ∑ v, pairMoment (ferroLaw g b K 0) ((f ∘ x) j) u * (K u v - L u v) * ∫ φ, φ v * ∏ i' ∈ univ.erase j, φ ((f ∘ x) i') ∂ferroLaw g b K 0
      ≤ ∑ v, pairMoment (ferroLaw g b K 0) ((f ∘ x) j) u * (K u v - L u v) * momentConst m M :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hlast v) (mul_nonneg (hpair _ _) (sub_nonneg.2 (hLK u v)))
    _ = momentConst m M * (pairMoment (ferroLaw g b K 0) (f (x j)) u * ∑ v, (K u v - L u v)) := by
        rw [← sum_mul, ← mul_sum, mul_comm]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDu (hpair _ _)) (momentConst_nonneg m hM0)

end Phi44Eps.Proofs.Limits
