module

public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm
public import SigmaModel.Defs.Obs.Torus

/-!
Row-to-column bounds for kernels covariant under translations, and mixed-norm Schur
estimates (L782, L4164, L4194, L4211). Use product coordinates for arbitrary
residues and label multiplicities, also with exponential weights via `KernelLe`.
The Schur estimates use `Bg.MixedNorm.proof`.
-/

public section

namespace SigmaModel.Tools

open MeasureTheory
open scoped NNReal

/-- A covariant kernel has column mass bounded by its row mass times the residue count. -/
theorem column_sum_le_of_covariant
    {G R S X Y : Type*} [AddCommGroup G] [Fintype R] {r : ℝ}
    (eX : G × R ≃ X) (eY : G × S ≃ Y) (K : X → Y → ℝ)
    (hn : ∀ x y, 0 ≤ K x y)
    (hcov : ∀ t a b k l, K (eX (a + t, k)) (eY (b + t, l)) =
      K (eX (a, k)) (eY (b, l)))
    (hr : ∀ x, Summable (K x) ∧ (∑' y, K x y) ≤ r) (y : Y) :
    Summable (fun x => K x y) ∧ (∑' x, K x y) ≤ (Fintype.card R : ℝ) * r := by
  obtain ⟨⟨b, l⟩, rfl⟩ := eY.surjective y
  let e : R × G ≃ X := (Equiv.prodComm R G).trans eX
  let f (p : R × G) := K (e p) (eY (b, l))
  have hshift (k : R) (z : G) : f (k, z) = K (eX (0, k)) (eY (b - z, l)) := by
    simpa [f, e] using hcov z 0 (b - z) k l
  have hrow (k : R) : Summable (fun z : G => f (k, z)) ∧
      (∑' z : G, f (k, z)) ≤ r := by
    let j (z : G) := eY (b - z, l)
    have hj : Function.Injective j := by
      intro u v huv
      have he := congrArg Prod.fst (eY.injective huv)
      exact sub_right_inj.mp he
    have hs := (hr (eX (0, k))).1.comp_injective hj
    simp only [hshift]
    exact ⟨hs, (hs.tsum_le_tsum_of_inj j hj
      (fun z _ => hn _ z) (fun _ => le_rfl) (hr (eX (0, k))).1).trans
      (hr (eX (0, k))).2⟩
  have hs : Summable f := (summable_prod_of_nonneg (fun p => hn (e p) _)).2
    ⟨fun k => (hrow k).1, (hasSum_fintype _).summable⟩
  refine ⟨e.summable_iff.mp hs, ?_⟩
  calc
    _ = ∑' p : R × G, f p := (e.tsum_eq _).symm
    _ = ∑ k : R, ∑' z : G, f (k, z) := by rw [hs.tsum_prod, tsum_fintype]
    _ ≤ ∑ _k : R, r := Finset.sum_le_sum fun k _ => (hrow k).2
    _ = _ := by simp

/-- Finite-sum form of the column estimate, for torus kernels. -/
theorem column_sum_le_of_covariant_finite
    {G R S X Y : Type*} [AddCommGroup G] [Fintype R] [Fintype X] [Fintype Y] {r : ℝ}
    (eX : G × R ≃ X) (eY : G × S ≃ Y) (K : X → Y → ℝ)
    (hn : ∀ x y, 0 ≤ K x y)
    (hcov : ∀ t a b k l, K (eX (a + t, k)) (eY (b + t, l)) =
      K (eX (a, k)) (eY (b, l)))
    (hr : ∀ x, (∑ y, K x y) ≤ r) (y : Y) :
    (∑ x, K x y) ≤ (Fintype.card R : ℝ) * r := by
  have h := column_sum_le_of_covariant eX eY K hn hcov
    (fun x => ⟨(hasSum_fintype _).summable, by simpa only [tsum_fintype] using hr x⟩) y
  simpa only [tsum_fintype] using h.2

/-- Schur for real majorants, with the output moments included. -/
theorem schur_of_real_sums
    {Ω X Y E F : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure Ω) {p r c : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (K : X → Y → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, (∑ y, K x y) ≤ r) (hcol : ∀ y, (∑ x, K x y) ≤ c)
    (f : Y → Ω → E) (g : X → Ω → F)
    (hf : ∀ y, MemLp (f y) (ENNReal.ofReal p) μ)
    (hg : ∀ x, AEStronglyMeasurable (g x) μ)
    (hG : ∀ x, ∀ᵐ ω ∂μ, ‖g x ω‖ ≤ ∑ y, K x y * ‖f y ω‖) :
    (∀ x, MemLp (g x) (ENNReal.ofReal p) μ) ∧
      Bg.MixedNorm.squareNorm μ p g ≤ Real.sqrt (r * c) * Bg.MixedNorm.squareNorm μ p f := by
  let K' (x : X) (y : Y) : ℝ≥0 := ⟨K x y, hn x y⟩
  exact Bg.MixedNorm.proof.2.2.1 Ω Y X E F μ p K' f g r c hp hr hc hf hg hG hrow hcol

end SigmaModel.Tools
