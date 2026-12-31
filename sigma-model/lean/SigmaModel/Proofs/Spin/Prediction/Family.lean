module

public import SigmaModel.Proofs.Spin.Prediction.Recursion
public import SigmaModel.Proofs.Spin.Prediction.TestBounds
public import SigmaModel.Proofs.Spin.Prediction.Rows

/-!
# Depth-independent test family
L3505–L3514 and L3522–L3535. A single family is chosen on the longest
eligible prefix. Every earlier endpoint uses the same family.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

theorem family_tests {n l k L h : ℕ} [NeZero L] {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {J C₀ C₁ T A : ℝ} {K : ℕ}
    (hn : 3 ≤ n) (hJ : 1 ≤ J) (_hA : 0 < A) (h₀ : C₀ ≤ A) (h₁ : C₁ ≤ A) (hT : T ≤ A)
    (hb : ∀ m ≤ h, 1 < b (k+m)) (_hB : ∀ m ≤ h, 0 < B (k+m))
    (hmass : ∀ m x, HasSum (predChain g C k m x) 1)
    (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (r : ∀ m x, Remainder (n := n) (l := l) (centre (g := g) (b := b) k m x)
      (b (k+m)) J C₀ C₁)
    (a : ℕ → Lattice → ℝ)
    (hbase : ∀ x, r 0 x = Remainder.zero (centre k 0 x) (b (k+0)) J C₀ C₁)
    (hstep : ∀ m < h, ∀ x,
      let Y := centre (g := g) (b := b) k (m+1) x
      let F := cutoffTest (b (k+m)) (spinPredLinear l g C b k m x (centre k m x)) (r m x).val
      let Q := (aux m).predictOn (g (k+m)) (ancestor g k x m) Y F
      (0 < a m x ∧ |a m x - (1 - spinEigenvalue n l * spinNoise (b (k+m)) ^ 2 *
        predVar g C k m x / 2)| ≤ T * spinNoise (b (k+m)) ^ 4) ∧
      (∀ e : Sph n, Q (fun _ => e) = a m x • harmonic l e) ∧
      ∀ V : Config (spinPredWindow g b k (m+1) x) n, spinGood (b (k+(m+1))) 3 V →
        (r (m+1) x).val (ambientConfig V) = (a m x)⁻¹ • Q V -
          spinPredLinear l g C b k (m+1) x Y (ambientConfig V))
    (hamp : ∀ m ≤ h, ∀ x, |(∏ i ∈ Finset.range m, a i x) /
      spinAmplitude n l (B k) (B (k+m)) - 1| ≤ A / B (k+m))
    (hglobal : ∀ m ≤ h, ∀ x,
      let o := centre (g := g) (b := b) k m x
      let G := spinPredLinear l g C b k m x o
      let F := cutoffTest (b (k+m)) G (r m x).val
      (∃ U : Set (spinPredWindow g b k m x → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
        ∀ q : Config (spinPredWindow g b k m x) n, ambientConfig q ∈ U) ∧
      ∀ q : Config (spinPredWindow g b k m x) n,
        ‖F (ambientConfig q)‖ ≤ A ∧
        ∀ y, spinSiteDeriv F q y ≤ ENNReal.ofReal (A * spinDecay (euclNorm (y.1 - o.1))) ∧
          spinSiteDeriv (F-G) q y ≤ ENNReal.ofReal (A * spinNoise (b (k+m))^2 *
            (1+Real.log (B (k+m)))^K)) :
    ∃ D : SpinPredictionData n l g b k, (∀ m < h, SpinNextTest C D aux m) ∧
      SpinPredictionTests C B (k+h) A K D := by
  classical
  let D : SpinPredictionData n l g b k :=
    ⟨fun m x => cutoffTest (b (k+m)) (spinPredLinear l g C b k m x (centre k m x)) (r m x).val, a⟩
  refine ⟨D, ?_, ?_⟩
  · intro m hm
    unfold SpinNextTest
    dsimp only
    intro x Y hY
    have he : Y = centre k (m+1) x := Subtype.ext hY
    subst Y
    obtain ⟨_, he, hv⟩ := hstep m hm x
    exact ⟨he, cutoffTest_next (hb (m+1) (by omega)) hv⟩
  · intro m hm x
    have hm' : m ≤ h := by omega
    let o := centre (g := g) (b := b) k m x
    let G := spinPredLinear (n := n) l g C b k m x o
    have hga : ∀ e : Sph n, G (fun _ => e) = harmonic l e :=
      aligned_linear _ (SpinLinearBounds.sharp_mass _ _ (hmass m x))
    have hge : SpinEquivariant G := spinLinear_equivariant (by omega : 2 ≤ n) _
    refine ⟨cutoffTest_aligned hga (r m x).aligned, cutoffTest_equiv hge (r m x).equiv,
      ?_, (hglobal m hm' x).1, ?_, hamp m hm' x, ?_, ?_⟩
    · intro hmzero q y hy
      subst m
      have hy' : y = centre k 0 x := Subtype.ext hy
      subst y
      change cutoffTest _ _ (r 0 x).val (ambientConfig q) = _
      rw [hbase]
      simp only [cutoffTest, Remainder.zero, Pi.zero_apply, smul_zero, add_zero]
      exact base_linear x (centre k 0 x) rfl q
    · intro hmout
      obtain ⟨⟨ha, he⟩, _⟩ := hstep m (by omega) x
      exact ⟨ha, he.trans (mul_le_mul_of_nonneg_right hT (by positivity))⟩
    · intro o' ho
      have ho' : o' = o := Subtype.ext ho
      subst o'
      refine ⟨(r m x).val, (r m x).near, (r m x).equiv, fun _ _ => rfl, ?_, ?_⟩
      · have hg : 0 < spinNoise (b (k+m)) :=
          inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hb m hm']))
        exact (semi_mono_size hg hJ o (r m x).val).trans ((r m x).full.trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hg.le _))))
      · have hg : 0 < spinNoise (b (k+m)) :=
          inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hb m hm']))
        exact (semi_mono_size hg hJ o (spinParallel o (r m x).val)).trans
          ((r m x).parallel.trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hg.le _))))
    · intro q
      obtain ⟨hnorm, hy⟩ := (hglobal m hm' x).2 q
      refine ⟨hnorm, fun y => ⟨(hy y).1, ?_⟩⟩
      intro o' ho
      have ho' : o' = o := Subtype.ext ho
      subst o'
      exact (hy y).2

end SigmaModel.SpinPredictionBounds
