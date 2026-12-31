module

public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Proofs.Spin.Contraction.Alignment

/-!
# One aligned prediction step
L3522–L3533. Combining the two continuations and normalizing the result.
-/

public section

open scoped ENNReal
namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction

theorem aligned_good {S : Finset Lattice} {n : ℕ} (b : ℝ) (e : Sph n) :
    spinGood b 3 (fun _ : S => e) := by
  intro y _
  simp only [sub_self, norm_zero]
  unfold spinNoise
  positivity

theorem aligned_size {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ) (e : Sph n) :
    spinSize o b J (fun _ => e) = 1 := by simp [spinSize]

theorem near_combination {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    {U E G : (S → Amb n) → Tensor n l}
    (hU : SpinTestNear b U) (hE : SpinTestNear b E) (hG : ContDiff ℝ 1 G)
    (a η : ℝ) :
    SpinTestNear b (fun q => a⁻¹ • (U q + E q - η • G q)) := by
  obtain ⟨V, hV, hUV, hv⟩ := hU
  obtain ⟨W, hW, hEW, hw⟩ := hE
  refine ⟨V ∩ W, hV.inter hW, ?_, fun q hq => ⟨hv q hq, hw q hq⟩⟩
  have h₁ : ContDiffOn ℝ 1 U (V ∩ W) := hUV.mono Set.inter_subset_left
  have h₂ : ContDiffOn ℝ 1 E (V ∩ W) := hEW.mono Set.inter_subset_right
  have h₃ : ContDiffOn ℝ 1 (fun q => η • G q) (V ∩ W) := hG.contDiffOn.const_smul η
  exact ((h₁.add h₂).sub h₃).const_smul _

theorem equiv_combination {S : Finset Lattice} {n l : ℕ}
    {U E G : (S → Amb n) → Tensor n l}
    (hU : SpinEquivariant U) (hE : SpinEquivariant E) (hG : SpinEquivariant G)
    (a η : ℝ) :
    SpinEquivariant (fun q => a⁻¹ • (U q + E q - η • G q)) := by
  constructor
  · intro q
    exact (symTraceless n l).smul_mem _ ((symTraceless n l).sub_mem
      ((symTraceless n l).add_mem (hU.1 q) (hE.1 q)) ((symTraceless n l).smul_mem _ (hG.1 q)))
  · intro g q
    dsimp only
    rw [hU.2 g q, hE.2 g q, hG.2 g q]
    change _ = tensorRotationIsometry g (a⁻¹ • (U (ambientConfig q) +
      E (ambientConfig q) - η • G (ambientConfig q)))
    rw [map_smul, map_sub, map_add, map_smul]
    rfl

theorem normalization_identity {E : Type} [AddCommGroup E] [Module ℝ E]
    {a c r η : ℝ} (ha : a ≠ 0) (hs : a = c + r + η) (U V G : E) :
    a⁻¹ • ((c • G + V) + (r • G + U)) - G =
      a⁻¹ • (U + V - η • G) := by
  have hscale : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have hsum : a⁻¹ * (c + r + η) = 1 := by rw [← hs]; exact hscale
  rw [mul_add, mul_add] at hsum
  simp only [smul_add, smul_sub, smul_smul]
  have hcoeff : a⁻¹ * c + a⁻¹ * r - 1 = -(a⁻¹ * η) := by linarith
  calc
    _ = (a⁻¹ * c + a⁻¹ * r - 1) • G + (a⁻¹ • U + a⁻¹ • V) := by
      rw [sub_smul, add_smul, one_smul]
      abel
    _ = _ := by rw [hcoeff, neg_smul]; abel

theorem alignment_error {S : Finset Lattice} {n l : ℕ}
    {b J g C : ℝ} (hg : 0 < g) (hC : 0 ≤ C)
    (hn : 2 ≤ n) (o : S) (E : (S → Amb n) → Tensor n l) (hE : SpinEquivariant E)
    (hbound : ∀ V : Config S n, spinGood b 3 V →
      (ENNReal.ofReal ‖E (ambientConfig V)‖ +
        ENNReal.ofReal (|spinParallel o E (ambientConfig V)| / g)) /
        spinSize o b J V ^ 6 ≤ ENNReal.ofReal (C * g ^ 3)) :
    ∃ η : ℝ, (∀ e : Sph n, E (fun _ => e) = η • harmonic l e) ∧
      |η| ≤ C * g ^ 4 := by
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  let η := inner ℝ (harmonic l (e : Amb n)) (E (fun _ => e))
  have h := alignment_coefficient hn e (fun v => E (fun _ => v))
    (fun v => hE.1 (fun _ => v)) (fun R v => hE.2 R (fun _ => v))
  refine ⟨η, h, ?_⟩
  have hval := hbound (fun _ => e) (aligned_good b e)
  rw [aligned_size, one_pow, div_one] at hval
  have hη : ENNReal.ofReal (|η| / g) ≤ ENNReal.ofReal (C * g ^ 3) := by
    refine le_trans ?_ hval
    have hηeq : |η| = |spinParallel o E (ambientConfig (fun _ => e))| := by
      change |inner ℝ (harmonic l (e : Amb n)) (E (fun _ => e))| =
        |inner ℝ (E (fun _ => e)) (harmonic l (e : Amb n))|
      rw [real_inner_comm]
    rw [hηeq]
    exact le_add_self
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hη
  have hmul := (div_le_iff₀ hg).1 hreal
  nlinarith only [hmul]

end SigmaModel.SpinPredictionBounds
