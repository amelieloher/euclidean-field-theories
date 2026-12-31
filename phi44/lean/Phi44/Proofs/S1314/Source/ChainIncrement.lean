module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S12.TransferOfGradients
import Phi44.Proofs.S1314.Source.ChainTelescope
import Phi44.Proofs.S1314.TwoGrad.Tower
import Phi44.Proofs.S1314.TwoGrad.LiftContraction
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S12.Testing.Calculus

/-! The form-domain tests used in the one-step remainder telescope,
paper lines 4590–4598. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

open TwoGrad S12Testing

private theorem field_difference_bound {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {u w : TorusField N → TorusSite N → ℂ}
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    Real.sqrt (sqNormField μ (u - w)).toReal ≤
      2 * (Real.sqrt (sqNormField μ u).toReal + Real.sqrt (sqNormField μ w).toReal) := by
  let v : TorusField N → TorusSite N → ℂ := fun φ x => -w φ x
  have hv (i : TorusSite N) : MemLp (fun φ => v φ i) 2 μ := (hw i).neg
  have hh := sqNormField_add_le u v hu hv
  have hTwo : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h₁ := ENNReal.mul_ne_top hTwo (sqNormField_ne_top hu)
  have h₂ := ENNReal.mul_ne_top hTwo (sqNormField_ne_top hv)
  have hNeg : sqNormField μ v = sqNormField μ w := by
    unfold sqNormField
    simp only [v, enorm_neg]
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) hh
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, hNeg] at hR
  let a := Real.sqrt (sqNormField μ u).toReal
  let b := Real.sqrt (sqNormField μ w).toReal
  have hB : 2 * (sqNormField μ u).toReal + 2 * (sqNormField μ w).toReal ≤ (2 * (a + b)) ^ 2 := by
    rw [← Real.sq_sqrt (x := (sqNormField μ u).toReal) ENNReal.toReal_nonneg,
      ← Real.sq_sqrt (x := (sqNormField μ w).toReal) ENNReal.toReal_nonneg]
    change 2 * a ^ 2 + 2 * b ^ 2 ≤ _
    nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonneg (show 0 ≤ a from Real.sqrt_nonneg _) (show 0 ≤ b from Real.sqrt_nonneg _)]
  have he : u - w = fun φ x => u φ x + v φ x := by
    funext φ x
    exact sub_eq_add_neg _ _
  rw [he]
  exact (Real.sqrt_le_sqrt (hR.trans hB)).trans_eq (Real.sqrt_sq (by positivity))

/-- If the consecutive reverse predictions have controlled gradients,
their round-trip difference is a valid test with controlled norm and
gradient on the earlier level. -/
public theorem prediction_chain_increment (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (n : ℕ) (hn : n + 1 ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
    let ν : Measure (TorusField (Ch.side (n + 1))) := Ch.extLaw (n + 2)
    let e := show n + 1 + 1 ≤ Ch.M + 1 by change n + 1 + 1 ≤ M + 1; omega
    ∀ (u : TorusField (Ch.side 0) → ℂ)
      (v : TorusField (Ch.side n) → TorusSite (Ch.side n) → ℂ)
      (w : TorusField (Ch.side (n + 1)) → TorusSite (Ch.side (n + 1)) → ℂ),
      let un := Ch.spinsTo n (by change n ≤ M; omega) u
      let un' := Ch.spinsTo (n + 1) hn u
      IsWeakGrad μ un v → IsWeakGrad ν un' w →
      let f (φ : TorusField (Ch.side n)) := un φ - Ch.condExpDown (n + 1) 1 e un' φ
      ∃ V, IsWeakGrad μ f V ∧
        Real.sqrt (sqNormField μ V).toReal ≤
          2 * (Real.sqrt (sqNormField μ v).toReal + (b : ℝ)⁻¹ * Real.sqrt (sqNormField ν w).toReal) := by
  intro Ch μ ν e u v w un un' hv hw f
  let L : TorusField (Ch.side n) → ℂ := Ch.condExpDown (n + 1) 1 e un'
  have hWData : ∃ W : TorusField (Ch.side n) → TorusSite (Ch.side n) → ℂ,
      IsWeakGrad μ L W ∧ (sqNormField μ W).toReal ≤
        (Ch.extEll (n + 1) / Ch.extEll (n + 1 + 1)) ^ 2 * (sqNormField ν w).toReal :=
    forward_lift_gradient_sq_le hD hCons hLift b Q M mass g hg ho n 1 e un' w hw
  obtain ⟨W, hW, hSq⟩ := hWData
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : Ch.extEll (n + 1) / Ch.extEll (n + 1 + 1) = (b : ℝ)⁻¹ := by
    change (b : ℝ) ^ n / (b : ℝ) ^ (n + 1) = _
    rw [pow_succ]
    field_simp [hb.ne']
  have hReal := Real.sqrt_le_sqrt hSq
  rw [hr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hb.le)] at hReal
  have hSub : IsWeakGrad μ f (v - W) := by
    have hh := weakGrad_sub_smul hv hW 1
    rw [one_smul, one_smul] at hh
    exact hh
  refine ⟨v - W, hSub, (field_difference_bound hv.2.1 hW.2.1).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right hReal _) (by norm_num)

/-- A pair of successive conditional pairings differs by testing the
earlier response against the round-trip prediction difference. -/
public theorem prediction_chain_pairing_step (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (n : ℕ) (hn : n + 1 ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
    let ν : Measure (TorusField (Ch.side (n + 1))) := Ch.extLaw (n + 2)
    let e := show n + 1 + 1 ≤ Ch.M + 1 by change n + 1 + 1 ≤ M + 1; omega
    ∀ (R u : TorusField (Ch.side 0) → ℂ),
      let rn := Ch.spinsTo n (by change n ≤ M; omega) R
      let un := Ch.spinsTo n (by change n ≤ M; omega) u
      let rn' := Ch.spinsTo (n + 1) hn R
      let un' := Ch.spinsTo (n + 1) hn u
      MemLp rn 2 μ → MemLp un 2 μ →
      l2Inner μ rn un - l2Inner ν rn' un' = l2Inner μ rn (fun φ => un φ - Ch.condExpDown (n + 1) 1 e un' φ) := by
  intro Ch μ ν e R u rn un rn' un' hR hu
  have hsplit (f : TorusField (Ch.side 0) → ℂ) :
      Ch.spinsTo (n + 1) hn f = Ch.condExpUp (n + 1) 1 e (Ch.spinsTo n (by change n ≤ M; omega) f) :=
    spinsTo_split Ch n 0 hn f
  have hr : rn' = Ch.condExpUp (n + 1) 1 e rn := hsplit R
  have hh : un' = Ch.condExpUp (n + 1) 1 e un := hsplit u
  rw [hr, hh]
  exact conditional_pairing_difference hD hCons b Q M mass g hg (n + 1) 1 e rn un hR hu

end Phi44.Proofs.Source
