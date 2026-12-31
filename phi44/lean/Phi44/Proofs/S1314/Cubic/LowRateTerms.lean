module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Cubic.BlockContraction
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.Cubic.FormIntegration

/-!
# The pairing terms in the low-rate estimate

At `R'=R` the two (e.tested) identities cancel the classical gradient
of the prediction. The remaining averaged gradient is estimated by
splitting it at the reference length `ℓ_j`.
-/

open Filter MeasureTheory
open scoped ENNReal Matrix ComplexConjugate Topology

namespace Phi44.Proofs

private theorem cubic_spinsTo_add_ae (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (f f' : TorusField (levelSide Q b M 0) → ℂ)
    (hf : MemLp f 2 (spinLaw b Q M mass g)) (hf' : MemLp f' 2 (spinLaw b Q M mass g)) :
    let C := depthChain b Q M mass g
    C.spinsTo j hj (f + f') =ᵐ[levelLaw b Q M mass g j] C.spinsTo j hj f + C.spinsTo j hj f' := by
  intro C
  have hh (i : Fin 2) (_ : i ∈ Finset.univ) :
      MemLp (![f, f'] i) 2 (spinLaw b Q M mass g) := by
    fin_cases i
    · exact hf
    · exact hf'
  have he := cubic_spinsTo_sum_ae hcons b Q M mass g hg j hj Finset.univ ![f, f'] hh
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  exact he

private theorem cubic_memLp_block (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    {G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ}
    (hG : ∀ x, MemLp (fun φ => G φ x) 2 (C.extLaw 0)) (y : TorusSite (C.side j)) :
    MemLp (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x) 2 (C.extLaw 0) :=
  memLp_finsetSum _ fun x _ => (hG x).const_mul _

/-- An averaged vector field can be passed through the block matrix.
This permits use of the averaged-gradient estimate at length `ℓ_j`. -/
public theorem cubic_spinsTo_block_after_average (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (mass g : ℝ) (hg : 0 < g)
    (j : ℕ) (hj : j ≤ M) (G : TorusField (levelSide Q b M 0) → TorusSite (levelSide Q b M 0) → ℂ)
    (hG : ∀ x, MemLp (fun φ => G φ x) 2 (spinLaw b Q M mass g)) :
    let C := depthChain b Q M mass g
    sqNormField (levelLaw b Q M mass g j)
      (C.spinsToField j hj fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x) ≤
    sqNormField (levelLaw b Q M mass g j) (C.spinsToField j hj G) := by
  intro C
  have hjC : j ≤ C.M := hj
  have he (y : TorusSite (C.side j)) :
      C.spinsTo j hjC (fun φ => ∑ x, (C.spinBlockSum j hjC y x : ℂ) * G φ x) =ᵐ[levelLaw b Q M mass g j]
        fun φ => ∑ x, (C.spinBlockSum j hjC y x : ℂ) * C.spinsTo j hjC (fun ψ => G ψ x) φ := by
    have hh := cubic_spinsTo_sum_ae hcons b Q M mass g hg j hj Finset.univ
      (fun x φ => (C.spinBlockSum j hjC y x : ℂ) * G φ x) (fun x _ => (hG x).const_mul _)
    filter_upwards [hh] with φ hφ
    refine hφ.trans (Finset.sum_congr rfl fun x _ => ?_)
    exact congrFun (cubic_spinsTo_const_mul C j hjC (fun ψ => G ψ x)
      (C.spinBlockSum j hjC y x : ℂ)) φ
  unfold sqNormField
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.mpr he] with φ hφ
  have hc := cubic_spinBlockSum_contraction C hb j hj (C.spinsToField j hjC G φ)
  have hc' :
      (∑ y, ‖∑ x, (C.spinBlockSum j hjC y x : ℂ) * C.spinsToField j hjC G φ x‖ ^ 2) ≤
        ∑ x, ‖C.spinsToField j hjC G φ x‖ ^ 2 := hc
  change (∑ y, ‖C.spinsTo j hjC (fun ψ => ∑ x, (C.spinBlockSum j hjC y x : ℂ) * G ψ x) φ‖ₑ ^ 2) ≤ _
  have hsum : (∑ y, ‖C.spinsTo j hjC (fun ψ => ∑ x, (C.spinBlockSum j hjC y x : ℂ) * G ψ x) φ‖ₑ ^ 2) =
      ∑ y, ‖∑ x, (C.spinBlockSum j hjC y x : ℂ) * C.spinsToField j hjC G φ x‖ₑ ^ 2 := by
    exact Finset.sum_congr rfl fun y _ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (hφ y)
  rw [hsum]
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal hc'

/-- The block prediction of a sum is the sum of the two block
predictions, at almost every field. -/
public theorem cubic_spinsToField_block_add (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (G H : TorusField (levelSide Q b M 0) → TorusSite (levelSide Q b M 0) → ℂ)
    (hG : ∀ x, MemLp (fun φ => G φ x) 2 (spinLaw b Q M mass g))
    (hH : ∀ x, MemLp (fun φ => H φ x) 2 (spinLaw b Q M mass g)) :
    let C := depthChain b Q M mass g
    (C.spinsToField j hj (fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * (G φ x + H φ x))) =ᵐ[levelLaw b Q M mass g j]
      (C.spinsToField j hj (fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x) +
        C.spinsToField j hj (fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * H φ x)) := by
  intro C
  have he (y : TorusSite (C.side j)) :=
    cubic_spinsTo_add_ae hcons b Q M mass g hg j hj
      (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x)
      (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * H φ x)
      (cubic_memLp_block C j hj hG y) (cubic_memLp_block C j hj hH y)
  filter_upwards [ae_all_iff.mpr he] with φ hφ
  funext y
  have heq : (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * (G φ x + H φ x)) =
      (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x) +
      (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * H φ x) := by
    funext φ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact (congrArg (fun F => C.spinsTo j hj F φ) heq).trans (hφ y)

private theorem cubic_l2InnerField_ae_add {X Y : Type} [Fintype X] [Fintype Y]
    (μ : Measure (X → ℝ)) (v f g H : (X → ℝ) → Y → ℂ)
    (hf : ∀ y, MemLp (fun φ => f φ y) 2 μ) (hg : ∀ y, MemLp (fun φ => g φ y) 2 μ)
    (hv : ∀ y, MemLp (fun φ => v φ y) 2 μ) (h : H =ᵐ[μ] f + g) :
    l2InnerField μ v H = l2InnerField μ v f + l2InnerField μ v g := by
  have hi {a : (X → ℝ) → Y → ℂ} (ha : ∀ y, MemLp (fun φ => a φ y) 2 μ) :
      Integrable (fun φ => ∑ y, conj (v φ y) * a φ y) μ := by
    apply integrable_finsetSum
    intro y _
    have hvc : MemLp (fun φ => conj (v φ y)) 2 μ :=
      (hv y).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (hv y).aestronglyMeasurable)
        (ae_of_all _ fun x => (Complex.norm_conj (v x y)).le)
    exact hvc.integrable_mul (ha y)
  unfold l2InnerField
  rw [← integral_add (hi hf) (hi hg)]
  apply integral_congr_ae
  filter_upwards [h] with φ hφ
  rw [hφ]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Split the tested block-gradient pairing at the reference length. -/
public theorem cubic_block_pairing_add (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (G H : TorusField (levelSide Q b M 0) → TorusSite (levelSide Q b M 0) → ℂ)
    (hG : ∀ x, MemLp (fun φ => G φ x) 2 (spinLaw b Q M mass g))
    (hH : ∀ x, MemLp (fun φ => H φ x) 2 (spinLaw b Q M mass g))
    (v : TorusField (levelSide Q b M j) → TorusSite (levelSide Q b M j) → ℂ)
    (hv : ∀ y, MemLp (fun φ => v φ y) 2 (levelLaw b Q M mass g j)) :
    let C := depthChain b Q M mass g
    let B : (TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) →
        TorusField (C.side j) → TorusSite (C.side j) → ℂ :=
      fun U => C.spinsToField j hj fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * U φ x
    l2InnerField (levelLaw b Q M mass g j) v (B (G + H)) =
      l2InnerField (levelLaw b Q M mass g j) v (B G) + l2InnerField (levelLaw b Q M mass g j) v (B H) := by
  intro C B
  have hm (U : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (hU : ∀ x, MemLp (fun φ => U φ x) 2 (C.extLaw 0)) (y : TorusSite (C.side j)) :
      MemLp (fun φ => B U φ y) 2 (levelLaw b Q M mass g j) :=
    (cubic_spinsTo_contraction hcons b Q M mass g hg j hj _
      (cubic_memLp_block C j hj hU y)).1
  exact cubic_l2InnerField_ae_add _ v (B G) (B H) (B (G + H)) (hm G hG) (hm H hH) hv
    (cubic_spinsToField_block_add hcons b Q M mass g hg j hj G H hG hH)

private theorem cubic_pairing_product_integrable {X : Type} (μ : Measure (X → ℝ))
    {f z : (X → ℝ) → ℂ} (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) :
    Integrable (fun φ => conj (f φ) * z φ) μ := by
  have hc : MemLp (fun φ => conj (f φ)) 2 μ :=
    hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_conj (f φ)).le)
  exact hc.integrable_mul hz

private theorem cubic_pairing_add {X : Type} (μ : Measure (X → ℝ))
    {f z w : (X → ℝ) → ℂ} (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) (hw : MemLp w 2 μ) :
    l2Inner μ f (z + w) = l2Inner μ f z + l2Inner μ f w := by
  simpa only [l2Inner, Pi.add_apply, mul_add] using
    integral_add (cubic_pairing_product_integrable μ hf hz) (cubic_pairing_product_integrable μ hf hw)

private theorem cubic_pairing_const {X : Type} (μ : Measure (X → ℝ))
    (f z : (X → ℝ) → ℂ) (c : ℂ) :
    l2Inner μ f (fun φ => c * z φ) = c * l2Inner μ f z := by
  unfold l2Inner
  simp only [mul_left_comm (conj (_ : ℂ)) c, integral_const_mul]

/-- Pairing with the projected source is the same as pairing with its
unprojected expression. Its generator term is in `L²`. -/
public theorem cubic_source_pairing {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (k : TorusSite N) {z f U V : TorusField N → ℂ} (B α : ℂ)
    (hf : f ∈ sectorPerp μ k) (hz : MemLp z 2 μ) (hV : MemLp V 2 μ)
    (he : z = perpPart μ (wave k) (U + B • V)) :
    MemLp U 2 μ ∧
    l2Inner μ f (α • U + B • V) = l2Inner μ f z + (α - 1) * l2Inner μ f U := by
  let c := l2Inner μ (wave k) (U + B • V) / ((sqNorm μ (wave k)).toReal : ℂ)
  have he' : U + B • V = z + c • wave k := by
    funext φ
    rw [he]
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, sub_add_cancel]
  have hUV : MemLp (U + B • V) 2 μ := he'.symm ▸ hz.add (hf.1.const_smul c)
  have hU : MemLp U 2 μ := by
    simpa only [add_sub_cancel_right] using hUV.sub (hV.const_smul B)
  have horth : l2Inner μ f (wave k) = 0 := by
    have hh := congrArg conj hf.2.2.2
    simpa only [l2Inner, ← integral_conj, map_mul, starRingEnd_self_apply, mul_comm, map_zero] using hh
  have hp := congrArg (l2Inner μ f) he'
  rw [cubic_pairing_add μ hf.2.1 hU (hV.const_smul B),
    cubic_pairing_add μ hf.2.1 hz (hf.1.const_smul c)] at hp
  change l2Inner μ f U + l2Inner μ f (fun φ => B * V φ) =
    l2Inner μ f z + l2Inner μ f (fun φ => c * wave k φ) at hp
  rw [cubic_pairing_const, cubic_pairing_const, horth, mul_zero, add_zero] at hp
  refine ⟨hU, ?_⟩
  rw [cubic_pairing_add μ hf.2.1 (hU.const_smul α) (hV.const_smul B)]
  change l2Inner μ f (fun φ => α * U φ) + l2Inner μ f (fun φ => B * V φ) = _
  rw [cubic_pairing_const, cubic_pairing_const]
  linear_combination hp

/-- Normalizing the source-resolvent solution gives a test datum of
squared norm one whenever the solution has positive norm. -/
public theorem cubic_normalize_sqNorm {X : Type} (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℂ)
    (_hf : MemLp f 2 μ) (hn : 0 < (sqNorm μ f).toReal) :
    sqNorm μ ((Real.sqrt (sqNorm μ f).toReal)⁻¹ • f) = 1 := by
  let r := Real.sqrt (sqNorm μ f).toReal
  have hr : 0 < r := Real.sqrt_pos.2 hn
  have hs : sqNorm μ f ≠ ∞ := by
    intro he
    rw [he, ENNReal.toReal_top] at hn
    exact (lt_irrefl _ hn)
  have he : ‖(r⁻¹ : ℝ) • (1 : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r⁻¹ ^ 2) := by
    rw [Complex.real_smul, mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.ofReal_pow (inv_nonneg.mpr hr.le)]
  calc
    _ = ENNReal.ofReal (r⁻¹ ^ 2) * sqNorm μ f := by
      change (∫⁻ φ, ‖(r⁻¹ : ℝ) • f φ‖ₑ ^ 2 ∂μ) =
        ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ φ, ‖f φ‖ₑ ^ 2 ∂μ
      simp only [Complex.real_smul, mul_one] at he
      simp_rw [Complex.real_smul, enorm_mul, mul_pow, he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (r⁻¹ ^ 2 * r ^ 2) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt hn.le, ENNReal.ofReal_toReal hs]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]

/-- Convert a squared norm bound to the norm used in the tested identity. -/
public theorem cubic_sqrt_toReal_le {a : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : a ≤ ENNReal.ofReal (B ^ 2)) : Real.sqrt a.toReal ≤ B := by
  rw [← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg B)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h)

end Phi44.Proofs
