module

public import Phi44.Proofs.S12.Lift.Classical
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Lift.Marginal
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S12.Lift.Transfer
import Phi44.Proofs.S12.OneForm.Quartic

/-! The weak forward gradient identity (e.lift), paper lines 3842–3846 and 3853. -/

open Filter MeasureTheory
open scoped Matrix Topology ContDiff ENNReal

namespace Phi44.Proofs

open Lift

private theorem extEllPos (C : ObservationChain) (e : ℕ) : 0 < C.extEll e := by
  cases e with
  | zero => exact zero_lt_one
  | succ e => exact pow_pos (Nat.cast_pos.mpr C.b_pos) e

private theorem depthDensity (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∃ H : TorusField (C.extSide e) → ℝ, Continuous H ∧ HasGibbsDensity H ∧ C.extLaw e = gibbsLaw H := by
  obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
  cases e with
  | zero =>
    exact ⟨_, (OneForm.smoothGibbsEnergy mass g).continuous, hspin, rfl⟩
  | succ j =>
    exact ⟨_, continuousFlowEnergy hD b Q M mass g hg j, hlevel j (by omega), rfl⟩

private theorem liftZero (C : ObservationChain) (e : ℕ) (he : e + 0 ≤ C.M + 1)
    {f : TorusField (C.extSide (e + 0)) → ℂ}
    {v : TorusField (C.extSide (e + 0)) → TorusSite (C.extSide (e + 0)) → ℂ}
    (hf : IsWeakGrad (C.extLaw (e + 0)) f v) :
    IsWeakGrad (C.extLaw e) (C.condExpDown e 0 he f)
      (fun p x => ((C.extEll e / C.extEll (e + 0) : ℝ) : ℂ) *
        ∑ y, (C.blockSum e 0 he y x : ℂ) * C.condExpDown e 0 he (fun z => v z y) p) := by
  have hCond (a : TorusField (C.extSide e) → ℂ) : C.condExpDown e 0 he a = a := by
    funext p
    change (∫ z, a z ∂Measure.dirac p) = a p
    exact integral_dirac _ _
  have hScale : C.extEll e / C.extEll (e + 0) = 1 := div_self (extEllPos C e).ne'
  have hb (x y : TorusSite (C.extSide e)) : C.blockSum e 0 he y x = if y = x then 1 else 0 := by
    have hScale' : C.extEll (e + 0) / C.extEll e = 1 := div_self (extEllPos C e).ne'
    rw [ObservationChain.blockSum, hScale', one_smul, ObservationChain.meanMap, Matrix.one_apply]
  have hv : (fun p x => ((C.extEll e / C.extEll (e + 0) : ℝ) : ℂ) *
        ∑ y, (C.blockSum e 0 he y x : ℂ) * C.condExpDown e 0 he (fun z => v z y) p) = v := by
    funext p x
    simp only [hScale, Complex.ofReal_one, one_mul, hCond, hb, apply_ite Complex.ofReal,
      Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rwa [hCond, hv]

private theorem weightedSumMemLp {E J : Type*} [MeasurableSpace E] [Fintype J] {μ : Measure E}
    {w : E → J → ℂ} (hw : ∀ j, MemLp (fun z => w z j) 2 μ) (c : J → ℂ) :
    MemLp (fun z => ∑ j, c j * w z j) 2 μ :=
  memLp_finsetSum _ fun j _ => (hw j).const_smul (c j)

private theorem weightedSumToLp {E J : Type*} [MeasurableSpace E] [Fintype J] {μ : Measure E}
    {w : E → J → ℂ} (hw : ∀ j, MemLp (fun z => w z j) 2 μ) (c : J → ℂ) :
    (weightedSumMemLp hw c).toLp (fun z => ∑ j, c j * w z j) =
      ∑ j, c j • (hw j).toLp (fun z => w z j) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (weightedSumMemLp hw c),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j => c j • (hw j).toLp (fun z => w z j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) ((hw j).toLp (fun z => w z j))),
    ae_all_iff.mpr (fun j => (hw j).coeFn_toLp)] with z hz hsum hsmul hrep
  rw [hz, hsum]
  exact Finset.sum_congr rfl fun j _ => by rw [hsmul j, Pi.smul_apply, hrep j, smul_eq_mul]

private theorem weakGradKernel {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H₀ : (I → ℝ) → ℝ} {H₁ : (J → ℝ) → ℝ}
    (hH₀ : Continuous H₀) (hH₁ : Continuous H₁)
    (hd₀ : HasGibbsDensity H₀) (hd₁ : HasGibbsDensity H₁)
    (κ : (I → ℝ) → Measure (J → ℝ)) (hκ : Measurable κ)
    (hm : (gibbsLaw H₀).bind κ = gibbsLaw H₁) (hp : ∀ x, IsProbabilityMeasure (κ x))
    (hdom : ∀ x, ∃ K : ENNReal, K < ⊤ ∧ κ x ≤ K • gibbsLaw H₁)
    (r : ℂ) (c : I → J → ℂ) :
    let T (a : (J → ℝ) → ℂ) := fun z => ∫ y, a y ∂κ z
    let U (w : (J → ℝ) → J → ℂ) (z : I → ℝ) (i : I) := r * ∑ j, c i j * T (fun x => w x j) z
    (∀ a, ContDiff ℝ ∞ a → HasCompactSupport a →
      Differentiable ℝ (T a) ∧ classicalGrad (T a) = U (classicalGrad a)) →
    ∀ {f v}, IsWeakGrad (gibbsLaw H₁) f v → IsWeakGrad (gibbsLaw H₀) (T f) (U v) := by
  intro T U hclass f v hf
  let F := J → ℝ
  let μ := gibbsLaw H₀
  let ν := gibbsLaw H₁
  have hT {a : F → ℂ} (ha : MemLp a 2 ν) : MemLp (T a) 2 μ :=
    (kernelContraction hκ hm hp hdom ha).choose
  have hTL {a : ℕ → F → ℂ} {f' : F → ℂ} (ha : ∀ n, MemLp (a n) 2 ν)
      (hf' : MemLp f' 2 ν)
      (ht : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hf'.toLp f'))) :
      Tendsto (fun n => (hT (ha n)).toLp (T (a n))) atTop (𝓝 ((hT hf').toLp (T f'))) :=
    kernelTendsto hκ hm hp hdom ha hf' (fun n => hT (ha n)) (hT hf') ht
  have hU {w : F → J → ℂ} (hw : ∀ j, MemLp (fun z => w z j) 2 ν) (i : I) :
      MemLp (fun z => U w z i) 2 μ :=
    (weightedSumMemLp (fun j => hT (hw j)) (c i)).const_smul r
  have hUL {w : ℕ → F → J → ℂ} {v' : F → J → ℂ} (hw : ∀ n j, MemLp (fun z => w n z j) 2 ν)
      (hv' : ∀ j, MemLp (fun z => v' z j) 2 ν)
      (ht : ∀ j, Tendsto (fun n => (hw n j).toLp (fun z => w n z j)) atTop
        (𝓝 ((hv' j).toLp (fun z => v' z j)))) (i : I) :
      Tendsto (fun n => (hU (hw n) i).toLp (fun z => U (w n) z i)) atTop
        (𝓝 ((hU hv' i).toLp (fun z => U v' z i))) := by
    have hrepr {u : F → J → ℂ} (hu : ∀ j, MemLp (fun z => u z j) 2 ν) :
        (hU hu i).toLp (fun z => U u z i) =
          r • ∑ j, c i j • (hT (hu j)).toLp (T (fun z => u z j)) := by
      let hu' (j : J) := hT (hu j)
      let hsum := weightedSumMemLp hu' (c i)
      change (hsum.const_smul r).toLp (r • fun z => ∑ j, c i j * T (fun x => u x j) z) = _
      exact (MemLp.toLp_const_smul r hsum).trans
        (congrArg (fun l : Lp ℂ 2 μ => r • l) (weightedSumToLp hu' (c i)))
    have ht' := (tendsto_finsetSum Finset.univ fun j _ => (hTL (fun n => hw n j) (hv' j) (ht j)).const_smul
      (c i j)).const_smul r
    rw [hrepr hv']
    exact ht'.congr' (Eventually.of_forall fun n => (hrepr (hw n)).symm)
  let P (a : F → ℂ) (G : F → J → ℂ) := IsWeakGrad μ (T a) (U G)
  refine weakGradDensity hH₁ hd₁ P ?_ ?_ hf
  · intro a ha hac
    have := hd₁.isProbabilityMeasure
    have haL : MemLp a 2 ν := ha.continuous.memLp_of_hasCompactSupport hac
    have hG (j : J) : MemLp (partialAt a j) 2 ν :=
      (OneForm.smoothPartial ha j).continuous.memLp_of_hasCompactSupport (OneForm.compactPartial hac j)
    obtain ⟨hdiff, hG'⟩ := hclass a ha hac
    change IsWeakGrad μ (T a) (U (classicalGrad a))
    rw [← hG']
    exact weakGradOfDifferentiable hH₀ hd₀ hdiff (hT haL) (fun i => by
      have hi : partialAt (T a) i = fun z => U (classicalGrad a) z i :=
        congrArg (fun V z => V z i) hG'
      rw [hi]
      exact hU hG i)
  · intro a G f' v' ha hG hf' hv' hta htG hP
    exact weakGradClosed hH₀ hd₀ hP (hT hf') (hU hv')
      (hTL ha hf' hta) (hUL hG hv' htG)

public theorem liftGradientWeak_of (h1 : Phi44.LiftGradient.Stmt) (_h2 : Phi44.LiftLaw.Stmt)
    (h3 : Phi44.ChainConsistency.Stmt) (h4 : Phi44.ForwardDomination.Stmt)
    (h5 : Phi44.FlowDomain.Stmt) : Phi44.LiftGradient.Weak.Stmt := by
  intro b Q M _ _ mass g hg C e d hd f v hf
  cases d with
  | zero => exact liftZero C e hd hf
  | succ d =>
    let k := d + 1
    let E := TorusField (C.extSide e)
    let F := TorusField (C.extSide (e + k))
    let J := TorusSite (C.extSide (e + k))
    let I := TorusSite (C.extSide e)
    let κ := C.forwardLaw e k hd
    let T (a : F → ℂ) := C.condExpDown e k hd a
    let r : ℂ := (C.extEll e / C.extEll (e + k) : ℝ)
    let c (i : I) (j : J) : ℂ := C.blockSum e k hd j i
    let U (w : F → J → ℂ) (z : E) (i : I) := r * ∑ j, c i j * T (fun x => w x j) z
    have hh : e + k ≤ M + 1 := hd
    obtain ⟨H₀, hH₀, hd₀, hμ⟩ := depthDensity h5 b Q M mass g hg e (by omega)
    obtain ⟨H₁, hH₁, hd₁, hν⟩ := depthDensity h5 b Q M mass g hg (e + k) hh
    obtain ⟨hκ, hm⟩ := forwardMarginal h5 h3 b Q M mass g hg e k hh

    have hm' : (gibbsLaw H₀).bind κ = gibbsLaw H₁ := by
      change ((depthChain b Q M mass g).extLaw e).bind κ =
        (depthChain b Q M mass g).extLaw (e + k) at hm
      rwa [hμ, hν] at hm
    have hp (x : E) : IsProbabilityMeasure (κ x) := (h4 b Q M mass g hg e d hd x).1
    have hdom (x : E) : ∃ K : ENNReal, K < ⊤ ∧ κ x ≤ K • gibbsLaw H₁ := by
      have hh := (h4 b Q M mass g hg e d hd x).2
      change ∃ K : ENNReal, K < ⊤ ∧ κ x ≤ K • (depthChain b Q M mass g).extLaw (e + k) at hh
      rwa [hν] at hh
    change IsWeakGrad ((depthChain b Q M mass g).extLaw e) (T f) (U v)
    change IsWeakGrad ((depthChain b Q M mass g).extLaw (e + k)) f v at hf
    rw [hμ]
    rw [hν] at hf
    refine weakGradKernel hH₀ hH₁ hd₀ hd₁ κ hκ hm' hp hdom r c ?_ hf
    intro a ha hac
    obtain ⟨hdiff, hgrad⟩ := h1 C e k hd a (hasExpGradientOfCompact ha hac)
    refine ⟨hdiff, ?_⟩
    have hr : r * ((C.extEll (e + k) / C.extEll e : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h₀ := (extEllPos C e).ne'
      have h₁ := (extEllPos C (e + k)).ne'
      field_simp [h₀, h₁]
      simp
    funext z i
    change partialAt (T a) i z = r * ∑ j, c i j * T (partialAt a j) z
    rw [← hgrad z i, ← mul_assoc, hr, one_mul]

end Phi44.Proofs
