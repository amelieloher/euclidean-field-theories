module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S12.Testing.PairedLift
import Phi44.Proofs.S12.Testing.Calculus

/-! The two identities (e.tested) and (e.testedR), paper lines 4347–4355. -/

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Testing

public theorem tested_pairings (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := torusGibbs (C.side 0) mass g
    let μj := gibbsLaw (C.H j)
    let hj' : j ≤ C.M := hj
    let ell := (b : ℝ) ^ j
    ∀ (k : TorusSite (C.side 0)) {f z : TorusField (C.side j) → ℂ}
      {v : TorusField (C.side j) → TorusSite (C.side j) → ℂ}
      {W : ℝ → TorusField (C.side 0) → ℂ}
      {G GW : ℝ → TorusField (C.side 0) → TorusSite (C.side 0) → ℂ}
      {α : ℝ → ℝ} {a R n : ℝ},
      let X := wave k
      let q : TorusSite (C.side j) := foldMomentum k
      let Y := wave q
      let B := (blockSymbol ell k : ℂ)
      let LX := generator (gibbsEnergy (C.side 0) mass g) X
      let LY := generator (C.H j) Y
      0 < R →
      IsFormResolvent μj (sectorPerp μj q) (a * (ell ^ 2 / R ^ 2)) z f v →
      IsWeakGenerator μ X (fun _ => waveCoeff k) LX →
      IsWeakGenerator μj Y (fun _ => waveCoeff q) LY →
      (∀ r, 0 < r → IsWeakGenerator μ (W r) (GW r)
        (((((r ^ 2)⁻¹ : ℝ) : ℂ)) • W r - ((n : ℂ) • X + (α r : ℂ) • LX))) →
      (∀ r, 0 < r → ∀ x, MemLp (fun φ => G r φ x) 2 μ) →
      (∀ r φ x, GW r φ x = G r φ x - (α r : ℂ) * waveCoeff k x) →
      (∀ r, 0 < r → IsWeakGrad μj (C.spinsTo j hj' (W r)) (classicalGrad (C.spinsTo j hj' (W r)))) →
      C.spinsTo j hj' (W R) ∈ sectorPerp μj q →
      (l2Inner μj z (C.spinsTo j hj' (W R)) / (ell : ℂ) -
        l2InnerField μj v (C.gradDifference j hj' a (W R) (GW R)) =
        (a : ℂ) * l2Inner μj f (fun φ => (α R : ℂ) * B * LY φ +
          (ell : ℂ) * (n : ℂ) * C.spinsTo j hj' X φ)) ∧
      ∀ h, IsWeakGenerator μj f v h → ∀ r, 0 < r →
        l2InnerField μj v (C.gradDifference j hj' a (W r) (GW r)) =
          l2Inner μj (fun φ => -h φ) (C.spinsTo j hj' (W r)) / (ell : ℂ) -
            (a : ℂ) * l2InnerField μj v (pushedGradient C j hj' (fun φ x => G r φ x - waveCoeff k x)) -
            (a : ℂ) * ((α r - 1 : ℝ) : ℂ) * B * l2Inner μj f LY := by
  intro C μ μj hj' ell k f z v W G GW α a R n X q Y B LX LY hR hf hX hY hW hG hGW hRev hPerp
  let t := (((ell⁻¹ : ℝ) : ℂ)) • liftVector C j hj' v
  let d := forwardFromLevel C j hj' f
  let xGrad (_ : TorusField (C.side 0)) : TorusSite (C.side 0) → ℂ := waveCoeff k
  let yGrad (_ : TorusField (C.side j)) : TorusSite (C.side j) → ℂ := waveCoeff q
  have ht : IsWeakGrad μ d t := forward_weakGrad hLift hg j hj hf.2.2.1
  have hv := hf.2.2.1.2.1
  have hell : (ell : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b)))
  have hγ : (((ell⁻¹ : ℝ) : ℂ)) = (ell : ℂ)⁻¹ := ofReal_inv _
  have hxpair : l2InnerField μj v (pushedGradient C j hj' xGrad) =
      -(B * l2Inner μj f LY) := by
    have hh := pushed_wave hD hg ho j hj k
    change pushedGradient C j hj' xGrad = B • yGrad at hh
    have htY : l2InnerField μj v yGrad = -l2Inner μj f LY := hY.2.2 f v hf.2.2.1
    rw [hh, field_scale, htY, mul_neg]
  have hxp : (ell : ℂ) * l2Inner μ d LX = B * l2Inner μj f LY := by
    have h := lift_pair hD hCons hg j hj hX.1.2.1 hv
    change l2InnerField μj v (pushedGradient C j hj' xGrad) =
      (ell : ℂ) * l2InnerField μ t xGrad at h
    have htX : l2InnerField μ t xGrad = -l2Inner μ d LX := hX.2.2 d t ht
    rw [hxpair, htX, mul_neg, neg_inj] at h
    exact h.symm
  have hdPair {F : TorusField (C.side 0) → ℂ} (hF : MemLp F 2 μ) :
      l2Inner μj f (C.spinsTo j hj' F) = l2Inner μ d F :=
    spinsTo_pairing hD hCons hg j hj hF hf.2.2.1.1
  have hDiff (r : ℝ) (hr : 0 < r) :
      l2InnerField μj v (C.gradDifference j hj' a (W r) (GW r)) =
        (ell : ℂ)⁻¹ * l2InnerField μj v (classicalGrad (C.spinsTo j hj' (W r))) -
          (a : ℂ) * l2InnerField μj v (pushedGradient C j hj' (GW r)) := by
    have he : C.gradDifference j hj' a (W r) (GW r) =
        (((ell⁻¹ : ℝ) : ℂ)) • classicalGrad (C.spinsTo j hj' (W r)) -
          (a : ℂ) • pushedGradient C j hj' (GW r) := by
      rw [hγ]
      funext φ y
      unfold ObservationChain.gradDifference
      change ((C.b : ℂ) ^ j)⁻¹ * classicalGrad (C.spinsTo j hj' (W r)) φ y -
        (a : ℂ) * pushedGradient C j hj' (GW r) φ y =
        (ell : ℂ)⁻¹ * classicalGrad (C.spinsTo j hj' (W r)) φ y -
          (a : ℂ) * pushedGradient C j hj' (GW r) φ y
      have he : (ell : ℂ) = (C.b : ℂ) ^ j := by
        change (((b : ℝ) ^ j : ℝ) : ℂ) = (b : ℂ) ^ j
        push_cast
        rfl
      rw [he]
    rw [he]
    rw [field_sub (V := (((ell⁻¹ : ℝ) : ℂ)) • classicalGrad (C.spinsTo j hj' (W r)))
      (W := (a : ℂ) • pushedGradient C j hj' (GW r)) hv
      (fun i => ((hRev r hr).2.1 i).const_smul (((ell⁻¹ : ℝ) : ℂ)))
      (fun i => (pushed_memLp hD hCons hg j hj (hW r hr).1.2.1 i).const_smul (a : ℂ)),
      field_scale, field_scale, hγ]
  constructor
  · have hForm := congrArg (conj : ℂ → ℂ)
      (hf.2.2.2 _ _ hPerp (hRev R hR))
    rw [map_add, map_mul, conj_ofReal, ← field_symm v, ← scalar_symm f, ← scalar_symm z] at hForm
    have hLiftW := lift_pair hD hCons hg j hj (hW R hR).1.2.1 hv
    change l2InnerField μj v (pushedGradient C j hj' (GW R)) =
      (ell : ℂ) * l2InnerField μ t (GW R) at hLiftW
    have hw := (hW R hR).2.2 d t ht
    let s := (((R ^ 2)⁻¹ : ℝ) : ℂ)
    have hWX := (hW R hR).1.1
    change l2InnerField μ t (GW R) =
      -l2Inner μ d (s • W R - ((n : ℂ) • X + (α R : ℂ) • LX)) at hw
    rw [scalar_sub ht.1 (hWX.const_smul s) ((hX.1.1.const_smul (n : ℂ)).add
      (hX.2.1.const_smul (α R : ℂ))), scalar_add ht.1 (hX.1.1.const_smul (n : ℂ))
      (hX.2.1.const_smul (α R : ℂ)), scalar_scale, scalar_scale, scalar_scale] at hw
    have hRHS : l2Inner μj f (fun φ => (α R : ℂ) * B * LY φ +
          (ell : ℂ) * (n : ℂ) * C.spinsTo j hj' X φ) =
        ((α R : ℂ) * B) * l2Inner μj f LY + ((ell : ℂ) * (n : ℂ)) * l2Inner μ d X := by
      change l2Inner μj f (((α R : ℂ) * B) • LY +
        ((ell : ℂ) * (n : ℂ)) • C.spinsTo j hj' X) = _
      rw [scalar_add hf.2.2.1.1 (hY.2.1.const_smul _)
        ((spinsTo_memLp hD hCons hg j hj hX.1.1).const_smul _),
        scalar_scale, scalar_scale, hdPair hX.1.1]
    have hcoef : ((a * (ell ^ 2 / R ^ 2) : ℝ) : ℂ) / (ell : ℂ) =
        (a : ℂ) * (ell : ℂ) * s := by
      unfold s
      push_cast
      field_simp [hell]
    rw [hRHS, hDiff R hR, hLiftW, hw, ← hForm, add_div, ← div_mul_eq_mul_div, hcoef, hdPair hWX, div_eq_mul_inv]
    linear_combination (a : ℂ) * (α R : ℂ) * hxp
  · intro h hh r hr
    let U := C.spinsTo j hj' (W r)
    let K := classicalGrad U
    let Gdiff := fun φ x => G r φ x - waveCoeff k x
    let c := ((α r - 1 : ℝ) : ℂ)
    have hGI (x : TorusSite (C.side 0)) : MemLp (fun φ => Gdiff φ x) 2 μ :=
      (hG r hr x).sub (hX.1.2.1 x)
    have hGS : GW r = Gdiff - c • xGrad := by
      funext φ x
      rw [hGW]
      change _ = (G r φ x - waveCoeff k x) - c * waveCoeff k x
      dsimp only [c]
      push_cast
      ring
    have hpush : l2InnerField μj v (pushedGradient C j hj' (GW r)) =
        l2InnerField μj v (pushedGradient C j hj' Gdiff) +
          c * B * l2Inner μj f LY := by
      have h₁ := lift_pair hD hCons hg j hj (hW r hr).1.2.1 hv
      have h₂ := lift_pair hD hCons hg j hj hGI hv
      have h₃ := lift_pair hD hCons hg j hj hX.1.2.1 hv
      change l2InnerField μj v (pushedGradient C j hj' xGrad) =
        (ell : ℂ) * l2InnerField μ t xGrad at h₃
      change l2InnerField μj v (pushedGradient C j hj' (GW r)) =
        (ell : ℂ) * l2InnerField μ t (GW r) at h₁
      change l2InnerField μj v (pushedGradient C j hj' Gdiff) =
        (ell : ℂ) * l2InnerField μ t Gdiff at h₂
      rw [hGS, field_sub (W := c • xGrad) ht.2.1 hGI
        (fun i => (hX.1.2.1 i).const_smul c), field_scale] at h₁
      rw [hxpair] at h₃
      rw [hGS]
      linear_combination h₁ - h₂ + c * h₃
    have hTest : l2InnerField μj v K = l2Inner μj (fun φ => -h φ) U := by
      have htest := hh.2.2 U K (hRev r hr)
      rw [field_symm v K, htest, map_neg, ← scalar_symm h U]
      change -l2Inner μj h U = l2Inner μj (-h) U
      rw [scalar_symm h U, scalar_symm (-h) U, show -h = (-1 : ℂ) • h by simp, scalar_scale,
        neg_one_mul, map_neg]
    rw [hDiff r hr, hpush]
    change (ell : ℂ)⁻¹ * l2InnerField μj v K - _ = _
    rw [hTest]
    change _ = l2Inner μj (fun φ => -h φ) U / (ell : ℂ) -
      (a : ℂ) * l2InnerField μj v (pushedGradient C j hj' Gdiff) -
      (a : ℂ) * c * B * l2Inner μj f LY
    rw [div_eq_mul_inv]
    ring

end Phi44.Proofs.S12Testing
