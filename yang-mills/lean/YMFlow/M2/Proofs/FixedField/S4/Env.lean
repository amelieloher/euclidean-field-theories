module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# l.fixedfield, helper: the envelope formula (Schur complement)

`g(b) = Q(a(b), b)` with `D_zQ(a(b), b) = 0` for `b` near `0` (criticality), `a(0) = 0`: the mixed second
derivative of `g` at `0` is `Q_{b₁b₂} - Σ Q_{b₂z_i} M_{ii'} Q_{z_{i'}b₁}` for a left inverse `M` of the matrix
`H_{ij} = Q_{z_iz_j}` in a basis (`envelope`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The envelope formula.** -/
theorem envelope {Q : E × (ℝ × ℝ) → ℝ} {a : ℝ × ℝ → E} (hQ : ContDiffAt ℝ 2 Q 0)
    (ha : ContDiffAt ℝ 1 a 0) (ha0 : a 0 = 0)
    (hcrit : ∀ᶠ b in 𝓝 0, fderiv ℝ (fun z => Q (z, b)) (a b) = 0)
    (bs : Module.Basis ι ℝ E) (Mm : Matrix ι ι ℝ)
    (hM : Mm * (Matrix.of fun i j => fderiv ℝ (fderiv ℝ Q) 0 (bs i, 0) (bs j, 0)) = 1) :
    fderiv ℝ (fun b => fderiv ℝ (fun b => Q (a b, b)) b (0, 1)) 0 (1, 0) =
      fderiv ℝ (fderiv ℝ Q) 0 (0, (1, 0)) (0, (0, 1)) -
        ∑ i, ∑ i', fderiv ℝ (fderiv ℝ Q) 0 (bs i, 0) (0, (0, 1)) * Mm i i' *
          fderiv ℝ (fderiv ℝ Q) 0 (bs i', 0) (0, (1, 0)) := by
  set D2 := fderiv ℝ (fderiv ℝ Q) 0 with hD2
  have hsym : ∀ v w, D2 v w = D2 w v := (hQ.isSymmSndFDerivAt (by simp)).eq
  -- the curve `b ↦ (a b, b)`
  set γ : ℝ × ℝ → E × (ℝ × ℝ) := fun b => (a b, b) with hγ
  have hγ0 : γ 0 = 0 := by simp [γ, ha0]
  have hγc : ContDiffAt ℝ 1 γ 0 := ha.prodMk contDiffAt_id
  have hγt : Tendsto γ (𝓝 0) (𝓝 0) := by
    have := hγc.continuousAt.tendsto; rwa [hγ0] at this
  -- `Q` is `C²` near `γ b`, `a` is differentiable near `0`
  have hQev : ∀ᶠ p in 𝓝 (0 : E × (ℝ × ℝ)), ContDiffAt ℝ 2 Q p := hQ.eventually (by simp)
  have haev : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 1 a b := ha.eventually (by simp)
  have hQγ : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 Q (γ b) := hγt.eventually hQev
  -- first-order envelope
  have h1 : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), ∀ v : ℝ × ℝ,
      fderiv ℝ (fun b => Q (a b, b)) b v = fderiv ℝ Q (γ b) (0, v) := by
    filter_upwards [hcrit, haev, hQγ] with b hc hab hQb v
    have hQd : HasFDerivAt Q (fderiv ℝ Q (γ b)) (γ b) :=
      (hQb.differentiableAt (by norm_num)).hasFDerivAt
    have had : HasFDerivAt a (fderiv ℝ a b) b := (hab.differentiableAt (by norm_num)).hasFDerivAt
    have hg : HasFDerivAt (fun b => Q (a b, b)) ((fderiv ℝ Q (γ b)).comp ((fderiv ℝ a b).prod
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) b := hQd.comp b (had.prodMk (hasFDerivAt_id b))
    rw [hg.fderiv]
    have hz : HasFDerivAt (fun z => Q (z, b)) ((fderiv ℝ Q (γ b)).comp
        ((ContinuousLinearMap.id ℝ E).prod 0)) (a b) := by
      exact hQd.comp (a b) (f := fun z : E => (z, b))
        ((hasFDerivAt_id (a b)).prodMk (hasFDerivAt_const b (a b)))
    have hz0 : fderiv ℝ Q (γ b) (fderiv ℝ a b v, 0) = 0 := by
      have := congrArg (fun L => L (fderiv ℝ a b v)) (hz.fderiv.symm.trans hc)
      simpa using this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    have hsplit : ((fderiv ℝ a b v, v) : E × (ℝ × ℝ)) = (fderiv ℝ a b v, 0) + (0, v) := by simp
    rw [hsplit, map_add, hz0, zero_add]
  -- differentiability of `fderiv Q` along `γ` at `0`
  have hdQ : HasFDerivAt (fderiv ℝ Q) D2 (γ 0) := by
    rw [hγ0]
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ Q) 0 := hQ.fderiv_right (m := 1) (by norm_num)
    exact (hc1.differentiableAt (by norm_num)).hasFDerivAt
  have hγd : HasFDerivAt γ ((fderiv ℝ a 0).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) 0 :=
    ((ha.differentiableAt (by norm_num)).hasFDerivAt).prodMk (hasFDerivAt_id 0)
  have hder : ∀ w : E × (ℝ × ℝ), HasFDerivAt (fun b => fderiv ℝ Q (γ b) w)
      ((D2.comp ((fderiv ℝ a 0).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))).flip w) 0 := by
    intro w
    have := (hdQ.comp 0 hγd).clm_apply (hasFDerivAt_const w 0)
    simpa using this
  set x := fderiv ℝ a 0 (1, 0) with hx
  -- the derivative of the first-order formula
  have hL : fderiv ℝ (fun b => fderiv ℝ (fun b => Q (a b, b)) b (0, 1)) 0 (1, 0) =
      D2 (x, 0) (0, (0, 1)) + D2 (0, (1, 0)) (0, (0, 1)) := by
    have he : (fun b => fderiv ℝ (fun b => Q (a b, b)) b (0, 1)) =ᶠ[𝓝 0]
        fun b => fderiv ℝ Q (γ b) (0, (0, 1)) := h1.mono fun b hb => hb (0, 1)
    rw [he.fderiv_eq, (hder (0, (0, 1))).fderiv]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    have hsplit : ((x, (1, 0)) : E × (ℝ × ℝ)) = (x, 0) + (0, (1, 0)) := by simp
    rw [← hx, hsplit, map_add, _root_.add_apply]
  -- the derivative of the criticality
  have hC : ∀ w : E, D2 (x, 0) (w, 0) = -D2 (0, (1, 0)) (w, 0) := by
    intro w
    have hz : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), fderiv ℝ Q (γ b) (w, 0) = 0 := by
      filter_upwards [hcrit, hQγ] with b hc hQb
      have hQd : HasFDerivAt Q (fderiv ℝ Q (γ b)) (γ b) :=
        (hQb.differentiableAt (by norm_num)).hasFDerivAt
      have hz : HasFDerivAt (fun z => Q (z, b)) ((fderiv ℝ Q (γ b)).comp
          ((ContinuousLinearMap.id ℝ E).prod 0)) (a b) :=
        hQd.comp (a b) (f := fun z : E => (z, b))
          ((hasFDerivAt_id (a b)).prodMk (hasFDerivAt_const b (a b)))
      have := congrArg (fun L => L w) (hz.fderiv.symm.trans hc)
      simpa using this
    have h0 := (hder (w, 0)).fderiv
    rw [(Filter.EventuallyEq.fderiv_eq (hz : (fun b => fderiv ℝ Q (γ b) (w, 0)) =ᶠ[𝓝 0] fun _ => 0))] at h0
    rw [(hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).fderiv] at h0
    have h00 := congrArg (fun L => L (1, 0)) h0
    simp only [_root_.zero_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at h00
    have hsplit : ((x, (1, 0)) : E × (ℝ × ℝ)) = (x, 0) + (0, (1, 0)) := by simp
    rw [← hx, hsplit, map_add, _root_.add_apply] at h00
    linarith
  -- coordinates
  set Hm : Matrix ι ι ℝ := Matrix.of fun i j => D2 (bs i, 0) (bs j, 0) with hHm
  set c := bs.repr x with hc
  have hxsum : x = ∑ i, c i • bs i := (bs.sum_repr x).symm
  have hHc : ∀ j, ∑ i, Hm j i * c i = -D2 (bs j, 0) (0, (1, 0)) := by
    intro j
    have h := hC (bs j)
    rw [hsym (0, (1, 0))] at h
    rw [← h, hsym (x, 0)]
    conv_rhs => rw [hxsum]
    have hp : ((∑ i, c i • bs i, (0 : ℝ × ℝ)) : E × (ℝ × ℝ)) = ∑ i, c i • ((bs i, 0) : E × (ℝ × ℝ)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hp, map_sum]
    simp only [map_smul, smul_eq_mul, hHm, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcM : ∀ i, c i = -∑ i', Mm i i' * D2 (bs i', 0) (0, (1, 0)) := by
    intro i
    have hv : Hm.mulVec c = -fun j => D2 (bs j, 0) (0, (1, 0)) := by
      funext j; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]; exact hHc j
    have h2 : (Mm * Hm).mulVec c = Mm.mulVec (Hm.mulVec c) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [hM, Matrix.one_mulVec, hv, Matrix.mulVec_neg] at h2
    rw [h2]
    simp [Matrix.mulVec, dotProduct]
  have hp : ((∑ i, c i • bs i, (0 : ℝ × ℝ)) : E × (ℝ × ℝ)) = ∑ i, c i • ((bs i, 0) : E × (ℝ × ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hX : D2 (x, 0) (0, (0, 1)) =
      -∑ i, ∑ i', D2 (bs i, 0) (0, (0, 1)) * Mm i i' * D2 (bs i', 0) (0, (1, 0)) := by
    rw [hxsum, hp, map_sum, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, hcM i, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hL, hX]
  ring

end YMFlow.M2.Proofs.FixedField.S4
