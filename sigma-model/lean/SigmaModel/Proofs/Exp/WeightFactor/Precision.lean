module

public import SigmaModel.Proofs.Exp.WeightFactor.RegularKernels
public import SigmaModel.Proofs.Exp.WeightFactor.Gram
import SigmaModel.Proofs.Obs.Fold.FoldBound
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra

/-!
# Precision perturbations for WeightFactorContinuity (L7073–L7078)
The cut-root bound adapts SigmaModel/Proofs/Exp/Precision/Precision.lean in this repository.
-/

public section

namespace SigmaModel.WeightFactor

open ObsEnergy

variable {G : Type} [AddCommGroup G]

private theorem edge_fibre (T : Periods G) (e f : EdgeOf Lattice) :
    (T.proj e.1, e.2) = (T.proj f.1, f.2) ↔
      ∃ p : T.proj.ker, ((p : Lattice) + e.1, e.2) = f := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine ⟨⟨f.1 - e.1, ?_⟩, Prod.ext (sub_add_cancel _ _) h₂⟩
    change T.proj (f.1 - e.1) = 0
    simp [h₁]
  · rintro ⟨p, hp⟩
    rw [← hp, map_add]
    have h : T.proj (p : Lattice) = 0 := p.property
    simp [h]

/-- Truncation and folding preserve the exponential bounds of the root. -/
theorem folded_cut_root_bound {G' : Type} [AddCommGroup G']
    (T : Periods G) (T' : Periods G')
    {O : StepOps Lattice Lattice} {g : StepGrid} {ε : EdgeCoef} {c B : ℝ}
    (he : O.root = edgeKer ε) (hc : 0 ≤ c)
    (hB : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root B B)
    (s : ℝ) : KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c
      ((O.cut g s).fold T T').root B B := by
  let : AddAction T.proj.ker (EdgeOf Lattice) :=
    { vadd := fun p e => ((p : Lattice) + e.1, e.2)
      zero_vadd := fun e => by change (0 + e.1, e.2) = e; simp
      add_vadd := fun p q e => by
        change (((p : Lattice) + q) + e.1, e.2) = ((p : Lattice) + (q + e.1), e.2)
        rw [add_assoc] }
  let le (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1, e.2)
  let pe (e : EdgeOf Lattice) : EdgeOf G := (T.proj e.1, e.2)
  have hle (e f : EdgeOf Lattice) : ‖(O.cut g s).root e f‖ ≤ ‖O.root e f‖ := by
    change ‖if placeDist (edgePlace e) (edgePlace f) ≤ s then O.root e f else 0‖ ≤ _
    split_ifs <;> simp
  refine FoldBound.proof T.proj.ker _ _ _ _ le pe pe ((O.cut g s).root)
    (fun e f => euclNorm (e.1 - f.1)) (fun e f => T.dist e.1 f.1) c B B hc
    (fun e => by simp [le, pe, T.proj_lift]) (edge_fibre T) (edge_fibre T)
    (fun e => ⟨le e, by simp [pe, le, T.proj_lift]⟩) ?_ ?_ ?_ ?_
  · intro p e h
    change ((p : Lattice) + e.1, e.2) = e at h
    apply Subtype.ext
    exact add_right_cancel (show (p : Lattice) + e.1 = (0 : Lattice) + e.1 by
      simpa only [zero_add] using congrArg Prod.fst h)
  · intro p e f
    have hd (x y : Lattice) : (p : Lattice) + x - (p + y) = x - y := by abel
    have hp : edgePlace ((p : Lattice) + e.1, e.2) -
        edgePlace ((p : Lattice) + f.1, f.2) = edgePlace e - edgePlace f := by
      ext i
      simp only [edgePlace, Pi.sub_apply, Pi.add_apply]
      ring
    change (if placeDist (edgePlace ((p : Lattice) + e.1, e.2))
        (edgePlace ((p : Lattice) + f.1, f.2)) ≤ s then
      O.root ((p : Lattice) + e.1, e.2) ((p : Lattice) + f.1, f.2) else 0) =
      (if placeDist (edgePlace e) (edgePlace f) ≤ s then O.root e f else 0)
    simp only [placeDist, hp, he, edgeKer, hd]
  · intro e f
    rw [← euclNorm_neg (e.1 - f.1), neg_sub]
    exact dist_le T (by simp [pe, map_sub])
  · constructor
    · intro e
      have h := hB.1 e
      have hl (f : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩
    · intro f
      have h := hB.2 f
      have hl (e : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩

/-- The absolute column sum of the two fine energy rows controls the Gram perturbation. -/
theorem rowKer_column_bound (T : Periods G) {K : EdgeOf G → EdgeOf G → ℝ} {B c₀ : ℝ}
    (hB : 0 ≤ B) (hK : KernelLe (fun _ _ => 0) 0 K B B) (x : G) :
    Summable (fun i => |rowKer T.step c₀ K i x|) ∧
      (∑' i, |rowKer T.step c₀ K i x|) ≤ 4 * √c₀ + 4 * B := by
  have hg : KernelLe (fun _ _ => 0) 0 (gradKer T.step) 2 4 := by
    simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using
      ObsEnergy.grad_bound T (a := 0) le_rfl
  have hprod := (Bg.KernelProduct.proof (EdgeOf G) (EdgeOf G) G ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 K (gradKer T.step)
    B B 2 4 le_rfl hB hB (by norm_num) (by norm_num) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) hK hg).2
  have hfirst : Summable (fun e => |√c₀ * gradKer T.step e x|) ∧
      (∑' e, |√c₀ * gradKer T.step e x|) ≤ 4 * √c₀ := by
    have h : Summable (fun e => |gradKer T.step e x|) ∧
        (∑' e, |gradKer T.step e x|) ≤ 4 := by
      simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using hg.2 x
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨h.1.mul_left _, by
      rw [tsum_mul_left, mul_comm 4]
      exact mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)⟩
  have hsecond : Summable (fun e => |kerMul K (gradKer T.step) e x|) ∧
      (∑' e, |kerMul K (gradKer T.step) e x|) ≤ B * 4 := by
    simpa only [kerMul, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using hprod.2 x
  have hs : Summable (fun i => |rowKer T.step c₀ K i x|) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
    refine ⟨fun i => ?_, Summable.of_finite⟩
    fin_cases i
    · simpa [rowKer] using hfirst.1
    · simpa [rowKer] using hsecond.1
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  simpa [rowKer, mul_comm B 4] using add_le_add hfirst.2 hsecond.2

end SigmaModel.WeightFactor
